from pathlib import Path
import re,sys,os,subprocess,time,graphlib,concurrent.futures,shutil
f=Path(__file__).parent.resolve()
root=f; src=root/'source'
build=Path(os.environ.get('ZOUT',root/'build')).resolve()
build.mkdir(exist_ok=True,parents=True)
env=dict(os.environ,LEAN_PATH=str(build),LEAN_NUM_THREADS='1',PATH=str(f/'tools')+':'+os.environ['PATH'])
print(subprocess.check_output(['lean','--version'],env=env,text=True),flush=True)
def plan(top):
    todo=top[:]; g={}
    while todo:
        name=todo.pop()
        if name in g:continue
        path=src/(name+'.lean')
        g[name]=[i for i in re.findall(r'^import (\w+)',path.read_text(),re.M) if (src/(i+'.lean')).is_file()]
        todo.extend(g[name])
    return g
graph=plan(sys.argv[1:] or ['Conclusion'])
def compile(name):
    obj=build/(name+'.olean');log=build/(name+'.log')
    srcfile=src/(name+'.lean')
    deps=[srcfile,*[build/(m+'.olean') for m in graph[name]]]
    if name in ['Verify','Classic','Published','Printed','Literal160']:deps+=list(src.glob('*.t*'))
    if obj.is_file() and all(obj.stat().st_mtime > d.stat().st_mtime for d in deps): return 'cached'
    with log.open('w') as w:
        p=subprocess.run(['lean','-j1','-DElab.async=false','-o',str(obj),str(srcfile)],cwd=src,env=env,stdout=w,stderr=subprocess.STDOUT)
    t=log.read_text()
    if p.returncode or 'sorryAx' in t or 'declaration uses `sorry`' in t:
        obj.unlink(missing_ok=True)
        print('FAILED',name,t[-1800:],flush=True)
        return 'failed'
    return 'compiled'
order=graphlib.TopologicalSorter(graph);order.prepare()
jobs=int(os.environ.get('NJ','1'));start=time.monotonic()
waiting=[];running={};done=set();bad=[]
with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
    while order.is_active():
        waiting.extend(order.get_ready())
        while waiting and len(running)<jobs:
            name=waiting.pop()
            running[pool.submit(compile,name)]=name
        if not running:break
        for task in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED).done:
            name=running.pop(task)
            status=task.result()
            if status!='failed':order.done(name);done.add(name)
            else:bad.append(name)
            print(f'{len(done)}/{len(graph)} {time.monotonic()-start:.1f}s {status} {name}',flush=True)
if bad or len(done)<len(graph):sys.exit('Failures '+str(bad))
print('OK',len(done),'modules')
for named in (sys.argv[1:] or ['Conclusion']):print((build/(named+'.log')).read_text()[-1200:])
