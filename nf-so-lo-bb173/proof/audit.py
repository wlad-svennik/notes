"""Check the proof dependencies printed by Lean, then replay the modules."""
import shutil,subprocess,pathlib,re,os,graphlib,sys
root=pathlib.Path(__file__).resolve().parent
src=root/'source'
build=pathlib.Path(os.environ.get('ZOUT',root/'build')).resolve()
env=dict(os.environ,LEAN_PATH=str(build),LEAN_NUM_THREADS='1')
graph={}
for f in sorted(src.glob('*.lean')):
    module=f.stem
    graph[module]=[n for n in re.findall(r'^import (\w+)',f.read_text(),re.M)if (src/(n+'.lean')).is_file()]
    evidence=(build/(module+'.log')).read_text()
    assert (build/(module+'.olean')).is_file()
    assert 'error:' not in evidence and 'sorryAx' not in evidence,module
names=['MeasuredMachine.machine_iff_model','PointModel.model_iff','Upper.Realization.no_two','Z160.machine_to_rules','Z160.word_matches','MeasuredMachine.consequences','PointModel.no_escape',
       'PointModel.no_counter','PointModel.skolem','PointModel.selection','PointModel.bounded','PointModel.context','PointModel.decision','PointModel.selector','PointModel.least']
alllogs='\n'.join((build/(k+'.log')).read_text() for k in graph)
for name in names:
    line=next(line for line in alllogs.splitlines() if line.startswith("'"+name+"' "))
    print(line,flush=True)
    assert 'does not depend on any axioms' in line or set(line.split('[')[-1].rstrip(']').split(', '))<={'propext','Classical.choice','Quot.sound'}
print('Proof dependency audit passed.',flush=True)
if os.environ.get('REPLAY','1')!='0':
    modules=list(graphlib.TopologicalSorter(graph).static_order())
    for i in range(0,len(modules),18):
        batch=modules[i:i+18]
        print('Rechecking',*batch,flush=True)
        subprocess.run(['leanchecker','--verbose',*batch],cwd=src,env=env,check=True)
    print('Kernel replay passed for all',len(modules),'modules.',flush=True)
