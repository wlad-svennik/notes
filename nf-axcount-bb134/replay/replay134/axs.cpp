#include "BBOptimiser/decoder/extra.h"
#include "BBOptimiser/decoder/repeat.h"
using namespace std;
#include <unistd.h>
int n,target;
double biasB,biasC;
double effort;
auto started=chrono::steady_clock::now(); 
void throttle(){
 if(effort<.999){double dt=chrono::duration<double>(chrono::steady_clock::now()-started).count();
 double todo=clock()/1e6/effort-dt;
 if(todo>0)usleep(min(900000.,todo*1000000));}
}
string theory;
vector<string> words[8];vector<int> tails[8];
uint64_t checks,evals,computed,actuals;
int best,bestSc=1000;
set<uint64_t> outputs;
struct Layout{
 Tree t;
 int ids[8],order[8];
 int bound,cost,nodes,wrong;
 double value; int hint;
 string spell(bool comma=false) const{
  string x;
  for(int i=0;i<n;i++){int k=order[i];x+=words[k][ids[k]];if(comma)x+=',';}
  return x;
 }
 bool tailsafe(){
   return tails[order[n-1]][ids[order[n-1]]]&&(words[2][ids[2]].find("C")!=string::npos||(order[n-2]!=2&&order[n-3]!=2));
 }
 bool mutate(){
  Layout save=*this;
  for(int r=0;r<10;r++){
   for(int j=0;j<n;j++)ids[j]=save.ids[j],order[j]=save.order[j];
   if(!pick(2)){
    int i=pick(n),j=pick(n);if(i==j)continue;
    if(i<j&&pick(2))rotate(order+i,order+i+1,order+j+1);
    else swap(order[i],order[j]);
   }else{
    int k=pick(n);int v=pick(words[k].size());if(pick(3))v=pick(1+pick(words[k].size()));
    if(v==ids[k])continue;ids[k]=v;
   }
   if(!tails[order[n-1]][ids[order[n-1]]])continue;
   if(theory=="axcount"&&words[2][ids[2]].find("C")==string::npos&&(order[n-2]==2||order[n-3]==2))continue;
   string w=spell();if(w.size()>=X/2||w[0]=='A')continue;
   if(spliceword(t,save.t,w))return true;
  }
  return false;
 }
 void save(Decoder&d){
   int c=d.cost();if(c>target||c>best+1||!d.all())return;
   best=min(best,c);auto tag=spell(true);
   U h=7;auto add=[&](int x){h=h*1000000007+U(x+1024);};
   for(int i=V;i<d.n;i++)for(int b:{0,1})add(d.next[i][b]);
   if(outputs.count(h))return;
   if(c==target){
     if(hint==0)return;
     static unordered_map<string,int>count;
     if(count[tag]++>40)return;
   }
   outputs.insert(h);
   d.output(tag,t);
 }
 void eval(double g,double route,double penal,int tries){
   evals++;
   pk.init(t);bound=pk.lower();
   hint=(pk.compare>=0?3:0);
   if(!hint){
    for(int z=V;z<pk.top;z++)if(pk.d[z].a==B&&pk.d[z].b==S){
      hint=max(hint,1);
      for(int u=z+1;u<pk.top;u++)if(pk.d[u].a==z&&(pk.d[u].inc&2))hint=max(hint,2);
    }
   }
nodes=pk.unique-V;wrong=pk.wrong;cost=100;
   int cutoff=target+min(6,tries+1);
   if(bound<=cutoff || route>.25){ 
    Decoder d;
    int K=(pk.wrong||bound>target+1)?1:tries;
    for(int i=0;i<K;i++){
     d.make(i==0?1:i==1?0:i);
     cost=min(cost,d.cost());
     if(!wrong&&d.cost()<=target)save(d);
    }
    if(!wrong&&bound<=target && (cost>bound || tries>=8)){
     for(int i=0;i<(tries>=8?7:1);i++){
      if(reroute(d,i)){cost=min(cost,d.cost());save(d);}
     }
    }
   }
   if(cost==100)cost=bound;
   value=bound-biasB*(hint>0)-biasC*(hint>=2)+g*(nodes-bound)+route*(cost-bound)+penal*(min(6,wrong)+(wrong?.75:0.));
 }
 double score() const{return .60*bound+.40*cost+.055*(nodes-bound)+3*wrong-.9*(hint>0)-.2*(hint>=2);}
 void shortdesc(){cerr<<bound<<"/"<<cost<<"/"<<nodes<<"/"<<wrong<<" ";for(int i=0;i<n;i++)cerr<<order[i]<<"."<<ids[order[i]]<<",";cerr<<endl;}
};
int main(int argc,char**argv){
 theory=argv[1];target=stoi(argv[2]);rng=stoull(argv[3])|1;int search=stoi(argv[4]);pl=true;
 effort=stod(argv[5]);ifstream read("ax-s.v");read>>n;for(int i=0;i<n;i++){
  int len,a;string s;read>>len;
  while(len--){read>>s>>a;words[i].push_back(s);tails[i].push_back(a);}
 }
 ifstream base("BBOptimiser/data/"+theory+".layout");string tag,tree;base>>tag>>tree;
 Layout initial{};for(int i=0;i<n;i++)initial.order[i]=i;
 initial.t.load(tree);assert(initial.spell()==initial.t.word());
 best=target+10;
 initial.eval(0,.3,2,32);initial.shortdesc();
 vector<Layout> pool={initial};
 int last=0;
 auto insert=[&](Layout cand){
  if(!cand.wrong&&cand.bound<=target+4){
   cand.eval(0,.5,3,24);
   string tag=cand.spell();
   auto q=find_if(pool.begin(),pool.end(),[&](auto& z){return z.spell()==tag;});
   if(q!=pool.end()&&q->score()<=cand.score()&&pick(4))return;
   if(q!=pool.end())*q=cand;
   else pool.push_back(cand);
   sort(pool.begin(),pool.end(),[](const auto&x,const auto&y){return x.score()<y.score();});
   while(pool.size()>120)pool.erase(pool.end()-1-pick(47));
  }
 };
 while(evals<search){
  Layout z=!pick(8)?initial:pool[pick(1+pick(pool.size()))]; 
  throttle();
  biasB=.7+rd()*1.2;biasC=.2+rd()*1.0;
  bool s=pick(3)==0;
  if(s){
    Layout y=z;
    y.ids[2]=pick(words[2].size());
    string w=y.spell();
    if(y.tailsafe()&&w.size()<X/2&&w[0]!='A'&&spliceword(y.t,z.t,w)&&y.t.allowed()&&y.t.depth[y.t.root]<=20)z=y;
  }
  bool hot=pick(3)==0;int changes=hot?pick(5):pick(2);
  for(int x=0;x<changes;x++){Layout y=z;if(y.mutate()&&y.t.depth[y.t.root]<=20&&y.t.allowed())z=y;}
  Moves moves;moves.init(z.t);Layout winner=z;double bestScore=1e7;
  int steps=2000+pick(9000);
  double T=hot?.31+.22*rd():.13+.19*rd(),bias=rd()*.4,route=.07+rd()*.41;
  double temp=0,g=0,r=0,b=0;
  for(int j=0;j<steps;j++){
    if(j%192==0){
     double v=double(j)/steps;
     temp=T*(1.-.94*v);g=bias*max(0.,1-1.4*v);r=route*(.4+.6*v);b=.26+1.35*v;
     z.eval(g,r,b,3);memcpy(moves.id,pk.id,sizeof(moves.id));
    }
    Layout y=z;bool mutate=pick(100)<(hot?22:10);
    if(mutate){if(!y.mutate()||(s&&y.ids[2]!=z.ids[2]))continue;}
    else if(!pick(33)){
     vector<int> seen;
     for(int i=0;i<y.t.n-1;i++)if(y.t.val[i]==B&&y.t.val[i+1]==S)seen.push_back(i);
     if(seen.empty())continue;
     int k=seen[pick(seen.size())];
     if(bind(y.t,k,k+1)<0)continue;
    }
    else if(pick(100)<12){if(!repeat(y.t,moves.dup))continue;}
    else if(!moves.apply(y.t))continue;
    if(y.t.depth[y.t.root]>20||!y.t.allowed())continue;
    y.eval(g,r,b,2);
    if(!y.wrong && (y.score()<bestScore||(y.score()==bestScore&&!pick(9)))){
     bestScore=y.score();winner=y;
    }
    if(y.value>z.value&&rd()>=exp((z.value-y.value)/temp))continue;
    z=y;if(mutate)moves.init(z.t);memcpy(moves.id,pk.id,sizeof(moves.id));
  }
  insert(z);if(bestScore<100)insert(winner);
  if(evals>last+500000){
   ofstream os("axspool.tmp");for(auto &z:pool)os<<z.hint<<" "<<z.bound<<" "<<z.cost<<" "<<z.spell(true)<<" "<<z.t.str()<<"\n";os.close();rename("axspool.tmp","axspool");last=evals;cerr<<(clock()/1e6)<<" "<<evals<<" pool="<<pool.size()<<" best="<<best<<" hits="<<outputs.size()<<" ";pool[0].shortdesc();}
 }
}
