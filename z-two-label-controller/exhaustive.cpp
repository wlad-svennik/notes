// Run from this directory with g++ -O3 -std=c++17 exhaustive.cpp -o exhaustive && ./exhaustive
// Preserve the 3897 finite controller probes in dyn, including exact return windows,
// with the original register engine and a single fixed halt edge at q44.0.
// Once q61.1 has been retargeted, the first failed simulation is deterministic.
// Any second edit outside its trace leaves that failure unchanged.
#include<cstdio>
#include<vector>
#include<fstream>
#include<set>
using namespace std;
using U=unsigned long long;
struct Probe{int q,p;U b;int need,mask;U B;};
vector<Probe> tests;int t[300];long long checked=0,ok=0;
bool run(const Probe&g,set<int>*path=nullptr){
 int q=g.q,p=g.p;U b=g.b;
 for(int n=0;n<2000;n++){
  if(q==150)return g.need==150;
  if(p==50){
   if(!(b>>49))return false;
   if(q==g.need)return g.B==b;
   if(q<17||q>23||(g.mask>>(q-17)&1))return false;
   q=26;p=49;
  }
  if(p<0||p>=50 )return false;
  int r=b>>p&1,e=2*q+r;
  if(path)path->insert(e);
  int u=t[e];b^=U(r^(u&1))<<p;p+=u&2?-1:1;q=u/4;
 }
 return false;
}

int main(){
 ifstream f("machine.tm"),g("dyn");
 int q,b,w,x,y;char d;
 for(int i=0;i<300;i++){f>>q>>b>>w>>d>>x;t[i]=4*x+2*(d=='R')+w;}
 Probe r;g>>x>>y;
 while(g>>x>>y>>r.q>>r.p>>r.b>>r.need>>r.mask>>r.B)tests.push_back(r);
 if(tests.size()!=3897)return 2;
 for(auto&s:tests)if(!run(s))return 3;
 for(int e=0;e<300;e++)if(t[e]/4==148&&e!=123)return 4;
 int indices[]={1986,1984,0,4,3870,3872,2015,2016,2011,3886,1,2,3,5,6,7,8,9};
 for(int u=0;u<600;u++)if(u/4!=148){
  t[123]=u;int j=-1;
  for(auto i:indices)if(!run(tests[i])){j=i;break;}
  if(j<0)for(int i=0;i<tests.size();i++)if(!run(tests[i])){j=i;break;}
  if(j<0){printf("HIT %d\n",u);continue;}
  set<int> path;run(tests[j],&path);
  for(int e:path){
   q=e/2;
   if((q>=2&&q<=32)||q==45||q==47||q==148||e==123||e==88)continue;
   int old=t[e];
   for(int v=0;v<600;v++)if(v/4!=148&&v!=old){
    checked++;t[e]=v;if(!run(tests[j]))continue;
    bool good=true;
    for(auto i:indices)if(!run(tests[i])){good=false;break;}
    if(!good)continue;
    for(auto&s:tests)if(!run(s)){good=false;break;}
    if(good){printf("HIT %d %d %d\n",u,e,v);ok++;}
   }
   t[e]=old;
  }
 }
 printf("tested %lld with %lld survivors\n",checked,ok);
}
