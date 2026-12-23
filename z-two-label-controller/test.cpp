#include <cstdint>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <bitset>
#include <vector>
#include <climits>
#include <cassert>
using namespace std;
using U=uint64_t;
using M=bitset<604>;
struct Step {
 int w,d,q;
 int code() const {return 4*q+2*(d>0)+w;}
 bool operator==(Step const& s) const = default;
};
Step mk(int c){return {c&1,c&2?1:-1,c/4};}
Step o[302],t[302];int tot;
struct Site {
 int p; U b; int q;
 int e()const{return 2*q+(b>>p&1);}
 void apply(Step u){b=(b&~(1ULL<<p))|(U(u.w)<<p);p-=u.d;q=u.q;}
};
struct Use {
  U blob[5];
  Use():blob{0,0,0,0,0}{}
  void set(int i){blob[i>>6] |= 1ULL<<(i&63);}
  bool has(const Use& h)const{
    return (blob[0]&h.blob[0])|(blob[1]&h.blob[1])|(blob[2]&h.blob[2])|(blob[3]&h.blob[3])|(blob[4]&h.blob[4]);
  }
};
Use avoid;
int cutver=0;
struct Test{
 int need,mask;U B;
 Site v;
 bool trace(Site u, Step *tab,int limit=500,Use*used=nullptr)const{
    for(int i=0;i<limit;++i){
      if(u.q==150)return need==150;
      if(u.p==50){
        if(!(u.b>>49))return false;
        if(u.q==need)return u.b==B;
        if(u.q<17||u.q>23||((mask>>(u.q-17))&1))return false;
        u.q=26;u.p=49;
      }
      if((unsigned)u.p>=50)return false;
      if(u.q>=7&&u.q<=24){
         int z=__builtin_ctzll(~(u.b>>u.p));
         if(z>0){u.p=min(u.p+z,50);continue;}
      }
      if(used)used->set(u.e());

      u.apply(tab[u.e()]);
    }
    return false;
 }
};
struct Mark {int tr,off;Site v;};
vector<Mark> pass[300];vector<Test> probes;vector<int> from[151];
int bt[300],first[300];
struct Boot{int q,p;vector<bool>b;} boots[300],checkpoint;
void init(){
 ifstream f("machine.tm"),g("dyn");
 int q,b,w,n,d;char c;
 for(int i=0;i<300;++i){f>>q>>b>>w>>c>>n;o[i]=t[i]={w,c=='R'?1:-1,n};from[n].push_back(i);first[i]=INT_MAX;}
 int N,M;g>>N>>M;
 int x,y; Test h;
 while(g>>x>>y>>h.v.q>>h.v.p>>h.v.b>>h.need>>h.mask>>h.B){
   int j=probes.size();
   assert(h.trace(h.v,o));
   probes.push_back(h);
   Site v=h.v;
   for(int k=0;k<1000;++k){
     if(v.p==50){
       if(v.q==h.need)break;
       v.q=26;v.p=49;
     }
     if(v.q==150)break;
     int i=v.e();if(pass[i].empty()||pass[i].back().tr!=j)pass[i].push_back({j,k,v});
     v.apply(o[i]);
   }
 }
}
using P=pair<int,Site>;
vector<int> edit;
int seen[300],stamp=0,root;
U loopL,loopC;
long long tried,passed;bool haltsearch;
bool run(int i,Site s, U&out,vector<P>*path=nullptr){
 auto&g=probes[i];
 ++stamp;
 for(int k=0;k<2000;k++){
  if(s.q==148&&t[123].q!=148)return false;
  if(s.q==150)return g.need==150;
  if(s.p==50){
   if(!(s.b>>49))return false;
   if(s.q==g.need){out=s.b;return i==1986||i==2015||s.b==(i==2016?loopL:g.B);}
   if(s.q<17||s.q>23||(g.mask>>(s.q-17)&1))return false;
   s.p=49;s.q=26;
  }
  if((unsigned)s.p>=50)return false;
  if(s.q>=7&&s.q<=24){int z=__builtin_ctzll(~(s.b>>s.p));if(z>0){s.p=min(50,s.p+z);continue;}}
  int j=s.e();
  s.apply(t[j]);
 }
 return false;
}
Site site(int i){
 Site s=probes[i].v;
 if(i==2015||i==1987)s.b=loopL;
 if(i==2016)s.b=loopC;
 return s;
}
bool full(int i,vector<P>*p=nullptr){
 U out=0;bool r=run(i,site(i),out,p);
 if(i==1986)loopL=out;
 if(i==2015)loopC=out;
 return r;
}
int core[]={1986,2015,2016,1987,1984,1985,3872,3873,2011,2012,2013,2014,3870,3871,3885,3886};
void dual(){
 init();
 int counts[6]={};
 long nn=0;
 vector<int> checkset;
 for(int i=0;i<probes.size();++i){
  bool a=false;for(int e:{96,123})for(auto &p:pass[e])if(p.tr==i)a=true;
  if(a&&find(begin(core),end(core),i)==end(core))checkset.push_back(i);
 }
 for(int f=0;f<600;f++)if(f/4!=148){
  t[123]=mk(f);
  for(int k=0;k<600;k++)if(k/4!=148){
   t[96]=mk(k);nn++;
   if(!full(1986))continue;counts[0]++;
   if(!full(2015))continue;counts[1]++;
   if(!full(2016))continue;counts[2]++;
   if(!full(1987))continue;counts[3]++;
   bool ok=true;
   for(int i:core)if(!full(i)){ok=false;break;}
   if(!ok)continue;counts[4]++;
   int failures=0, first=-1;
   for(int i:checkset)if(!full(i)){failures++;if(first<0)first=i;}
   cout<<"Local match: codes "<<f<<" "<<k<<", residual failures "<<failures<<", first "<<first<<endl;
   for(int i:checkset)if(!full(i)){ok=false;break;}
   if(!ok)continue;counts[5]++;
   cout<<"HIT "<<f<<" "<<k<<" "<<loopL<<" "<<loopC<<endl;
  }
 }
 cout<<"Tried "<<nn<<" successive passes ";for(int x:counts)cout<<x<<" ";cout<<endl;
}

int main(int argc,char**argv){
 dual();copy(o,o+300,t);
 for(int mode=0;mode<2;++mode){
  if(mode){t[123]={1,-1,60};t[96]={0,-1,62};}else t[123]={1,1,148};
  int hist[5]={};int extra=0;
  int n=22;
  for(U a=0;a<(1ULL<<n);++a){
   U l=(1ULL<<50)-1-(a<<10);l=(l>>10<<10)|(probes[2015].v.b&1023);
   loopL=l;
   if(!full(2015))continue;hist[0]++;
   if(!full(2016))continue;hist[1]++;
   if(!full(1987))continue;hist[2]++;
   if(extra++<10)cout<<mode<<" "<<l<<" "<<loopC<<" "<<a<<" "<<bitset<24>(l>>10)<<endl;
  }
  cout<<"count "<<mode<<" "<<hist[0]<<" "<<hist[1]<<" "<<hist[2]<<endl;
 }
}
