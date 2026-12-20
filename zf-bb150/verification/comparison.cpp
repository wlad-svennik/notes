// Targeted search on the comparison routine of Fusion 150.
// Compile with g++ -O3 -mpopcnt comparison.cpp -o comparison
// Run separately with ./comparison 0, 1, 2, 3 next to machine.tm
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using V=vector<int>;
struct A {int w,d,r;int code()const{return r*4+2*(d>0)+w;}};
A t[300];
A dec(int x){return {x%2,x&2?1:-1,x/4};}
void init(){
 ifstream f("machine.tm");
 int q,b,w,r;char d;
 for(int k=0;k<300;k++){
   if(!(f>>q>>b>>w>>d>>r)||2*q+b!=k||r>150)throw runtime_error("expected Fusion 150");
   t[k]={w,d=='R'?1:-1,r};
 }
 assert(t[80].r==149&&t[298].r==120&&t[299].r==69);
}
const U mask=(1ull<<40)-1;
const U top=934127469592575ull&~mask;
U pref(int code,int length){return top+mask-(U(code)<<(40-length));}
const U cs=pref(0b01101111,8),dest=pref(0b01101,5);
U advance(U x){
 if(!(x&1))return 0;
 U nxt=x&(x+1);if(!nxt)return 0;
 U h=nxt&-nxt;return(x|(h-1))^h;
}
int M=150;
struct Reg{int b,c,t;};
vector<Reg> tests; int root=0;
int score=0;
long long tries[10],found;
V ids;
void logit(){for(auto i:ids)cerr<<i/2<<'.'<<i%2<<'='<<t[i].code()<<' ';cerr<<endl;}
struct Cfg{
 U x,old;int q,j;int iter,lim,p;
 int a[8];
 Cfg(int u){x=old=cs;q=126;j=31; if(root&1)x|=1ull<<32;if(root&2)j=33;iter=0;lim=0;p=u;
  auto b=tests[u];fill(a,a+8,0);a[1]=b.t;a[3]=b.b;a[4]=b.c;
 }
 void apply(A e){int b=x>>j&1;x^=U(b^e.w)<<j;j+=e.d;q=e.r;}
};
vector<int> act;
int lastlog=0;
void hunt(Cfg c,int depth=0){
 tries[depth]++;
 for(;;){
  int q=c.q,j=c.j;
  if(!c.x||++c.lim>26||q>=150)return;
  if(q>=8&&q<=24&&q!=16&&j>=0){
   int r=q-__builtin_popcountll((~c.x)&((1ull<<(j+1))-1));
   if((q>=17&&r<17)||r<8)return;q=r;j=-1;
  }
  if(j<0){
   if(q==21&&c.x==dest){
    auto inp=tests[c.p];auto a=c.a;
    if(a[0]||a[2]||a[3]||a[5])return;
    if(!a[4]){if(a[1]!=(inp.c==inp.t+1?inp.b:0))return;}
    else if((inp.c==inp.t+1&&inp.b>0)||a[4]>inp.c)return;
    if(c.p>=score){score=c.p+1;cerr<<"score "<<score<<" ";logit();}
    if(c.p+1==tests.size()){
     ++found;if(found<100){for(auto i:ids)cout<<t[i].code()<<' ';cout<<endl;}
     return;
    }
    c=Cfg(c.p+1);continue;
   }
   if(q>=17&&q<=22){
    if(c.a[q-17]>0)c.a[q-17]--;
    else c.x=advance(c.x);
   }else if(q==9)c.a[1]++;
   else return;
   if(c.x==c.old&&q<17)return;
   if((c.x>>34)!=(cs>>34)||++c.iter>50)return;
   c.old=c.x;c.lim=0;
   if((c.x|((1ULL<<32)-1))!=cs){c.q=127;c.j=39;}else{c.q=126;c.j=31;if(root&1)c.x|=1ull<<32;if(root&2)c.j=33;}
   continue;
  }
  if(j>=50)return;
  int k=q*2+(c.x>>j&1);auto e=t[k];
  if(e.r<0){
   if((tries[5]/50000000)>lastlog){lastlog=tries[5]/50000000;cerr<<"iters "<<tries[5]<<" "<<tries[4]<<" "<<tries[3]<<" "<<tries[2]<<" "<<tries[1]<<endl;}
   for(int i:act){t[k]=dec(i);Cfg y=c;y.apply(t[k]);hunt(y,depth+1);}
   t[k]={0,0,-1};return;
  }
  c.apply(e);
 }
}
int main(int argc,char**argv){root=argc==2?atoi(argv[1]):0;assert(root>=0&&root<4);
 init();t[80]=A{0,-1,120};t[241]=A{1,-1,69};t[225]=A{1,-1,62};t[224]=dec(126*4+root);
 tests={{1,1,0},{1,0,0},{1,2,1},{1,1,1},{1,2,0},{0,0,0},{2,1,0},{0,1,1},{2,2,1},{1,0,2},{1,3,0}};
 for(int b=0;b<4;++b)for(int c=0;c<4;++c)for(int t=0;t<4;++t)tests.push_back({b,c,t});
 ids={252,253,226,227,99};
 for(int k:ids)t[k]={0,0,-1};
 for(int z=0;z<596;z++)if(z/4!=44&&!(z/4>=7&&z/4<=8)&&!(z/4>=12&&z/4<=16))act.push_back(z);
 auto key=[](int z){int q=z/4;if(q==113||q==126||q==1||q==55||q==49||q==112||q==46||q==92||q==75)return 0;if(q<70||q>=111&&q<130)return 1;return 2;};
 stable_sort(act.begin(),act.end(),[&](int a,int b){return key(a)<key(b);});
 hunt(Cfg(0));for(auto x:tries)cerr<<x<<" ";cerr<<"found "<<found<<endl;
}
