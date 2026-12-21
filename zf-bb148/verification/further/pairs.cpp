#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct C {int q,j; U x; bool operator==(const C&r)const{return x==r.x&&q==r.q&&j==r.j;} };
struct Path{ C a,b; int pc;};
vector<Path> input;
struct A { int w,d,q; int code()const{return q*4+(d>0)*2+w;} };
A dec(int k){return {k&1,k&2?1:-1,k/4};}
A src[296],t[296];int a,b;
vector<int> mods;long long countd[30],score,tops;
int lim=90;
vector<int> valid;
vector<int> order[296];
vector<int> sorted[296];
vector<int> keys;
vector<int> cases;
vector<pair<int,C>> occ[296];
bool optimize=false;
int nn=148;
void init(){
 ifstream f("machine.tm");
 int q,i,w,r;char d;
 for(int k=0;k<296;k++){ f>>q>>i>>w>>d>>r;src[k]={w,d=='R'?1:-1,r};}
 ifstream g("traces");
 Path p;string x,y;
 while(g>>p.a.q>>p.a.j>>x>>p.b.q>>p.b.j>>y>>p.pc){
   reverse(x.begin(),x.end());reverse(y.begin(),y.end());
   p.a.x=stoull(x,nullptr,2);p.b.x=stoull(y,nullptr,2);
   C c=p.a;
   for(int l=0;c.q!=148&&c.j>=0;l++){
     int f=c.x>>c.j&1,k=c.q*2+f;
     occ[k].emplace_back(input.size(),c);
     auto [w,d,q]=src[k]; c.x^=U(f^w)<<c.j;c.j+=d;c.q=q;
   }
   assert(c==p.b);
   input.push_back(p);
 }
 valid.push_back(1);for(int q=33;q<148;q++)if(q!=45&&q!=47&&q!=65&&q!=127&&q!=44)valid.push_back(q);
}
int n=0; 
void print(int d){
 cout<<a<<" "<<b<<" ";
 for(int k:keys)cout<<k<<" "<<t[k].code()<<" ";
 cout<<endl;if(++n==30)exit(0);
}
inline bool isstop(const C &c){return c.j<0||c.q==nn;}
int levels=1;
void run(C c, int id, int depth, int l) {
 countd[depth]++;
 for(;;){
   if(c.j<0||c.q==nn){
     if(!(c==input[cases[id]].b))return;
     if(++id==cases.size()){print(depth);return;}
     c=input[cases[id]].a;l=0;continue;
   }
   if(c.j>=50||l++>lim)return;
   int x=c.x>>c.j&1,k=c.q*2+x;
   if(c.q>=8&&c.q<=24&&c.q!=16) {
     int r=c.q-__builtin_popcountll(~c.x&((1ull<<(c.j+1))-1));
     if(r<(c.q<16?8:17))return;
     c.q=r;c.j=-1;continue;
   }
   auto e=t[k];
   if(e.q<0){
     for(int z:order[k]){
       t[k]=dec(z); auto [w,d,q]=t[k];
       run({q,c.j+d,c.x^(U(w^x)<<c.j)},id,depth+1,l);
     }
     t[k]=e;return;
   }
   c.x^=U(e.w^x)<<c.j;c.j+=e.d;c.q=e.q;
 }
}
vector<int> sums;
void setup(vector<int> graph) {
 memcpy(t,src,sizeof(t));keys=graph;
 for(auto &e:t)if(e.q==b)e.q=a;
 int used[4000]={};cases.clear();
 for(int u:keys)t[u].q=-1;
 for(int u:keys){
   order[u].clear();
   for(int k=0;k<592;k++) if(k/4!=b && (!optimize||k%2==u%2))order[u].push_back(k);
 }
 vector<int> lists=keys;lists.push_back(2*b);lists.push_back(2*b+1);
 for(int l=0;;l++){
  bool done=true;
  for(int k:lists)if(l<occ[k].size()){
    done=false;
    int i=occ[k][l].first;
    if(!used[i]++)cases.push_back(i);
  }
  if(done)break;
 }
 run(input[cases[0]].a,0,0,0);
}
int main(int argc,char **argv){
 init();
 if(argc>1)optimize=true;
 for(int i:valid){
   for(int j:valid)if(i<j){
    a=i;b=j;
    if(argc<=2)setup({2*i,2*i+1});
    else {
     int k=atoi(argv[2]);
     if(k>0 && i!=k && j!=k)continue;
     for(int h:valid)if(h!=i&&h!=j)for(int s:{0,1}){
       if(src[2*h+s].q!=i&&src[2*h+s].q!=j && (src[2*i].q!=h&&src[2*i+1].q!=h&&src[2*j].q!=h&&src[2*j+1].q!=h))continue;
       setup({2*i,2*i+1,2*h+s});
     }
    }
   }
   if(i%10==0)cerr<<i<<" "<<countd[1]<<" "<<countd[2]<<" "<<countd[3]<<" "<<countd[4]<<endl;
 }
 for(int i=0;i<6;i++)cerr<<countd[i]<<" ";cerr<<endl;
}
