#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct S{int q,j; U x; int k()const{return 2*q+((x>>j)&1);}
 void apply(int a){x^=((x>>j^a)&1)<<j; j+=(a&2)?1:-1;q=a>>2;}
};
struct Path{S s,e;int steps;};
int t[296],src[296],killq,k0,k1,lim=2000;
vector<Path> all,paths;
vector<int> keys;
U calls=0;int sols;bool quit=false;
vector<int> options[296];
bool possible(int k,int r){
 t[k]=r;
 for(auto [v,e,n]:paths){
   if(v.k()!=k)continue;
   bool open=false;
   while(v.q<148&&v.j>=0){
    if(v.j>=50||n++>=lim)return false;
    int a=t[v.k()]; if(a<0){open=true;break;}
    v.apply(a);
   }
   if(!open&&(v.q!=e.q||(e.q!=148&&v.x!=e.x)))return false;
 }
 return true;
}
void dfs(int idx,S v,int n){
 if(++calls>=20000000){quit=true;return;}
 while(true){
  if(v.j<0||v.q==148){
   auto e=paths[idx].e;
   if(v.q!=e.q||(e.q!=148&&v.x!=e.x))return;
   if(++idx==paths.size()){
    if(++sols<5){
     cout<<"remove "<<killq;
     for(int k:keys)cout<<" "<<k/2<<"/"<<k%2<<"->"<<t[k];
     cout<<endl;
    }
    return;
   }
   v=paths[idx].s;n=paths[idx].steps;continue;
  }
  if(v.j>=50||n++>=lim)return;
  int k=v.k();
  if(t[k]<0){
   for(int r:options[k]){
      t[k]=r;S z=v;z.apply(r);dfs(idx,z,n);if(quit)break;
   }
   t[k]=-1;return;
  }
  v.apply(t[k]);
 }
}
int main(int argc,char**argv){
 ifstream in("machine.tm");
 for(int i=0;i<296;i++){
  int q,b,w,r;char d;in>>q>>b>>w>>d>>r;assert(i==2*q+b);src[i]=r*4+2*(d=='R')+w;
 }
 Path p{};
 while(cin>>p.s.q>>p.s.j>>p.s.x>>p.e.q>>p.e.j>>p.e.x)all.push_back(p);
 assert(all.size()==3168);
 for(killq=0;killq<148;killq++){
  if(killq==0||(killq>=2&&killq<=32)||killq==45||killq==47||killq==127||killq==44)continue;
  keys.clear();paths.clear();calls=sols=0;quit=false;
  copy(src,src+296,t);
  for(int k=0;k<296;k++)if(k/2!=killq&&t[k]>>2==killq){keys.push_back(k);t[k]=-1;}
  map<int,vector<Path>> bins;
  for(auto [s,e,_]:all){
   int n=0;
   while(s.q<148&&s.j>=0){
     int k=s.k();
     if(t[k]<0){bins[k].push_back({s,e,n});break;}
     s.apply(t[k]);n++;
   }
  }
  auto x=bins;
  for(int i=0;;i++){
   bool done=true;
   for(auto&[k,v]:x)if(i<v.size()){paths.push_back(v[i]);done=false;}
   if(done)break;
  }
  bool ok=true;
  for(int k:keys){
    options[k].clear();
    for(int r=0;r<596;r++)if((r>>2)!=killq&&possible(k,r))options[k].push_back(r);
    t[k]=-1;
    if(options[k].empty()){ok=false;break;}
  }
  if(ok&&paths.size()){
    stable_sort(paths.begin(),paths.end(),[](auto&a,auto&b){return options[a.s.k()].size()<options[b.s.k()].size();});
    dfs(0,paths[0].s,paths[0].steps);
  }
  cerr<<killq<<" inbound "<<keys.size()<<" active "<<bins.size()<<" tests "<<paths.size()<<" visits "<<calls<<" cut "<<quit<<" solutions "<<sols<<endl;
 }
}
