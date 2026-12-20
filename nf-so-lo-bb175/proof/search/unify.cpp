#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
constexpr int K=256;
struct Goal{
 U tape; int q,pos,result;
};
struct Dec{
 string tag,tree;
 int root,head,reset,comp,n;
 int a[K][2];
 vector<Goal> tests;
 vector<int> occ[K][2];
 int run(int q,U w,int j,int last,int killed=-1)const{
    for(int k=0;k<85;k++){
       if(j==last)return q;
       if(j<0||j>last||q==killed)return -1;
       int b=(w>>j)&1;
       if(q==2&&b&&reset>=0){q=reset;j--;continue;}
       if(q<6)return -1;
       int v=a[q][b];q=abs(v);j+=(v>=0?1:-1);
    }
    return -1;
 }
 bool aux()const{
  if(run(reset,0,3,4)!=4||run(reset,3,0,2)!=3)return false;
  if(comp<0)return true;
  return run(comp,201,5,8)==1&&run(comp,73,5,8)==4&&
   (run(comp,241,5,6)==1||run(comp,241,5,7)==4||run(comp,241,5,7)==2||run(comp,241,5,8)==3);
 }
 bool walk(const string&t,int& p,int q,U w,int j,bool record){
    char x=t[p++];if(q<0||j>30)return false;
    if(x!='(')return q<6&&x=="ABCZ*+"[q];
    if(q<6)return false;
    for(int b:{1,0}){
       U z=w|(U(b)<<j);
       int v=run(q,z,j,j+1);
       if(v<0)return false;
       if(record){occ[q][b].push_back(tests.size());tests.push_back({z,q,j,v});}
       if(!walk(t,p,v,z,j+1,record))return false;
    }
    return t[p++]==')';
 }
 bool verify(bool record){
    if(!aux())return false;
    if(record){
       tests.clear();
       for(int i=0;i<n;i++)for(int b:{0,1})occ[i][b].clear();
    }
    int p=0,l=0;
    if(!walk(tree,p,root,9,5,record)||!walk("(Z(C(*+)))",l,head,21,5,record))return false;
    return true;
 }
 bool input(const string&line){
   istringstream f(line);
   int cost;
   if(!(f>>tag>>tree>>cost>>root>>head>>reset>>comp))return false;
   n=6+cost-(comp<0);assert(n<K);
   for(int i=6;i<n;i++)if(!(f>>a[i][0]>>a[i][1]))return false;
   if(!verify(true))return false;
   return true;
 }
 void print(){
   cout<<tag<<" "<<tree<<" "<<n-6+(comp<0)<<" "<<root<<" "<<head<<" "<<reset<<" "<<comp;
   for(int i=6;i<n;i++)cout<<" "<<a[i][0]<<" "<<a[i][1];
   cout<<endl;
 }
 void rename(int i,int j){
   auto cv=[&](int t){return t==j?i:t>j?t-1:t;};
   root=cv(root);head=cv(head);reset=cv(reset);comp=cv(comp);
   for(int u=6;u<n;u++)if(u!=j) for(int b:{0,1}){
     int d=a[u][b];a[cv(u)][b]=(d<0?-1:1)*cv(abs(d));
   }
   n--;
 }
 using Choices=bitset<2*K>;
 Choices good[K][2];
 struct Entry {U w;int q,j,l,r;Choices accept;};
 vector<Entry> list;
 vector<int> uses[K];
 int plan(const string &str,int &p,int q,U w,int j){
    int curr=list.size();list.push_back({w,q,j,-1,-1,{}});
    if(q<6){list[curr].accept.set(q);p++;return curr;}
    uses[q].push_back(curr);assert(str[p++]=='(');
    auto arg=[&](int b){
       U sub=w|(U(b)<<j);int r=run(q,sub,j,j+1);
       assert(r>=0);
       return plan(str,p,r,sub,j+1);
    };
    int l=arg(1),r=arg(0);
    assert(str[p++]==')');
    auto &e=list[curr];e.l=l;e.r=r;
    auto &a=list[l].accept,&b=list[r].accept;
    for(int t=6;t<n;t++){
       int x=run(t,w,j,j+1);if(x<0||!b[x])continue;
       int y=run(t,w|(U(1)<<j),j,j+1);if(y>=0&&a[y])e.accept.set(t);
    }
    assert(e.accept[q]);
    return curr;
 }
 void prep(){
    list.clear();for(int i=0;i<n;i++)uses[i].clear();
    int p=0,l=0;plan(tree,p,root,9,5);plan("(Z(C(*+)))",l,head,21,5);
    for(int i=6;i<n;i++)for(int b=0;b<2;b++){
       Choices &g=good[i][b];
       if(uses[i].empty()){g.reset();continue;}
       g.set();
       for(int t:uses[i]){
          auto &e=list[b?list[t].l:list[t].r];
          if(g.all())g=e.accept;
          else g&=e.accept;
       }
       for(int k=2;k<n;k++){ if(k!=2&&k<6)continue;
          bool ok=true;
          for(int t:uses[i]){
            auto &e=list[b?list[t].l:list[t].r];
            int v=run(k,e.w,e.j-2,e.j);
            if(v<0||!e.accept[v]){ok=false;break;}
          }
          if(ok)g[K+k]=1;
       }
       int orig=a[i][b];assert(g[orig<0?K-orig:orig]);
    }
 }
 static int label(int v){return v>=K?K-v:v;}
 void copyto(Dec&d){
   d.tag=tag;d.tree=tree;d.n=n;d.head=head;d.root=root;d.reset=reset;d.comp=comp;
   memcpy(d.a,a,sizeof(int)*2*n);
 }
 bool merge(){
    Dec d;
    for(int i=6;i<n;i++)for(int j=i+1;j<n;j++){
       auto r=good[i][0]&good[j][0];if(r.none())continue;
       auto l=good[i][1]&good[j][1];if(l.none())continue;
       for(int u=r._Find_first();u<2*K;u=r._Find_next(u))for(int v=l._Find_first();v<2*K;v=l._Find_next(v)){
          copyto(d);d.a[i][0]=label(u);d.a[i][1]=label(v);d.rename(i,j);
          if(d.verify(true)){d.copyto(*this);return true;}
       }
    }
    return false;
 }
 bool erase(){
   Dec d;
   for(int j=n-1;j>=6;j--){
     if(j==comp||j==reset||j==head||j==root)continue;
     bool ok=true;vector<tuple<int,int,Choices>> edits;
     for(int i=6;i<n&&ok;i++)if(i!=j)for(int b=0;b<2;b++)if(abs(a[i][b])==j){
        auto c=good[i][b];c.reset(j);c.reset(K+j);
        if(!c.any()){ok=false;break;}
        edits.emplace_back(i,b,c);
     }
     if(!ok)continue;
     auto search=[&](auto &&rec,int z)->bool{
        if(z==edits.size()){
          copyto(d);
          if(j==6){d.rename(6,7);return false;}
          d.rename(6,j);
          if(d.verify(true)){d.copyto(*this);return true;}return false;
        }
        auto [i,b,c]=edits[z];int orig=a[i][b];
        for(int t=c._Find_first();t<2*K;t=c._Find_next(t)){
          a[i][b]=label(t);
          if(rec(rec,z+1))return true;
        }
        a[i][b]=orig;
        return false;
     };
     if(search(search,0))return true;
   }
   return false;
 }
 bool refit(int z){
   vector<array<int,3>> can;
   for(int i=6;i<n;i++)for(int b=0;b<2;b++){
     auto g=good[i][b];
     if(g.count()<2)continue;
     for(int t=g._Find_first();t<2*K;t=g._Find_next(t)){
        if(label(t)!=a[i][b])can.push_back({i,b,label(t)});
     }
   }
   int hits=0;
   for(int i=0;i<can.size();i++){
      swap(can[i],can[i+rand()%(can.size()-i)]);
      auto [q,b,t]=can[i];
      int old=a[q][b];a[q][b]=t;
      if(!verify(false))a[q][b]=old;
      else if(++hits>=z)break;
   }
   return hits>0;
 }
 bool improve(int tries){
    int orig=n;
    for(int k=0;k<=tries;k++){
       prep();
       if(merge()||erase()){k=-1;continue;}
       if(k>=tries||!refit(1+rand()%6))break;
    }
    return n<orig;
 }
};
int main(int argc,char**argv){
 int tries=argc>1?atoi(argv[1]):0,total=0,hits=0,skips=0,best=999;
 string line;
 while(getline(cin,line)){
   Dec z;if(!z.input(line)){skips++;continue;}
   if(z.improve(tries)){
     if(!z.verify(true))abort();
     z.print();hits++;best=min(best,z.n-6+(z.comp<0));
   }
   total++;
   if(total%500==0)cerr<<total<<" hits "<<hits<<" best "<<best<<endl;
 }
 cerr<<"checked "<<total<<" hits "<<hits<<" invalid "<<skips<<" best "<<best<<endl;
}
