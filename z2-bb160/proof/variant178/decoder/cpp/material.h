#pragma once
#include "common.h"
#include "scanfunc.h"
struct Relay{int age,head;};
struct Edge {int i,j,v[2];};
struct Pack {
 int top,root,header,age=0;
 int id[X],seen[M*M]={},labels[M*M];
 DNode d[M];int child[2][M];
 Relay r[2][M*M]={};int next[2][M];
 int wrong,reset,compare;
 int add(int a,int b){
   int key=(a<<10)+b;
   if(seen[key]==age)return labels[key];
   seen[key]=age; labels[key]=top;
   assert(top<M); d[top]={a,b,0};child[1][top]=a;child[0][top]=b;
   d[a].inc|=1;d[b].inc|=2;
   return top++;
 }
 int walk(const Tree&t,int i,U w,int depth){
   if(i<t.n){wrong+=!goodleaf(t.val[i],w,depth);return id[i]=t.val[i];}
   int a=walk(t,t.s[i].x,w|(1ull<<depth),depth+1);
   int b=walk(t,t.s[i].y,w,depth+1);
   return id[i]=add(a,b);
 }
 void init(const Tree&t){
   ++age;top=V;wrong=0;
   for(int i=0;i<V;i++)d[i]={-1,-1,0},child[0][i]=child[1][i]=-1;
   d[C].a=Z;child[1][C]=Z;
   root=walk(t,t.root,0,1);d[root].inc|=2;
   header=add(add(Z,add(C,S)),P);d[header].inc|=1;
 }
 int links[2][M],parent[2][M];
 int lefts[M],rights[M],nl,nr;
 int link2[M][2],prev[M];
 int via(int i,int j,int b){
   int x=child[b][i],y=child[b][j];
   if(x==y)return 0;
   auto q=r[b][(x<<10)+y];if(q.age!=age)return -1;
   for(int k=q.head;k;k=next[b][k]){
     if(k!=i&&k!=j&&d[k].a!=i&&d[k].b!=j)return k;
   }
   return -1;
 }
 int edges[M][M],ne[M],match[M],tried[M],ns,eligible[M];
 void build(){
   reset=compare=-1;nl=nr=ns=0;fill(prev,prev+top,0);prev[root]=prev[header]=3;
   for(int i=V;i<top;i++){
     auto [a,b,m]=d[i];prev[a]|=m;prev[b]|=m;
     if(m==1)lefts[nl++]=i;
     if(m==2)rights[nr++]=i;
     if(b==S&&d[a].a==Z&&a!=C)reset=i;
     if(d[a].a==S&&d[b].a>=V&&d[d[b].a].a==B&&d[d[b].a].b==S)compare=i;
     for(int s=0;s<2;s++){
       int x=child[s][a],y=child[s][b];
       if(x<0||y<0||x==y)continue;
       auto& q=r[s][(x<<10)+y];next[s][i]=q.age==age?q.head:0;q={age,i};
     }
   }
   for(int l=0;l<nl;l++){
     int i=lefts[l],n=0;if(i==reset||i==compare)continue;
     for(int k=0;k<nr;k++){
       int j=rights[k];if(j==reset||j==compare)continue;
       if(via(i,j,1)<0||via(i,j,0)<0)continue;
       edges[i][n++]=j;
     }
     if(n>0)eligible[ns++]=i;ne[i]=n;
   }
 }
 bool dfs(int i,int stamp){
   for(int k=0;k<ne[i];k++){
     int j=edges[i][k];if(tried[j]==stamp)continue;
     tried[j]=stamp;
     if(match[j]==0||dfs(match[j],stamp)){match[j]=i;return true;}
   }
   return false;
 }
 int lower(){
   build();fill(match,match+top,0);fill(tried,tried+top,0);
   int res=top-V+(reset<0)+(compare<0);
   for(int k=0;k<ns;k++)res-=dfs(eligible[k],1+k);
   return res;
 }
} pk;

struct Decoder{
 int lab[M],index[M],next[M][2],n,aux1,aux2,entry,head;
 int alias[M],way[M][2],held[M],partner[M];
 int relay(int i,int j,int b,bool nested,bool random){
   int x=pk.child[b][i],y=pk.child[b][j];
   if(x==y)return 0;
   auto q=pk.r[b][(x<<10)+y];if(q.age!=pk.age)return -1;
   int ans=-1,nv=0;
   for(int k=q.head;k;k=pk.next[b][k]){
     int a=pk.d[k].a,c=pk.d[k].b;
     if(a==i||c==j)continue;
     if(!nested&&(k==i||k==j||partner[k]||partner[a]||partner[c]))continue;
     if(!random)return k;
     if(!pick(++nv))ans=k;
   }
   return ans;
 }
 int ready[M],used[M];
 void fixpoint(int mode){
   for(;;){
   auto d=pk.d;
   fill(ready,ready+pk.top,3);
   int cnt=0;
   for(int k=0;k<pk.ns;k++){
     int i=pk.eligible[k],j=partner[i];if(!j)continue;
     ready[i]=ready[j]=(d[i].a==d[j].a?2:0)|(d[i].b==d[j].b?1:0);
     used[cnt++]=i;
   }
   int edits;
   do{
      edits=0;
      for(int z=0;z<cnt;z++){
        int i=used[z],j=partner[i];
        for(int b=0;b<2;b++){
           if(ready[i]&(1<<b))continue;
           int x=pk.child[b][i],y=pk.child[b][j];
           auto rel=pk.r[b][(x<<10)+y];if(rel.age!=pk.age)continue;
           for(int k=rel.head;k;k=pk.next[b][k]){
             if(ready[k]!=3)continue;
             auto [a,c,inc]=d[k];
             if(!(ready[a]&(1<<b))||!(ready[c]&(1<<b)))continue;
             int e=partner[k];
             if(e&&((d[k].a!=d[e].a&&pk.prev[i]!=inc)||(d[k].b!=d[e].b&&pk.prev[j]!=inc)))continue;
             edits++;ready[i]|=1<<b;ready[j]=ready[i];
             way[i][b]=k;break;
           }
        }
      }
   }while(edits);
   int pop=0,fails=0;
   for(int z=0;z<cnt;z++){
     int i=used[z],j=partner[i];
     if(ready[i]!=3){
       if(mode==1){alias[j]=j;partner[i]=partner[j]=0;way[i][0]=way[i][1]=0;}
       else if(!pick(++fails))pop=i;
     }
   }
   if(!pop)return;
   int j=partner[pop];alias[j]=j;partner[pop]=partner[j]=0;
   way[pop][0]=way[pop][1]=0;
   }
 }
 void make(int mode){
   auto d=pk.d;
   bool random=(mode>1),nested=(mode&1);
   for(int i=0;i<pk.top;i++)alias[i]=i,held[i]=partner[i]=way[i][0]=way[i][1]=0;
   if(pk.reset>0)held[pk.reset]=1;
   if(pk.compare>0)held[pk.compare]=1;
   int sz=pk.ns,ord[M];
   for(int k=0;k<sz;k++)ord[k]=pk.eligible[k];
   if(random)for(int k=1;k<sz;k++)swap(ord[k],ord[pick(k+1)]);
   else sort(ord,ord+sz,[](int i,int j){return pk.ne[i]<pk.ne[j];});
   if(mode==1||mode%8==5){
     for(int j=V;j<pk.top;j++)if(pk.match[j]){
       int i=pk.match[j];
       alias[j]=i;partner[i]=j;partner[j]=i;
     }
   }else for(int z=0;z<sz;z++){
     int i=ord[z];if(held[i])continue;
     int ne=pk.ne[i];int offset=random?pick(ne):0;
     for(int k=0;k<ne;k++){
       int j=pk.edges[i][(k+offset)%ne];if(held[j]||partner[j])continue;
       int u=relay(i,j,0,nested,random),v=relay(i,j,1,nested,random);
       if(u<0||v<0)continue;
       alias[j]=i;partner[i]=j;partner[j]=i;
       way[i][0]=u;way[i][1]=v;
       if(!nested)for(int w:{u,v})if(w>0)held[w]=held[d[w].a]=held[d[w].b]=1;
       break;
     }
   }
   if(nested)fixpoint(mode);
   n=0;for(int i=0;i<pk.top;i++)if(alias[i]==i)lab[i]=n++,index[lab[i]]=i;
   for(int i=0;i<pk.top;i++)lab[i]=lab[alias[i]];
   for(int i=V;i<pk.top;i++)if(alias[i]==i){
     int a=lab[i];
     for(int b=0;b<2;b++)next[a][b]=way[i][b]?-lab[way[i][b]]:lab[pk.child[b][i]];
   }
   if(pk.reset>0)aux1=lab[pk.reset];
   else{
     aux1=n++;next[aux1][0]=S;next[aux1][1]=lab[pk.d[pk.header].a];
   }
   aux2=pk.compare>0?lab[pk.compare]:-1;
   entry=lab[pk.root];head=lab[pk.header];
 }
 int cost()const{return n-V+(aux2<0);}
 bool run(int q,U stack,int j,int last,int target)const{
  for(int k=0;k<60;k++){
   if(j==last)return q==target;
   if(j<0||j>last)return false;
   if(q==C&&(stack>>j&1))q=aux1,j--;
   else if(q<V)return false;
   else{
    int e=next[q][stack>>j&1];
    if(e>=0)q=e,j++;else q=-e,j--;
   }
  }
  return false;
 }
 bool check(int i,U h,int b)const{
  if(i<V)return goodleaf(i,h,b);
  if(b>31)return false;
  for(int side:{0,1}){
   int child=side?pk.d[i].a:pk.d[i].b;U w=h|(U(side)<<b);
   if(!run(lab[i],w,b,b+1,lab[child])||!check(child,w,b+1))return false;
  }
  return true;
 }
 bool all()const{
  if(!check(pk.root,0,1)||!check(pk.header,1,1))return false;
  if(!run(aux1,0,0,1,S)||!run(aux1,3,0,2,Z))return false;
  if(aux2>0){
   if(!run(aux2,6,0,3,B)||!run(aux2,2,0,3,S)||!run(aux2,3,0,2,S))return false;
  }
  return true;
 }
 void output(string tag,const Tree&t){
  cout<<tag<<" "<<t.str()<<" "<<n-V+(aux2<0)<<" "<<entry<<" "<<head<<" "<<aux1<<" "<<aux2;
  for(int i=V;i<n;i++)cout<<" "<<next[i][0]<<" "<<next[i][1];
  cout<<endl;
 }
};
