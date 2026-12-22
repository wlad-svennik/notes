#pragma once
#include "common.h"
#include "scanfunc.h"
inline bool leftHeader=getenv("LEFT")!=nullptr;
inline bool oldHeader=(getenv("HEADER")&&atoi(getenv("HEADER"))==598);
struct Relay{int age,head;};
struct Edge {int i,j,v[2];};
bool expanded=false;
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
   header=oldHeader?add(add(Z,add(C,S)),P):leftHeader ? add(Z,add(add(C,S),P)):add(Z,add(C,add(S,P)));d[header].inc|=1;expand();
 }
 // Duplicate each mixed-input fork into left-only and right-only occurrences.
 // Pairing the copies recovers the original. Alternative pairings let
 // either side use a relay independently.
 int unique;void expand(){
   unique=top;
   int copy[M]={},n=top;
   for(int i=V;i<n;i++)if(d[i].inc==3){
      int a=d[i].a,b=d[i].b;
      if(b==S&&d[a].a==Z&&a!=C)continue;
      if((a==B||d[a].a==C||d[a].a==S||(d[a].a>=V&&d[d[a].a].a==Z))&&d[b].a>=V&&d[d[b].a].a==B&&d[d[b].a].b==S)continue;
      d[i].inc=1;copy[i]=top;d[top++]={a,b,2};
   }
   for(int i=V;i<top;i++){
      if(copy[d[i].b])d[i].b=copy[d[i].b];
      child[0][i]=d[i].b;child[1][i]=d[i].a;
   }
   if(copy[root])root=copy[root];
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
 // Index virtual parent forks by child, incoming bit and outgoing bit.
 int hd[2][2][M],nx[2][M];
 unsigned char available[M][M];
 int qx[4096],qy[4096],end=0;
 bool ignoreaux;
 template<bool Extended>
 inline void invite(int b,int x,int y,int k,int u,int w){
   if(x<0||y<0)return;
   for(int i=hd[1][b][x];i;i=nx[b][i]){
     if(!Extended&&k&& (i==k || d[k].a==i))continue;
     if(Extended && (prev[i]!=u || d[k].a==i))continue;
     for(int j=hd[0][b][y];j;j=nx[b][j]){
       if(!Extended&&k&& (j==k || d[k].b==j))continue;
       if(Extended&&(prev[j]!=w || d[match[k]].b==j))continue;
       auto &bits=available[i][j];
       if(bits&(1<<b))continue;
       bits|=1<<b;
       if(bits==3&&end<4096){
          if(!ne[i])eligible[ns++]=i;
          edges[i][ne[i]++]=j;
          qx[end]=i;qy[end++]=j;
       }
     }
   }
 }
 int alt[2][2][M][20];
 void build(){
   reset=compare=-1;nl=nr=ns=0;fill(prev,prev+top,0);prev[root]=1;prev[header]=2;
   for(int i=V;i<top;i++){
     auto [a,b,m]=d[i];prev[a]|=m;prev[b]|=m;
     if(m==1)lefts[nl++]=i;
     if(m==2)rights[nr++]=i;
     if(b==S&&d[a].a==Z&&a!=C)reset=i;
     if((a==B||d[a].a==C||d[a].a==S||(d[a].a>=V&&d[d[a].a].a==Z))&&d[b].a>=V&&d[d[b].a].a==B&&d[d[b].a].b==S)compare=i;
     for(int s=0;s<2;s++){
       int x=child[s][a],y=child[s][b];
       if(x<0||y<0||x==y)continue;
       auto& q=r[s][(x<<10)+y];next[s][i]=q.age==age?q.head:0;q={age,i};
     }
   }
   for(int k=0;k<2;k++)for(int b=0;b<2;b++)fill(hd[k][b],hd[k][b]+top,0);
   end=0;
   for(int k=0;k<2;k++){
      int n=k?nl:nr;
      int* list=k?lefts:rights;
      for(int t=0;t<n;t++){
        int i=list[t];ne[i]=0;

        if(k)memset(available[i],0,top);
        for(int b=0;b<2;b++){
          auto &h=hd[k][b][child[b][i]];
          nx[b][i]=h;h=i;
        }
      }
   }
   for(int b=0;b<2;b++){
     for(int x=0;x<top;x++)if(hd[1][b][x]&&hd[0][b][x])invite<false>(b,x,x,0,0,0);
     for(int k=V;k<unique;k++){
       int x=child[b][d[k].a],y=child[b][d[k].b];
       if(x>=0&&y>=0&&x!=y)invite<false>(b,x,y,k,0,0);
     }
   }

   if(!expanded)return;
   // change a normal arc to a two-bit return into an earlier branch.
   // A parent with history opposite to the native use sees an alternate child.
   // alt[bit][orientation][target] = list of new targets
   int cnt[2][2][M];for(int b=0;b<2;++b)for(int k=0;k<2;++k)fill(cnt[b][k],cnt[b][k]+top,0);
   for(int m=V;m<unique;m++)for(int b=0;b<2;b++){
      int x=child[b][d[m].a],y=child[b][d[m].b];
      if(x<0||y<0||x==y)continue;
      if(cnt[b][1][x]<20)alt[b][1][x][cnt[b][1][x]++]=y;
      if(cnt[b][0][y]<20)alt[b][0][y][cnt[b][0][y]++]=x;
   }
   for(int k=V;k<top;k++){
     int orientation=d[k].inc-1;if(orientation!=0&&orientation!=1)continue;
     int ori=1-orientation;
     int l=d[k].a,r0=d[k].b;
     for(int m=-1;m<cnt[1][ori][l];m++)for(int n=-1;n<cnt[0][ori][r0];n++){
       if(m<0&&n<0)continue;
       int v=m<0?l:alt[1][ori][l][m];
       int z=n<0?r0:alt[0][ori][r0][n];
       for(int b:{0,1}) {
         int a=child[b][v],c=child[b][z];
         if(a<0||c<0||a==c)continue;
         for(int i=hd[1][b][a];i;i=nx[b][i]){
           if((m>=0&&prev[i]!=3-d[k].inc)||i==k||i==v)continue;
           for(int j=hd[0][b][c];j;j=nx[b][j]){
             if((n>=0&&prev[j]!=3-d[k].inc)||j==k||j==z)continue;
             auto &bits=available[i][j];if(bits&(1<<b))continue;
             bits|=1<<b;
             if(bits==3&&end<4096){
               if(!ne[i])eligible[ns++]=i;
               edges[i][ne[i]++]=j;qx[end]=i;qy[end++]=j;
             }
           }
         }
       }
     }
   }
   // A merged state can itself be a relay. Its two interpretations
   // need not coincide if we know the grandparent bit at each call.
   for(int z=0;z<end;z++){
      int i=qx[z],j=qy[z];
      if(d[i].a==d[j].a||d[i].b==d[j].b)continue;
      match[i]=j;match[j]=i;
      for(int b=0;b<2;b++){
        invite<true>(b,child[b][d[i].a],child[b][d[j].b],i,1,2);
        invite<true>(b,child[b][d[j].a],child[b][d[i].b],j,2,1);
      }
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

 int residual,penalty;
 void prune(){
    int num[2][M];fill(num[0],num[0]+top,0);fill(num[1],num[1]+top,0);
    for(int i=V;i<top;i++)for(int b:{0,1}) num[b][child[b][i]]++;
    int nx=0;
    for(int z=0; z<ns; z++){
      int i=eligible[z], k=0;
      for(int x=0;x<ne[i];x++){
        int j=edges[i][x];
        bool ok=true;
        for(int b:{0,1}){
          int p=child[b][i],q=child[b][j];
          if(p!=q&&(num[b][p]==1||num[b][q]==1)){ok=false;break;}
        }
        if(ok)edges[i][k++]=j;
      }
      ne[i]=k;if(k)eligible[nx++]=i;
    }
    ns=nx;
 }
 int lower(){
   build();prune();fill(match,match+top,0);fill(tried,tried+top,0);
   int res=top-V+(reset<0)+(compare<0);
   for(int k=0;k<ns;k++)res-=dfs(eligible[k],1+k);
   residual=res;penalty=0;
   int counts[2][M];fill(counts[0],counts[0]+top,0);fill(counts[1],counts[1]+top,0);
   for(int z=V;z<top;z++) for(int b:{0,1})counts[b][child[b][z]]++;
   for(int j=V;j<top;j++)if(match[j]){
     int i=match[j];
     for(int b:{0,1}){
       int l=child[b][i],r=child[b][j];
       if(l!=r){
          if(!--counts[b][l])penalty++;
          if(!--counts[b][r])penalty++;
       }
     }
   }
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
           auto usable=[&](int a,int c){
             return a>=0&&c>=0&&pk.child[b][a]==x&&pk.child[b][c]==y&&
                    (ready[a]&(1<<b))&&(ready[c]&(1<<b));
           };
           auto rel=pk.r[b][(x<<10)+y];
           int chose=0;
           if(rel.age==pk.age)for(int k=rel.head;k;k=pk.next[b][k]){
             if(ready[k]!=3)continue;
             auto [a,c,inc]=d[k];int e=partner[k];
             if(!usable(a,c))continue;
             if(e){
                if(pk.prev[i]!=inc&&!usable(d[e].a,c))continue;
                if(pk.prev[j]!=inc&&!usable(a,d[e].b))continue;
             }
             chose=k;break;
           }
           if(!chose&&pk.prev[i]+pk.prev[j]==3){
             for(int f=0;f<cnt;f++){
               int k=used[f];if(ready[k]!=3)continue;
               int e=partner[k];
               if(usable(d[pk.prev[i]==1?k:e].a,d[pk.prev[j]==1?k:e].b)){chose=k;break;}
             }
           }
           if(chose){
             edits++;ready[i]|=1<<b;ready[j]=ready[i];way[i][b]=chose;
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
       if(!nested&&(u<0||v<0))continue;
       alias[j]=i;partner[i]=j;partner[j]=i;
       way[i][0]=nested?0:u;way[i][1]=nested?0:v;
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
   aux1=-1;
   if(pk.reset>0)aux1=lab[pk.reset];
   if(aux1<0||!run(aux1,0,3,4,S)||!run(aux1,3,0,2,Z)){aux1=-1;
     for(int i=V;i<n;i++)if(next[i][1]>=0&&run(i,0,3,4,S)&&run(i,3,0,2,Z)){aux1=i;break;}
     if(aux1<0){aux1=n++;next[aux1][0]=S;next[aux1][1]=lab[pk.d[pk.header].a];if(!oldHeader){for(int i=V;i<n-1;i++)if(next[i][1]==Z){next[aux1][1]=i;break;}}}
   }
   aux2=pk.compare>0?lab[pk.compare]:-1;
   if(aux2<0||!auxcompare(aux2)){aux2=-1;
      for(int i=V;i<n;i++)if(auxcompare(i)){aux2=i;break;}
   }
   entry=lab[pk.root];head=lab[pk.header];
 }
 int cost()const{return n-V+(aux2<0);}
 bool run(int q,U stack,int j,int last,int target)const{
  for(int k=0;k<60;k++){
   if(j==last)return q==target;
   if(j<0||j>last)return false;
   if(q==C&&(stack>>j&1)&&aux1>=0)q=aux1,j--;
   else if(q<V)return false;
   else{
    int e=next[q][stack>>j&1];
    if(e>=0)q=e,j++;else q=-e,j--;
   }
  }
  return false;
 }
 bool auxcompare(int q)const{
   return run(q,201,5,8,B)&&run(q,73,5,8,S)&&(run(q,241,5,6,B)||run(q,241,5,7,S)||run(q,241,5,7,C)||run(q,241,5,8,Z));
 }
 bool check(int i,U h,int b)const{
  if(i<V)return goodleaf(i,h>>4,b-4);
  if(b>31)return false;
  for(int side:{0,1}){
   int child=side?pk.d[i].a:pk.d[i].b;U w=h|(U(side)<<b);
   if(!run(lab[i],w,b,b+1,lab[child])||!check(child,w,b+1))return false;
  }
  return true;
 }
 bool all()const{
  if(!check(pk.root,9,5)||!check(pk.header,21,5))return false;
  if(!run(aux1,0,3,4,S)||!run(aux1,3,0,2,Z))return false;
  if(aux2>0){
   if(!auxcompare(aux2))return false;
  }
  return true;
 }
 void output(string tag,const Tree&t){
  cout<<tag<<" "<<t.str()<<" "<<n-V+(aux2<0)<<" "<<entry<<" "<<head<<" "<<aux1<<" "<<aux2;
  for(int i=V;i<n;i++)cout<<" "<<next[i][0]<<" "<<next[i][1];
  cout<<endl;
 }
};
