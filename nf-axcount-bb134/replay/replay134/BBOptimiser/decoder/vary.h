// Adapted from R. Gutin’s NF130_Axiom_Search and NF_AxCount_136. See SOURCES.md.
#include "mutate.h"
int cloneinto(Tree&t,const Tree&v,int i,int dist){
 if(i<v.n)return i+dist;
 int x=cloneinto(t,v,v.s[i].x,dist),y=cloneinto(t,v,v.s[i].y,dist);
 return t.join(x,y);
}
// Reuse every intact subtree of the previous parse, then rebracket across the cuts.
bool spliceword(Tree&t,const Tree&v,const string &w){
 t.leaves(w);
 if(!legal(t.val[0],0)||!legal(t.val[t.n-1],1))return false;
 int fst[V*V],nxt[X],block[X],m=0;
 fill(fst,fst+V*V,-1);
 for(int i=0;i<v.n-1;i++){
   int k=V*v.val[i]+v.val[i+1];nxt[i]=fst[k];fst[k]=i;
 }
 int h=0,z=0;
 while(h<min(t.n,v.n)&&v.val[h]==t.val[h])h++;
 while(z<min(t.n,v.n)-h&&v.val[v.n-z-1]==t.val[t.n-z-1])z++;
 for(int pos=0;pos<t.n;){
  int best=-1,len=1;
  if(pos<t.n-1){
   int k=V*t.val[pos]+t.val[pos+1];
   for(int j=fst[k];j>=0;j=nxt[j]){
    int u=v.parent[j];if(v.lo[u]!=j)continue;
    int y=j+1;int end=min(v.n,j+t.n-pos);
    while(y<end&&v.val[y]==t.val[pos+y-j])y++;
    while(u>=0&&v.lo[u]==j&&v.hi[u]<y){
     int l=v.hi[u]-j+1;
     if(l>len||l==len&&(pick(2)||(j==pos&&j<h)||(t.n-pos==v.n-j&&t.n-pos<=z)))best=u,len=l;
     u=v.parent[u];
    }
   }
  }
  if(best>=0){
   if(!pick(10)&&len>4){
    best=v.s[best].x;len=v.hi[best]-v.lo[best]+1;
   }
   block[m++]=cloneinto(t,v,best,pos-v.lo[best]);
  }else block[m++]=pos;
  pos+=len;
 }
 // Random contraction of adjacent compatible blocks.
 while(m>1){
  int j=pick(m-1);
  for(int k=0;k<m-1;k++){
   if(legal(t.val[block[j]],0)&&legal(t.val[block[j+1]],1))break;
   if(++j==m-1)j=0;
  }
  if(!legal(t.val[block[j]],0)||!legal(t.val[block[j+1]],1))return false;
  block[j]=t.join(block[j],block[j+1]);memmove(block+j+1,block+j+2,(m-j-2)*sizeof(int));m--;
 }
 t.root=block[0];t.parent[t.root]=-1;
 return true;
}
