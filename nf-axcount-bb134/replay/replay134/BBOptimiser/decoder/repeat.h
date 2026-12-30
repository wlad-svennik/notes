// Adapted from R. Gutin’s NF130_Axiom_Search and NF_AxCount_136. See SOURCES.md.
#pragma once
#include "vary.h"
inline int cluster(Tree&t,int*q,int n){
 while(n>1){
  int p=pick(n-1),z=0;
  for(;z<n-1;z++){
   if(legal(t.val[q[p]],0)&&legal(t.val[q[p+1]],1))break;
   if(++p==n-1)p=0;
  }
  if(z==n-1)return -1;
  q[p]=t.join(q[p],q[p+1]);
  memmove(q+p+1,q+p+2,(n-p-2)*sizeof(int));n--;
 }
 return q[0];
}
int bind(Tree&t,int x,int y,int source=-1){
 int z=x;while(t.hi[z]<y)z=t.parent[z];
 int p=t.parent[z];bool side=p>=0&&t.s[p].y==z;
 int m[X],mid=0,out[X],n=0,at=-1;
 Frags f;f.n=1;f.nodes[0]=z;
 for(int k=0;k<f.n;){
  int r=f.nodes[k];
  if(t.hi[r]<x||t.lo[r]>y){out[n++]=r;k++;continue;}
  if(t.lo[r]<x||t.hi[r]>y){f.expand(t,k);continue;}
  if(at<0){at=n;out[n++]=-1;}
  m[mid++]=r;k++;
 }
 int t0;
 if(source>=0)t0=echo(t,source,x-t.lo[source]);
 else{
  if(mid<3||pick(2)){mid=y-x+1;for(int k=0;k<mid;k++)m[k]=x+k;}
  t0=cluster(t,m,mid);if(t0<0)return -1;
 }
 out[at]=t0;int newz=cluster(t,out,n);if(newz<0)return -1;
 t.reconnect(p,newz,side);
 return t0;
}
bool repeat(Tree&t,const Dups&d){
 if(d.pos.empty())return false;
 for(int k=0;k<30;k++){
  auto [i,j]=d.pos[pick(d.pos.size())];
  int n=2;while(n+i<j&&n+j<t.n&&t.val[i+n]==t.val[j+n])n++;
  if(n<3||!legal(t.val[i],0))continue;
  int m=3+pick(n-2);
  for(int a=0;a<n-2;a++){
    if(legal(t.val[i+m-1],1))break;
    if(++m>n)m=3;
  }
  if(!legal(t.val[i+m-1],1))continue;
  if(pick(2))swap(i,j);
  int root=bind(t,i,i+m-1);if(root<0)return false;
  if(bind(t,j,j+m-1,root)<0)return false;
  if(pick(3))for(int a=0;a+m<=t.n;a++){
   if(abs(a-i)<m||abs(a-j)<m||memcmp(t.val+a,t.val+i,m*sizeof(int)))continue;
   if(bind(t,a,a+m-1,root)<0)return false;
   a+=m-1;
  }
  return true;
 }
 return false;
}
