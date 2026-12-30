// Adapted from R. Gutin’s NF130_Axiom_Search and NF_AxCount_136. See SOURCES.md.
#pragma once
#include <bits/stdc++.h>
using namespace std;
constexpr int M=512, X=304, A=0,B=1,C=2,Z=3,S=4,P=5, V=6;
const string chars="ABCZ*+";
using U=uint64_t;
U rng=7832923;
inline U rnd(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
inline int pick(int n){return unsigned((rnd()>>32)*n>>32);}
inline double rd(){return (rnd()>>11)*0x1p-53;}
inline int leaf(char ch){return (int)chars.find(ch);}
bool pl=false;inline bool legal(int t,int side){return t>=V || (side==0?(t!=A&&(pl||t!=P)):(t!=B&&t!=C));}
struct Pair{int x,y;int operator[](int k)const{return k?y:x;}};
struct Tree{
 int n,root;
 int val[X],parent[X],lo[X],hi[X],depth[X];
 Pair s[X];
 string str(int i=-1)const{
  if(i<0)i=root;
  if(i<n)return string(1,chars[val[i]]);
  return "("+str(s[i].x)+str(s[i].y)+")";
 }
 string word()const{string w;for(int i=0;i<n;i++)w+=chars[val[i]];return w;}
 void leaves(const string &w){
  n=w.size();assert(n*2<X);
  for(int i=0;i<n;i++)lo[i]=hi[i]=i,depth[i]=0,val[i]=leaf(w[i]);
 }
 int join(int a,int b){
  assert(hi[a]+1==lo[b]);
  int k=hi[a]+n;s[k]={a,b};lo[k]=lo[a];hi[k]=hi[b];depth[k]=1+max(depth[a],depth[b]);
  parent[a]=parent[b]=k;val[k]=V;
  return k;
 }
 void up(int i){
  for(;i>=0;i=parent[i])depth[i]=1+max(depth[s[i].x],depth[s[i].y]);
 }
 int read(const string&t,int&pos,int&j){
  if(t[pos++]!='(')return j++;
  int a=read(t,pos,j),b=read(t,pos,j);
  assert(t[pos]==')');pos++;return join(a,b);
 }
 void load(const string&t){
  string w;for(char c:t)if(c!='('&&c!=')')w+=c;
  leaves(w);int p=0,j=0;root=read(t,p,j);parent[root]=-1;
  assert(j==n&&p==t.size());
 }
 // Replace one subtree while retaining its leaf interval.
 void reconnect(int p,int r,bool isright){
  if(p<0){root=r;parent[r]=-1;return;}
  (isright?s[p].y:s[p].x)=r;parent[r]=p;up(p);
 }
 bool rot(int i){
  int p=parent[i];if(p<0||i<n)return false;
  int g=parent[p];bool right=g>=0&&s[g].y==p;
  int a=s[i].x,b=s[i].y;
  if(s[p].x==i){
   if(!legal(val[b],0))return false;
   int c=s[p].y;join(a,join(b,c));
  }else{
   if(!legal(val[a],1))return false;
   int c=s[p].x;join(join(c,a),b);
  }
  reconnect(g,i,right);
  return true;
 }
 bool allowed()const{
  for(int i=n;i<2*n-1;i++)if(!legal(val[s[i].x],0)||!legal(val[s[i].y],1))return false;
  return true;
 }
};
struct DNode{int a,b,inc;};
