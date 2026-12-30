// Adapted from R. Gutin’s NF130_Axiom_Search and NF_AxCount_136. See SOURCES.md.
#include "common.h"
inline bool rotate1(Tree&t,int i){
 if(t.parent[i]<0)return false;
 int p=t.parent[i],m=t.s[p].x==i?t.s[i].y:t.s[i].x;
 if(m<t.n&&t.val[m]!=Z&&t.val[m]!=S&&(!pl||t.val[m]!=P))return false;
 return t.rot(i);
}
bool multirot(Tree&t,int i,const int *id){
 int p=t.parent[i];if(p<0)return false;
 int key=id[p],side=t.s[p].y==i;
 if(!rotate1(t,i))return false;
 for(int j=t.n;j<2*t.n-1;j++){
  if(j!=p&&id[j]==key){
   int z=t.s[j][side];
   if(z<t.n||!rotate1(t,z))return false;
  }
 }
 return true;
}
int echo(Tree &t,int k,int shift){
 if(k<t.n)return k+shift;
 int a=echo(t,t.s[k].x,shift),b=echo(t,t.s[k].y,shift);
 return t.join(a,b);
}
struct Frags{
 int nodes[X],n;
 void expand(const Tree&t,int i){
  auto s=t.s[nodes[i]];memmove(nodes+i+2,nodes+i+1,(n-i-1)*sizeof(int));
  nodes[i]=s.x;nodes[i+1]=s.y;n++;
 }
 void init(const Tree&t,int i,int m){
  nodes[0]=i;n=1;
  while(n<m){
   int idx=pick(n),a=0;while(nodes[idx]<t.n&&a++<n)idx=(idx+1)%n;
   if(a>n||nodes[idx]<t.n)break;
   expand(t,idx);
  }
 }
 int sample(Tree&t,int a,int b){
  if(a==b)return nodes[a];
  int k=a+pick(b-a);
  for(int i=0;i<b-a;i++){
   if((k!=a||legal(t.val[nodes[k]],0))&&(k!=b-1||legal(t.val[nodes[k+1]],1))){
    int x=sample(t,a,k);if(x!=-1){int y=sample(t,k+1,b);if(y!=-1)return t.join(x,y);}
   }
   k=k+1==b?a:k+1;
  }
  return -1;
 }
 // all leaves held fixed
 bool change(Tree&t,int i,int m){
  int p=t.parent[i];bool side=p>=0&&t.s[p].y==i;
  init(t,i,m);if(n<3)return false;
  int x=sample(t,0,n-1);if(x<0)return false;
  t.reconnect(p,x,side);return true;
 }
};
struct Dups{
 vector<pair<int,int>> pos;
 void init(string w){
  pos.clear();
  for(int i=0;i<(int)w.size();i++)for(int j=i+2;j<(int)w.size();j++){
   for(int h=0;i+h<j&&j+h<(int)w.size()&&w[i+h]==w[j+h];h++)if(h)pos.emplace_back(i,j);
  }
 }
 bool paste(Tree&t){
  if(pos.empty())return false;
  auto [a,b]=pos[pick(pos.size())];if(pick(2))swap(a,b);
  int i=t.parent[a+pick(2)],count=0,where=-1;
  while(i>=0){
   int l=t.lo[i],r=t.hi[i],d=b-a;
   if(l+d<0||r+d>=t.n||abs(d)<=r-l)break;
   if(memcmp(t.val+l,t.val+l+d,(r-l+1)*sizeof(int)))break;
   if(!pick(++count))where=i;
   i=t.parent[i];
  }
  if(where<0)return false;
  i=where;
  int x=t.lo[i]+b-a,y=t.hi[i]+b-a;
  int z=x;
  while(t.hi[z]<y)z=t.parent[z];
  if(t.lo[z]==x&&t.hi[z]==y){
   int p=t.parent[z];bool side=p>=0&&t.s[p].y==z;
   int k=echo(t,i,b-a);t.reconnect(p,k,side);return true;
  }
  // contract the new interval and repair its enclosing subtree
  Frags u;u.nodes[0]=z;u.n=1;
  for(int j=0;j<u.n;){
   int q=u.nodes[j];
   if((t.lo[q]<x&&t.hi[q]>=x)||(t.lo[q]<=y&&t.hi[q]>y))u.expand(t,j);
   else j++;
  }
  int m=0;for(int j=0;j<u.n;j++){
   int q=u.nodes[j];
   if(t.hi[q]<x||t.lo[q]>y)u.nodes[m++]=q;
   else if(t.lo[q]==x)u.nodes[m++]=-1;
  }
  u.n=m;
  int p=t.parent[z];bool side=p>=0&&t.s[p].y==z;
  for(int j=0;j<m;j++)if(u.nodes[j]<0)u.nodes[j]=echo(t,i,b-a);
  if(m>14)return false;
  int r=u.sample(t,0,m-1);if(r<0)return false;
  t.reconnect(p,r,side);return true;
 }
};
struct Moves{
 Dups dup; int id[X];
 void init(const Tree&t){dup.init(t.word());}
 bool apply(Tree&t){
  int n=t.n;
  for(int j=0;j<16;j++){
   int i=n+pick(n-1),r=pick(100);
   if(r<42){if(rotate1(t,i))return true;}
   else if(r<56){if(t.parent[i]>=0)return multirot(t,i,id);}
   else if(r<88){
    Frags f;int m=4+pick(7);
    if(t.hi[i]-t.lo[i]<3)continue;
    return f.change(t,i,m);
   }else return dup.paste(t);
  }
  return false;
 }
};
