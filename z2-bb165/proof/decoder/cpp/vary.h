#include "mutate.h"
struct Row{bool last;string key,w;};
vector<Row> db[6];
vector<int> special;
void initdb(string file="words"){
 int i,k;string x,w;
 ifstream f(file);while(f>>i>>k>>x>>w){
   if(w=="-")w="";
   if(i==0&&(x.size()<11||x.find("BC*BC*")!=string::npos||x.find("ZC*+B*")!=string::npos||x.find("ZC*+*A")!=string::npos||x.find("AC*BC*")!=string::npos||x.find("ZC*+")!=string::npos||x.find("AC*")!=string::npos&&x.find("BC*")!=string::npos))special.push_back(db[i].size());
   db[i].push_back({bool(k),x,w});
 }
}
struct Program{
 int p[6]={0,1,2,3,4,5},r[6]={0};
 string word()const{
  string w;w.reserve(150);
  for(int i:p)w+=db[i][r[i]].w;
  return w;
 }
 string tag()const{
  string s;for(int i:p)s+=to_string(i)+"."+to_string(r[i])+",";
  return s;
 }
 Program()=default;
 Program(string s){
  int j=0;
  stringstream t(s);int i,k;char a,b;
  while(t>>i>>a>>k>>b){r[i]=k;p[j++]=i;}
  assert(j==6);
 }
 bool ok(){int i=0,j=5;while(db[p[i]][r[p[i]]].w=="")i++;while(db[p[j]][r[p[j]]].w=="")j--;return db[p[j]][r[p[j]]].last&&db[p[i]][r[p[i]]].w[0]!='A';}
 void vary(int mode){
  for(int tries=0;tries<12;tries++){
   Program a=*this;int h=pick(100);
   if(h<(mode==1?90:25)){
    int x=pick(6),y=pick(6);if(x==y)continue;
    if(pick(3))swap(a.p[x],a.p[y]);
    else if(x<y)rotate(a.p+x,a.p+x+1,a.p+y+1);
    else rotate(a.p+y,a.p+x,a.p+x+1);
   }else{
    int i=h>80?0:1+pick(5);
    a.r[i]=i!=0?pick(db[i].size()):pick(12)==0?pick(2):pick(3)?special[pick(special.size())]:pick(db[0].size());
    if(a.r[i]==r[i])continue;
   }
   if(a.ok()){*this=a;return;}
  }
 }
};
int cloneinto(Tree&t,const Tree&v,int i,int dist){
 if(i<v.n)return i+dist;
 int x=cloneinto(t,v,v.s[i].x,dist),y=cloneinto(t,v,v.s[i].y,dist);
 return t.join(x,y);
}
// Reuse every intact subtree of the previous parse, then rebracket across the cuts.
bool spliceword(Tree&t,const Tree&v,const string &w){
 t.leaves(w);
 if(!legal(t.val[0],0)||!legal(t.val[t.n-1],1))return false;
 int fst[36],nxt[X],block[X],m=0;
 fill(fst,fst+36,-1);
 for(int i=0;i<v.n-1;i++){
   int k=6*v.val[i]+v.val[i+1];nxt[i]=fst[k];fst[k]=i;
 }
 int h=0,z=0;
 while(h<min(t.n,v.n)&&v.val[h]==t.val[h])h++;
 while(z<min(t.n,v.n)-h&&v.val[v.n-z-1]==t.val[t.n-z-1])z++;
 for(int pos=0;pos<t.n;){
  int best=-1,len=1;
  if(pos<t.n-1){
   int k=6*t.val[pos]+t.val[pos+1];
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
