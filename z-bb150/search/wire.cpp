#include "cpp/turbo.h"
string tag,word;Tree tree;
long long tried=0,wins=0,ex=0,ex2=0,cases=0;
int aim=63,best=66,limit=650;
struct Call {U h;int b,goal;};
struct Wire:Decoder{
 vector<Call> calls[190][2];
 struct Arc{int i,b;};Arc todo[380];int cnt;
 int ori[210];
 bool fit(int i,int b,int k){
  for(auto e:calls[i][b]){
    int q=k,j=e.b-1;
    for(int s=0;;s++){
     if(j==e.b+1){if(q!=e.goal)return false;break;}
     if(j<0||s>28)return false;
     int v;
     if(q==C&&(e.h>>j&1)&&aux1>=0)v=-aux1;
     else if(q<V)return false;
     else v=next[q][e.h>>j&1];
     if(v==999)return false;
     q=abs(v);j+=v<0?-1:1;
    }
  }
  return true;
 }
 void rec(int i,U h,int depth){
  if(i<V)return;
  for(int b:{0,1}){
   int y=pk.child[b][i];U w=h|(U(b)<<depth);
   calls[lab[i]][b].push_back({w,depth,lab[y]});
   rec(y,w,depth+1);
  }
 }
 int fill0(){
  int c,loops=-1;
  do{
   loops=loops<0?cnt+1:c;
   c=0;
   for(int z=0;z<cnt;z++){
    auto [i,b]=todo[z];
    if(next[i][b]!=999)continue;
    int q=-1;
    for(int k=V;k<n;k++){
      if(k==i||!fit(i,b,k))continue;
      q=k;break;
    }
    if(q>=0)next[i][b]=-q;else c++;
   }
  }while(c&&loops>c);
  return c;
 }
 bool finish(){
   aux1=pk.reset>=0?lab[pk.reset]:-1;
   if(aux1<0||!run(aux1,0,3,4,S)||!run(aux1,3,0,2,Z)){
     aux1=-1;
     for(int i=V;i<n;i++)if(next[i][1]>=0&&run(i,0,3,4,S)&&run(i,3,0,2,Z)){aux1=i;break;}
     if(aux1<0)return false;
   }
   aux2=-1;for(int i=V;i<n;i++)if(auxcompare(i)){aux2=i;break;}
   return cost()<=aim&&all();
 }

 bool patch(int dep){
  int c=0;
  for(int pass=0;pass<4;pass++){
    c=fill0();
    bool ok=true;
    for(int z=0;z<cnt;z++){
      auto [i,b]=todo[z];
      if(next[i][b]>=0)continue;
      int k=-next[i][b];
      if(!fit(i,b,k)){
        next[i][b]=999;
        ok=false; c++;
      }
    }
    if(ok)break;
  }
  if(!c)return finish();
  if(dep>=4||c>10||++cases>=limit)return false;
  int cnt2[190][2],alt[190][2][190];if(true){
   ex++;
   for(int k=V;k<n;k++)for(int p:{0,1}){
    cnt2[k][p]=0;
    if(next[k][p]==999)continue;
    int s=ori[k]==1?1:0;
    for(int m=V;m<n;m++){
      int j=next[m][s];
      if(m==k||j==k||next[k][p]==-m) continue;
      if(j>=V&&j<n&&next[j][p]==next[k][p]&&next[k][p]>0&&ori[k]!=3){
         alt[k][p][cnt2[k][p]++]=m;
       }else if((j<0||(j>=V&&j<n&&next[j][p]<0)||next[k][p]<0)&&fit(k,p,m)){
         alt[k][p][cnt2[k][p]++]=m;
       }
    }
   }
  }
  int saved[190][2];memcpy(saved,next,n*sizeof(next[0]));
  for(int z=0;z<cnt;z++){
   auto [i,b]=todo[z];if(next[i][b]!=999)continue;
   for(int k=V;k<n;k++){
    if(k==i)continue;
    int l=next[k][0],r=next[k][1];
    for(int a=-1;a<(cnt2[k][0]);a++)for(int d=-1;d<(cnt2[k][1]);d++){
     if(a<0&&d<0)continue;
     next[k][0]=a<0?l:-alt[k][0][a];
     next[k][1]=d<0?r:-alt[k][1][d];
     if(fit(i,b,k)){
       ex2++;next[i][b]=-k;
       if(patch(dep+1))return true;
       memcpy(next,saved,n*sizeof(next[0]));
       if(cases>=limit)return false;
     }
    }
    next[k][0]=l;next[k][1]=r;
   }
  }
  return false;
 }
 bool attempt(){
   for(int i=0;i<pk.top;i++)alias[i]=i;
   for(int i=V;i<pk.top;i++)if(pk.match[i])alias[i]=pk.match[i];
   n=0;for(int i=0;i<pk.top;i++)if(alias[i]==i)lab[i]=n++,index[lab[i]]=i;
   for(int i=0;i<pk.top;i++)lab[i]=lab[alias[i]];
   for(int i=V;i<n;i++)for(int b=0;b<2;b++)calls[i][b].clear();
   aux1=pk.reset>=0?lab[pk.reset]:-1;
   entry=lab[pk.root];head=lab[pk.header];cnt=0;
   rec(pk.root,9,5);rec(pk.header,21,5);
   fill(ori,ori+n,0);
   for(int i=V;i<pk.top;i++)ori[lab[i]]|=pk.d[i].inc;
   for(int i=V;i<n;i++)for(int b=0;b<2;b++){
     if(calls[i][b].empty())return false;
     int x=calls[i][b][0].goal;
     for(auto t:calls[i][b])if(t.goal!=x){x=999;todo[cnt++]={i,b};break;}
     next[i][b]=x;
   }
   cases=0;return patch(0);
 }
} w;
int count0;
bool rec(int i,int need){
 if(need<=0){
  tried++;count0++;
  if(w.attempt()){
   cerr<<"COST "<<w.cost()<<" at "<<tried<<" "<<ex2<<" "<<wins<<endl;
   w.output(tag,tree);wins++;return true;
  }
  return false;
 }
 if(i>=pk.ns||pk.ns-i<need||count0>=240)return false;
 int z=pk.eligible[i];
 for(int k=0;k<pk.ne[z];k++){
  int j=pk.edges[z][k];if(pk.match[j])continue;
  pk.match[j]=z;if(rec(i+1,need-1))return true;pk.match[j]=0;
 }
 return rec(i+1,need);
}
int main(int argc,char**argv){
 string s;pl=true;expanded=true;int cnt=0;
 if(argc>1)aim=atoi(argv[1]);if(argc>2)limit=atoi(argv[2]);
 while(getline(cin,s)){
  istringstream in(s);in>>tag>>word;
  if(!in)continue;tree.load(word);pk.init(tree);if(pk.wrong)continue;
  int lower=pk.lower();
  if(lower>aim||pk.reset<0)continue;
  if(w.attempt()){cerr<<"DIRECT "<<w.cost()<<endl; w.output(tag,tree);wins++;continue;}

  sort(pk.eligible,pk.eligible+pk.ns,[](int x,int y){return pk.ne[x]<pk.ne[y];});
  fill(pk.match,pk.match+pk.top,0);
  count0=0;rec(0,pk.top-6+(pk.compare<0)-aim);
  if(++cnt%10==0)cerr<<cnt<<" "<<tried<<" "<<ex<<" "<<ex2<<" "<<wins<<endl;
 }
 cerr<<"done "<<cnt<<" "<<tried<<" "<<ex<<" "<<ex2<<" "<<wins<<endl;
}
