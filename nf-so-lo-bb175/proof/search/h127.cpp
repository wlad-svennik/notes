// Postfix tree search. Always check the output against the intended logical rules.
#include "cpp/h127.h"
#include "cpp/repeat.h"
vector<string> rows;
bool ab=true;
int nbase; vector<int> options;
struct Order{
 vector<int> pos;
 string str()const{string s;for(int i:pos)s+=rows[i];return s;}
 string tag()const{string s;for(int i:pos)s+=to_string(i%nbase)+"."+to_string(i/nbase)+","; return s;}
 bool ok()const{return rows[pos[0]][0]!='A';}
 bool mutate(){
  int n=pos.size()-1;
  if(n<2)return false;
  for(int k=0;k<12;k++){
   int i=pick(n),j=pick(n);if(!pick(6))i=n;
   if(i==n||ab&&pick(5)<3){
      int newi=(pos[i]%nbase)+pick(options[pos[i]%nbase])*nbase;
      if(rows[pos[i]]==rows[newi])continue;
      int old=pos[i];pos[i]=newi;
      if(ok())return true;pos[i]=old;
   }else{
     if(i==j)continue;
     int a=min(i,j),b=max(i,j);
     if(pick(2))b=min(b,a+1+pick(2));
     if(pick(2)){
       swap(pos[a],pos[b]);if(ok())return true;swap(pos[a],pos[b]);
     }else{
       rotate(pos.begin()+a,pos.begin()+a+1,pos.begin()+b+1);if(ok())return true;
       rotate(pos.begin()+a,pos.begin()+b,pos.begin()+b+1);
     }
   }
  }
  return false;
 }
};
// Keep portions of the original parse that still have identical contiguous leaves.
bool preserve(Tree&t,const Tree&v,const Order&before,const Order&after){
 string w=after.str();t.leaves(w);
 if(t.n!=v.n||!legal(t.val[0],0)||!legal(t.val[t.n-1],1))return false;
 int start[X],map[X],p=0;
 for(int z:before.pos){start[z%nbase]=p;p+=rows[z].size();}
 p=0;
 for(int z:after.pos){
   int j=start[z%nbase];
   for(int k=0;k<rows[z].size();k++)map[p++]=j+k;
 }
 int length[X],block[X],m=0;
 for(int i=t.n-1;i>=0;i--){
   length[i]=(t.val[i]==v.val[map[i]])?(1+(i+1<t.n&&map[i+1]==map[i]+1?length[i+1]:0)):0;
 }
 for(int i=0;i<t.n;){
   int j=map[i],q=j;
   while(v.parent[q]>=0){
     int r=v.parent[q];
     if(v.lo[r]!=j||v.hi[r]>=j+length[i])break;
     q=r;
   }
   if(q>v.n&& !pick(64))q=v.s[q].x;
   block[m++]=q==j?i:cloneinto(t,v,q,i-j);
   i+=v.hi[q]+1-j;
 }
 // Recreate nearby existing phrases before fresh, random contractions.
 int hits=pick(3);
 while(m>1){
   int k=-1,n=0,best=-5;
   for(int j=0;j<m-1;j++){
     int a=block[j],b=block[j+1];
     if(!legal(t.val[a],0)||!legal(t.val[b],1))continue;
     int score=0;
     if(hits){
       int l=t.hi[b]-t.lo[a]+1;
       if(l<=11){
         int start=t.lo[a];
         for(int y=0;y+l<=v.n;y++)if(v.val[y]==t.val[start]&&memcmp(v.val+y,t.val+start,sizeof(int)*l)==0){
           int r=y;
           while(v.hi[r]+1<y+l)r=v.parent[r];
           if(v.hi[r]+1==y+l&&v.lo[r]==y){score=2+(l>=3);break;}
         }
       }
       if(!pick(5))score--;
     }
     if(score>best)k=j,n=1,best=score;
     else if(score==best&&!pick(++n))k=j;
   }
   if(k<0)return false;
   block[k]=t.join(block[k],block[k+1]);memmove(block+k+1,block+k+2,sizeof(int)*(m-2-k));m--;
 }
 t.root=block[0];t.parent[t.root]=-1;
 return true;
}
void initial(Tree&t,string w){
 t.leaves(w);vector<int> live(t.n);iota(live.begin(),live.end(),0);
 int lab[X],n=V;
 for(int i=0;i<t.n;i++)lab[i]=t.val[i];
 static int hits[M*M];int pair[M];
 while(live.size()>1){
   int best=-1,key=-1,depth=1000,total=0;
   for(int k=0;k+1<live.size();k++){
     int i=live[k],j=live[k+1];
     pair[k]=!legal(t.val[i],0)||!legal(t.val[j],1)?-1:(lab[i]<<10)+lab[j];
     if(pair[k]>=0)hits[pair[k]]++;
   }
   for(int k=0;k+1<live.size();k++){
     int i=live[k],j=live[k+1],p=pair[k];if(p<0)continue;
     int score=hits[p]*2-(max(t.depth[i],t.depth[j]));
     if(score>best||key<0||(score==best&&!pick(++total))){
       if(score!=best)total=1;
       best=score;key=p;
     }
   }
   assert(key>=0);
   int z=0;
   for(int k=0;k+1<live.size();k++)if(pair[k]>=0)hits[pair[k]]=0;
   for(int k=0;k<live.size();k++){
     int i=live[k];
     if(k+1<live.size()&&pair[k]==key){
       int j=live[++k],b=t.join(i,j);lab[b]=n; live[z++]=b;
     }else live[z++]=i;
   }
   live.resize(z);n++;
 }
 t.root=live[0];t.parent[t.root]=-1;
 assert(t.allowed()&&t.word()==w);
}
struct Sol{Tree t;Order pg;int wrong,cost,n,rough;double value;};
int best=99999,shown=0;
unordered_set<U> visited;
bool output(Sol &s,int rounds=7){
 if(pk.wrong)return false;
 Decoder d;bool done=false;
 for(int k=0;k<rounds;k++){
   d.make(k);
   int score=d.cost();
   if(score>best||!d.all())continue;
   U code=123456789;for(int i=V;i<d.n;i++)for(int x:d.next[i])code=code*998244353+x;
   if(!visited.insert(code).second)continue;
   if(score<best){
     best=score;shown=0;
     cerr<<"cost "<<best<<" n "<<pk.top-V<<" lower "<<s.cost<<endl;
   }
   if(shown++>1700)continue;
   assert(s.t.word()==s.pg.str()&&s.t.allowed());
   if (score<=188) d.output(s.pg.tag(),s.t);
   if(score<=67) return true;
   done=true;
 }
 return done;
}
double alpha=.3;

bool fixedOrder=true;

void rate(Sol&s,double penalty,double merge){
 pk.init(s.t);s.wrong=pk.wrong;s.n=pk.unique-V;s.cost=pk.lower();
 Decoder d;int estimate=s.cost;
 
 if(s.cost<=best+4){
   d.make(1);estimate=d.cost();if(estimate>s.cost){d.make(5);estimate=min(estimate,d.cost());}
   if(estimate>best&&s.cost<best&&!s.wrong){d.make(9);estimate=min(estimate,d.cost());}
 }else estimate=s.cost+2;
 
 s.value=s.n+(s.cost-s.n)*merge+alpha*(estimate-s.cost)+penalty*(s.wrong+0.2*(s.wrong>0));
 s.rough=estimate;
 if(!s.wrong&&s.cost<=min(best,166)&&estimate<=best+1){
   if(estimate<=best||s.cost<best)output(s,s.cost<best?7:2);
   if(s.cost<=82){
     static unordered_set<U> low;
     U h=435883;for(int i=V;i<pk.top;i++)h=(h*59238867ull)^(pk.d[i].a*1024+pk.d[i].b);
     if(low.size()<4000&&low.insert(h).second)cerr<<"TREE "<<s.cost<<" "<<s.pg.tag()<<" "<<s.t.str()<<endl;
   }
 }
}
int main(int argc,char**argv){
 if(argc!=5){cerr<<"usage: search seed.tree seed_number rounds fixed_order <options.txt"<<endl;return 2;}
 ios::sync_with_stdio(false);
 rng=stoull(argv[2])*998244353+41;
 pl=true;fixedOrder=atoi(argv[4])==1;ab=atoi(argv[4])!=2;
 string s;Order base;
 {
   vector<vector<string>> choices;
   while(getline(cin,s)){
     istringstream in(s);vector<string> part;string t;
     while(in>>t){part.push_back(t);}
     if(part.empty())continue;
     base.pos.push_back(choices.size());options.push_back(part.size());choices.push_back(part);
   }
   nbase=choices.size();
   for(int k=0;k<*max_element(options.begin(),options.end());k++)
      for(int j=0;j<nbase;j++)rows.push_back(choices[j][k%options[j]]);
 }
 assert(base.ok());
 string w=base.str();
 int n=w.size();assert(n<WORD_LIMIT&&n>5);
 vector<Sol> pool;
 Sol top;
 int bestlow=9999;
 int iters=0;
 auto keep=[&](Sol&s){
   if(s.wrong||s.cost>bestlow+3||s.rough>best+3)return;
   if(s.cost<bestlow||s.cost==bestlow&&!pick(20)){bestlow=s.cost;top=s;}
   if(pool.size()<256)pool.push_back(s);
   else{
     int k=pick(pool.size());
     if(pool[k].cost+pool[k].rough>s.cost+s.rough||!pick(25))pool[k]=s;
   }
 };
 {
   ifstream f(argv[1]);
   if (!f) return 2;
   string line;
   while(getline(f,line)){
       std::istringstream in(line);string tag,tree;
       if(!(in>>tag>>tree))continue;
       Sol s;int x,y;char c;std::istringstream tags(tag);
       while(tags>>x>>c>>y>>c)s.pg.pos.push_back(x+y*nbase);
       if(s.pg.pos.size()!=nbase)continue;
       Tree prev;prev.load(tree);
       if(s.pg.str()==prev.word()){s.t=prev;}else{
          for(int jj=0;jj<90;jj++){
            if(!spliceword(s.t,prev,s.pg.str())||s.t.depth[s.t.root]>21) continue;
            rate(s,1,1);keep(s);output(s,32);
          }
          continue;
       }
       rate(s,1,1);keep(s);output(s,24);
   }
 }
 for(int round=0;round<atoi(argv[3]) && best>67;round++){
   bool warm=pool.size()>0&&true;
   Sol z;
   if(warm){
     int j=pick(pool.size());
     double slope=rd();
     for(int t=pick(10);t;t--){
       int h=pick(pool.size());
       if(pool[h].cost+slope*pool[h].rough < pool[j].cost+slope*pool[j].rough)j=h;
     }
     z=pick(12)?pool[j]:top;
   }
   else{
     z.pg=base;
     if(!fixedOrder&&round&&pick(2))for(int k=0;k<20;k++)z.pg.mutate();
     initial(z.t,z.pg.str());
   }
   double starttemp=warm?(.120+.285*rd()):(.24+.18*rd());
   int steps=(warm?16:38)*n;
   if(!round)steps=min(steps,1700);
   double rough=pick(8)?.93+.125*rd():rd()*.85;alpha=.47+.55*rd();
   double penalty=round?.4+rd():1.9,merge=rough;
   Moves m;m.init(z.t);
   rate(z,penalty,merge);memcpy(m.id,pk.id,sizeof(pk.id));
   int wrong=z.wrong;double temp=starttemp;
   int scoreBest=9999;Sol local;
   for(int it=0;it<steps;it++){
     if(!(it&255)){
       double p=double(it)/steps;
       temp=starttemp*(1-.9*p);
       penalty=round?.38+p*(1.65+p):1.9;
       merge=rough+(1.02-rough)*min(1.,1.45*p);
       rate(z,penalty,merge);memcpy(m.id,pk.id,sizeof(pk.id));
     }
     Sol y=z;
     bool diff=!fixedOrder&&!pick(6);
     if(diff){
       if(!y.pg.mutate())continue;
       if(pick(3)&&y.pg.str().size()==z.pg.str().size()){
          string w=y.pg.str();for(int i=0;i<y.t.n;i++)y.t.val[i]=leaf(w[i]);
          if(!y.t.allowed())continue;
       }else if(pick(4)&&y.pg.str().size()==z.pg.str().size()&&equal(y.pg.pos.begin(),y.pg.pos.end(),z.pg.pos.begin(),[](int a,int b){return rows[a].size()==rows[b].size();})){if(!preserve(y.t,z.t,z.pg,y.pg))continue;}
       else if(!spliceword(y.t,z.t,y.pg.str()))continue;
     }else if(pick(100)<12){if(!repeat(y.t,m.dup))continue;}
     else if(!m.apply(y.t))continue;
     if(y.t.depth[y.t.root]>20)continue;
     rate(y,penalty,merge);iters++;
     if (best<=67) return 0;
     if(y.value>z.value&&rd()>=exp((z.value-y.value)/temp))continue;
     z=y;
     if(diff)m.init(z.t);
     memcpy(m.id,pk.id,sizeof(pk.id));
     if(!z.wrong&&z.cost+z.rough<=scoreBest){
       if(z.cost+z.rough<scoreBest)scoreBest=z.cost+z.rough,local=z;
       if(!pick(4))keep(z);
     }
   }
   if(scoreBest<9999){keep(local);pk.init(local.t);pk.lower();output(local,120);}
   keep(z);
   if(round<3||!(round%50))cerr<<"round "<<round<<" iterations "<<iters<<" lower "<<bestlow<<" best "<<best<<" errors "<<z.wrong<<endl;

 }
 cerr<<"best "<<best<<" moves "<<iters<<endl;
}
