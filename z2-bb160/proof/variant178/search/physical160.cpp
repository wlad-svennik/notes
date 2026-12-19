// Search for smaller controllers under the register-graph specification.
// All initially reachable digits can change. Only the single checkpoint,
// instruction graph and the dedicated engine transitions are held fixed.
#include <bits/stdc++.h>
using namespace std;
using Tape = uint64_t;
constexpr int N=160, M=3200, K=24, B=2000;
struct Config {
    int q,j; Tape v;
    bool operator==(const Config& c) const = default;
    bool live()const{return unsigned(j)<50&&q<N;}
    int edge()const{return q*2+int((v>>j)&1);}
    void step(int a){v^=Tape(((v>>j)^a)&1)<<j;j+=(a&2)-1;q=a>>2;}
};
struct Task { Config c; int pc,possible,t; };
struct Instr {int q,may,pos,zero;};
Tape start;
int orig[2*N],n,entry,halt,mask0;
Instr ins[M];
void read(){
    for(int i=0;i<2*N;i++){
        int q,b,w,u; char d;
        if(!(cin>>q>>b>>w>>d>>u)||q!=i/2||b!=i%2||w<0||w>1||(d!='L'&&d!='R')||u<0||u>N)abort();
        orig[i]=u*4+2*(d=='R')+w;
    }
    if(!(cin>>n>>entry>>halt>>mask0>>start)||n>M)abort();
    for(int i=0;i<n;i++){
        auto& x=ins[i];
        if(!(cin>>x.q>>x.may>>x.pos>>x.zero))abort();
    }
}
int tab[2*N], idx[2*N], epoch;
struct Memo{Config key,next;int len,stamp;};
Memo mem[1<<17];
inline int bucket(const Config& c) {
    return (c.v*0xa3b195354a39b70dull+uint64_t(c.j)*0xd9cf4a3502623ee5ull+uint64_t(c.q)*0x911a98aaecba972bull)>>(64-17);
}
struct Solver {
    int del=-1,m,edges[K],val[K];
    uint64_t digit[M]={};
    vector<Task> wait[K],more;
    vector<int> trail;
    vector<int> opt[K];
    bool found=false,aborted=false;
    long long trials=0,limit,probes=0,seen=0;
    void setup(int d,const vector<int>& edits,long long bound){
        ++epoch; del=d;m=edits.size();limit=bound;
        fill(idx,idx+2*N,-1);
        for(int p=0;p<m;p++)idx[edits[p]]=p,tab[edits[p]]=-1-p,edges[p]=edits[p],val[p]=-1;
        for(int p=0;p<m;p++){
            int i=edges[p];
            if(i==88){opt[p].push_back(N*4);continue;}
            for(int u=0;u<N;u++)if(u!=d)for(int x=0;x<4;x++)opt[p].push_back(4*u+x);
        }
    }
    inline int walk(Config& c,int& t) {
        // Memoize runs between editable actions. The step budget includes
        // any extra decrements on known-zero registers.
        Config mark=c;int s=1,count=0;
        while(c.live()&&t>0){
            int i=c.edge(),a=tab[i];
            if(a<0)return -1-a;
            if(idx[i]>=0){c.step(a);--t;}
            if(c.live()&&idx[c.edge()]<0){
                auto& h=mem[bucket(c)];
                if(h.stamp==epoch&&h.key==c){
                    t-=h.len;c=h.next;
                }else{
                    int len=0;h.key=c;h.stamp=epoch;
                    do{
                        c.step(tab[c.edge()]);++len;
                    }while(c.live()&&idx[c.edge()]<0&&len<=B);
                    h.len=len;h.next=c;t-=len;
                }
            }
            if(c==mark)return -2;
            if(++count==s)mark=c,count=0,s*=2;
        }
        return t<0||c.live()?-2:-1;
    }
    inline bool advance(Task z){
        ++probes;
        auto [q,may,pos,zero]=ins[z.pc];auto& c=z.c;
        while(true){
            int k=walk(c,z.t);
            if(k==-2)return false;
            if(k>=0){wait[k].push_back(z);return true;}
            if(c.q==N)return z.pc==halt;
            if(c.j!=-1 || !(c.v&1))return false;
            if(c.q==q)break;
            if(c.q<17||c.q>=24||(z.possible>>(c.q-17)&1))return false;
            c.q=26;c.j=0;
        }
        if(digit[z.pc])return digit[z.pc]==c.v;
        digit[z.pc]=c.v;trail.push_back(z.pc);
        if(q<17)more.push_back({{25,0,c.v},pos,may|(1<<(q-8)),B});
        else{
            const int bit=1<<(q-17);
            if(may&bit)more.push_back({{25,0,c.v},pos,may,B});
            more.push_back({{26,0,c.v},zero,may&~bit,B});
        }
        return true;
    }
    inline bool propagate(int k){
        more.clear();
        for(auto z:wait[k])if(!advance(z))return false;
        for(size_t i=0;i<more.size();i++)if(!advance(more[i]))return false;
        return true;
    }
    bool solve(unsigned active){
        int best=-1,score=-1;
        int old[K],start=trail.size();
        for(int p=0;p<m;p++){
            auto count=old[p]=wait[p].size();
            if((active>>p&1)&&count>0&&count>score)score=count,best=p;
        }
        if(best<0){
            if(int(trail.size())!=n-1)abort();
            found=true;return true;
        }
        // If several actions already have obligations, filter each of
        // their domains against that context before combining them.
        vector<int> keep[K];
        int vars=0;
        for(int i=0;i<m;i++)if((active>>i&1)&&old[i])vars++;
        if(vars>=2){
            int smallest=100000;
            for(int i=0;i<m;i++)if((active>>i&1)&&old[i]){
                for(int a:opt[i]){
                    ++trials;if(trials>limit){aborted=true;return false;}
                    val[i]=tab[edges[i]]=a;
                    if(propagate(i))keep[i].push_back(a);
                    while(int(trail.size())>start)digit[trail.back()]=0,trail.pop_back();
                    for(int r=0;r<m;r++)wait[r].resize(old[r]);
                }
                val[i]=-1;tab[edges[i]]=-1-i;
                if(keep[i].empty())return false;
                if(int(keep[i].size())<smallest)best=i,smallest=keep[i].size();
            }
            for(int i=0;i<m;i++)if(!keep[i].empty())swap(opt[i],keep[i]);
        }
        int p=best;
        for(int a:opt[p]){
            if(++trials>limit){aborted=true;return false;}
            val[p]=tab[edges[p]]=a;
            if(propagate(p)&&solve(active^(1u<<p)))return true;
            if(aborted)return false;
            while(int(trail.size())>start)digit[trail.back()]=0,trail.pop_back();
            for(int i=0;i<m;i++)wait[i].resize(old[i]);
        }
        if(vars>=2)for(int i=0;i<m;i++)if(!keep[i].empty())swap(opt[i],keep[i]);
        val[p]=-1;tab[edges[p]]=-1-p;return false;
    }
    bool run(){
        more.push_back({{127,39,start},entry,mask0,B});
        for(size_t i=0;i<more.size();i++)if(!advance(more[i]))return false;
        return solve((1u<<m)-1);
    }
    void report(){
        cout<<"Remove "<<del;
        for(int p=0;p<m;p++){
            int i=edges[p],a=val[p];
            cout<<" "<<i/2<<"."<<i%2<<"=";
            if(a==-1)cout<<"?";else cout<<(a&1)<<((a&2)?"R":"L")<<a/4;
        }
        cout<<endl;
    }
};
bool controller(int q){
    return q==1||(q>=27&&q<N&&q!=32&&q!=47&&q!=127);
}
#ifndef NO_MAIN
int main(int argc,char**argv){
    read();
    int lo=argc>1?atoi(argv[1]):0, hi=argc>2?atoi(argv[2]):N;
    long long bound=argc>3?atoll(argv[3]):1000000;
    copy(orig,orig+2*N,tab);
    {Solver p;p.setup(-1,{},1); if(!p.run())abort();cerr<<"reference passes "<<p.trail.size()<<" digits, "<<p.probes<<" phases\n";}
    int done=0,hit=0,cut=0;
    long long tests=0;
    for(int x=lo;x<=hi;x++)if(controller(x)){
        for(int y=x+1;y<N;y++)if(controller(y)){
            int a=x,b=y;if(y==44)swap(a,b);
            copy(orig,orig+2*N,tab);
            for(auto& v:tab)if(v/4==b)v+=4*(a-b);
            Solver p;p.setup(b,{a*2,a*2+1},bound);
            if(p.run()){p.report();++hit;}
            else if(p.aborted){cout<<"Unresolved "<<x<<" "<<y<<endl;++cut;}
            else ++done;
            tests+=p.trials;
        }
        cerr<<x<<" "<<done<<" "<<hit<<" "<<cut<<" "<<tests<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    cout<<done<<" excluded, "<<hit<<" candidates, "<<cut<<" unresolved, "<<tests<<" trials.\n";
}
#endif
