// Remove one state, rewriting all incoming actions with one optional further edit.
// As in merge_scan each changed suffix gets up to 480 transitions.
#include <algorithm>
#include <array>
#include <string_view>
#include <fstream>
#include <string>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=165, limit=480, windows=4048;
struct Act{int write, direction, target;};
struct Config {
    int state,head; uint64_t tape;
    bool operator==(const Config&) const = default;
    int edge() const {return 2*state+int(tape>>head&1);}
    bool running() const {return state<N && head>=0 && head<50;}
    void step(Act a){
        tape=(tape&~(1ull<<head)) | (uint64_t(a.write)<<head);
        head+=a.direction; state=a.target;
    }
};
struct Test{Config c,goal;int remaining;};
array<Act,2*N> original,table;
vector<Test> scans;
vector<int> edits;
long long trials;
int removed;
bool cutoff,refine;
// Prune each domain using only scans whose first edited instruction is k.
// A visit to a different unspecified action defers the test.
bool retry[N][2*N];
vector<Act> domain[2*N];
bool valid(const vector<Test>& group){
  for(auto t:group) {
    auto& c=t.c;
    while(c.running() && t.remaining>0) {
      auto a=table[c.edge()];
      if(a.target<0)break;
      c.step(a);--t.remaining;
    }
    if((!c.running()||!t.remaining)&&!(c==t.goal))return false;
  }
  return true;
}
bool initDomains(const vector<Test>& cases){
   vector<Test> group[2*N];
   for(auto t:cases)group[t.c.edge()].push_back(t);
   for(int k:edits){
      domain[k].clear();
      for(int u=0;u<N;++u)if(u!=removed)for(int w:{0,1})for(int d:{-1,1}){
        table[k]={w,d,u};
        if(valid(group[k]))domain[k].push_back(table[k]);
      }
      table[k]={0,0,-1};
      if(domain[k].empty())return false;
   }
   return true;
}



bool solve(const vector<Test>& tests){
    // Execute only instructions already fixed. Each deferred scan is waiting
    // at the next unspecified instruction, with its own remaining budget.
    vector<Test> waiting;
    int count[2*N]={};
    int k=-1;
    for(auto t:tests){
        auto& c=t.c;
        while(c.running() && t.remaining>0){
            int i=c.edge();
            Act a=table[i];
            if(a.target<0){
                waiting.push_back(t);
                ++count[i];
                if(k<0 || (!refine && count[i]>count[k]) ||
                    (refine && (domain[i].size()<domain[k].size() ||
                    (domain[i].size()==domain[k].size()&&count[i]>count[k]))))k=i;
                break;
            }
            c.step(a);--t.remaining;
        }
        if((!c.running()||!t.remaining)&&!(c==t.goal))return false;
    }
    if(k<0){
        cout<<"Remove "<<removed;
        for(int i:edits){
            auto a=table[i];
            cout<<" "<<(i/2)<<"."<<i%2<<"=";
            if(a.target<0)cout<<"?";else cout<<a.write<<(a.direction==1?"R":"L")<<a.target;
        }
        cout<<endl;return true;
    }
    partition(waiting.begin(),waiting.end(),[k](auto& t){return t.c.edge()==k;});
    auto attempt=[&](Act a){
        if(++trials>(refine?90000:80000)){cutoff=true;return false;}
        table[k]=a;
        return solve(waiting);
    };
    if(refine){
        for(auto a:domain[k]){
            if(attempt(a))return true;
            if(cutoff)return false;
        }
    }else{
        for(int u=0;u<N;++u)if(u!=removed)for(int w:{0,1})for(int d:{-1,1}){
            if(attempt({w,d,u}))return true;
            if(cutoff)return false;
        }
    }
    table[k]={0,0,-1};return false;
}
struct Cache{Config c;int at=0;};
Cache initial[2*N][windows];
int main(int argc, char** argv){
    refine=argc==3 && string_view(argv[1])=="--refine";
    bool extra_mode=refine || (argc==2 && string_view(argv[1])=="--extra");
    if(refine){
        ifstream previous(argv[2]);
        if(!previous)return 2;
        string tag;
        int x,y;
        while(previous>>tag && tag=="Unresolved"){
            if(!(previous>>x>>y) || x<0 || x>=N || y<0 || y>=2*N)return 2;
            retry[x][y]=true;
        }
    }
    if(argc!=1&&!extra_mode)return 2;
    for(int i=0;i<N*2;i++){
        int q,b,w,u;char d;
        if(!(cin>>q>>b>>w>>d>>u)||q!=i/2||b!=i%2||w<0||w>1||
           (d!='L'&&d!='R')||u<0||u>N)return 2;
        original[i]={w,d=='L'?-1:1,u};
    }
    Config c,g;
    while(cin>>c.state>>c.head>>c.tape>>g.state>>g.head>>g.tape) {
        if(scans.size()>=windows || c.state<0 || !c.running())return 2;
        scans.push_back({c,g,limit});
        int steps=0;
        while(c.running()&&steps++<limit){
            Cache& r=initial[c.edge()][scans.size()-1];
            if(!r.at)r={c,steps};
            c.step(original[c.edge()]);
        }
        if(c.running()||!(c==g))return 2;
    }
    if(scans.size()!=windows)return 2;
    int found=0,aborted=0,done=0;
    long long total=0;
    for(int x=1;x<N;x++){
        if((x>1&&x<27)||x==32||x==44||x==47||x==127)continue;
        for(int extra=extra_mode?0:-1;extra<(extra_mode?2*N:0);++extra){
            if(extra_mode){
                if(refine&&!retry[x][extra])continue;
                int src=extra/2;
                if(src==x||original[extra].target==x||original[extra].target==N)continue;
                if(src<27&&src!=1)continue;
                if(src==32||src==47||src==127)continue;
            }
            removed=x;table=original;edits.clear();cutoff=false;trials=0;
            for(int i=0;i<N*2;i++)if(i/2!=x&&original[i].target==x){
                edits.push_back(i);table[i].target=-1;
            }
            if(extra_mode){edits.push_back(extra);table[extra].target=-1;}
            // Prefixes are unchanged up to the first edited instruction.
            vector<Test> cases;
            for(int i=0;i<windows;++i){
                Cache first;
                for(int j:edits){
                    const auto& visit=initial[j][i];
                    if(visit.at&&(!first.at||visit.at<first.at))first=visit;
                }
                if(first.at)cases.push_back({first.c,scans[i].goal,limit});
            }
            if((!refine||initDomains(cases))&&solve(cases))++found;
            else if(cutoff){++aborted;cout<<"Unresolved "<<x<<" "<<extra<<endl;}
            else ++done;
            total+=trials;
        }
    }
    cout<<scans.size()<<" windows, "<<done<<" excluded, "<<found<<" candidates, "
        <<aborted<<" unresolved, "<<total<<" actions tested.\n";
}
