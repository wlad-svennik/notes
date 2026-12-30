// Enumerate a six-state scanner (state 0 runs right on ones).
// Bound the number of changing rows in each direction. Require full restoration.
#include <algorithm>
#include <array>
#include <atomic>
#include <thread>
#include <mutex>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int N=6,Width=64,Exit=N,Start=5,Goal=44;
struct Action{int next=-1,move=0,flip=0;};
thread_local Action a[2*N];
vector<U> words;
thread_local uint64_t nodes=0,solved=0;
thread_local int deepest=0;
int limit=160;
// Split the same enumeration at depth four. A job owns the partial table.
struct Job {array<Action,2*N> table; int used,i,q,h; U w; int k,up,down;};
vector<Job> jobs;
atomic<unsigned> cursor{0};
mutex output;
thread_local bool distributing=false;

bool solve(int used,int i,int q,int h,U w,int k,int up,int down,int free,bool canExit){
    if(distributing && free==8){
        Job t{{},used,i,q,h,w,k,up,down};copy(a,a+12,t.table.begin());
        jobs.push_back(t);return false;
    }
    U w0=w;int q0=q,h0=h,r=0,period=2;

    ++nodes;
    while(true){
        if(q==Exit){
            if(h!=Goal||w!=words[i])return false;
            ++i; deepest=max(i,deepest);
            if(i==(int)words.size()){
                lock_guard<mutex> lock(output); for(auto e:a)cout<<e.next<<" "<<e.move<<" "<<e.flip<<" ";
                cout<<endl;++solved;return true;
            }
            w=words[i];h=Start;q=0;k=0; w0=w;q0=q;h0=h;r=0;period=2;
        }
        if(h<0||h>=Width||k+abs(h-Goal)>limit||k>=limit)return false;
        U bit=U(1)<<h;int b=(w>>h)&1;
        Action &edge=a[2*q+b];
        if(edge.next<0){
            // With no exit yet, the last unassigned action must lead to it.
            for(int z=(free==1&&!canExit ? Exit : 0);z<=used;z++)for(int d:{1,-1}){
                if(z==Exit&&h+d!=Goal)continue;
                for(int f=0; f<=min(b?down:up,1);f++){
                    if(d==1&&q==z&&!f&&b==0&&a[q*2+1].move==d&&a[q*2+1].next==q)continue;
                    if(d==1&&q==z&&!f&&b==1&&a[q*2].move==d&&a[q*2].next==q)continue;
                    edge={z,d,f};
                    if(solve(used+(z==used&&used<N),i,z,h+d,w^(bit*f),k+1,up-f*(1-b),down-f*b,free-1,canExit||z==Exit))return true;
                }
            }
            if(used<N&&(h==Goal-1||h==Goal+1)){
                for(int f=0; f<=min(b?down:up,1);f++){
                    edge={Exit,Goal-h,f};
                    if(solve(used,i,Exit,Goal,w^(bit*f),k+1,up-f*(1-b),down-f*b,free-1,true))return true;
                }
            }
            edge={};return false;
        }
        w^=bit*edge.flip;h+=edge.move;q=edge.next;++k;
        // Compare only against a previously visited full configuration.
        if(q==q0 && h==h0 && w==w0)return false;
        if(++r==period){q0=q;h0=h;w0=w;period*=2;r=0;}
    }
}
int main(int argc,char**argv){
    assert(argc==5);
    int up=atoi(argv[1]),down=atoi(argv[2]);limit=atoi(argv[3]);
    U x;
    while(cin>>x)words.push_back((x << Start) | 31 | (U(1)<<(52+Start)));
    assert(!words.empty());
    a[1]={0,1,0};
    distributing=true;
    bool found=solve(1,0,0,Start,words[0],0,up,down,11,false);
    distributing=false;
    vector<thread> threads;
    atomic<uint64_t> total{nodes};
    atomic<int> best{deepest};
    atomic<bool> any{found};
    int parallelism=atoi(argv[4]);assert(parallelism>0);
    for(int j=0;j<parallelism;j++)threads.emplace_back([&]{
        for(unsigned t=cursor++;t<jobs.size()&&!any;t=cursor++){
            auto &y=jobs[t];
            copy(y.table.begin(),y.table.end(),a);
            bool hasExit=any_of(a,a+12,[](Action v){return v.next==Exit;});
            if(solve(y.used,y.i,y.q,y.h,y.w,y.k,y.up,y.down,8,hasExit)){
                any=true;break;
            }
        }
        lock_guard<mutex> lock(output);
        total+=nodes;best=max(best.load(),deepest);
    });
    for(auto &t:threads)t.join();
    found=any;solved=found;nodes=total;deepest=best;

    cout<<words.size()<<" windows, "<<nodes<<" search nodes, "<<solved<<" solutions found, maximum prefix "<<deepest<<endl;
    return found ? 1 : 0;
}
