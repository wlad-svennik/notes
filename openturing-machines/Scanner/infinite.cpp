// Search all deterministic read-only scanners on the given binary windows.
// Each branch moves one square, then the scanner either continues or exits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Wide=__uint128_t;
constexpr int N=6,Width=70,Exit=N,Start=11,Goal=50;
struct Action{int next=-1,move=0;};
Action a[2*N];
vector<Wide> words;
using Trail=array<Wide,N>;
uint64_t nodes=0,solved=0;
int deepest=0;
bool solve(int used,int i,int q,int h,Trail trail){
    ++nodes;
    while(true){
        if(q==Exit){
            if(h!=Goal)return false;
            ++i; deepest=max(i,deepest);
            if(i==(int)words.size()){
                for(auto e:a)cout<<e.next<<" "<<e.move<<" ";
                cout<<endl;++solved;return true;
            }
            trail={};h=Start;q=0;
        }
        if(h<0||h>=Width)return false;
        Wide bit=Wide(1)<<h;
        if(trail[q]&bit)return false;
        trail[q]|=bit;
        Action &edge=a[2*q+((words[i]>>h)&1)];
        if(edge.next<0){
            // Names are assigned when a new working state is first visited.
            // All existing states, one fresh state if available, and Exit.
            for(int z=0;z<=used;z++)for(int d:{1,-1}){
                if(z==Exit&&h+d!=Goal)continue;
                edge={z,d};
                if(solve(used+(z==used&&used<N),i,z,h+d,trail))return true;
            }
            if(used<N&&(h==Goal-1||h==Goal+1)){
                edge={Exit,Goal-h};
                if(solve(used,i,Exit,Goal,trail))return true;
            }
            edge={};return false;
        }
        h+=edge.move;q=edge.next;
    }
}
int main(){
    uint64_t x;
    while(cin>>x)words.push_back((Wide(x) << Start) | (Wide(31)<<(Start-5)) | (Wide(1)<<(52+Start)));
    assert(!words.empty());
    bool found=solve(1,0,0,Start,{});
    cout<<words.size()<<" windows, "<<nodes<<" search nodes, "<<solved<<" solutions found, maximum prefix "<<deepest<<endl;
    return found ? 1 : 0;
}
