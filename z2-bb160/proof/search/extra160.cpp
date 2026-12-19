#define NO_MAIN
#include "physical160.cpp"
bool allController(int q){return controller(q)||q==0||q==127;}
struct Sweep{
    long long trials=0,limit=1000000;
    int impossible=0,opened=0,hits=0;
    void test(int d, vector<int> v, int extra, bool merge=false){
        Solver p;p.setup(d,v,limit);
        if(p.run()){p.report();++hits;}
        else if(p.aborted){cout<<"Unresolved "<<d<<" "<<extra<<endl;++opened;}
        else ++impossible;
        trials+=p.trials;
    }
    void show(int x){
        cerr<<x<<" "<<impossible<<" "<<hits<<" "<<opened<<" "<<trials<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    void report(){
        cout<<impossible<<" excluded, "<<hits<<" candidates, "<<opened<<" unresolved, "<<trials<<" trials."<<endl;
    }
};
int main(int argc,char**argv){
    read();Sweep s;
    string mode=argc>1?argv[1]:"incoming";
    int degree=argc>2?atoi(argv[2]):1;
    s.limit=argc>3?atoll(argv[3]):1000000;
    int low=argc>4?atoi(argv[4]):0,high=argc>5?atoi(argv[5]):160;
    if(mode=="prefix"){
        // Additional merges that keep the initial label or the boot checkpoint.
        for(int x:{0,127})for(int y=1;y<N;y++)if(controller(y)&&y!=44){
            copy(orig,orig+2*N,tab);
            for(auto& v:tab)if(v/4==y)v+=4*(x-y);
            s.test(y,{2*x,2*x+1},x,true);
        }
    } else if(mode=="engine"){
        // Direct all edges to an existing fixed register-engine label.
        for(int x=0;x<N;x++)if(!allController(x))for(int y=1;y<N;y++)if(controller(y)&&y!=44){
            copy(orig,orig+2*N,tab);
            for(auto& v:tab)if(v/4==y)v+=4*(x-y);
            s.test(y,{},x,true);
        }
    } else for(int d=low;d<=high;d++)if(controller(d)&&d!=44){
        vector<int> a;
        for(int i=0;i<2*N;i++)if(i/2!=d&&orig[i]/4==d)a.push_back(i);
        if(int(a.size())!=degree)continue;
        if(mode=="incoming"){
            for(int e=0;e<2*N;e++){
                if(!allController(e/2)||e/2==d||orig[e]/4==d||orig[e]/4==N)continue;
                copy(orig,orig+2*N,tab);
                a.push_back(e);
                s.test(d,a,e);
                a.pop_back();
            }
        } else if(mode=="delete"){
            copy(orig,orig+2*N,tab);
            s.test(d,a,-1);
        }
        s.show(d);
    }
    s.report();
}
