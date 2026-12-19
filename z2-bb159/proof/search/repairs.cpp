// Two local searches starting at the comparison trial, with 127.0 restored.
#define NO_MAIN
#include "physical158.cpp"
int main(int argc,char** argv){
    if(argc!=4)return 1;
    read();
    if(orig[254]!=4*69+1||orig[241]!=4*133+1||orig[80]!=4*120)abort();
    orig[254]=4*120+1;
    copy(orig,orig+2*N,tab);
    long long trials=0;
    int hit=0,open=0,total=0;
    auto test=[&](int x,int y,bool relay){
        if(x==y||x==241||y==241||x==254||y==254||x==88||y==88)return;
        vector<int> todo={x,y};
        if(relay)todo.insert(todo.begin(),241);
        Solver s;
        s.setup(-1,todo,relay?480000:410000);
        if(relay)s.opt[0]={4*(x/2)+3};
        if(s.run()){s.report();hit++;}
        else if(s.aborted){open++;cout<<"Unresolved "<<x<<" "<<y<<endl;}
        trials+=s.trials;
        for(int i:todo)tab[i]=orig[i];
        total++;
    };
    int lo=atoi(argv[2]),hi=atoi(argv[3]);
    if(string(argv[1])=="relay"){
        for(int u=lo;u<=hi;u++)if(controller(u)||u==127)
            for(int i=2;i<2*N;i++)if(controller(i/2))
                for(int b:{0,1})test(2*u+b,i,true);
    }else{
        set<int> seen;
        for(int i:{247,246,244,245,242,243,110,111,185,116,117,68,69,249,257,
                   139,129,121,67,267,255,131,130,91,62,63,56,57,58,59,60,61,54,55}){
            seen.insert(i);
            if(i/2<lo||i/2>hi)continue;
            for(int j=2;j<2*N;j++)if(controller(j/2)&&!seen.count(j))test(i,j,false);
        }
    }
    cout<<total<<" "<<hit<<" "<<open<<" "<<trials<<endl;
}
