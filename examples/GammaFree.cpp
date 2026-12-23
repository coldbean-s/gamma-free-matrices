// 精确版 g++ -O3 -std=c++17 GammaFree.cpp -lgmpxx -lgmp -o gf
// 取模版 g++ -O3 -std=c++17 -DMOD998 GammaFree.cpp -o gf
// GNU C++17 + GMP。输入 m n，输出弱 Γ-free 矩阵数。
// 禁止有序子矩阵 [1 1; 1 0]，行列可不连续，允许全 1 的二阶子矩阵。
// 默认把短边作行，精确整数。-DMOD998 改为模 998244353。
// -DCOEFFICIENTS 不转置，先逐行输出 k 和 p_m^{(k)}(0)，再单行输出总数。
// 按行枚举无标号森林，行数上限 15。建议先尝试 12 以内。
// 列自动机见 Daniel Weber 在 MathOverflow 468136 的回答。这里按终态逆推。
#include <bits/stdc++.h>
#ifndef MOD998
#include <gmpxx.h>
#endif
using namespace std;
using U=uint64_t;
constexpr int M=15;
#ifdef MOD998
struct Num {
    static constexpr uint64_t P=998244353;
    uint64_t x;
    Num(uint64_t v=0):x(v%P){}
    Num operator+(Num y)const{return Num(x+y.x);}
    Num operator-(Num y)const{return Num(x+P-y.x);}
    Num operator*(Num y)const{return Num(x*y.x);}
    Num& operator+=(Num y){return *this=*this+y;}
    Num& operator*=(Num y){return *this=*this*y;}
    bool operator!=(int y)const{return x!=uint64_t(y);}
    friend ostream& operator<<(ostream& o,Num a){return o<<a.x;}
};
#else
using Num=mpz_class;
#endif

// 0 为虚根。括号串中 1 为左括号。孩子按子树编码递增排序。
// 同时返回标记点的新先序编号。相同子树任意排序即可。
struct Forest {
    int p[M+1]{},dep[M+1]{};
    Forest(U code,int s){
        int id=0,v=0;
        for(int i=2*s-1;i>=0;--i){
            if(code>>i&1){
                p[++id]=v;
                dep[id]=dep[v]+1;
                v=id;
            }else v=p[v];
        }
        assert(v==0 && id==s);
    }
    pair<U,int> canonical(int s,int mark=0)const{
        int head[M+1]{},nxt[M+1]{},len[M+1]{},pos[M+1]{};
        U code[M+1]{};
        for(int v=s;v>=0;--v){
            U cur=v?1:0;
            int bits=v?1:0,at=(v && v==mark)?1:0;
            for(int u=head[v];u;u=nxt[u]){
                if(pos[u])at=(bits+1)/2+pos[u];
                cur=(cur<<len[u])|code[u];
                bits+=len[u];
            }
            if(v==0)return {cur,at};
            code[v]=cur<<1;len[v]=bits+1;pos[v]=at;
            int *link=&head[p[v]];
            while(*link && code[*link]<code[v])link=&nxt[*link];
            nxt[v]=*link;*link=v;
        }
        abort();
    }
};

struct Solver {
    int m,F;
    vector<U> keys;
    vector<Num> weight;
    vector<int> heightSum;
    // id=f*m+v-1 代表森林 f 标记 v。按标记深度递增扫描。
    vector<vector<int>> order;
    vector<int> beg,edge;
    void generate(){
        // 按行号从大到小添加叶子，每次挂在任一已有点或虚根。
        // weight 是每个无标号形状对应的合法标号状态数。
        map<U,Num> cur{{0,1}};
        for(int s=1;s<=m;s++){
            map<U,Num> next;
            for(const auto &kv:cur){
                Forest t(kv.first,s-1);
                for(int a=0;a<s;a++){
                    t.p[s]=a;
                    next[t.canonical(s).first]+=kv.second;
                }
            }
            cur.swap(next);
        }
        for(const auto &kv:cur){keys.push_back(kv.first);weight.push_back(kv.second);}
        F=(int)keys.size();
    }
    void prepare(){
        order.resize(m+1);heightSum.resize(F);
        beg.reserve(F*m+1);
        for(int f=0;f<F;f++){
            Forest t(keys[f],m);
            for(int v=1;v<=m;v++){
                int id=f*m+v-1,a=t.p[v];
                order[t.dep[v]].push_back(id);
                heightSum[f]+=t.dep[v]-1;
                beg.push_back((int)edge.size());
                // 旧父亲为 a 时原树不变。其他选择是 a 的严格祖先，含虚根。
                if(a){
                    edge.push_back(f*m+a-1);
                    for(int b=t.p[a];;b=t.p[b]){
                        t.p[v]=b;
                        auto [key,mark]=t.canonical(m,a);
                        auto it=lower_bound(keys.begin(),keys.end(),key);
                        assert(it!=keys.end() && *it==key && mark>0);
                        edge.push_back(int(it-keys.begin())*m+mark-1);
                        if(b==0)break;
                    }
                    t.p[v]=a;
                }
            }
        }
        beg.push_back((int)edge.size());
    }
    vector<Num> coefficients(int m_,int limit){
        m=m_;
        generate();prepare();
        vector<Num> x(F),r(F*m),ans{1};
        U star=0;
        for(int i=0;i<m;i++)star=(star<<2)|2;
        x[lower_bound(keys.begin(),keys.end(),star)-keys.begin()]=1;
        for(int k=1;k<=min(m*(m-1)/2,limit);k++){
            // r(F,v) 枚举逆转整条路径，包括一条完全不动的选择。
            for(int d=1;d<=m;d++)for(int id:order[d]){
                int f=id/m;
                if(heightSum[f]<k-1){r[id]=0;continue;}
                if(d==1){r[id]=x[f];continue;}
                Num z=0;
                for(int j=beg[id];j<beg[id+1];j++)z+=r[edge[j]];
                r[id]=move(z);
            }
            Num total=0;
            for(int f=0;f<F;f++){
                if(heightSum[f]<k){x[f]=0;continue;}
                Num z=0;
                for(int v=0;v<m;v++)z+=r[f*m+v];
                // 去掉每条非空祖先路径的自环，空列也不计入。
                x[f]=z-x[f]*Num(m);
                if(x[f]!=0)total+=weight[f]*x[f];
            }
            ans.push_back(total);
        }
        return ans;
    }
};
Num powerNum(Num a,long long b){
    Num r=1;
    for(;b;b>>=1,a*=a)if(b&1)r*=a;
    return r;
}
Num evaluate(const vector<Num>& q,int m,long long n){
    int h=(int)min<long long>(n,q.size()-1);
    Num ret=1,c=1;
    for(int k=1;k<=h;k++){
        // Avoid truncation on platforms with 32-bit unsigned long.
#ifdef MOD998
        c*=Num(static_cast<uint64_t>(n-k+1));
        c*=powerNum(Num(k),Num::P-2);
#else
        c*=Num(to_string(n-k+1),10);
        c/=k;
#endif
        ret=ret*Num(m+1)+c*q[k];
    }
    return ret*powerNum(Num(m+1),n-h);
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    long long a,b;
    if(!(cin>>a>>b)||a<0||b<0)return 1;
#ifndef COEFFICIENTS
    if(a>b)swap(a,b);
#endif
    if(a>M){cerr<<"row limit exceeded\n";return 1;}
    Solver sol;
    int lim=M*M;
#ifndef COEFFICIENTS
    lim=(int)min<long long>(lim,b);
#endif
    auto q=sol.coefficients((int)a,lim);
#ifdef COEFFICIENTS
    for(int k=0;k<(int)q.size();k++)cout<<k<<" "<<q[k]<<"\n";
#endif
    cout<<evaluate(q,(int)a,b)<<"\n";
}
