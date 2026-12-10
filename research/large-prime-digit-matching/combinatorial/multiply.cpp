// Independent sparse multiplicative-residue checker. Input is a TSV of (prime,size,mask,digits).
// No primitive roots, discrete logs, arrays of field size, or scaling-normalization of partial sets.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using V=std::uint32_t;
using B=std::uint64_t;
using R=std::array<V,8>;

struct H {
    size_t operator()(R const&a) const {
        B h=1469598103934665603ULL;
        for(V v:a)h=(h^v)*1099511628211ULL;
        return h;
    }
};

// Hash only the at most 64*7 options used at one node.
struct Table {
    std::array<V,1024> keys{}, ids{};
    std::array<B,1024> vals{};
    V epoch=0;
    void reset(){if(++epoch==0){ids.fill(0);epoch=1;}}
    B& operator[](V key) {
        V i=(key*2654435761u)>>22;
        while(ids[i]==epoch && keys[i]!=key)i=(i+1)&1023;
        if(ids[i]!=epoch){ids[i]=epoch;keys[i]=key;vals[i]=0;}
        return vals[i];
    }
};

struct Checker {
    V p,mask; int k;
    R digit{},inv{};
    std::unordered_set<R,H> visited;
    Table options;
    B nodes=0,blocked=0,tested=0;
    Checker(V prime,V m):p(prime),mask(m),k(std::popcount(m)){
        int i=0;
        for(V e=1;e<=10;e++)if(mask&(1u<<(e-1))){
            digit[i]=e;
            inv[i]=power(e,p-2);
            if(mul(digit[i],inv[i])!=1)throw std::runtime_error("inverse failure");
            ++i;
        }
    }
    V mul(V x,V y)const{return V(B(x)*y%p);}
    V power(V x,V a)const{V v=1;while(a){if(a&1)v=mul(v,x);x=mul(x,x);a>>=1;}return v;}

    void verify_multiset(R const&r,int h) {
        // All positive compositions k=n_1+...+n_h, by k-1 possible separators.
        for(unsigned cuts=0;cuts<(1u<<(k-1));++cuts){
            if(std::popcount(cuts)!=h-1)continue;
            ++tested;
            R row{},perm=digit;
            int ix=0;
            for(int i=0;i<k;++i){row[i]=r[ix]; if(cuts&(1u<<i))++ix;}
            bool good=false;
            do {
                R products{}; bool distinct=true;
                for(int i=0;i<k&&distinct;++i){
                    V w=mul(row[i],perm[i]);
                    for(int j=0;j<i;++j)if(products[j]==w){distinct=false;break;}
                    products[i]=w;
                }
                if(distinct){good=true;break;}
            }while(std::next_permutation(perm.begin(),perm.begin()+k));
            if(!good){
                std::cerr<<"unmatched p "<<p<<" mask "<<mask<<" rows";
                for(int i=0;i<k;++i)std::cerr<<" "<<row[i];
                std::cerr<<"\n";
                throw std::runtime_error("explicit unmatched input");
            }
        }
    }

    void append(R r,int h,V x){
        int j=h;
        while(j>0&&r[j-1]>x){r[j]=r[j-1];--j;}
        if(j>0&&r[j-1]==x)return;
        r[j]=x;visit(r,h+1);
    }
    void visit(R const&r,int h){
        if(!visited.insert(r).second)return;
        ++nodes;
        std::array<V,64> cells{},single{};
        int m=0;
        for(int i=0;i<h;++i)for(int j=0;j<k;++j)cells[m++]=mul(r[i],digit[j]);
        std::sort(cells.begin(),cells.begin()+m);
        int u=0, distinct=0;
        for(int i=0;i<m;){
            int j=i+1;
            while(j<m&&cells[j]==cells[i])++j;
            if(j==i+1)single[u++]=cells[i];
            ++distinct; i=j;
        }
        // The final product table has at most k*k entries and uses each value twice.
        if(2*distinct>k*k)return;
        if(u==0){
            ++blocked;
            verify_multiset(r,h);
            if(h<k){
                std::vector<V> adj;
                for(int i=0;i<m;++i)for(int j=0;j<k;++j)adj.push_back(mul(cells[i],inv[j]));
                std::sort(adj.begin(),adj.end());
                adj.erase(std::unique(adj.begin(),adj.end()),adj.end());
                for(V x:adj)append(r,h,x);
            }
            return;
        }
        int slots=k-h;
        if(u>k*slots)return;
        std::array<R,64> choices{};
        std::array<int,64> nc{};
        std::array<B,64> share{};
        options.reset();
        int vmax=0;
        for(int i=0;i<u;++i){
            for(int j=0;j<k;++j){
                V x=mul(single[i],inv[j]);
                if(std::binary_search(r.begin(),r.begin()+h,x))continue;
                choices[i][nc[i]++]=x;
                auto& c=options[x]; c|=B(1)<<i;
                vmax=std::max(vmax,std::popcount(c));
            }
        }
        if(u>slots*vmax)return;
        for(int i=0;i<u;++i)for(int j=0;j<nc[i];++j)share[i]|=options[choices[i][j]];
        B remaining=u==64?~B(0):(B(1)<<u)-1;
        int pivot=0,needed=0;
        while(remaining){
            int index=0,smallest=65;
            for(B bits=remaining;bits;bits&=bits-1){
                int i=std::countr_zero(bits);
                int score=std::popcount(remaining&share[i]);
                if(score<smallest){smallest=score;index=i;}
            }
            if(needed==0)pivot=index;
            if(++needed>slots)return;
            if(!(share[index]&(B(1)<<index)))throw std::runtime_error("empty option set");
            remaining&=~share[index];
        }
        // choices is local; recursive calls may therefore reuse the temporary hash table.
        for(int i=0;i<nc[pivot];++i)append(r,h,choices[pivot][i]);
    }
    void run(){R root{};root[0]=1;visit(root,1);}
};

V integer(const std::string &x){
    V n=0;
    auto [end,err]=std::from_chars(x.data(),x.data()+x.size(),n);
    if(err!=std::errc{}||end!=x.data()+x.size())throw std::runtime_error("invalid TSV integer");
    return n;
}
std::vector<std::string> split(const std::string&x,char sep){
    std::vector<std::string> fields; size_t start=0;
    for(;;){auto next=x.find(sep,start);fields.push_back(x.substr(start,next-start));if(next==std::string::npos)return fields;start=next+1;}
}
bool prime(V p){for(V d=2;B(d)*d<=p;++d)if(p%d==0)return false;return p>=2;}
int main(int argc,char**argv){
  try{
    if(argc!=2)throw std::runtime_error("expected one input TSV");
    std::ifstream f(argv[1]);if(!f)throw std::runtime_error("cannot open input");
    std::string line; if(!std::getline(f,line))throw std::runtime_error("empty input");
    if(!line.empty()&&line.back()=='\r')line.pop_back();
    bool hasDigits=line=="p\tsize\tmask\tdigits" || line=="p\tk\tmask\tdigits";
    if(!hasDigits&&line!="p\tsize\tmask"&&line!="p\tk\tmask")throw std::runtime_error("unexpected TSV header");
    std::set<std::pair<V,V>> pairs;std::set<V> primes;
    std::cout<<"p\tk\tmask\tnodes\tblocked\tprofiles\n";
    while(std::getline(f,line)){
        if(!line.empty()&&line.back()=='\r')line.pop_back();
        auto a=split(line,'\t');
        if(a.size()!=(hasDigits?4u:3u))throw std::runtime_error("malformed TSV row");
        V p=integer(a[0]),k=integer(a[1]),mask=integer(a[2]);
        if(p<23||k==0||k>8||mask>=1024||k!=V(std::popcount(mask)))throw std::runtime_error("invalid row range");
        if(primes.insert(p).second&&!prime(p))throw std::runtime_error("nonprime");
        if(!pairs.emplace(p,mask).second)throw std::runtime_error("duplicate row");
        if(hasDigits){
            std::vector<V> given;for(auto& e:split(a[3],','))given.push_back(integer(e));
            std::vector<V> wanted;for(V e=1;e<=10;++e)if(mask&(1u<<(e-1)))wanted.push_back(e);
            if(given!=wanted)throw std::runtime_error("digit mask mismatch");
        }
        Checker s(p,mask);s.run();
        std::cout<<p<<'\t'<<k<<'\t'<<mask<<'\t'<<s.nodes<<'\t'<<s.blocked<<'\t'<<s.tested<<'\n';
        if(pairs.size()%256==0)std::cout.flush();
    }
    if(f.bad()||pairs.empty())throw std::runtime_error("no data or read failure");
    std::cerr<<"checked all "<<pairs.size()<<" rows, "<<primes.size()<<" primes\n";
  }catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}
}
