#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

using U64 = std::uint64_t;
using Set = std::array<std::uint16_t,8>;
const unsigned nil = 65535;
struct SetHash {
    size_t operator()(const Set &s) const {
        U64 x=0xcbf29ce484222325ULL;
        for (auto a:s) { x ^= a; x *= 0x100000001b3ULL; }
        return x ^ (x>>32);
    }
};

struct Search {
    int p, n, k, digitsMask;
    std::vector<int> s;
    std::vector<int> freq;
    std::vector<U64> covers;
    std::unordered_set<Set,SetHash> seen;
    U64 nodes=0, blocked=0, profiles=0;
    bool allGood=true;

    int add(int x,int y) const {int z=x+y;return z>=n?z-n:z;}
    int sub(int x,int y) const {int z=x-y;return z<0?z+n:z;}

    Search(int prime,int mask):p(prime),n(p-1),k(std::popcount((unsigned)mask)),digitsMask(mask),freq(n),covers(n) {
        for (int g=2;g<p;++g) {
            std::vector<int> log(p,-1);
            int x=1,i=0;
            while(log[x]<0){log[x]=i++;x=int((std::int64_t)x*g%p);}
            if (i<n) continue;
            for(int d=1;d<=10;++d)if(mask&(1<<(d-1)))s.push_back(log[d]);
            break;
        }
        if((int)s.size()!=k)throw std::runtime_error("bad field");
    }

    Set canonical(Set a,int h) const {
        std::sort(a.begin(),a.begin()+h);
        Set best;best.fill(nil);
        for(int j=0;j<h;++j) {
            Set norm;norm.fill(nil);
            for(int i=0;i<h;++i)norm[i]=sub(a[(i+j)%h],a[j]);
            best=std::min(best,norm);
        }
        return best;
    }

    bool match(const Set& rows,int j,int unused,std::array<int,8>& products) const {
        if(j==k)return true;
        for(int bits=unused;bits;bits&=bits-1){
            int d=std::countr_zero((unsigned)bits), v=add(rows[j],s[d]);
            if(std::find(products.begin(),products.begin()+j,v)!=products.begin()+j)continue;
            products[j]=v;
            if(match(rows,j+1,unused^(1<<d),products))return true;
        }
        return false;
    }

    void multiplicities(const Set& r,int h,int source,int j,Set& rows) {
        if(!allGood)return;
        if(source==h){
            if(j!=k)return;
            ++profiles;
            std::array<int,8> products{};
            if(!match(rows,0,(1<<k)-1,products)){
                allGood=false;
                std::cerr<<"unmatched p="<<p<<" digitsMask="<<digitsMask<<" logs";
                for(int i=0;i<k;++i)std::cerr<<" "<<rows[i];
                std::cerr<<"\n";
            }
            return;
        }
        for(int m=1;j+m+(h-source-1)<=k;++m){
            rows[j+m-1]=r[source];
            multiplicities(r,h,source+1,j+m,rows);
        }
    }

    void visit(Set r,int h) {
        if(!allGood)return;
        r=canonical(r,h);
        if(!seen.insert(r).second)return;
        ++nodes;
        std::array<int,64> touched{},single{};
        int nt=0,ns=0;
        for(int i=0;i<h;++i)for(int a:s){
            int y=add(r[i],a);
            if(freq[y]++==0)touched[nt++]=y;
        }
        for(int i=0;i<nt;++i){
            int y=touched[i];
            if(freq[y]==1)single[ns++]=y;
            freq[y]=0;
        }
        if(nt>k*k/2)return;
        if(ns==0){
            ++blocked;
            Set rows;rows.fill(nil);multiplicities(r,h,0,0,rows);
            if(h==k)return;
            // A larger connected support can contain this blocked proper subset.
            std::vector<int> neighbors;
            for(int i=0;i<nt;++i)for(int a:s){
                int x=sub(touched[i],a);
                if(!std::binary_search(r.begin(),r.begin()+h,x))neighbors.push_back(x);
            }
            std::sort(neighbors.begin(),neighbors.end());
            neighbors.erase(std::unique(neighbors.begin(),neighbors.end()),neighbors.end());
            for(int x:neighbors){r[h]=x;visit(r,h+1);}
            return;
        }
        int budget=k-h;
        if(!budget||ns>budget*k)return;
        std::array<std::array<int,8>,64> opts{};
        std::array<int,64> sizes{};
        int maxCover=0;
        for(int i=0;i<ns;++i){
            for(int a:s){
                int x=sub(single[i],a);
                if(std::binary_search(r.begin(),r.begin()+h,x))continue;
                opts[i][sizes[i]++]=x;
                covers[x]|=U64(1)<<i;
            }
        }
        std::array<U64,64> linked{};
        int pivot=0;
        for(int i=0;i<ns;++i){
            for(int j=0;j<sizes[i];++j) {
                U64 c=covers[opts[i][j]];
                maxCover=std::max(maxCover,std::popcount(c));linked[i]|=c;
            }
            if(std::popcount(linked[i])<std::popcount(linked[pivot]))pivot=i;
        }
        for(int i=0;i<ns;++i)for(int j=0;j<sizes[i];++j)covers[opts[i][j]]=0;
        if(ns>budget*maxCover)return;
        // Pairwise disjoint candidate sets require that many different rows.
        U64 left=ns==64?~U64(0):(U64(1)<<ns)-1;
        for(int used=0;left;++used){
            if(used==budget)return;
            int pick=std::countr_zero(left),cost=65;
            for(U64 rem=left;rem;rem&=rem-1){
                int i=std::countr_zero(rem),c=std::popcount(linked[i]&left);
                if(c<cost){cost=c;pick=i;}
            }
            left&=~linked[pick];
        }
        for(int j=0;j<sizes[pivot];++j){r[h]=opts[pivot][j];visit(r,h+1);}
    }
    void run(){Set r;r.fill(nil);r[0]=0;visit(r,1);}
};

int main(int argc,char** argv){
    if(argc<2)return 2;
    std::ifstream in(argv[1]);
    std::string line;
    std::getline(in,line);
    int limit=argc>2?std::stoi(argv[2]):1000000;
    int lo=argc>3?std::stoi(argv[3]):0;
    int hi=argc>4?std::stoi(argv[4]):99999999;
    std::cout<<"p\tk\tmask\tnodes\tblocked\tprofiles\n";
    int done=0;
    while(std::getline(in,line)){
        std::istringstream ss(line);
        int p,k,mask;
        if(!(ss>>p>>k>>mask)||p<lo||p>hi)continue;
        Search search(p,mask);
        if(search.k!=k)return 3;
        search.run();
        if(!search.allGood)return 1;
        std::cout<<p<<"\t"<<k<<"\t"<<mask<<"\t"<<search.nodes<<"\t"<<search.blocked<<"\t"<<search.profiles<<"\n";
        if(++done%64==0)std::cout.flush();
        if(done>=limit)break;
    }
    return 0;
}
