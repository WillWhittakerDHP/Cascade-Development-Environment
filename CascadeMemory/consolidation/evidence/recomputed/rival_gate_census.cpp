// Independent port of the counts of Cascade.Form.Splits.CrossedCuts.Census (census, squarePairs) and
// MixedRadixCensus.maximal, with random rivals at n = 5, 6. AND along P, OR along Q; a rival is (Y, N) with N off the
// AND hull of Y, Y off the OR hull of N, and a verdict-changing flip in every bit.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u; typedef vector<int> V;
struct Cut{int M; V a,b; vector<u> ca,cb;
 Cut(){} Cut(V A,V B):M(A.size()),a(A),b(B){int x=*max_element(a.begin(),a.end())+1,y=*max_element(b.begin(),b.end())+1;ca.assign(x,0);cb.assign(y,0);for(int i=0;i<M;i++){ca[a[i]]|=1ull<<i;cb[b[i]]|=1ull<<i;}}
 u hull(u S)const{u x=0,y=0;for(u c:ca)if(c&S)x|=c;for(u c:cb)if(c&S)y|=c;return x&y;}};
int pext_(int x,int m,int n){int r=0,k=0;for(int i=0;i<n;i++)if(m>>i&1){if(x>>i&1)r|=1<<k;k++;}return r;}
Cut cut(int n,int p){V a,b;int f=(1<<n)-1;for(int x=0;x<1<<n;x++){a.push_back(pext_(x,p,n));b.push_back(pext_(x,f^p,n));}return Cut(a,b);}
u shift(u S,int i,int M){u r=0;for(int x=0;x<M;x++)if(S>>x&1)r|=1ull<<(x^(1<<i));return r;}
bool ok(const Cut&P,const Cut&Q,u Y,u N){return !(N&P.hull(Y))&&!(Y&Q.hull(N));}
struct Rs{long r=0,none=0,t1=0,t2=0,nodec=0;int mn=99;};
void rec(const Cut&P,const Cut&Q,int n,u Y,u N,Rs&R){int M=P.M;u all=M==64?~0ull:(1ull<<M)-1,h=all^(Y|N),d=0;
 for(int x=0;x<M;x++)if(h>>x&1){u b=1ull<<x;if(!ok(P,Q,Y|b,N)&&!ok(P,Q,Y,N|b))d|=b;}
 u t=d&P.hull(Y)&Q.hull(N);R.r++;R.mn=min(R.mn,__builtin_popcountll(h));R.none+=!d;R.t1+=__builtin_popcountll(t);R.t2+=__builtin_popcountll(d&~t);}
Rs census(int n,int p,int q){Cut P=cut(n,p),Q=cut(n,q);int M=1<<n;u all=(1ull<<M)-1;Rs R;vector<u> hq(1ull<<M);for(u s=0;s<=all;s++)hq[s]=Q.hull(s);
 for(u Y=1;Y<=all;Y++){u r=all&~(Y|P.hull(Y));u f[6];bool g=1;for(int i=0;i<n&&g;i++){f[i]=shift(Y,i,M);g=f[i]&r;}if(!g)continue;
  for(u N=r;N;N=(N-1)&r){if(Y&hq[N])continue;bool k=1;for(int i=0;i<n&&k;i++)k=(f[i]&N)!=0;if(k)rec(P,Q,n,Y,N,R);}}return R;}
void maximal(V rad,V p1,V q1){int n=rad.size(),M=1;for(int r:rad)M*=r;auto dig=[&](int x){V d;for(int r:rad){d.push_back(x%r);x/=r;}return d;};
 auto blk=[&](V s,int w){V o;for(int x=0;x<M;x++){V d=dig(x);int v=0;for(int i=n;i--;)if(s[i]==w)v=v*rad[i]+d[i];o.push_back(v);}return o;};
 Cut P(blk(p1,1),blk(p1,0)),Q(blk(q1,1),blk(q1,0));u all=(1ull<<M)-1;vector<vector<u>>L(n,vector<u>(M,0));
 for(int x=0;x<M;x++)for(int z=0;z<M;z++){V d=dig(x),e=dig(z);int c=0,w=0;for(int i=0;i<n;i++)if(d[i]!=e[i])c++,w=i;if(c==1)L[w][x]|=1ull<<z;}
 auto un=[&](const vector<u>&c){vector<u>o;for(u m=0;m<(1ull<<c.size());m++){u s=0;for(size_t i=0;i<c.size();i++)if(m>>i&1)s|=c[i];o.push_back(s);}return o;};
 auto fa=un(P.ca),fb=un(P.cb),ga=un(Q.ca),gb=un(Q.cb);long qd=0,ti=0,wt=0;
 for(u a:fa)for(u b:fb)for(u c:ga)for(u e:gb){u F=a&b,G=c|e,H=F^G,A=all^H,Y=A&F,N=A&~F;bool g=1;for(int i=0;i<n&&g;i++){u s=0;for(int x=0;x<M;x++)if(Y>>x&1)s|=L[i][x];g=s&N;}
  if(!g)continue;qd++;u t=H&P.hull(Y)&Q.hull(N);ti+=__builtin_popcountll(t);wt+=t!=0;}
 printf("(%d,%d,%d) quadruples %ld type I instances %ld with type I %ld\n",rad[0],rad[1],rad[2],qd,ti,wt);}
int main(){Rs t=census(3,1,2);printf("n=3 L|HZ,H|LZ: rivals %ld min holes %d none %ld I %ld II %ld\n",t.r,t.mn,t.none,t.t1,t.t2);
 long s=0;for(int p:{1,3,5})for(int q:{1,3,5}){Rs r=census(3,p,q);s+=r.r;}printf("n=3 all cut pairs: rivals %ld\n",s);
 map<array<long,6>,int> m;for(int p=1;p<15;p+=2)for(int q=1;q<15;q+=2){Rs r=census(4,p,q);m[{r.r,r.mn,r.none,r.t1>0,r.t2>0,0}]++;}
 puts("n=4 (rivals, min holes, rivals without indispensable hole, type I occurs, type II occurs) x cut pairs");for(auto&k:m)printf("  %ld %ld %ld %ld %ld  x%d\n",k.first[0],k.first[1],k.first[2],k.first[3],k.first[4],k.second);
 {Cut P=cut(4,3),Q=cut(4,5);map<int,int>h;int c=0;auto un=[](const vector<u>&c,int k){u s=0;for(int i=0;i<4;i++)if(k>>i&1)s|=c[i];return s;};
  for(int f=0;f<16;f++)for(int g=0;g<16;g++)for(int p=0;p<16;p++)for(int q=0;q<16;q++){u F=un(P.ca,f)&un(P.cb,g),G=un(Q.ca,p)|un(Q.cb,q),A=65535^(F^G),Y=A&F,N=A&~F;bool k=1;for(int i=0;i<4;i++)k&=(shift(Y,i,16)&N)!=0;if(k){c++;h[__builtin_popcountll(F^G)]++;}}
  printf("square: quadruples %d holes:",c);for(auto&x:h)printf(" %d:%d",x.first,x.second);puts("");}
 puts("b|cd, c|bd");for(V r:vector<V>{{3,3,2},{3,2,3},{2,3,3}})maximal(r,{1,0,0},{0,1,0});
 puts("x|yz, xy|z");for(V r:vector<V>{{3,3,2},{3,2,3},{2,3,3}})maximal(r,{1,0,0},{1,1,0});}
