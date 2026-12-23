import java.util.*;
/** Schedules of a limit vector, written over groups of equal limits. State = for each group the sorted remaining deadlines (1..d). Serving a group = serving its most urgent member. */
public class Eng {
  final int G,n; final int[] d,q,off; final long[] mul; 
  long[] key; int[] val; int mask; int N=0; long[] st; // id->code
  int[] nx; boolean[] alive; int aliveN;
  Eng(int[] v){ int[] s=v.clone(); Arrays.sort(s); n=s.length; int g=0; int[] dd=new int[n],qq=new int[n]; for(int i=0;i<n;i++){ if(i>0&&s[i]==s[i-1]) qq[g-1]++; else {dd[g]=s[i];qq[g]=1;g++;} }
    G=g; d=Arrays.copyOf(dd,g); q=Arrays.copyOf(qq,g); off=new int[g+1]; for(int i=0;i<g;i++) off[i+1]=off[i]+q[i]; mul=new long[n]; long p=1; for(int i=0;i<g;i++) for(int k=0;k<q[i];k++){ mul[off[i]+k]=p; p*=d[i]; if(p<0) throw new RuntimeException("big"); } }
  static double dens(int[] v){ double s=0; for(int x:v) s+=1.0/x; return s; }
  void dec(long c,int[] u){ for(int i=0;i<G;i++) for(int k=0;k<q[i];k++){ u[off[i]+k]=(int)(c%d[i])+1; c/=d[i]; } }
  long enc(int[] u){ long c=0; for(int j=0;j<n;j++) c+=mul[j]*(u[j]-1); return c; }
  /** u -> w after serving group g; false if violates Hall */
  boolean step(int[] u,int g,int[] w,int[] cnt){ Arrays.fill(cnt,0); for(int i=0;i<G;i++){ int o=off[i]; if(i!=g){ for(int k=o;k<off[i+1];k++){ int x=u[k]-1; if(x<=0) return false; w[k]=x; if(x<=n) cnt[x]++; } }
      else { for(int k=o+1;k<off[i+1];k++){ int x=u[k]-1; if(x<=0) return false; w[k-1]=x; if(x<=n) cnt[x]++; } int x=d[i]; w[off[i+1]-1]=x; if(x<=n) cnt[x]++; } }
    int c=0; for(int k=1;k<=n;k++){ c+=cnt[k]; if(c>k) return false; } return true; }
  void init(int cap){ int m=Integer.highestOneBit(cap*2-1)*2; key=new long[m]; Arrays.fill(key,-1); val=new int[m]; mask=m-1; }
  int find(long c){ int h=(int)((c*0x9E3779B97F4A7C15L)>>>40)&mask; while(key[h]!=-1&&key[h]!=c) h=(h+1)&mask; return h; }
  void rehash(){ long[] k0=key; int[] v0=val; int m=key.length*2; key=new long[m]; Arrays.fill(key,-1); val=new int[m]; mask=m-1; for(int i=0;i<k0.length;i++) if(k0[i]!=-1){ int h=find(k0[i]); key[h]=k0[i]; val[h]=v0[i]; } }
  /** infinite schedule exists? DFS. 1 yes, 0 no, -1 limit */
  int feasible(int maxN){ if(dens(expand())>1+1e-12) return 0; init(1<<10); st=new long[1<<10]; N=0; int[] u=new int[n],w=new int[n],cnt=new int[n+1]; for(int i=0;i<G;i++) for(int k=off[i];k<off[i+1];k++) u[k]=d[i];
    // val: 1 on stack, 2 dead
    int cap=1<<10; long[] sk=new long[cap]; int[] it=new int[cap]; int sp=0; long c=enc(u); int h=find(c); key[h]=c; val[h]=1; N=1; sk[0]=c; it[0]=0; sp=1; int[] ord=new int[G];
    while(sp>0){ c=sk[sp-1]; dec(c,u); if(it[sp-1]>=G){ val[find(c)]=2; sp--; continue; }
      // order groups by urgency (relative)
      order(u,ord); int g=ord[it[sp-1]++]; if(!step(u,g,w,cnt)) continue; long t=enc(w); h=find(t); if(key[h]==t){ if(val[h]==1) return 1; continue; }
      if(N>=maxN) return -1; key[h]=t; val[h]=1; N++; if(N*2>key.length) rehash(); if(sp==cap){ cap*=2; sk=Arrays.copyOf(sk,cap); it=Arrays.copyOf(it,cap);} sk[sp]=t; it[sp]=0; sp++; }
    return 0; }
  void order(int[] u,int[] ord){ double[] r=new double[G]; for(int i=0;i<G;i++){ ord[i]=i; r[i]=u[off[i]]<=1?-1:(double)u[off[i]]/d[i]; } for(int i=1;i<G;i++){ int x=ord[i],j=i; while(j>0&&r[ord[j-1]]>r[x]){ord[j]=ord[j-1];j--;} ord[j]=x; } }
  int[] expand(){ int[] r=new int[n]; for(int i=0;i<G;i++) for(int k=off[i];k<off[i+1];k++) r[k]=d[i]; return r; }
  /** full graph from the all-fresh state, trimmed. false if over limit */
  boolean build(int maxN){ init(1<<12); int cap=1<<12; st=new long[cap]; nx=new int[cap*G]; int[] u=new int[n],w=new int[n],cnt=new int[n+1]; for(int i=0;i<G;i++) for(int k=off[i];k<off[i+1];k++) u[k]=d[i];
    long c=enc(u); int h=find(c); key[h]=c; val[h]=0; st[0]=c; N=1; for(int s=0;s<N;s++){ dec(st[s],u); if((s+1)>=cap){} for(int g=0;g<G;g++){ int r=-1; if(step(u,g,w,cnt)){ long t=enc(w); h=find(t); if(key[h]!=t){ if(N>=maxN) return false; if(N==cap){ cap*=2; st=Arrays.copyOf(st,cap); nx=Arrays.copyOf(nx,cap*G);} key[h]=t; val[h]=N; st[N++]=t; r=N-1; if(N*2>key.length) rehash(); } else r=val[h]; } nx[s*G+g]=r; } }
    key=null; val=null; trim(); return true; }
  void trim(){ alive=new boolean[N]; int[] deg=new int[N]; int[] head=new int[N+1]; for(int e=0;e<N*G;e++) if(nx[e]>=0){ deg[e/G]++; head[nx[e]+1]++; } for(int i=0;i<N;i++) head[i+1]+=head[i]; int[] src=new int[head[N]]; int[] p=Arrays.copyOf(head,N); for(int e=0;e<N*G;e++) if(nx[e]>=0) src[p[nx[e]]++]=e/G;
    int[] stk=new int[N]; int sp=0; aliveN=N; for(int s=0;s<N;s++){ alive[s]=true; if(deg[s]==0){ alive[s]=false; aliveN--; stk[sp++]=s; } } while(sp>0){ int s=stk[--sp]; for(int x=head[s];x<head[s+1];x++){ int a=src[x]; if(alive[a]&&--deg[a]==0){ alive[a]=false; aliveN--; stk[sp++]=a; } } }
    for(int e=0;e<N*G;e++) if(nx[e]>=0&&!alive[nx[e]]) nx[e]=-1;
    // compact
    int[] id=new int[N]; int m=0; for(int s=0;s<N;s++) id[s]=alive[s]?m++:-1; long[] s2=new long[m]; int[] n2=new int[m*G]; for(int s=0;s<N;s++) if(alive[s]){ s2[id[s]]=st[s]; for(int g=0;g<G;g++){ int t=nx[s*G+g]; n2[id[s]*G+g]=t<0?-1:id[t]; } } st=s2; nx=n2; N=m; }
  /** is there a cycle with sum w >=0 ? Returns 0 = no (proved: after T steps every path is negative), 1 = yes (cycle found, stored), -1 undecided */
  int usedT; int[] cyc; 
  int nonneg(long[] w,int maxT){ long[] v=new long[N],z=new long[N]; byte[][] pol=new byte[maxT][]; long per=0; for(int T=1;T<=maxT;T++){ byte[] pl=new byte[N]; long mx=Long.MIN_VALUE; int arg=0; for(int s=0;s<N;s++){ long b=Long.MIN_VALUE; int o=s*G; int bg=0; for(int g=0;g<G;g++){ int t=nx[o+g]; if(t>=0){ long x=w[g]+v[t]; if(x>b){b=x;bg=g;} } } z[s]=b; pl[s]=(byte)bg; if(b>mx){mx=b;arg=s;} } long[] y=v; v=z; z=y; pol[T-1]=pl; usedT=T; if(mx<0) return 0;
      if((T&(T-1))==0||T==maxT){ // follow optimal path from arg, look for repeat with nonneg sum
        int s=arg; HashMap<Integer,long[]> seen=new HashMap<>(); long sum=0; int[] path=new int[T]; for(int k=0;k<=T;k++){ long[] o=seen.get(s); if(o!=null&&sum-o[1]>=0){ cyc=Arrays.copyOfRange(path,(int)o[0],k); return 1; } if(o==null) seen.put(s,new long[]{k,sum}); if(k==T) break; int g=pol[T-1-k][s]; path[k]=g; sum+=w[g]; s=nx[s*G+g]; } } }
    return -1; }
}
