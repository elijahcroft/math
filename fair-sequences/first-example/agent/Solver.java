import java.util.*;
/** Exact decision: circular word of length T, symbol i has exactly m[i] copies, circular gaps <= d[i].
 *  Position by position DFS with an interval (EDF) test in both directions at every node. */
public class Solver {
  int n,T; int[] d,m,first,last,rem,word; public long nodes, limit=Long.MAX_VALUE; boolean aborted;
  int[] same; // same[i]= previous symbol with identical (d,m) or -1
  int[] cntHi=new int[4096], cntLo=new int[4096];
  public static final int YES=1,NO=0,UNK=-1;
  public int solve(int[] d0,int[] m0,int T){
    n=d0.length; this.T=T; int s=0; for(int i=0;i<n;i++){ s+=m0[i]; if((long)m0[i]*d0[i]<T) return NO; }
    if(s!=T) return NO;
    d=d0;m=m0; first=new int[n]; last=new int[n]; rem=m.clone(); word=new int[T];
    Arrays.fill(first,-1); same=new int[n];
    for(int i=0;i<n;i++){ same[i]=-1; for(int j=0;j<i;j++) if(d[j]==d[i]&&m[j]==m[i]) same[i]=j; }
    // start symbol: least slack m*d-T
    int b=0; for(int i=1;i<n;i++){ if((long)m[i]*d[i]-T < (long)m[b]*d[b]-T) b=i; }
    while(same[b]>=0) b=same[b];
    nodes=0; aborted=false;
    word[0]=b; first[b]=0; last[b]=0; rem[b]--;
    boolean r=dfs(1);
    return r?YES:(aborted?UNK:NO);
  }
  boolean check(int t){
    // windows of all remaining copies
    int R=T-t; if(R==0) return true;
    for(int i=0;i<=R;i++){cntHi[i]=0;cntLo[i]=0;}
    for(int i=0;i<n;i++){
      int r=rem[i], di=d[i];
      if(first[i]>=0){
        int need=T+first[i];
        int hi=last[i], lo=need-(r+1)*di;
        if(hi<lo) return false;
        for(int j=0;j<r;j++){ hi+=di; lo+=di; int h=hi>T-1?T-1:hi, l=lo<t?t:lo;
          if(h<l) return false; if(l>T-1) return false; cntHi[h-t]++; cntLo[l-t]++; }
      } else {
        // first copy at f in [t, di-1]; copy j in [t+?, ...]; last copy >= T+f-di >= T+t-di
        int hi=di-1; if(hi<t) return false; // f<=last+di-T<=di-1
        for(int j=0;j<r;j++){ // copy j : hi = min(di-1+j*di, T-1-(r-1-j)), lo = max(t+j, T+t-(r-j)*di)
          int h=Math.min(di-1+j*di,T-1-(r-1-j)), l=Math.max(t+j,T+t-(r-j)*di);
          if(h<l) return false; cntHi[h-t]++; cntLo[l-t]++; }
      }
    }
    int a=0,c=0; for(int i=0;i<R;i++){ a+=cntHi[i]; if(a>i+1) return false; c+=cntLo[i]; if(c<i+1) return false; }
    return true;
  }
  boolean dfs(int t){
    if(++nodes>limit){aborted=true;return false;}
    if(!check(t)) return false;
    if(t==T) return true;
    // order by deadline
    int used=0;
    for(int c=0;c<n;c++){
      int bi=-1,bh=1<<30;
      for(int i=0;i<n;i++) if((used>>i&1)==0 && rem[i]>0){
        int h= first[i]>=0? last[i]+d[i] : d[i]-1; if(h<bh){bh=h;bi=i;} }
      if(bi<0) break; used|=1<<bi;
      int i=bi;
      if(first[i]<0){
        if(same[i]>=0 && first[same[i]]<0) continue;
        first[i]=t; last[i]=t; rem[i]--; word[t]=i;
        if(dfs(t+1)) return true;
        first[i]=-1; rem[i]++;
      } else {
        if(T+first[i]-rem[i]*d[i]>t) continue;
        int ol=last[i]; last[i]=t; rem[i]--; word[t]=i;
        if(dfs(t+1)) return true;
        last[i]=ol; rem[i]++;
      }
      if(aborted) return false;
    }
    return false;
  }
}
