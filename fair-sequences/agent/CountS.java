import java.util.*;
/** counting version (no symmetry), start symbol st fixed at 0 */
public class CountS extends Solver {
  long count,cap;
  long countAll(int[] d0,int[] m0,int T,int st,long cap){
    n=d0.length; this.T=T; int s=0; for(int i=0;i<n;i++){ s+=m0[i]; if((long)m0[i]*d0[i]<T) return 0; } if(s!=T) return 0;
    d=d0;m=m0;first=new int[n];last=new int[n];rem=m.clone();word=new int[T];Arrays.fill(first,-1);
    same=new int[n]; for(int i=0;i<n;i++){ same[i]=-1; for(int j=0;j<i;j++) if(d[j]==d[i]&&m[j]==m[i]&&j!=st) same[i]=j; }
    if(st>=0){} count=0; this.cap=cap; nodes=0; word[0]=st; first[st]=0; last[st]=0; rem[st]--; go(1); return count;
  }
  void go(int t){ nodes++; if(count>=cap) return; if(!check(t)) return; if(t==T){count++;return;}
    for(int i=0;i<n;i++) if(rem[i]>0){ if(first[i]<0){ if(same[i]>=0&&first[same[i]]<0) continue; first[i]=t;last[i]=t;rem[i]--;word[t]=i;go(t+1);first[i]=-1;rem[i]++; }
      else { if(T+first[i]-rem[i]*d[i]>t) continue; int ol=last[i]; last[i]=t;rem[i]--;word[t]=i;go(t+1);last[i]=ol;rem[i]++; } } }
}
