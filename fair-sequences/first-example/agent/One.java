import java.util.*;
/** args T limit d1 d2 ... : for spare s = T - sum min, decide every count vector */
public class One { 
  static int T; static long lim; static int[] d; static boolean monoYes=false,monoUnk=false;
  static void rec(int[] m,int i,int left){ int n=d.length; if(i==n){ if(left>0) return; boolean mono=true; for(int j=1;j<n;j++) if(m[j]>m[j-1]){ mono=false; if(d[j]==d[j-1]) return; }
      Solver s=new Solver(); s.limit=lim; long t0=System.nanoTime(); int r=s.solve(d,m.clone(),T); if(mono&&r==1) monoYes=true; if(mono&&r==-1) monoUnk=true;
      System.out.printf("%s m=%s -> %s nodes=%d %.1fs %s%n",mono?"MONO":"non ",Arrays.toString(m),r==1?"YES":r==0?"no":"unk",s.nodes,(System.nanoTime()-t0)/1e9,r==1?Arrays.toString(s.word):""); return; }
    int b=m[i]; for(int e=0;e<=left;e++){ m[i]=b+e; rec(m,i+1,left-e);} m[i]=b; }
  public static void main(String[] a){ T=Integer.parseInt(a[0]); lim=Long.parseLong(a[1]); d=new int[a.length-2]; for(int i=0;i<d.length;i++) d[i]=Integer.parseInt(a[i+2]); int[] m=new int[d.length]; int s=0; for(int i=0;i<d.length;i++){m[i]=(T+d[i]-1)/d[i]; s+=m[i];} System.out.println("min sum "+s+" T "+T); monoYes=false;monoUnk=false; if(s<=T) rec(m,0,T-s); System.out.println("monotone solution at this length: "+(monoYes?"YES":monoUnk?"unknown":"NO")); }
}
