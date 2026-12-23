import java.util.*;
/** args Tmax limit d... : for every T<=Tmax with sum ceil(T/d)<=T decide every count vector */
public class Range { public static void main(String[] a){ int Tm=Integer.parseInt(a[0]); for(int T=1;T<=Tm;T++){ int s=0; for(int i=2;i<a.length;i++){ int d=Integer.parseInt(a[i]); s+=(T+d-1)/d; } if(s>T) continue; String[] b=a.clone(); b[0]=""+T; System.out.println("== T="+T+" spare="+(T-s)); if(T-s<=6) One.main(b); } } }
