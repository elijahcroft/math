# symbolic verification of the proof steps for Conjectures 8 and 16 (Benelli, Hassin 2019)
import sympy as sp
M,a,h,d=sp.symbols('M a h d',positive=True)
b=h*M
w=M*a+2*M*b+2*M+a*a+2*a*b+2*a+b*b+b
z=M*M*a*b+M*M*a+M*M*b+M*M+M*a*a*b+M*a*a+M*a*b*b+2*M*a*b+M*a+M*b*b+M*b+a*a*b+a*b*b+a*b
g=(1+2*a+2*a*a)/(1+a)
T=sp.expand(sp.cancel((1+a)*(2*sp.cancel(z/M)-g*sp.expand(w))).subs(h,a+d))
rest=sp.expand(T-a**2*(M-1)**2)
P=sp.Poly(rest,d,M,a); print("T - a^2(M-1)^2 coefficients min",min(P.coeffs()),"divisible by d:",sp.expand(rest.subs(d,0))==0, len(P.coeffs()))
