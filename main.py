import json,os,sys
from urllib.request import Request,urlopen
D=((1,-1),(1,1),(-1,-1),(-1,1));CR=(0xF0000000,15)
def q_(r,f):return r*4+(f>>1)if 0<=r<8 and 0<=f<8 else -1
S=[];J=[];P=[];Q=[];A=[];B=[];C=[]
for q in range(32):
 r,f=q>>2,(q&3)*2+(q>>2&1);s=[];j=[];a=b=c=0
 for d,(x,y) in enumerate(D):
  t=q_(r+x,f+y);s.append(t);j.append(q_(r+2*x,f+2*y))
  if t>=0:
   c|=1<<t
   if d<2:a|=1<<t
   else:b|=1<<t
 S.append(s);J.append(j);A.append(a);B.append(b);C.append(c)
 P.append((0,2,5,9,14,20,28,0)[r]+3*(2<=r<=5 and 2<=f<=5)-(f in(0,7))+((0,0,8,0,4,0,8,0)[f] if r==0 else 0));Q.append(3*(min(f,7-f)+min(r,7-r))-6)
def E_(k,s):return(0,3)if k else((0,1)if s==0 else(2,3))
def U(s0,q,g,a,z,o,t,n,s,O):
 y=0
 for d in range(a,z+1):
  l=J[q][d];e=S[q][d]
  if l<0 or(o>>l)&1 or not(t>>e)&1:continue
  y=1;v=1<<e;w=n|v
  if not g and(CR[s]>>l)&1:O.append(s0|l<<5|1024|w<<11)
  else:U(s0,l,g,a,z,o&~v,t&~v,w,s,O)
 if not y and n:O.append(s0|q<<5|n<<11)
def V(b,w,k,s):
 o=b|w;u,t=(b,w)if s==0 else(w,b);O=[];m=u
 while m:
  i=m&-m;q=i.bit_length()-1;m^=i;g=(k>>q)&1;a,z=E_(g,s)
  U(q,q,g,a,z,o&~i,t,0,s,O)
 if O:return O
 m=u
 while m:
  i=m&-m;q=i.bit_length()-1;m^=i;g=(k>>q)&1;a,z=E_(g,s)
  for d in range(a,z+1):
   t=S[q][d]
   if t<0 or(o>>t)&1:continue
   O.append(q|t<<5|1024*(not g and(CR[s]>>t)&1))
 return O
def W(b,w,k,s,p):
 v,t=p&2047,p>>11;f,g=v&31,(v>>5)&31;x=1<<f;y=1<<g
 if s==0:b=b&~x|y;w&=~t
 else:w=w&~x|y;b&=~t
 k&=~t
 if(k>>f)&1:k=k&~x|y
 elif(v>>10)&1:k|=y
 return b,w,k,s^1
def E(b,w,k,s):
 o=b|w;m=p=0;u=0
 for X,Y,Z in((b,A,1),(w,B,-1)):
  x=X
  while x:
   i=x&-x;q=i.bit_length()-1;x^=i
   if(k>>q)&1:m+=135*Z;p+=Q[q]*Z;u+=(C[q]&~o).bit_count()*Z
   else:m+=100*Z;p+=P[q if Z>0 else 31-q]*Z;u+=(Y[q]&~o).bit_count()*Z
 n=o.bit_count();r=m+p+m*(24-n)//96+4*u
 return r if s==0 else -r
N=0;L=9000;T={};K={};X=0
def R(b,w,k,s,q,y,d,a,e):
 global N,X
 N+=1
 if N>=L:X=1;return 0
 if q>=40 or y>=400:return 0
 V_=V(b,w,k,s)
 if not V_:return -100000+y
 if d<=0 and not V_[0]>>11:return E(b,w,k,s)
 d=max(d,0)
 z=(b,w,k,s,q);n=T.get(z);t=n[3]if n and n[0]>=d else -1
 if n and n[0]>=d and(n[1]==1 or(n[1]==2 and n[2]>=e)or(n[1]==3 and n[2]<=a)):return n[2]
 O=[]
 for p in V_:
  v=p&2047;t2=p>>11
  if v==t:z2=1<<30
  elif t2:z2=(1<<29)+t2.bit_count()*4+((v>>10)&1)
  elif(v>>10)&1:z2=1<<28
  elif K.get((y,v)):z2=(1<<27)+1
  else:z2=0
  O.append((-z2,p))
 O.sort();a0=a;B2=-1e9;B3=V_[0]
 for _,p in O:
  nb,nw,nk,ns=W(b,w,k,s,p);z2=-R(nb,nw,nk,ns,0 if p>>11 else q+1,y+1,d-1,-e,-a)
  if X:return 0
  if z2>B2:B2=z2;B3=p
  if z2>a:a=z2
  if a>=e:
   if not p>>11 and not(p>>10)&1:K[(y,p&2047)]=1
   break
 f=3 if B2<=a0 else(2 if B2>=e else 1);T[z]=(d,f,B2,B3&2047)
 return B2
def Z(b,w,k,s,q):
 global N,X,T,K
 T={};K={};V_=V(b,w,k,s)
 if len(V_)==1:return V_[0]
 O=V_;B3=V_[0]
 for d in range(1,15):
  X=0;N=0;S2=[];a=-1e9
  for p in O:
   nb,nw,nk,ns=W(b,w,k,s,p);z2=-R(nb,nw,nk,ns,0 if p>>11 else q+1,1,d-1,-1e9,-a)
   if X:break
   S2.append((-z2,p))
   if z2>a:a=z2
  if X:break
  S2.sort(key=lambda x:x[0]);O=[p for _,p in S2];B3=O[0]
  if -S2[0][0]>=99600:break
 return B3
def F(t):
 p=t.split();h=p[0];s=0 if p[1]=='b' else 1;b=w=k=0
 for i,c in enumerate(h):
  if c!='.':
   v=1<<i
   if c in'bB':b|=v
   else:w|=v
   if c.isupper():k|=v
 return b,w,k,s,int(p[2])
U2=os.environ.get("MAKEFUN_ENV_URL")or sys.exit(1)
def O2(n):return(ord(n[1])-49)*4+((ord(n[0])-97)>>1)
def P2(p,b):
 q=Request(U2+p,data=json.dumps(b).encode())
 try:
  with urlopen(q)as r:return json.load(r)
 except Exception:sys.exit(1)
def K2(t):
 s=[O2(t[i:i+2])for i in range(0,len(t),2)];n=0
 for a,c in zip(s,s[1:]):
  if abs((c>>2)-(a>>2))==2:
   for d in range(4):
    if J[a][d]==c:n|=1<<S[a][d]
 return s[0],s[-1],n
def C2(p,l,y):
 global L;L=(9000,4500,2000)[(y>=160)+(y>=240)]
 b,w,k,s,q=F(p);D2={}
 for t in l:D2[K2(t)]=t
 z=Z(b,w,k,s,q);v=(z&31,(z>>5)&31,z>>11)
 return D2.get(v,l[0])
while True:
 g=P2("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  g=P2("/move",{"game":g["game"],"move":C2(g["position"],g["legal_moves"],g["plies"])})
