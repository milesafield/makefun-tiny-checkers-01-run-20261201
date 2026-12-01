import os,json,http.client as H
D=((3,4,-5,-4),(4,5,-4,-3))
N=[[-1]*32 for _ in range(4)]
for s in range(32):
 r=s>>2;f=(s&3)*2+(r&1)
 for d in range(4):
  if(r<7 if d<2 else r>0)and(f>0 if d%2==0 else f<7):N[d][s]=s+D[r&1][d]
Q=[a+str(b)for b in range(1,9)for a in('aceg'if b&1 else'bdfh')]
L=(7,0)
T=[r*4+2*max(0,4-abs(2*f-7))+(4 if r==0 else 0)for r in range(8)for f in range(8)]
T+=[2*max(0,3-max(abs(r-3),abs(f-3)))for r in range(8)for f in range(8)]
TT={};KL={};ND=0;NB=9000
class X(Exception):pass
def pc(x):return x.bit_count()
def it(w):
 while w:
  b=w&-w;w^=b;yield b.bit_length()-1
def dr(sd,g):return(0,1,2,3)if g else((0,1),(2,3))[sd]
def ap(M,K,sd,p,c):
 s,e=p[0],p[-1];A=M[:];B=K[:];g=(K[sd]>>s)&1;A[1-sd]&=~c;B[1-sd]&=~c;x=1<<s;y=1<<e
 w=(not g)and((e>>2)==L[sd])
 if g:B[sd]=B[sd]&~x|y
 elif w:B[sd]|=y;A[sd]&=~x
 else:A[sd]=A[sd]&~x|y
 return A,B
def gc(M,K,sd,s,p,c,o):
 g=(K[sd]>>s)&1;oc=M[0]|M[1]|K[0]|K[1];en=M[1-sd]|K[1-sd];f=0
 for d in dr(sd,g):
  m=N[d][s]
  if m>=0 and(en>>m)&1 and(l:=N[d][m])>=0 and not(oc>>l)&1:
   f=1;w=(not g)and((l>>2)==L[sd])
   if w:o.append((p+(l,),c|(1<<m)))
   else:A,B=ap(M,K,sd,(s,l),1<<m);gc(A,B,sd,l,p+(l,),c|(1<<m),o)
 if not f and len(p)>1:o.append((p,c))
def qg(M,K,sd):
 q=[];oc=M[0]|M[1]|K[0]|K[1]
 for s in it(M[sd]|K[sd]):
  g=(K[sd]>>s)&1
  for d in dr(sd,g):
   if(t:=N[d][s])>=0 and not(oc>>t)&1:q.append(((s,t),0))
 return q
def mv(M,K,sd):
 o=[]
 for s in it(M[sd]|K[sd]):gc(M,K,sd,s,(s,),0,o)
 return(o,None)if o else(None,qg(M,K,sd))
def mb(M,K,sd):return len(qg(M,K,sd))
def sm(m,o,f):
 v=0
 for i in it(m):
  r=i>>2;g=(i&3)*2+(r&1);v+=T[o+(7-r if f else r)*8+g]
 return v
def ev(M,K,sd):
 v=100*(pc(M[0])-pc(M[1]))+135*(pc(K[0])-pc(K[1]))+sm(M[0],0,0)-sm(M[1],0,1)+sm(K[0],64,0)-sm(K[1],64,0)+(mb(M,K,0)-mb(M,K,1))*4
 return v+8 if sd==0 else-v+8
def od(M,K,sd,ms,pl,tm):
 return sorted(ms,key=lambda m:pc(m[1])*1000+(100000 if tm and m[0]==tm else 0)+(500 if not(K[sd]>>m[0][0])&1 and(m[0][-1]>>2)==L[sd] else 0)+(100 if m[0] in KL.get(pl,())else 0),reverse=True)
def sr(M,K,sd,d,a,b,pl):
 global ND
 ND+=1
 if ND>NB:raise X
 if d==0:
  st=ev(M,K,sd)
  if st>=b:return b
  if st>a:a=st
  c,q=mv(M,K,sd)
  if c:
   for m in sorted(c,key=lambda m:-pc(m[1])):
    A,B=ap(M,K,sd,m[0],m[1]);v=-sr(A,B,1-sd,0,-b,-a,pl+1)
    if v>a:a=v
    if a>=b:return a
   return a
  if q:return a
  return-99999+pl
 y=M[0]|M[1]<<32|K[0]<<64|K[1]<<96|sd<<128
 e=TT.get(y);tm=e[3]if e else None
 if e and e[0]>=d:
  if e[2]==0:return e[1]
  if e[2]==1:a=max(a,e[1])
  elif e[2]==2:b=min(b,e[1])
  if a>=b:return e[1]
 c,q=mv(M,K,sd);ms=c if c else q
 if not ms:return-99999+pl
 ms=od(M,K,sd,ms,pl,tm);ao=a;bt=-1e9;bm=None
 for m in ms:
  A,B=ap(M,K,sd,m[0],m[1]);v=-sr(A,B,1-sd,d-1,-b,-a,pl+1)
  if v>bt:bt=v;bm=m
  if bt>a:a=bt
  if a>=b:break
 fl=2 if bt<=ao else 1 if bt>=b else 0
 if len(TT)>4e5:TT.clear()
 TT[y]=(d,bt,fl,bm)
 if bt>=b and bm and not bm[1]:KL[pl]=[bm[0]]+KL.get(pl,[])[:1]
 return bt
def rt(M,K,sd,pl):
 global ND,NB
 NB=(9000,4500,2000)[(pl>=160)+(pl>=240)]
 KL.clear()
 c,q=mv(M,K,sd);ms=c if c else q
 if not ms:return None
 if len(ms)==1:return ms[0]
 ND=0;bm=ms[0];d=1;y=M[0]|M[1]<<32|K[0]<<64|K[1]<<96|sd<<128
 while d<=32:
  try:
   sr(M,K,sd,d,-1e9,1e9,1)
   e=TT.get(y)
   if e and e[3]:bm=e[3]
   d+=1
  except X:break
 return bm
def main():
 u=os.getenv('MAKEFUN_ENV_URL')[7:].split(':')
 c=H.HTTPConnection(u[0],int(u[1]))
 def post(p,o):
  c.request('POST',p,json.dumps(o),{'Content-Type':'application/json'})
  r=c.getresponse();t=r.read()
  return r.status,json.loads(t) if t else{}
 while True:
  s,g=post('/game',{})
  if g['status']=='done':break
  while g['status']=='your_move':
   a=g['position'].split();M=[0,0];K=[0,0]
   for i,ch in enumerate(a[0]):
    if ch!='.':(M if ch.islower()else K)[0 if ch in'bB'else 1]|=1<<i
   sd=a[1]!='b';lm=g['legal_moves']
   if len(lm)==1:v=lm[0]
   else:
    m=rt(M,K,sd,g['plies'])
    v=''.join(Q[x] for x in m[0]) if m else(lm[0] if lm else'')
    if v not in lm and lm:v=lm[0]
   _,g=post('/move',{'game':g['game'],'move':v})
main()
