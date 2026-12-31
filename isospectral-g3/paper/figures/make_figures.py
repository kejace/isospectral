"""Draws the figures of the paper from Table 1 (python3 make_figures.py writes fig_*.tex here).
Not part of the formal proof."""
import cmath,math,heapq,os
HERE=os.path.dirname(os.path.abspath(__file__))
r2,r3=2**.5,3**.5
T={1:([1,0,4,6,2,8,3,11,5,14,15,7,18,19,9,10,22,23,12,13,27,29,16,17,31,33,30,20,37,21,26,24,41,25,42,38,43,28,35,46,47,32,34,36,45,44,39,40],
[2,3,5,7,6,9,10,12,13,0,16,17,1,20,19,21,4,24,25,26,28,30,31,18,32,34,35,36,8,38,39,40,11,27,23,14,44,41,45,15,46,47,29,37,33,42,22,43]),
2:([1,0,4,6,2,8,3,11,5,14,15,7,18,19,9,10,22,23,12,13,24,28,16,17,20,31,33,35,21,37,39,25,41,26,36,27,34,29,45,30,46,32,43,42,47,38,40,44],
[2,3,5,7,6,9,10,12,13,0,16,17,1,20,19,21,4,24,25,26,27,29,28,18,30,32,34,8,36,38,11,40,23,42,14,37,43,44,15,35,33,46,31,22,39,41,47,45])}
AL={24,31,35,38}; BE={4,14,16,23,34,35,40,42,43,45,46,47}
def mm(A,B): (a,b,c,d),(e,f,g,h)=A,B; return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
X=(0.,1.,-1.,0.); Y=(r2/2,(1+r3)/2,(1-r3)/2,r2/2); I=(1.,0.,0.,1.)
inv=lambda A:(A[3],-A[1],-A[2],A[0])
def word(s):
    g=I
    for l in s: g=mm(g,X if l=='x' else Y)
    return g
def act(g,z): return (g[0]*z+g[1])/(g[2]*z+g[3])
def fix(g):
    a,b,c,d=g; disc=(d-a)**2+4*b*c
    r=cmath.sqrt(disc); zs=[((a-d)+s*r)/(2*c) for s in(1,-1)]
    return zs
def ell(g): return [z for z in fix(g) if z.imag>0][0]
P=ell(Y); R=ell(mm(X,Y)); R2=act(X,R)
def dist(z,w): return math.acosh(1+abs(z-w)**2/(2*z.imag*w.imag))
def perm(i,w,s):
    for l in s: w=T[i][0 if l=='x' else 1][w]
    return w
def key(g):  # tile key by image of an interior pt (elements of Delta)
    z=act(g,IP); return (round(z.real/z.imag,5),round(math.log(z.imag),5))
IP=None
def disc(c,rot=0):
    return lambda z:(z-c)/(z-c.conjugate())*cmath.exp(1j*rot)
# D = hyperbolic triangle P,R,R2. sides
def tilesnear(rad,c=1j,base=I):
    """all elements of Delta (mod +-1) with d(c, g*i)<=rad"""
    ip=0.13+1.35j
    def k(g):
        z=act(g,ip); return (round(z.real/z.imag,4),round(math.log(z.imag),4))
    S=[(X,'x'),(Y,'y'),(inv(Y),'yyy')]
    seen={k(base):(base,'')}; fr=[(base,'')]
    while fr:
        n=[]
        for g,w in fr:
            for s,l in S:
                h=mm(g,s)
                if dist(act(h,1.5j),c)>rad: continue
                kk=k(h)
                if kk not in seen: seen[kk]=(h,w+l); n.append((h,w+l))
        fr=n
    return seen
to=disc(P)
A=[to(P),to(R),to(R2)]
def geod_disc(g):  # axis endpoints in H reals -> disc boundary
    zs=[z.real for z in fix(g)]
    return [to(complex(z,0)) for z in zs]
# use Klein model for clipping: w -> 2w/(1+|w|^2)
kl=lambda w:2*w/(1+abs(w)**2)
unk=lambda k:k/(1+math.sqrt(max(0,1-abs(k)**2)))
TK=[kl(a) for a in A]
def orient(a,b,c): return ((b-a).conjugate()*(c-a)).imag
def clip(p,q,poly,eps=1e-9):
    t0,t1=0.,1.
    n=len(poly); s=1 if orient(*poly[:3])>0 else -1
    for i in range(n):
        a,b=poly[i],poly[(i+1)%n]
        f0,f1=s*orient(a,b,p),s*orient(a,b,q)
        if f0<-eps and f1<-eps: return None
        if abs(f0-f1)<1e-14: continue
        t=f0/(f0-f1)
        if f0<f1: t0=max(t0,t) if f0<0 else t0
        else: t1=min(t1,t) if f1<0 else t1
    return (t0,t1) if t1-t0>1e-7 else None
def segments(g,i,w0,near):
    """tiles hD crossed by axis of g within one period: list of (sheet, p, q) Klein coords in D, plus the h,word"""
    e=[z.real for z in fix(g)]
    L=2*math.acosh(abs(g[0]+g[3])/2)
    out={}
    for h,w in near.values():
        hi=inv(h); E=[kl(to(complex((hi[0]*x+hi[1])/(hi[2]*x+hi[3]),0))) for x in e]
        c=clip(E[0],E[1],TK)
        if not c: continue
        sh=perm(i,w0,w); p=E[0]+c[0]*(E[1]-E[0]); q=E[0]+c[1]*(E[1]-E[0])
        kk=(sh,round(p.real,5)+0.,round(p.imag,5)+0.,round(q.real,5)+0.,round(q.imag,5)+0.)
        out.setdefault(kk,(sh,p,q,h,w,E))
    return L,list(out.values())
def plen(p,q):
    a,b=unk(p),unk(q); return 2*math.atanh(abs((a-b)/(1-a.conjugate()*b)))
def crossings(S1,S2):
    pts=[]
    for a in S1:
        for b in S2:
            if a[0]!=b[0]: continue
            p,q,r,s=a[1],a[2],b[1],b[2]
            d=((q-p).conjugate()*(s-r)).imag
            if abs(d)<1e-7: continue
            t=((r-p).conjugate()*(s-r)).imag/d; m=((r-p).conjugate()*(q-p)).imag/d
            if -1e-6<=t<=1+1e-6 and -1e-6<=m<=1+1e-6: pts.append((a[0],p+t*(q-p),t,m))
    return pts
u=word('xyxyyyxyxyyx');v=word('xyyyxyxyyy');W=mm(u,v)
ver={i:None for i in(1,2)}
def orb(i,s):
    seen={};o=[]
    for w in range(48):
        if w in seen: continue
        c=[w];z=perm(i,w,s)
        while z!=w: c.append(z); z=perm(i,z,s)
        for t in c: seen[t]=len(o)
        o.append(c)
    return seen,o
V={i:orb(i,'xy') for i in(1,2)}; S={i:orb(i,'y') for i in(1,2)}
def layout(i,w0,c,order=None):
    """grow from sheet w0 at identity; squares added by distance of centre from c. returns {sq:(g,w)} g places quarter w"""
    sq=S[i][0]; placed={}; h=[(dist(P,c),0,I,w0)];n=0
    parent={}
    while h:
        d,_,g,w=heapq.heappop(h)
        if sq[w] in placed: continue
        placed[sq[w]]=(g,w,d)
        for k in range(4):
            n+=1; gx=mm(g,X); wx=perm(i,w,'x')
            heapq.heappush(h,(round(dist(act(gx,P),c),6),n,gx,wx))
            g=mm(g,Y); w=perm(i,w,'y')
    return placed
def quarters(i,pl):
    o={}
    for g,w,d in pl.values():
        for k in range(4):
            o[w]=g; g=mm(g,Y); w=perm(i,w,'y')
    return o
def inner(i,q):
    """edges interior to polygon: w with q[w]x == q[w x] up to sign"""
    r=set()
    for w,g in q.items():
        a=mm(g,X);b=q[perm(i,w,'x')]
        if min(sum(abs(s*p-t) for p,t in zip(a,b)) for s in(1,-1))<1e-6: r.add(w)
    return r
RAD=1.0
def arc(z,w):
    """cubic bezier for the disc geodesic from z to w (unit disc coords)"""
    d=(z.conjugate()*w).imag
    f=lambda c:'(%.4f,%.4f)'%(c.real,c.imag)
    if abs(d)<1e-6: return '%s -- %s'%(f(z),f(w))
    # centre of orthogonal circle: |c|^2=1+r^2, 2Re(conj(c) z)=1+|z|^2
    a,b=1+abs(z)**2,1+abs(w)**2
    D=2*(z.real*w.imag-z.imag*w.real)
    c=complex((a*w.imag-b*z.imag)/D,(z.real*b-w.real*a)/D)
    th=cmath.phase((w-c)/(z-c)); k=4/3*math.tan(th/4)
    return '%s .. controls %s and %s .. %s'%(f(z),f(z+1j*(z-c)*k),f(w-1j*(w-c)*k),f(w))
def cont(z,w): return arc(z,w).split(' ',1)[1]
def lbl(z): return '(%.4f,%.4f)'%(z.real,z.imag)
class View:
    def __init__(s,c,rot=0): s.t=disc(c,rot)
    def __call__(s,g,z): return s.t(act(g,z))
def poly(vw,g):
    a,b,c=vw(g,P),vw(g,R),vw(g,R2); return a,b,c
def square(vw,g):
    v=[]
    for k in range(4): v.append(vw(g,R)); g=mm(g,Y)
    return v
def closed(v):
    s=lbl(v[0])
    for a,b in zip(v,v[1:]+v[:1]): s+=' '+cont(a,b)
    return s+' -- cycle'
def mid(vw,g,t=.70):
    """label point on the segment from P towards the midpoint i of the side"""
    a=vw(g,P);m=vw(g,1j); u=(m-a)/(1-a.conjugate()*m); r=abs(u); d=2*math.atanh(r)*t; q=u/r*math.tanh(d/2)
    return (q+a)/(1+a.conjugate()*q)
LAY={1:(0,),2:(4,)}
def rotfor(i):return math.pi/4*0
def data(i,w0,rot):
    vw=View(P,rot); q=quarters(i,layout(i,w0,P)); return vw,q,inner(i,q)
def scale_font(vw,g):
    a=vw(g,P);return 1-abs(a)**2
def surface(i,w0,rot=0,labels=True):
    vw,q,inn=data(i,w0,rot); o=[]
    done=set()
    for c in S[i][1]:
        # find consecutive
        o.append('\\fill[tile] %s;'%closed(square(vw,q[c[0]])))
    for w,g in q.items():
        if w in inn: 
            if w<perm(i,w,'x'): o.append('\\draw[inner] %s;'%arc(vw(g,R),vw(g,R2)))
        if labels: o.append('\\draw[spoke] %s;'%arc(vw(g,P),vw(g,R)))
    for w,g in q.items():
        if w not in inn: o.append('\\draw[outer] %s;'%arc(vw(g,R),vw(g,R2)))
    if labels:
        for w,g in q.items():
            t=.62 if w in inn else .58; z=mid(vw,g,t); fs=max(3.8,min(8.5,15.7*(1-abs(z)**2)**.75))
            o.append('\\node[font=\\fontsize{%.1f}{%.1f}\\selectfont%s] at %s {%d};'%(fs,fs,'' if w in inn else '\\color{glue}',lbl(z),w))
    return o,vw,q,inn
def theta_edges():
    s={}
    for c in S[1][1]:
        e=0
        for w in c: s[w]=e; e^=w in BE
        assert e==0
    al={w:(w in AL)^s[w]^s[perm(1,w,'x')] for w in range(48)}
    best=None
    sq=S[1][0]
    allb=[]
    for m in range(2048):
        k={w for w in range(48) if al[w]^(m>>sq[w]&1)^(m>>sq[perm(1,w,'x')]&1)}
        allb.append((len(k)//2,sorted(k)))
    allb.sort(); return allb
HDR='% Generated by make_figures.py from Table 1. Do not edit by hand.\n'
def pic(o,scale,extra=''):
    return HDR+'\\begin{tikzpicture}[scale=%s,%s]\n'%(scale,extra)+'\n'.join(o)+'\n\\end{tikzpicture}%\n'
def save(n,s): open(os.path.join(HERE,n+'.tex'),'w').write(s)
def hyp_dot(z,r,style): return '\\fill[%s] %s circle[radius=%s];'%(style,lbl(z),r)
CIRC='\\draw[horizon] (0,0) circle[radius=1];'
# ---------- 1 tiling
def fig_tiling():
    vw=View(P,0); o=[]
    near=tilesnear(4.6,P); T1=[];sp=set();ed={};half={}
    def k(a,b): 
        s=sorted([(round(a.real,4)+0.,round(a.imag,4)+0.),(round(b.real,4)+0.,round(b.imag,4)+0.)]); return tuple(s[0]+s[1])
    for g,w in near.values():
        p,a,b,m=vw(g,P),vw(g,R),vw(g,R2),vw(g,1j)
        # dark/light: triangle P,R,i  is light; P,i,R2 dark
        if abs(p)<.985: T1.append('\\fill[dark] %s %s %s -- cycle;'%(arc(p,m),cont(m,b),cont(b,p)))
        ed[k(a,b)]=arc(a,b); half[k(p,a)]=arc(p,a); half[k(p,b)]=arc(p,b); half[k(p,m)]=arc(p,m)
    o+=T1
    # fundamental tile
    p,a,b,m=vw(I,P),vw(I,R),vw(I,R2),vw(I,1j)
    o.append('\\fill[tileD] %s %s %s -- cycle;'%(arc(p,a),cont(a,b),cont(b,p)))
    o.append('\\fill[tileDD] %s %s %s -- cycle;'%(arc(p,m),cont(m,b),cont(b,p)))
    o+=['\\draw[thinline] %s;'%s for s in half.values()]
    o+=['\\draw[edge] %s;'%s for s in ed.values()]
    o.append('\\draw[strong] %s;'%closed(square(vw,I)))
    o.append(CIRC)
    for z in(p,a,b,m): o.append(hyp_dot(z,.013,'black'))
    o+=['\\node[pt] at (.075,.035) {$4$};','\\node[pt] at %s {$6$};'%lbl(a*1.13),'\\node[pt] at %s {$6$};'%lbl(b*1.13),'\\node[pt] at %s {$2$};'%lbl(m*1.19)]
    return pic(o,3.45), (p,a,b,m)
def fig_zoom():
    """one quadrilateral, enlarged, with the tile D and the two rotations"""
    k=1; vw=View(P,0); o=[]; g=I
    p,a,b,m=vw(I,P),vw(I,R),vw(I,R2),vw(I,1j)
    o.append('\\fill[tile] %s;'%closed(square(vw,I)))
    o.append('\\fill[tileD] %s %s %s -- cycle;'%(arc(p,a),cont(a,b),cont(b,p)))
    o.append('\\fill[tileDD] %s %s %s -- cycle;'%(arc(p,m),cont(m,b),cont(b,p)))
    for j in range(4):
        o.append('\\draw[edge] %s;'%arc(p,vw(g,R)))
        o.append('\\node[tl] at %s {$%s$};'%(lbl(mid(vw,g,.52)),['D','yD','y^2D','y^3D'][j]))
        g=mm(g,Y)
    o.append('\\draw[strong] %s;'%closed(square(vw,I)))
    # neighbour xD
    gx=mm(I,X); q=[vw(gx,P),vw(gx,R),vw(gx,R2)]
    o.append('\\fill[tileD,opacity=.5] %s %s %s -- cycle;'%(arc(q[0],q[1]),cont(q[1],q[2]),cont(q[2],q[0])))
    o.append('\\draw[edge] %s %s;'%(arc(q[1],q[0]),cont(q[0],q[2])))
    o.append('\\node[tl] at %s {$xD$};'%lbl(mid(vw,gx,.45)))
    for z in(p,a,b,m): o.append(hyp_dot(z,.009,'black'))
    return pic(o,5.4)
# ---------- 2 surfaces
def outerlabels(i,vw,q,inn,r0=1.055):
    o=[]; L=[]
    for w,g in q.items():
        if w in inn: continue
        a,b,m=vw(g,R),vw(g,R2),vw(g,1j)
        L.append((cmath.phase(m),w,m))
    L.sort()
    # spread angles
    th=[l[0] for l in L]; n=len(th); mind=.10
    for _ in range(400):
        for j in range(n):
            k=(j+1)%n; d=(th[k]-th[j])%(2*math.pi)
            if d<mind: e=(mind-d)/2; th[j]-=e; th[k]+=e
        for j in range(n): th[j]+=.03*(L[j][0]-th[j]) if False else 0
    for t,(_,w,m) in zip(th,L):
        z=cmath.rect(r0,t); st=m
        al='west' if math.cos(t)>.35 else 'east' if math.cos(t)<-.35 else ('south' if math.sin(t)>0 else 'north')
        o.append('\\draw[leader] %s -- %s -- %s;'%(lbl(st),lbl(m+.01*m/abs(m)),lbl(cmath.rect(r0-.03,t))))
        o.append('\\node[glued,anchor=%s] at %s {%d};'%('center',lbl(z),perm(i,w,'x')))
    return o
def fig_surface(i,w0,rot):
    o,vw,q,inn=surface(i,w0,rot); 
    return pic([CIRC]+o+outerlabels(i,vw,q,inn),3.7)
# ---------- search tree
def fig_search():
    vw=View(1j,0); o=[]; near=tilesnear(4.9,1j)
    ed={};nodes={}
    def r(z): return (round(z.real,4)+0.,round(z.imag,4)+0.)
    for g,w in near.values():
        a,b,m=vw(g,R),vw(g,R2),vw(g,1j); s=tuple(sorted([r(a),r(b)])); ed[s]=arc(a,b); nodes.setdefault(r(m),(g,m))
    o+=['\\draw[edge,black!22] %s;'%s for s in ed.values()]
    Rm=math.acosh(12)
    o.append('\\draw[bound] (0,0) circle[radius=%.4f];'%math.tanh(Rm/2))
    N=0; pts=[];tie=0
    for k,(g,m) in nodes.items():
        d=dist(act(g,1j),1j)
        if d>Rm+1e-9: continue
        N+=1; pts.append(m)
        if d<1e-6: continue
        c=[]
        for h in(g,mm(g,X)):
            for s in(Y,inv(Y)):
                h2=mm(h,s); c.append((round(dist(act(h2,1j),1j),7),vw(h2,1j)))
        c.sort(key=lambda t:(t[0],round(t[1].real,5),round(t[1].imag,5)))
        assert c[0][0]<d-1e-6
        o.append('\\draw[tree] %s;'%arc(m,c[0][1]))
    for m in pts: o.append('\\fill[node] %s circle[radius=%.4f];'%(lbl(m),.017*(1-abs(m)**2)**.35))
    o.append('\\fill[root] (0,0) circle[radius=.024];'); o.append(CIRC)
    return pic(o,3.7),N
# ---------- double cover
def fig_double(rot):
    o,vw,q,inn=surface(1,0,rot,labels=False)
    for w,g in q.items():
        if w not in inn: o.append('\\draw[%s] %s;'%('same' if w in(21,29) else 'cross',arc(vw(g,R),vw(g,R2))))
    for w in(21,29):
        g=q[w]; m=vw(g,1j); o.append('\\node[samelab] at %s {%d};'%(lbl(m/abs(m)*(1.07)),w))
    return pic([CIRC]+o,3.42)
def fig_curves(rot):
    o,vw,q,inn=surface(2,4,rot,labels=False); near=tilesnear(5.5); seen=set()
    back=lambda k:None
    pc=P.conjugate()
    for n,g in(('u',u),('v',v),('uv',W)):
        L,s=segments(g,2,22,near); tot=0
        for sh,p,qq,h,w,E in s:
            zz=[]
            for k in(p,qq):
                d=unk(k); z=(P-d*pc)/(1-d); zz.append(vw(q[sh],z))
            key=(n,)+tuple(sorted((round(t.real,3)+0.,round(t.imag,3)+0.) for t in zz))
            if key in seen: continue
            seen.add(key); tot+=plen(p,qq); o.append('\\draw[curve%s] %s;'%(n,arc(*zz)))
        print(n,'drawn length',tot,'expected',L)
        assert abs(tot-L)<1e-5
    o+=['\\node[clab,text=cu] at (.28,-.36) {$u$};','\\node[clab,text=cv] at (.28,.36) {$v$};','\\node[clab,text=cw] at (-.27,.12) {$uv$};','\\node[clab,text=cw] at (-1.09,0) {$uv$};']
    return pic([CIRC]+o,3.42),vw,q
if __name__=='__main__':
    s,_=fig_tiling(); save('fig_tiling',s); save('fig_zoom',fig_zoom())
    save('fig_X1',fig_surface(1,0,math.pi/4)); save('fig_X2',fig_surface(2,4,math.pi/4))
    s,N=fig_search(); save('fig_search',s); print('nodes in search',N)
    save('fig_double',fig_double(math.pi/4)); s,vw,q=fig_curves(math.pi/4); save('fig_curves',s)
    # checks on the double cover rule
    k={w for w in range(48) if w not in data(1,0,0)[2]}-{21,29}
    bad=0;cnt=0
    for g,w in tilesnear(2*math.acosh(5)+2*1.15).values():
        t=abs(g[0]+g[3])
        if t<2.001 or t>=10-1e-6: continue
        for sh in range(48):
            if perm(1,sh,w)==sh:
                e=0;z=sh
                for l in w:
                    if l=='x': e^=z in k
                    z=perm(1,z,l)
                cnt+=1; bad+= e==0
    print('closed words |tr|<10 on X1:',cnt,'with theta=0:',bad)
    for i,w in((1,0),(2,4)):
        vw,q,inn=data(i,w,0)
        assert len(q)==48 and all((perm(i,a,'x') in inn)==(a in inn) for a in q)
        assert len(V[i][1])==8 and all(len(o)==6 for o in V[i][1]) and all(len(o)==4 for o in S[i][1])
    S3=[segments(g,2,22,tilesnear(5.5))[1] for g in(u,v,W)]
    assert not any(crossings(a,b) for a in S3 for b in S3)      # simple and disjoint inside the tiles
    assert (u[0]+u[3])*(v[0]+v[3])*(W[0]+W[3])<0                # pair of pants
    assert bad==0
    # vertices met by the curves (sheets of the corner R): all different
    vs=[]
    for s in S3:
        t=set()
        for sh,p,qq,h,w,E in s:
            for z in(p,qq):
                if abs(z-TK[1])<1e-6: t.add(V[2][0][sh])
                if abs(z-TK[2])<1e-6: t.add(V[2][0][perm(2,sh,'x')])
        vs.append(t)
    print('vertices met by u, v, uv:',vs); assert not(vs[0]&vs[1] or vs[0]&vs[2] or vs[1]&vs[2])
