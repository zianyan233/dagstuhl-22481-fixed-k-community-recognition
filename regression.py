"""Exact integer regression. A bag is a clique unless marked independent."""
from itertools import combinations, product

def check(m, edges, J):
    E, T = len(edges), m*(m-2)//8
    c = 2*E - 4*T + 1
    f = 2*E+abs(c)
    g = f + m*(f+1)
    L = 100*(m+g+1)
    R = 3+m*L+g
    M = 1000*(R+5)
    sizes, side, adj = {}, {}, {}
    def bag(key, sz, b, clique=True):
        assert key not in sizes and sz > 0
        sizes[key], side[key], adj[key] = sz, int(b), {key} if clique else set()
    def link(a,b):
        assert a != b
        adj[a].add(b)
        adj[b].add(a)
    def join(a,block):
        for j in block: link(a,j)
    P = ['p','u','l','v','r']
    for name, sz, b in [('i',4*M,0),('p',6*M-1,0),('u',1,0),
                        ('j',4*M,1),('l',3*M-1,1),('v',1,1),('r',3*M,1)]:
        bag(name,sz,b)
    for core in [('i','p','u'),('j','l','v','r')]:
        for x,y in combinations(core,2):
            if 'r' not in (x,y) or 'j' in (x,y): link(x,y)
    for i in range(m):
        for t,s in [('q',1),('bulk',L-1)]:
            bag((t,i),s,i in J)
            join((t,i),P)
        link(('q',i),('bulk',i))
        bag(('ctrl',i),f+1,i in J,False)
        join(('ctrl',i),P+[('q',i)])
    for i,j in edges:
        bag((i,j),2,i in J and j in J,False)
        join((i,j),[x for x in P if x!='v']+[('q',i),('q',j)])
    bag('const',abs(c),c>0,False)
    join('const',[x for x in P if x!=('u' if c>0 else 'v')])
    bag('w',1,0)
    bag('y',1,1)
    bag('z',1,1)
    join('w',[x for x in sizes if x not in ('w','z')])
    join('y',[x for x in sizes if x not in ('w','y','i','j','u')])
    assert sum(sizes.values())==20*M+R
    a,b=[sum(sizes[x] for x in sizes if side[x]==i) for i in range(2)]
    valid = True
    for x in sizes:
        inside=sum(sizes[t] for t in adj[x] if side[t]==side[x])-int(x in adj[x])
        outside=sum(sizes[t] for t in adj[x] if side[t]!=side[x])
        own,other=(b,a) if side[x] else (a,b)
        if inside*other < outside*(own-1): valid=False
    expect=set(combinations(sorted(J),2))<=set(edges)
    assert valid == expect and (not valid or b-a==2), (m, edges,J,a,b)
    return int(valid)

def run():
    trials=wins=0
    for m in [4,6,8]:
        pairs=list(combinations(range(m),2))
        samples=range(64) if m==4 else [0,1,2**len(pairs)-1,2**len(pairs)-2,
                     sum(1<<k for k,(i,j) in enumerate(pairs) if j<m//2)]
        for mask in samples:
            edges=[p for k,p in enumerate(pairs) if (mask>>k)&1]
            for J in combinations(range(m),m//2):
                wins+=check(m,edges,J)
                trials+=1
    print('Canonical partitions:',trials,'valid:',wins,'invalid:',trials-wins)
    # Remaining gate placements for D=0,2: maximize B over permitted signs.
    cases=0
    for m in range(4,42,2):
        T=m*(m-2)//8
        for E in range(m*(m-1)//2+1):
            c=2*E-4*T+1
            f=2*E+abs(c)
            t=m*(f+1)
            for e in range(min(T,E)+1):
                pos=t//2 + 2*e + max(0,c)
                maxD=1+pos-(f+t-pos)
                assert (maxD>=0)==(e==T)
                assert maxD!=0 and maxD<=2
                cases+=1
    print('Gate count checks:',cases)
if __name__=='__main__': run()
