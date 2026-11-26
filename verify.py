"""Exhaustive checks using exact integer arithmetic; run with Python 3."""
from itertools import combinations, permutations

def graph_metric(n, edges):
    d = [[0 if i == j else n+1 for j in range(n)] for i in range(n)]
    for i,j in edges:
        d[i][j] = d[j][i] = 1
    for t in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][t]+d[t][j])
    return d

def defect(d):
    worst = 0
    for a,b,c,e in combinations(range(len(d)),4):
        sums = sorted((d[a][b]+d[c][e], d[a][c]+d[b][e], d[a][e]+d[b][c]))
        worst = max(worst, sums[-1]-sums[-2])
    return worst

def value(s,d,w):
    return sum(w[i] for i in s)+sum(d[i][j] for i,j in combinations(s,2))

def check(d):
    n=len(d)
    eps=defect(d)
    w=[i%3-1 for i in range(n)]
    counts=[0,0]
    for k in range(1,n):
        subsets=[frozenset(s) for s in combinations(range(n),k)]
        values={s:value(s,d,w) for s in subsets}
        for s in subsets:
            diff={t:values[t]-values[s] for t in subsets}
            radius={p:max(v for t,v in diff.items() if len(t-s)<=p)
                    for p in range(1,min(k,n-k)+1)}
            for t in subsets:
                a=sorted(s-t)
                r=len(a)
                if not r:
                    continue
                b=min(permutations(t-s),key=lambda order:sum(d[x][y] for x,y in zip(a,order)))
                g=sum(diff[s-{x}|{y}] for x,y in zip(a,b))
                q=sum(d[a[i]][a[j]]+d[b[i]][b[j]]-d[a[i]][b[j]]-d[b[i]][a[j]]
                      for i,j in combinations(range(r),2))
                assert diff[t]==g+q
                assert 2*q <= eps*r*(r-1)
                counts[0]+=1
                for p in range(1,r+1):
                    assert 2*p*diff[t] <= 2*r*radius[p]+p*eps*r*(r-p)
                    counts[1]+=1
    return counts

if __name__=='__main__':
    total=[0,0,0]
    for n in range(2,6):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            d=graph_metric(n,[edge for j,edge in enumerate(edges) if mask>>j&1])
            if max(d[0])>n:
                continue
            a,b=check(d)
            total=[total[0]+1,total[1]+a,total[2]+b]
    print('Connected graphs, matched identities, radius bounds:',*total)
    for r in range(2,8):
        d=graph_metric(2*r,[(a,b) for a in range(r) for b in range(r,2*r)])
        assert defect(d)==2
        for p in range(1,r+1):
            # Use eta=p, giving integer right-side reward r-p+1.
            w=[0]*r+[r-p+1]*r
            base=value(range(r),d,w)
            gains=[value(s,d,w)-base for s in combinations(range(2*r),r)]
            assert max(gains)==r*(r-p)+r
            for t in range(r+1):
                s=list(range(r-t))+list(range(r,r+t))
                assert value(s,d,w)-base==t*(t-p+1)
                if t<=p:
                    assert value(s,d,w)-base<=p
    print('Sharp bipartite family checked for all 2 <= r <= 7 and 1 <= p <= r.')
