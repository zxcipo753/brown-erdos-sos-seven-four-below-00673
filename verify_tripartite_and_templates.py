"""Finite certificates for shadow matchings. Run with Python 3.12, optionally -O."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from random import Random


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def mask(points):
    return sum(1 << i for i in points)


def union(items):
    result = 0
    for item in items:
        result |= item
    return result


def raw_free(family, k=4):
    codes = [mask(e) for e in family]
    return all(union(group).bit_count() > k + 3 for group in combinations(codes, k))


def shadow(n, family):
    links = [dict() for _ in range(n)]
    for e in family:
        require(len(set(e)) == 3 and min(e) >= 0 and max(e) < n, "triple domain")
        for x, y, z in permutations(e):
            require(y not in links[x], "repeated pair in a linear fixture")
            links[x][y] = z
    return links, [set(row) for row in links]


def loose_triangles(family, links, neighbors):
    triples = {tuple(sorted(e)) for e in family}
    for x, nx in enumerate(neighbors):
        for y in nx:
            if y <= x:
                continue
            for z in nx & neighbors[y]:
                if z <= y or (x, y, z) in triples:
                    continue
                outside = (links[y][z], links[z][x], links[x][y])
                yield (x, y, z), outside


def sealed(family, links, ns):
    for center, outside in loose_triangles(family, links, ns):
        gaps = list(zip(center, outside)) + list(combinations(outside, 2))
        if len(set(center + outside)) != 6 or any(y in ns[x] for x, y in gaps):
            return False
    return True


def component_lengths(first, second, points):
    remaining = set(points)
    lengths = []
    while remaining:
        start = remaining.pop()
        stack = [start]
        vertices = degree_sum = 0
        while stack:
            x = stack.pop()
            vertices += 1
            for m in (first, second):
                if x in m:
                    degree_sum += 1
                    if m[x] in remaining:
                        remaining.remove(m[x])
                        stack.append(m[x])
        if degree_sum:
            edges = degree_sum // 2
            lengths.append((edges, vertices))
    return lengths


def four_checks(n, family, part=None, direct=False):
    links, ns = shadow(n, family)
    m = len(family)
    if direct:
        require(raw_free(family), "literal four-edge unions")
    require(sealed(family, links, ns), "induced six-point shadow of each loose triangle")
    loose = sum(1 for _ in loose_triangles(family, links, ns))
    sum_s = sum_common = nonedge_common = 0
    wedges_without_cross = 0
    for x in range(n):
        matching = [(u,v) for u,v in links[x].items() if u < v]
        for p,q in combinations(matching,2):
            hits = sum(v in ns[u] for u in p for v in q)
            require(hits <= 1, "one cross-pair per pair of link edges")
            wedges_without_cross += hits == 0
    pair_stats = Counter()
    for x,y in combinations(range(n),2):
        common = ns[x] & ns[y]
        inside = []
        for b in (x,y):
            inside.append({(u,v) for u in common if (v:=links[b][u]) in common and u<v})
        s = len(inside[0]) + len(inside[1])
        endpoints = [u for edges in inside for e in edges for u in e]
        require(len(set(endpoints)) == len(endpoints) == 2*s, "two-root internal matching")
        slack = len(common)-2*s
        require(slack >= 0, "two-root bound")
        if y in ns[x]:
            require(s == 0, "adjacent roots have no internal edge, including the common triple")
        else:
            nonedge_common += len(common)
        sum_s += s
        sum_common += len(common)
        if part and x//part == y//part:
            paths = component_lengths(links[x], links[y], ns[x] | ns[y])
            require(all(1 <= ell <= 3 and v == ell+1 for ell,v in paths), "two-symbol paths")
            require(slack == sum(ell == 2 for ell,v in paths), "exact path-length-two slack")
            require(s == sum(ell == 3 for ell,v in paths), "middle edges of three-edge paths")
            pair_stats[x//part,"S"] += s
            pair_stats[x//part,"C"] += len(common)
        elif part:
            require(s == 0, "different-part roots")
    require(sum_s == 3*loose, "oriented completion sum")
    degrees = [len(a) for a in ns]
    require(2*sum_common == sum(d*(d-1) for d in degrees), "common-neighbor normalization")
    require(2*nonedge_common == sum(d*d for d in degrees)-6*(loose+m)-sum(degrees),
            "off-diagonal nonedge sum")
    require(12*loose <= 2*nonedge_common, "global nonedge inequality")
    if part:
        for i in range(3):
            require(pair_stats[i,"S"] == loose, "one contribution per triangle and part")
    return loose, wedges_without_cross


def cell_graph(n, edges, base, grids=True):
    # Rotate the three roles; cells are ordered pairs from the other parts.
    grid = set()
    matches = defaultdict(list)
    for e in edges:
        color,x,y = (e[(base+j)%3] % n for j in range(3))
        grid.add((x,y))
        matches[color].append((x,y))
    adj = defaultdict(set)
    empty_edges = 0
    used = 0
    for mat in matches.values():
        for (x,y),(u,v) in combinations(mat,2):
            a,b = (x,v),(u,y)
            require(a != b and b not in adj[a], "unique opposite rectangle")
            require(not (a in grid and b in grid), "occupied cells form an independent set")
            empty_edges += a not in grid and b not in grid
            used += int(a in grid) + int(b in grid)
            adj[a].add(b)
            adj[b].add(a)
    for x,y in product(range(n),repeat=2):
        wanted = sum(any(i==x for i,j in es) and any(j==y for i,j in es)
                     for es in matches.values()) - int((x,y) in grid)
        require(len(adj[x,y]) == wanted, "cell degree")
    capacity = sum(comb(len(es),2) for es in matches.values())
    require(capacity == empty_edges + used, "exact deficit of the cell graph")
    triangles = 0
    if grids:
        owner = {p:k for k,es in matches.items() for p in es}
        for a in tuple(adj):
            for b in adj[a]:
                if b <= a:
                    continue
                for c in adj[a] & adj[b]:
                    if c <= b:
                        continue
                    triangles += 1
                    points = (a,b,c)
                    colors = []
                    for (x,y),(u,v) in combinations(points,2):
                        require(owner[x,v] == owner[u,y], "grid equal-color opposite cells")
                        colors.append(owner[x,v])
                    require(len(set(colors)) == 3 and sum(p in grid for p in points)<=1,
                            "six-edge grid and odd-cycle defect")
        require(triangles <= n*empty_edges, "one hole-hole edge hits every cell triangle")
    return used, empty_edges, triangles


def contracted(n, family, base):
    links, ns = shadow(3*n, family)
    p,q = (base+1)%3,(base+2)%3
    statistics = Counter()
    for root in range(base*n,(base+1)*n):
        pairs = sorted((a,links[root][a]) for a in ns[root] if a//n == p)
        size = len(pairs)
        arc = {}
        for i,(a,b) in enumerate(pairs):
            for j,(u,v) in enumerate(pairs):
                if i!=j and v in ns[a]:
                    k = links[a][v]
                    require(k//n == base and k!=root and u not in ns[k] and b not in ns[k],
                            "outside color avoids the opposite two endpoints")
                    arc[i,j] = k
        require(all((j,i) not in arc for i,j in arc), "contracted orientation")
        by = defaultdict(list)
        for edge,k in arc.items():
            by[k].append(edge)
        for edges in by.values():
            require(len(set(i for e in edges for i in e))==2*len(edges),"contracted color matching")
            for (r,s),(u,v) in combinations(edges,2):
                require((r,v) not in arc or (u,s) not in arc,"same-color crossed arcs")
                statistics["repeated"] += 1
        for i,j,k in combinations(range(size),3):
            if sum((u,v) in arc or (v,u) in arc for u,v in ((i,j),(j,k),(k,i)))!=3:
                continue
            cyclic = all(e in arc for e in ((i,j),(j,k),(k,i))) or all(e in arc for e in ((j,i),(k,j),(i,k)))
            statistics["cyclic" if cyclic else "transitive"] += 1
    return statistics


def colored_family(n, local):
    return [(a,n+b,2*n+c) for a,b,c in local]


def from_rows(n, rows):
    words=rows.split()
    require(len(words)==n and all(len(w)==n for w in words), "witness board dimensions")
    return colored_family(n,[(a,b,int(s,36)) for a,w in enumerate(words) for b,s in enumerate(w) if s!='.'])


BOARDS = {
    3: ".02 21. 1.0",
    4: "3.21 031. 21.0 .203",
    5: "2.04. 403.. 1..02 31..0 .2134",
    6: "31.5.. 453.2. .41302 1.50.4 0...53 20...5",
    7: "...3421 4...536 .32..04 .4.106. 054..1. 2.64.5. 36152.0",
    8: "3.76.54. ..4103.6 4650...2 .5.7.014 031.5267 .4237.0. 71.264.. 1..54.23",
    9: "837..6..0 .840..7.1 ..851..02 1..862..3 .2..873.4 ..3..8045 5..4..816 26..5..87 01234567.",
    10: "83...6..04 .840..7.1. ..85..902. 1..862..37 .2..893.4. ..3..80.51 5..4..8162 26.9...87. 01234567.9 .56.0..398",
    12: "5..86.7..31. ..3.85..049a 6b....917.23 .5.a96.0.b.7 0..3..4.1..5 836..1.a.9.. .152..0.6..8 ..79.8.34... .4b.0.a..256 9..b30....74 2.9.1b85a... .80..2.4.7a.",
    15: "e.dc2...a.86.54 bec.....7a.364. dc.b....987.4.3 .dbe.....9a.536 2..1.bdc6.4.... 021.bec.36...8. .1.0d.eb.43.... a.98..54...2..1 7a.9364....021. .8.754.3d...1.0 ..7a.536.d...02 6...a.98..1..dc ..4.7a8.02.be.. 5...98.7.10dc.b .5...97a1.2c.be",
    20: "h.fj......c.ae.7.59. jfi.......ead..958.. g..fh.....b..ac6..57 ig..f.....db..a86..5 .hgij......cbde.7689 2.04.h.fj.7.59...... 403..jfi..958....... 1..02g..fh6..57..... 31..0ig..f86..5..... .2134.hgij.7689..... c.ae.7.59......2.04. ead..958.......403.. b..ac6..57.....1..02 db..a86..5.....31..0 .cbde.7689......2134 .....c.ae.2.04.h.fj. .....ead..403..jfi.. .....b..ac1..02g..fh .....db..a31..0ig..f ......cbde.2134.hgij",
}


def degree_profiles(n,total):
    """Nonincreasing column degrees consistent with all rainbow biclique budgets."""
    caps = [comb(n,t)*(n//t) for t in range(n+1) if t>0]
    def rec(prefix,rest,cap):
        slots=n-len(prefix)
        if not slots:
            if rest==0: yield tuple(prefix)
            return
        for d in range(min(cap,rest), (rest+slots-1)//slots-1,-1):
            q,r=divmod(rest-d,slots-1) if slots>1 else (0,0)
            if any(sum(comb(v,t) for v in prefix)+comb(d,t)+(slots-1-r)*comb(q,t)+r*comb(q+1,t)>caps[t-1] for t in range(2,n+1)):continue
            yield from rec(prefix+[d],rest-d,d)
    return rec([],total,n)
@lru_cache(None)
def children(groups,d):
    if not groups:return (0,) if not d else ()
    g,*others=groups;rest=tuple(others)
    need=max(0,d-sum(p.bit_count() for p in rest))
    out=[];s=0
    for q in range(min(d,g.bit_count())+1):
        if q>=need:out.extend(s|x for x in children(rest,d-q))
        unused=g^s;s|=unused&-unused
    return tuple(out)
def boards(n,total):
    allrows=(1<<n)-1
    subs=[]
    pop=[s.bit_count() for s in range(1<<n)]
    for m in range(1<<n):
        s=m;ss=[]
        while s:
            if pop[s]>=2:ss.append(s)
            s=(s-1)&m
        subs.append(ss)
    for profile in degree_profiles(n,total):
        counts=[0]*(1<<n)
        def rec(cols,groups):
            l=len(cols)
            if l==n:
                yield cols;return
            d=profile[l]
            # Rows initially indistinguishable retain their earlier column memberships.
            for mask in children(groups,d):
                if l and d==profile[l-1] and mask<cols[-1]:continue
                if any((counts[s]+1)*pop[s]>n for s in subs[mask]):continue
                for s in subs[mask]:counts[s]+=1
                new=tuple(sorted(q for g in groups for q in (g&mask,g&~mask) if q))
                yield from rec(cols+(mask,),new)
                for s in subs[mask]:counts[s]-=1
        yield from rec((),(allrows,))
def color_board(n,cols):
    cells=[(i,j) for j,mask in enumerate(cols) for i in range(n) if mask>>i&1]
    m=len(cells);conf=[[] for p in cells]
    for i,(a,b) in enumerate(cells):
        for j,(x,y) in enumerate(cells[:i]):
            if cols[b]>>x&1 and cols[y]>>a&1:
                conf[i].append(j);conf[j].append(i)
    masks=[(1<<n)-1]*m
    row=[[-1]*n for i in range(n)]; col=[[-1]*n for i in range(n)]
    def visit(opened,used):
        if not opened:return True
        allowed=(1<<min(n,used+1))-1
        v=min(opened,key=lambda i:((masks[i]&allowed).bit_count(),-len(conf[i])))
        a,b=cells[v];opts=masks[v]&allowed
        while opts:
            bit=opts&-opts;opts-=bit;k=bit.bit_length()-1
            ok=True
            for j in range(used):
                if j==k:continue
                length=1
                for side,point in ((0,a),(1,b)):
                    nextcolor=j
                    while length<4:
                        point=(row,col)[side][nextcolor][point]
                        if point<0:break
                        length+=1;side^=1;nextcolor=j if nextcolor==k else k
                if length>=4:ok=False;break
            if not ok:continue
            changed=[i for i in conf[v] if masks[i]&bit]
            for i in changed:masks[i]^=bit
            row[k][a]=b;col[k][b]=a
            if visit(opened-{v},max(used,k+1)):return True
            row[k][a]=col[k][b]=-1
            for i in changed:masks[i]|=bit
        return False
    return visit(set(range(m)),0)


def finite_cap(n):
    def permits(m):
        d,r = divmod(m,n)
        if 3*((n-r)*d*d+r*(d+1)**2) > (2*n+1)*m:
            return False
        return all((n-r)*comb(d,t)+r*comb(d+1,t) <= comb(n,t)*(n//t) for t in range(2,n+1))
    return max(m for m in range(n*n+1) if permits(m))


def greedy(n, candidates, predicate, seed):
    items = list(candidates)
    Random(seed).shuffle(items)
    kept = []
    for e in items:
        trial = kept+[e]
        if predicate(trial):
            kept = trial
    return kept


def linear_free(n, family):
    seen = set()
    for e in family:
        for pair in combinations(sorted(e),2):
            if pair in seen:
                return False
            seen.add(pair)
    links,ns = shadow(n,family)
    return sealed(family,links,ns)


def arithmetic(n, slopes):
    return colored_family(n,[(x,(x+d)%n,(x+2*d)%n) for x in range(n) for d in slopes])


def baseline_examples():
    grid=[tuple(3*i+j for j in range(3)) for i in range(3)]
    grid += [tuple(3*i+j for i in range(3)) for j in range(3)]
    small={
        7:[(0,1,2),(0,3,4),(1,3,5)],
        8:[(0,1,2),(0,3,4),(1,3,5),(2,6,7)],
        9:grid, 10:grid+[(0,4,9)], 11:grid+[(0,4,9),(1,3,10),(8,9,10)],
        12:[(0,1,2),(0,3,4),(1,3,5),(0,6,7),(2,6,8),(1,9,10),(2,9,11),
            (3,8,11),(4,7,9),(4,8,10),(5,6,10),(5,7,11)],
        13:[(i,(i+1)%13,(i+4)%13) for i in range(13)],
        14:[(0,1,4),(0,3,13),(0,6,12),(1,2,5),(1,7,13),(2,3,6),(2,4,10),
            (3,8,11),(4,8,9),(4,11,12),(5,6,9),(5,11,13),(6,7,8),(7,10,12),(9,10,13)]}
    small[15]=small[14]+[(1,8,14),(3,10,14),(5,12,14)]
    require([len(es) for es in small.values()]==[3,4,6,7,9,12,13,15,18],"baseline unpartite extremizers")
    return small


def tournament_lift(d, arcs):
    # One private color per arc. The distinguished color is 0 in the first part.
    n=max(d,len(arcs)+1)
    local=[(0,i,i) for i in range(d)]+[(k,i,j) for k,(i,j) in enumerate(arcs,1)]
    return n,colored_family(n,local)


def four_examples():
    for n,es in baseline_examples().items():
        four_checks(n,es,direct=True)
    for n in (9,12,15,18):
        for seed in range(2):
            es=greedy(n,combinations(range(n),3),lambda hs:linear_free(n,hs),971*n+seed)
            four_checks(n,es,direct=True)
            used={tuple(sorted(e)) for e in es}
            require(all(not linear_free(n,es+[e]) for e in combinations(range(n),3) if e not in used),
                    "inclusion-maximal random example")
    n3 = from_rows(3,BOARDS[3])
    require(any(cell_graph(3,n3,i)[2] for i in range(3)) or
            cell_graph(3,colored_family(3,list(permutations(range(3)))),0)[2]>0,
            "actual cell triangle positive control")
    stats=Counter()
    for n,rows in BOARDS.items():
        es=from_rows(n,rows)
        loose,missing=four_checks(3*n,es,n,direct=n<=8)
        totals=[cell_graph(n,es,b) for b in range(3)]
        require(all(l==loose for l,_,_ in totals) and sum(h for _,h,_ in totals)==missing,
                "all three cell-graph deficits")
        for b in range(3):
            stats.update(contracted(n,es,b))
    require(all(stats[x]>0 for x in ("cyclic","transitive","repeated")), "colored tournament controls")
    # Every tournament on four vertices, and one larger deterministic tournament.
    for bits in range(64):
        arcs=[(i,j) if bits>>k&1 else (j,i) for k,(i,j) in enumerate(combinations(range(4),2))]
        n,es=tournament_lift(4,arcs)
        four_checks(3*n,es,n,direct=True)
        _,ns=shadow(3*n,es)
        require(all((2*n+j in ns[n+i])==((i,j) in arcs) for i,j in permutations(range(4),2)),
                "every prescribed root orientation realized")
    d=7
    n,es=tournament_lift(d,[(i,j) for i,j in permutations(range(d),2) if (j-i)%d in (1,2,4)])
    four_checks(3*n,es,n,direct=True)
    # Two different outer centers can have a crossed shadow edge.
    es=colored_family(4,[(0,0,0),(1,0,1),(0,1,1),(2,0,2),(0,2,2),(1,2,3)])
    four_checks(12,es,4,direct=True)
    # The triangular prism has two loose triangles with exactly the same three outside vertices.
    prism=colored_family(3,[(0,i,i) for i in (1,2)]+[(i,0,i) for i in (1,2)]+[(i,i,0) for i in (1,2)])
    four_checks(9,prism,3,direct=True)
    links,ns=shadow(9,prism)
    counts=Counter(tuple(sorted(o)) for _,o in loose_triangles(prism,links,ns))
    require(counts[(0,3,6)]==2,"opposite empty triple can have multiple preimages")
    # Completion maps for a genuine no-carry sphere and for cyclic difference sets.
    sphere=[sum(a*3**j for j,a in enumerate(digits)) for digits in product((0,1),repeat=4) if sum(digits)==2]
    for n,ds in [(7,[0,1]),(11,[0,1,3,4]),(73,sphere)]:
        require(all((x+y-2*z)%n or x==z==y for x,y,z in product(ds,repeat=3)), "cyclic AP-free set")
        es=arithmetic(n,ds)
        loose,_=four_checks(3*n,es,n,direct=(n==7))
        require(loose==0,"RS construction has no loose triangles")
        used,_,_=cell_graph(n,es,0,grids=False)
        require(used==0,"RS cell triangles have no occupied endpoints on cell edges")
    for n in (5,7,9):
        for bits in range(1<<n):
            ds=[i for i in range(n) if bits>>i&1]
            es=arithmetic(n,ds)
            ap=any(x!=z and (x+y-2*z)%n==0 for x,y,z in product(ds,repeat=3))
            require(linear_free(3*n,es)==(not ap),"translation-invariant slope equivalence")
    for n in (5,7,9):
        parent=colored_family(n,[(a,b,(a+b)%n) for a,b in product(range(n),repeat=2)])
        require(not linear_free(3*n,parent),"full group table negative control")
        for seed in (41,83):
            es=greedy(3*n,parent,lambda hs:linear_free(3*n,hs),seed)
            four_checks(3*n,es,n,direct=len(es)<=45)
    group=list(permutations(range(3)))
    es=colored_family(6,[(i,j,group.index(tuple(p[q[t]] for t in range(3))))
                         for i,p in enumerate(group) for j,q in enumerate(group)])
    four_checks(18,greedy(18,es,lambda hs:linear_free(18,hs),507),6,direct=True)
    print("Four-edge configurations, grids, tournament lifts, arithmetic and nonabelian controls passed.")


def check_boards():
    best={}
    for n,words in BOARDS.items():
        es=from_rows(n,words)
        require(len(es)<=finite_cap(n),"degree and biclique upper bound")
        best[n]=len(es)
    require(all(best[n]==finite_cap(n) for n in (3,4,5)),"analytic small maxima")
    counts={}
    for n in (6,7,8):
        count=0
        for cols in boards(n,best[n]+1):
            count+=1
            require(not color_board(n,cols),"a purported upper threshold is feasible")
        counts[n]=count
    require(counts=={6:436,7:42,8:0},"exhaustive shadow-board counts")
    for n in (3,4,5,6,7,8):
        es=from_rows(n,BOARDS[n])
        cols=tuple(mask(a for a,b,c in es if b==n+j) for j in range(n))
        require(color_board(n,cols),"coloring search positive control on an optimum")
    print("Exact balanced maxima for N=3..8:",[best[n] for n in range(3,9)])
    print("Witness sizes:",best)
    print("Integer analytic caps:",{n:finite_cap(n) for n in BOARDS})


def components(n, edges, f):
    projected=[(e,e&~f) for e in edges if (e&f).bit_count()==1]
    left=((1<<n)-1)^f
    while left:
        points=left&-left
        while True:
            grown=points | union(p for _,p in projected if p&points)
            if grown==points:
                break
            points=grown
        left^=points
        yield points,frozenset(e for e,p in projected if p&points)


def closure(edges, seed):
    while True:
        grown=seed | union(e for e in edges if (e&seed).bit_count()>=2)
        if grown==seed:
            return seed
        seed=grown


def tree_shapes(r):
    # Attach a leaf in every possible position. Rooted-parenthesis encodings
    # at all possible roots distinguish unrooted tree isomorphism types.
    trees=[[]]
    for n in range(1,r):
        shapes={}
        for old in trees:
            for v in range(n):
                tree=old+[(v,n)]
                adj=[[] for _ in range(n+1)]
                for x,y in tree:
                    adj[x].append(y)
                    adj[y].append(x)
                def code(x,parent):
                    return '('+''.join(sorted(code(y,x) for y in adj[x] if y!=parent))+')'
                shapes.setdefault(min(code(x,-1) for x in range(n+1)),tree)
        trees=list(shapes.values())
    return trees


def old_loss(r):
    return F(4*(r-3),r*(r-1)*(7*r-12))


def new_loss(r):
    return F(r-2,r*(r*r-r+2))


def tree_checks():
    counts={}
    for r in (4,5,6,7):
        shapes=tree_shapes(r)
        require(len(shapes)=={4:2,5:3,6:6,7:11}[r],"unlabelled tree counts")
        count=0
        min_ratio=None
        for tree in shapes:
            for colors in product(range(3),repeat=r-1):
                es=[7]+[(1<<c)|(8<<a)|(8<<b) for (a,b),c in zip(tree,colors)]
                support=union(es)
                projs={f:list(components(r+3,es,f)) for f in es}
                full=[f for f in es if any(s.bit_count()==r and len(edges)==r-1
                                           for s,edges in projs[f])]
                require(full,"the initial root is full")
                u=len(full)
                if r>=5:
                    require(1<=u<=3,"at most three full roots")
                if r>=5 and u==3:
                    require(not (full[0]&full[1]&full[2]) and union(full).bit_count()==6,"loose full roots")
                paid=[]
                for f in set(es)-set(full):
                    seed=min(full)
                    starts=seed&~f
                    component=next((s,labels) for s,labels in projs[f] if s&starts)
                    s,labels=component
                    require(all(closure(es,f|(1<<x))==support for x in range(r+3) if s>>x&1),
                            "charged component recovers its block")
                    paid.append((s.bit_count(),len(labels)))
                    if r>=5 and u==3:
                        require((s.bit_count(),len(labels))==(4,3),"four-vertex re-rooted path")
                count+=1
                if any(t>=s for s,t in paid):
                    continue
                flags=r*u+sum(s for s,t in paid)
                loss=sum((F(r-1,r)*s-t for s,t in paid),F(0))
                ratio=loss/flags
                min_ratio=ratio if min_ratio is None else min(ratio,min_ratio)
                if r>=6 or (r==4 and u<=2):
                    require(ratio>=new_loss(r),"component-weighted density loss")
        counts[r]=(count,min_ratio)
    require(counts[5][1]==F(2,115) and counts[6][1]==F(1,48),"exact five/six-vertex template losses")
    require(counts[7][1]==F(6,301),"seven-vertex template minimum")
    for r in range(6,251):
        require(old_loss(r)<new_loss(r)<=F(1,r*(r-1)),"strict gain for all tested r")
        require(F((r-3)*(r-4),r*(7*r-12))>=new_loss(r),"three-root class")
        require((F(r-1,r)-new_loss(r))/9==F(r*r-2*r+2,9*(r*r-r+2)),"closed form")
    print("Colored rooted trees and minimum charged deficits:",counts)


def rectangle_tests(n, es, links, ns):
    r_total=0
    oriented=[list(L.items()) for L in links]
    for mat in oriented:
        r_total+=sum(a!=u and a!=v and v in ns[a] and j in ns[u]
                     for a,j in mat for u,v in mat)
    rng=Random(75*n+len(es))
    for trial in range(4):
        anchors=[rng.randrange(n) for _ in range(4)]
        by=defaultdict(set)
        for i in range(n):
            by[tuple(z in ns[i] for z in anchors)].add(i)
        inside_r=diag=0
        for sig,I in by.items():
            J={y for y in range(n) if sum(v*(1-2*(z in ns[y])) for v,z in zip(sig,anchors))>=trial-1}
            entries=sum(len(ns[x]&J) for x in I)
            holes=len(I)*len(J)-entries
            crossmiss=recip=same=square=0
            for mat in oriented:
                take=[(a,j) for a,j in mat if a in I and j in J]
                square+=len(take)**2
                for a,j in take:
                    for u,v in take:
                        if a==u or a==v:
                            same+=1
                        else:
                            recip+=(v in ns[a] and j in ns[u])
                            crossmiss+=(v not in ns[a])+(j not in ns[u])
            require(entries**2<=n*square and square<=same+recip+crossmiss and
                    crossmiss<=2*len(I)*holes,"finite rectangle comparison")
            inside_r+=recip
            diag+=same
        require(inside_r<=r_total and diag<=2*n*n,"disjoint rectangle budgets")
    return r_total


def five_checks(n, family):
    require(raw_free(family,5),"five-edge hypothesis")
    links,ns=shadow(n,family)
    es=[mask(e) for e in family]
    small=cyclic=bad=full=isolated=0
    sails=set()
    for f in es:
        for pts,labels in components(n,es,f):
            v,t=pts.bit_count(),len(labels)
            require(t<=3,"five-edge projection component size")
            if t>=v:
                cyclic+=v
            elif v<4:
                small+=v
                isolated+=int(v==1)
            else:
                group=labels|{f}
                full+=1
                if any(not (a&b) for a,b in combinations(group,2)):
                    bad+=1
                else:
                    sails.add(group)
    flags=(n-3)*len(es)
    require(4*full+small+cyclic==flags and full-bad==4*len(sails),"five-edge flag partition")
    require(4*bad<=3*(small+cyclic),"non-sail charge")
    deg=[len(N) for N in ns]
    t_num=sum(len(ns[x]&ns[y]) for x in range(n) for y in ns[x])
    require(8*t_num<=48*len(es)+9*flags+192*(small+cyclic),"sail triangle budget")
    missed=0
    for x,y in permutations(range(n),2):
        if y in ns[x]:
            continue
        c=len(ns[x]&ns[y])
        val=sum(u<v and u not in ns[y] and v not in ns[y] for u,v in links[x].items())
        require(deg[x]//2-c<=val,"codegree deficit at a missing pair")
        missed+=val
    require(missed==3*isolated,"missed flags at nonedges")
    require(sum(deg[x]//2-len(ns[x]&ns[y]) for x in range(n) for y in ns[x])==
            sum(d*d for d in deg)//2-t_num,"edgewise signed deficit identity")
    reciprocal=rectangle_tests(n,es,links,ns)
    require(reciprocal<=12*(bad+cyclic),"reciprocal witnesses")
    return len(sails),reciprocal


def graphon_checks():
    W=[[F(i!=j,2) for j in range(3)] for i in range(3)]
    code=[[sum(W[i][z]*W[j][z] for z in range(3))/3 for j in range(3)] for i in range(3)]
    p=sum(map(sum,W))/9
    h2=sum(sum(row)**2 for row in W)/27
    t=sum(W[i][j]*code[i][j] for i,j in product(range(3),repeat=2))/9
    C4=sum(x*x for row in code for x in row)/9
    K23=sum(x**3 for row in code for x in row)/9
    require((p,h2,t,C4,K23)==(F(1,3),F(1,9),F(1,36),F(1,72),F(5,2592)),"tripartite graphon flags")
    require(2*t<h2-t and 4*t==h2 and t-h2+p/4==0,"slacks at the equality kernel")
    # Exact scalar margins for the sampling proof. Work with K*epsilon directly.
    s=2**18
    keps=F(1,2**20)
    eps_upper=F(1,2**30)
    p_lo=F(1,2)-eps_upper
    require(p_lo*p_lo/2-F(3,32)-36*eps_upper>F(1,40),"positive signed edge deficit")
    require(2*(F(1,40)-F(1,64))>F(1,64),"mass of good edges")
    require(2*s*F(1,128)**2==32 and F(8,3)**32>2**41,"Hoeffding bound using exp(1)>8/3")
    eta=F(1,2**40)
    # Sharper auxiliary upper bound on epsilon is available because K is huge.
    require(192*F(3,2)*F(1,2**40)+eta<F(1,2**20),"few holes")
    require(F(27,2)*keps<F(1,2**16),"reciprocal contribution after multiplying by K")
    require(F(1,64)-eta>F(1,128) and
            2*F(1,2**20)<F(1,512)**2 and F(1,512)+F(1,256)<F(1,128),
            "incompatible rectangle estimates")
    require((F(3,4)-new_loss(4))/9==F(5,63),"tripartite five-edge coefficient")
    require((F(6,7)-F(6,301))/9==F(4,43),"eight-edge coefficient")



def private_flags():
    profiles=Counter()
    for tree in tree_shapes(5):
        for coloring in product(range(3),repeat=4):
            es=[7]+[(1<<c)|(8<<a)|(8<<b) for (a,b),c in zip(tree,coloring)]
            if any((a&b).bit_count()>1 for a,b in combinations(es,2)):
                continue
            ps={f:list(components(8,es,f)) for f in es}
            roots={f for f in es if any(p.bit_count()==5 and len(t)==4 for p,t in ps[f])}
            sizes=[]
            qualified=[]
            for f in set(es)-roots:
                paid=next(p for p,t in ps[f] if p&(min(roots)&~f))
                sizes.append(paid.bit_count())
                for point,labels in ps[f]:
                    if labels:
                        continue
                    good=False
                    for a,b,c in combinations(es,3):
                        V=a|b|c
                        inner=(a&b)|(a&c)|(b&c)
                        tips=V^inner
                        good |= (V.bit_count()==6 and (tips&f).bit_count()==2 and
                                 bool(tips&point) and not (inner&~paid))
                    if good:
                        qualified.append((f,point))
            u=len(roots)
            flags=5*u+sum(sizes)+F(len(qualified),3)
            cost=sum((1-F(v,5) for v in sizes),F(0))+F(4*len(qualified),15)
            require(cost>=F(14,355)*flags,"six-edge protected isolated flags")
            profiles[u,tuple(sorted(sizes)),len(qualified)]+=1
    require(profiles=={(3,(4,4),2):18,(2,(3,4,4),2):12,(1,(3,3,4,4),2):6},
            "all linear four-edge projected tree colorings")
    require((F(4,5)-F(14,355))/9==F(6,71)<F(2,23),"six-edge rational")
    cluster=[(0,1,2),(0,3,4),(1,4,5),(0,5,6),(1,6,7)]
    f=(0,3,4)
    def glue(perms):
        es=list(cluster)
        for i,p in enumerate(perms,1):
            relabel=dict(zip(f,p))
            relabel[7]=7
            relabel.update({v:v+8*i for v in range(7) if v not in f})
            es.extend(tuple(relabel[x] for x in e) for e in cluster if e!=f)
        return es
    require(not raw_free(glue([f]),6),"two identical pairs of tips force six on nine")
    require(raw_free(glue([(0,4,3),(3,0,4)]),6),"three distinct tip pairs at one isolated flag")
    print("Six-edge protected-flag table:",dict(sorted(profiles.items())))


def diamond_budget(n,family):
    require(raw_free(family,6),"six-edge diamond fixture")
    es=[mask(e) for e in family]
    used=set()
    diamonds=[]
    for a,b in combinations(es,2):
        if (a&b).bit_count()==2 and a not in used and b not in used:
            used.update((a,b))
            diamonds.append((a|b,a))
    require(all((a&b).bit_count()<=1 for a,b in combinations(set(es)-used,2)),"diamond deletion")
    for a,b in combinations(range(n),2):
        require(sum(bool(p>>a&1) and bool(p>>b&1) for p,_ in diamonds)<=2,"diamond pair multiplicity")
    packed=[]
    for p,f in diamonds:
        if all((p&q).bit_count()<=1 for q,_ in packed):
            packed.append((p,f))
    require(len(diamonds)<=7*len(packed),"linear four-block extraction")
    require(all((a[1]|b[1]|c[1]).bit_count()>=7 for a,b,c in combinations(packed,3)),
            "six-edge linearization RS input")
    return len(diamonds)


def substitution_test():
    four=from_rows(4,BOARDS[4])
    five=from_rows(5,BOARDS[5])
    local=lambda f,n:[tuple(v%n for v in e) for e in f]
    for t,small in [(4,four),(5,five)]:
        es=colored_family(4*t,[tuple(x*t+y for x,y in zip(a,b)) for a in local(four,4) for b in local(small,t)])
        require(linear_free(12*t,es),"independent tripartite substitution check")
        require(len(es)==(144 if t==4 else 192),"explicit product size")
    n=9
    es=colored_family(n,[(x,(x+a)%8,(x+b)%8) for x in range(8) for a,b in ((1,3),(2,7),(5,6))]
                      +[(8,i,i) for i in range(8)]+[(i,8,i) for i in range(8)]+[(i,i,8) for i in range(8)])
    require(len(es)==48 and linear_free(27,es),"explicit nine-by-nine infinity construction")



def binary_geometry(d):
    n=1<<d
    lines=sorted({tuple(sorted((x,y,x^y))) for x,y in combinations(range(1,n),2)})
    planes=sorted({tuple(sorted((0,x,y,z,x^y,x^z,y^z,x^y^z)))
                   for x,y,z in combinations(range(1,n),3) if x^y^z})
    return lines,planes


def insert_parity(basis,equation):
    # Bit zero is the right side. Higher bits are coefficient columns.
    while equation>1:
        pivot=equation.bit_length()-1
        if pivot not in basis:
            basis[pivot]=equation
            return True
        equation ^= basis[pivot]
    return equation==0


def plane_orientations():
    lines,planes=binary_geometry(4)
    systems=[]
    all_equations=set()
    good_board=None
    for plane in planes:
        local=[line for line in lines if set(line)<=set(plane)]
        good=[]
        for bits in range(128):
            ordinary=set()
            for j,(a,b,c) in enumerate(local):
                if bits>>j&1:
                    b,c=c,b
                ordinary.update(((a,b),(b,c),(c,a)))
            squares={frozenset(((x,y),(x^h,y),(x,y^h),(x^h,y^h)))
                     for x,y in ordinary for h in plane if h and
                     (x^h,y) in ordinary and (x,y^h) in ordinary and (x^h,y^h) in ordinary}
            if squares:
                require(len(squares)==3 and len(set().union(*squares))==12,
                        "three disjoint ordinary intercalates in each bad plane")
            else:
                good.append(bits)
                if plane==tuple(range(8)):
                    good_board=ordinary|{(x,0) for x in plane if x}|{(0,x) for x in plane if x}|{(x,x) for x in plane if x}
        require(len(good)==16,"good Fano orientations")
        basis={}
        for subset in range(1,128):
            values={(word&subset).bit_count()%2 for word in good}
            if len(values)==1:
                eq=sum(2<<lines.index(line) for j,line in enumerate(local) if subset>>j&1)|values.pop()
                all_equations.add(eq)
                require(insert_parity(basis,eq),"consistent local affine equations")
        require(len(basis)==3,"the affine constraints describe all 16 good assignments")
        systems.append(tuple(basis.values()))
    require(good_board is not None and len(good_board)==42,"dimension-three construction")
    es=colored_family(8,[(x,y,x^y) for x,y in sorted(good_board)])
    l,gaps=four_checks(24,es,8,direct=True)
    require((l,gaps)==(91,0),"simultaneously saturated Boolean example")
    certificate=[(5,6,11,12),(3,5,19,20),(3,6,27,28),(7,11,19,27),(7,12,20,28)]
    xor=0
    for cols in certificate:
        eq=sum(2<<i for i in cols)|1
        require(eq in all_equations,"displayed inconsistent parity circuit")
        xor ^= eq
    require(xor==1,"five parity equations sum to 0 = 1")
    compatible=Counter()
    def extend(i,k,basis):
        if i==len(systems):
            compatible[k]+=1
            return
        extend(i+1,k,basis)
        extra=basis.copy()
        if all(insert_parity(extra,eq) for eq in systems[i]):
            extend(i+1,k+1,extra)
    extend(0,0,{})
    require(dict(compatible)==dict(enumerate((1,15,105,455,1365,2835,3325,1395,135))),
            "compatible subfamilies of the 15 planes")
    require(F(1,2)*(1-F(7,105))==F(7,15),"orientation-family density cap")
    print("Binary orientations: 16 good local signs, at most 8 compatible planes of 15.")


def main():
    graphon_checks()
    plane_orientations()
    four_examples()
    check_boards()
    tree_checks()
    private_flags()
    substitution_test()
    examples=[(7,[(0,1,2),(0,3,4),(0,5,6),(1,3,5)]),
              (7,[(0,1,2),(0,3,4),(1,4,5),(2,3,6)]),
              (6,[(0,1,2),(0,3,4),(1,4,5),(2,3,5)])]
    examples+=list(baseline_examples().items())
    for n in (9,11,13,15):
        def eligible(es):
            return all(len(set(e)&set(g))<=1 for e,g in combinations(es,2)) and raw_free(es,5)
        for seed in range(2):
            examples.append((n,greedy(n,combinations(range(n),3),eligible,853*n+seed)))
    checks=[five_checks(n,es) for n,es in examples]
    require(any(a for a,_ in checks) and any(b for _,b in checks),"sail and reciprocal positive controls")
    diamonds=[(0,1,2),(0,1,3),(3,4,5),(3,4,6),(7,8,9),(7,8,10)]
    require(diamond_budget(11,diamonds)==3,"nonlinear positive control at six edges")
    print("Five-edge fixtures:",len(checks),"including positive and negative rectangle margins.")
    print("PASS")


if __name__=="__main__":
    main()
