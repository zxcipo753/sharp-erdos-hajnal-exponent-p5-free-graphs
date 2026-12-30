#!/usr/bin/env python3
"""Exact checks for The sharp Erdos-Hajnal exponent for the five-vertex path.

Run with python3 -B verify.py. Only the Python standard library is needed.
A graph is a tuple of open-neighborhood bit masks. Subsets are bit masks
on the same vertex set. All tests use integers or fractions.

The census verifies the weighted inequality through order seven by testing
positive extreme points after support reduction. The recursive construction
is also exercised on specific inputs and its final colorings are checked
directly. The proofs for arbitrary graphs and real weights are in main.tex.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O")
Z = Q(0)
stats = Counter()


def bits(s):
    while s:
        z = s & -s
        yield z.bit_length() - 1
        s ^= z


def subs(s):
    t = s
    while t:
        yield t
        t = (t - 1) & s
    yield 0


def full(g):
    return (1 << len(g)) - 1


def graph(n, edges):
    a = [0] * n
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        a[i] |= 1 << j
        a[j] |= 1 << i
    return tuple(a)


def comp(g):
    return tuple(full(g) ^ (1 << i) ^ x for i, x in enumerate(g))


def clique(g, s):
    return all((s ^ (1 << v)) & ~g[v] == 0 for v in bits(s))


def stable(g, s):
    return all((s & g[v]) == 0 for v in bits(s))


def module(g, h, s):
    return s & h == s and all(g[v] & s in (0, s) for v in bits(h ^ s))


def components(g, h):
    out = []
    while h:
        a = h & -h
        old = 0
        while old != a:
            frontier = a ^ old
            old = a
            for v in bits(frontier):
                a |= g[v] & h
        out.append(a)
        h ^= a
    return out


def free5(g):
    # A connected 5-set with this degree sequence is exactly a P5.
    for c in combinations(range(len(g)), 5):
        s = sum(1 << v for v in c)
        deg = sorted(bin(g[v] & s).count("1") for v in c)
        if deg == [1, 1, 2, 2, 2] and len(components(g, s)) == 1:
            return False
    return True


def row_property(g):
    h = full(g)
    for i in range(len(g)):
        b = h ^ g[i]
        for j in bits(g[i] | (1 << i)):
            for d in components(g, b & ~g[j]):
                if not module(g, b, d):
                    return False
    return True


def canon(g):
    # Order by degree and neighbor-degree multiset. Exhaust all residual ties.
    d = [bin(x).count("1") for x in g]
    groups = defaultdict(list)
    for v, x in enumerate(g):
        groups[d[v], tuple(sorted(d[w] for w in bits(x)))].append(v)
    best = None
    for parts in product(*(permutations(groups[t]) for t in sorted(groups))):
        p = sum(parts, ())
        code = tuple(sum(1 << j for j, v in enumerate(p) if g[u] >> v & 1)
                     for u in p)
        if best is None or code < best:
            best = code
    return best


def census():
    graphs = {()}
    yield 0, [()]
    for n, count in enumerate((1, 2, 4, 11, 34, 156, 1044), 1):
        # Every graph can be obtained by adjoining a vertex to a smaller one.
        graphs = {canon(tuple(x | (((s >> i) & 1) << (n-1))
                              for i, x in enumerate(g)) + (s,))
                  for g in graphs for s in subs(full(g))}
        assert len(graphs) == count
        yield n, sorted(graphs)


def sum_on(w, s):
    return sum((w[v] for v in bits(s)), Z)


def ships(r, c, can):
    # Alternating paths for the supply lemma. can[j] lists destinations.
    a, b = len(r), len(c)
    out = [[Z] * b for _ in r]
    need, cap = list(r), list(c)
    while any(need):
        q = deque(i for i in range(a) if need[i])
        parent = {i: None for i in q}
        end = None
        while q:
            v = q.popleft()
            if v < a:
                nxt = [a+j for j in range(b) if (can[j] >> v) & 1]
            else:
                j = v - a
                if cap[j]:
                    end = v
                    break
                nxt = [i for i in range(a) if out[i][j]]
            for u in nxt:
                if u not in parent:
                    q.append(u)
                    parent[u] = v
        if end is None:
            cut = sum(1 << i for i in parent if i < a)
            assert sum_on(r, cut) > sum(t for s, t in zip(can, c) if s & cut)
            return None
        amt, v = cap[end-a], end
        while parent[v] is not None:
            u = parent[v]
            if v < a:
                amt = min(amt, out[v][u-a])
            v = u
        amt = min(amt, need[v])
        assert amt > 0
        need[v] -= amt
        cap[end-a] -= amt
        v = end
        while parent[v] is not None:
            u = parent[v]
            if u < a:
                out[u][v-a] += amt
            else:
                out[v][u-a] -= amt
                stats["reverse"] += 1
            v = u
    assert [sum(row) for row in out] == list(r)
    assert all(0 <= out[i][j] and (not out[i][j] or can[j] >> i & 1)
               for i in range(a) for j in range(b))
    assert all(sum(row[j] for row in out) <= c[j] for j in range(b))
    return out


class Certificates:
    def __init__(self, g):
        self.g = g
        self.h = full(g)
        self.cliques = [s for s in subs(self.h) if clique(g, s)]
        self.mem = {}
        self.qmem = {}

    def cl(self, h):
        if h not in self.qmem:
            self.qmem[h] = [s for s in self.cliques if s & h == s]
        return self.qmem[h]

    def allocate(self, h, d, labels):
        # A label is (support, capacity). Return one column vector per label.
        pieces, idx = [], []
        for j, (s, c) in enumerate(labels):
            for t in components(self.g, s):
                assert module(self.g, h, t)
                pieces.append((t, c))
                idx.append(j)
        ans = [[Z] * len(d) for _ in labels]
        for j, col in zip(idx, self.modules(h, d, pieces)):
            for v in bits(h):
                ans[j][v] += col[v]
        self.check_alloc(h, d, labels, ans)
        return ans

    def check_alloc(self, h, d, labels, ans):
        assert len(labels) == len(ans)
        assert all(sum(col[v] for col in ans) == d[v] for v in bits(h))
        for (s, c), col in zip(labels, ans):
            assert s & h == s and c >= 0
            assert all(x >= 0 and (not x or s >> v & 1) for v, x in enumerate(col))
            assert all(sum_on(col, q) <= c for q in self.cl(h))

    def modules(self, h, d, labs):
        g = self.g
        assert all(module(g, h, s) for s, _ in labs)
        for q in self.cl(h):
            assert sum_on(d, q) <= sum(c for s, c in labs if s & q)
        out = [[Z] * len(d) for _ in labs]
        parts = components(g, h)
        if len(parts) != 1:
            stats["disconnected"] += 1
            for t in parts:
                cols = self.modules(t, d, [(s & t, c) for s, c in labs])
                for row, col in zip(out, cols):
                    for v in bits(t):
                        row[v] = col[v]
        elif h & (h-1) == 0:
            v, = bits(h)
            need = d[v]
            for row, (s, c) in zip(out, labs):
                if s & h:
                    row[v] = min(need, c)
                    need -= row[v]
            assert need == 0
        else:
            parts = components(comp(g), h)
            join = len(parts) > 1
            if join:
                stats["join"] += 1
            else:
                stats["connected_both"] += 1
                parts = []
                # Submasks in decreasing order, supersets first.
                for s in subs(h):
                    if s and s != h and module(g, h, s) and not any(
                            s & p == s for p in parts):
                        parts.append(s)
            assert len(parts) >= 2 and sum(parts) == h
            assert all(module(g, h, t) for t in parts)
            assert all(not s & t for s, t in combinations(parts, 2))
            local = [[j for j, (s, _) in enumerate(labs) if s and s & t == s]
                     for t in parts]
            glob = [j for j, (s, _) in enumerate(labs) if s and
                    not any(j in loc for loc in local)]
            caps = [labs[j][1] for j in glob]
            allowed = []
            for j in glob:
                s = labs[j][0]
                assert all(s & t in (0, t) for t in parts)
                allowed.append(sum(1 << i for i, t in enumerate(parts) if s & t))
            extra, r = [], []
            for t, loc in zip(parts, local):
                ls = [labs[j] for j in loc]
                ri = max(sum_on(d, q) - sum(c for s, c in ls if s & q)
                         for q in self.cl(t))
                r.append(ri)
                cols = self.modules(t, d, ls + [(t, ri)])
                extra.append(cols.pop())
                for j, col in zip(loc, cols):
                    out[j] = col
            if join:
                tt = ships(r, caps, allowed)
                assert tt is not None
            else:
                assert all(labs[j][0] == h for j in glob)
                tot = sum(caps, Z)
                assert tot or not any(r)
                tt = [[ri*c/tot if tot else Z for c in caps] for ri in r]
            for i, t in enumerate(parts):
                for v in bits(t):
                    if not r[i]:
                        assert not extra[i][v]
                    else:
                        for j, val in zip(glob, tt[i]):
                            out[j][v] = extra[i][v]*val/r[i]
        self.check_alloc(h, d, labs, out)
        return out

    def color(self, b):
        b = tuple(map(Q, b))
        if b in self.mem:
            return self.mem[b]
        assert min(b, default=Z) >= 0
        g = self.g
        h = sum(1 << i for i, x in enumerate(b) if x)
        w, q = max((sum_on(b, s), s) for s in self.cl(h))
        target = tuple(b[v]*w if q >> v & 1 else Z for v in range(len(g)))
        ans = self.at_clique(b, q, target)
        self.mem[b] = ans
        stats["certificates"] += 1
        return ans

    def at_clique(self, b, q, target):
        """Exact coverages target on the specified maximum-weight clique."""
        b, target = tuple(map(Q, b)), tuple(map(Q, target))
        g = self.g
        assert clique(g, q) and len(b) == len(target) == len(g)
        assert all(x >= 0 for x in b + target)
        w = sum_on(b, q)
        assert w == max(sum_on(b, s) for s in self.cl(self.h))
        assert all(target[i] >= b[i]**2 for i in bits(q))
        assert all(sum_on(target, s) <= w*w-sum_on(b, q ^ s)**2 for s in subs(q))
        h = sum(1 << i for i, x in enumerate(b) if x)
        ids = list(bits(q & h))
        pairs = list(product(ids, repeat=2))
        caps = [b[i]*b[j] for i, j in pairs]
        can = [(1 << ids.index(i)) | (1 << ids.index(j)) for i, j in pairs]
        ship = ships([target[i] for i in ids], caps, can)
        assert ship is not None
        ans = defaultdict(Q)
        for ii, i in enumerate(ids):
            row = (h & ~q) & ~g[i]
            assert row != h
            labels = [(row & ~g[j], b[j]) for j in ids]
            columns = self.allocate(row, b, labels)
            for v in bits(row):
                r = (q & h) & ~g[v]
                sv = sum_on(b, r)
                assert sv >= b[v]
                cost = sum(col[v]**2/b[j] for j, col in zip(ids, columns))
                err = sum((col[v]-b[j]*b[v]/sv)**2/b[j]
                          for j, col in zip(ids, columns) if r >> j & 1)
                assert cost - b[v]**2/sv == err >= 0
            for jj, (j, col) in enumerate(zip(ids, columns)):
                index = ii*len(ids)+jj
                assert pairs[index] == (i, j)
                cert = dict(self.color(col)) if any(col) else {}
                cert[0] = b[j]**2-sum(cert.values(), Z)
                assert cert[0] >= 0
                unshipped = caps[index]-sum(r[index] for r in ship)
                assert unshipped >= 0
                for s, x in cert.items():
                    ans[s] += x*unshipped/b[j]**2
                    assert not (s & (g[i] | g[j] | q))
                    for u in bits(can[index]):
                        # Scale by b_i/b_j and split in the shipped proportions.
                        ans[s | (1 << ids[u])] += x*ship[u][index]/b[j]**2
        ans = {s: x for s, x in ans.items() if x}
        check_color(g, b, ans, w)
        assert sum(ans.values(), Z) == w*w
        for i in bits(q):
            assert sum((x for s, x in ans.items() if s >> i & 1), Z) == target[i]
        return ans


def check_color(g, b, cert, w):
    # Verify from the final list of sets alone. No allocation data needed.
    for s, x in cert.items():
        assert 0 <= s <= full(g) and x > 0 and isinstance(x, Q) and stable(g, s)
        assert all(b[v] > 0 for v in bits(s))
    assert sum(cert.values(), Z) <= w*w
    assert all(sum(x for s, x in cert.items() if s >> v & 1) >= d*d
               for v, d in enumerate(b))


def positive_extremes(g):
    """Positive vertices of {b>=0: b(K)<=1 on all cliques}. Exact arithmetic."""
    n, h = len(g), full(g)
    maximal = [s for s in subs(h) if clique(g, s)
               and not any(g[v] & s == s for v in bits(h ^ s))]
    out = set()
    for base in combinations(maximal, n):
        m = [[Q((s >> i) & 1) for i in range(n)] + [Q(1)] for s in base]
        for i in range(n):
            j = next((k for k in range(i, n) if m[k][i]), None)
            if j is None:
                break
            m[i], m[j] = m[j], m[i]
            m[i] = [x / m[i][i] for x in m[i]]
            for j in range(n):
                if j != i and m[j][i]:
                    m[j] = [x-m[j][i]*y for x, y in zip(m[j], m[i])]
        else:
            b = tuple(row[-1] for row in m)
            if all(x > 0 for x in b) and all(sum_on(b, s) <= 1 for s in maximal):
                out.add(b)
    return out


def check_refinement(g):
    # Test the refined inequality for every maximizing clique on sample
    # weights. Check the equality criterion for (1) separately.
    n = len(g)
    weights = {(Q(1),)*n, (Z,)*n,
               tuple(Q(i % 3, 2) for i in range(n)),
               tuple(Q(1+i % 4, 1+i % 3) for i in range(n))}
    h = full(g)
    cliques = [s for s in subs(h) if clique(g, s)]
    independent = [s for s in subs(h) if stable(g, s)]
    for b in sorted(weights):
        totals = {s: sum_on(b, s) for s in cliques}
        w = max(totals.values())
        for a in sorted(weights):
            alpha = max(sum_on(a, s) for s in independent)
            rhs = alpha*w*w
            d = sum(1 << v for v in range(n) if a[v]*b[v])
            lhs = sum((x*y*y for x, y in zip(a, b)), Z)
            equal = (not rhs or (stable(g, d) and sum_on(a, d) == alpha
                                 and all(b[v] == w for v in bits(d))))
            assert (lhs == rhs) == equal
            for q, weight in totals.items():
                if weight != w:
                    continue
                outside = sum((a[v]*b[v]**2 for v in bits(h ^ q)), Z)
                inside = sum((b[i]*b[j]*max(a[i], a[j])
                              for i, j in product(bits(q), repeat=2)), Z)
                assert lhs <= outside + inside <= rhs
                stats["refinements"] += 1


def check_census():
    print("n  types  P5-free  full-support vertex pairs", flush=True)
    expected_free = (1, 1, 2, 4, 11, 33, 136, 685)
    expected_pairs = (0, 1, 0, 0, 0, 1, 0, 2)
    for n, graphs in census():
        paths, pairs = 0, 0
        for g in graphs:
            ok = free5(g)
            assert row_property(g) == ok
            if not ok:
                continue
            paths += 1
            check_refinement(g)
            if not n:
                continue
            # A zero in either weight permits deletion in the weighted inequality.
            bs, aa = positive_extremes(g), positive_extremes(comp(g))
            for b, a in product(bs, aa):
                assert sum(x*y*y for x, y in zip(a, b)) <= 1
                pairs += 1
            solver = Certificates(g)
            weights = {(Q(1),)*n, tuple(Q(2+i % 4, 1+i % 3) for i in range(n))}
            for b in sorted(weights | bs):
                cert = solver.color(b)
                check_color(g, b, cert,
                            max(sum_on(b, s) for s in subs(full(g)) if clique(g, s)))
                stats["outer"] += 1
        assert (paths, pairs) == (expected_free[n], expected_pairs[n])
        stats["types"] += paths
        stats["graphs"] += len(graphs)
        stats["positive_pairs"] += pairs
        print(n, len(graphs), paths, pairs, flush=True)


def check_ships():
    # All bipartite 3-by-3 support patterns with two choices per demand and
    # capacity, comparing the shipment constructor with all Hall cuts.
    for can in product(range(8), repeat=3):
        for v in product((1, 2), repeat=6):
            a, b = v[:3], v[3:]
            expected = all(sum(a[i] for i in bits(s)) <=
                           sum(c for c, t in zip(b, can) if s & t)
                           for s in subs(7))
            assert (ships(a, b, can) is not None) == expected
            stats["ship_cases"] += 1
    assert stats["ship_cases"] == 32768 and stats["reverse"] > 0
    print("All 32768 three-by-three supply instances passed.")


def check_interfaces():
    # Local witnesses for the module arguments. In the overlap case pick
    # vertices x,y,z in A-B, A&B, B-A. A fourth vertex can be outside both.
    edges = list(combinations(range(4), 2))
    for e in range(64):
        g = graph(4, (edges[i] for i in bits(e)))
        if module(g, 15, 3) and module(g, 15, 6):
            assert module(g, 15, 7)
            assert stable(g, 7) or clique(g, 7)
        if module(g, 15, 3) and module(g, 15, 12):
            assert g[0] & 12 == g[1] & 12 and g[0] & 12 in (0, 12)
        # An edge of a complement component cannot cross a module when
        # the module also meets a different complement component.
        if module(g, 7, 5) and (g[2] & 3) == 3:
            assert g[1] & 1
    # Check the expansion underlying the coverage bound for an arbitrary
    # row. A=sum x_j^2/b_j, B=sum x_j, S=sum b_j, t=B/S.
    # In the ring Q[A,B,S,t] the required difference after completing
    # squares is a square, which vanishes under S*t=B.
    # S*(A-2*t*B+t*t*S) - (S*A-B*B) = (S*t-B)^2.
    def mul(u, v):
        z = Counter()
        for s, i in u.items():
            for t, j in v.items():
                z[''.join(sorted(s+t))] += i*j
        return {s: i for s, i in z.items() if i}
    left = Counter(mul({"S": 1}, {"A": 1, "Bt": -2, "Stt": 1}))
    left.subtract({"AS": 1, "BB": -1})
    diff = {"St": 1, "B": -1}
    assert {s: i for s, i in left.items() if i} == mul(diff, diff)
    print("Module interfaces and the symbolic squared-error identity passed.")


def check_path_step():
    path = graph(5, zip(range(4), range(1, 5)))
    assert len(set(path)) == 5 and stable(path, 0b10101)
    lab = set()
    for p in permutations(range(5)):
        lab.add(graph(5, zip(p, p[1:])))
    assert len(lab) == factorial(5)//2
    e = list(combinations(range(5), 2))
    for s in range(1024):
        g = graph(5, [e[i] for i in bits(s)])
        assert (g not in lab) == row_property(g) == free5(g)
    # Six vertices i,j,y,z,w,t. Two columns, with first-row amounts
    # forced by singleton lists, then by edges, then in conflict.
    g = graph(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 1)])
    assert not free5(g) and not row_property(g)
    assert not any(clique(g, sum(1 << v for v in t))
                   for t in combinations(range(6), 3))
    assert sorted(bin(x).count("1") for x in g) == [1, 2, 2, 2, 2, 3]
    h, j = full(g) ^ g[0], full(g) ^ g[1]
    assert h & j == 24 and not module(g, h, h & j)
    assert all(bin(s).count("1") <= 1 + int(bool(s & j))
               for s in subs(h) if clique(g, s))
    # For adjacent unit-demand vertices with 2 unit budgets, amounts
    # on column i sum to one (both column constraints). Propagate on path.
    x = {2: 1, 5: 1}
    x[3], x[4] = 1-x[2], 1-x[5]
    assert all(g[u] >> v & 1 for u, v in [(2, 3), (3, 4), (4, 5)])
    assert 2-x[3]-x[4] > 1
    print("All 1024 labelled five-vertex cases and the six-vertex obstruction passed.")


def check_larger():
    # Replace two vertices of a pentagon by pentagons. Add a disjoint K3.
    # A maximum weight clique can then send three different full supports
    # into a connected, co-connected graph with nontrivial maximal modules.
    def ring(n):
        return [(i, (i+1) % n) for i in range(n)]
    parts = [range(5), [5], range(6, 11), [11], [12]]
    edges = ring(5) + [(i+6, j+6) for i, j in ring(5)]
    for i, j in ring(5):
        edges.extend(product(parts[i], parts[j]))
    g = graph(16, edges + list(combinations(range(13, 16), 2)))
    assert free5(g) and row_property(g)
    solver = Certificates(g)
    init = stats["connected_both"]
    for k in range(5):
        b = tuple(Q(1+((k+1)*v+k*k) % 9, 1+(v*k) % 7) for v in range(13))
        w = max(sum_on(b, q) for q in solver.cl((1 << 13)-1))
        b += (w/6, w/3, w/2)
        assert max((sum_on(b, q), q) for q in solver.cliques) == (w, 7 << 13)
        check_color(g, b, solver.color(b), w)
    assert stats["connected_both"] > init

    # Direct tests of the allocation lemma with multiple crossing modules
    # on a join and nested modules on a nonperfect quotient. Scale each
    # demand vector up until at least one nonempty clique constraint binds.
    jg = graph(10, ring(5) + [(i+5, j+5) for i, j in ring(5)]
               + list(product(range(5), range(5, 10))))
    examples = [
        (jg, [31, 31 << 5, 1023, 1023, 1, 4, 1 << 8]),
        (graph(8, [(i, j) for i, j in combinations(range(8), 2)
                   if i//2 != j//2]), [15, 60, 240, 195, 63, 252, 255, 3]),
        (graph(13, edges), [8191, 8191, 31, 31 << 6, 1 << 12, 1, 4, 32])
    ]
    for f, sets in examples:
        engine = Certificates(f)
        for k in range(16):
            labs = [(s, Q(1+(k+3*i) % 7, 1+(k*i) % 5)) for i, s in enumerate(sets)]
            d = [Q(1+(k+5*v) % 9, 1+(k+v) % 4) for v in range(len(f))]
            mult = min(sum(c for s, c in labs if s & q)/sum_on(d, q)
                       for q in engine.cliques if q)
            assert mult > 0
            engine.allocate(full(f), tuple(x*mult for x in d), labs)
    print("Five 16-vertex coloring tests and 48 tight module allocations passed.")


def check_constants():
    # Uniform bounds for k >= 12, m = 2^k, N = m^2, r = 256 k m.
    # The inequalities here use log(2) <= 1 and k*r >= 1.
    base, scale = 12, 256
    assert scale*base <= 2**base and base >= 1  # k+1 <= 2k
    assert (scale-20*12)*base >= 1              # r-1 >= 240 k m
    assert 2*base >= 4                         # N^(-r) <= 1/16
    assert Q(2, 1000) < Q(1, 2)
    assert Q(6, 1000)+Q(1, 16) < Q(1, 2)
    assert Q(2*scale, 1000)+Q(1, 8) <= 1
    assert 4+1 < 12  # x_I >= exp(-4kr), neighborhood product >= exp(-kr)
    for k in (base, 13, 17, 59, 256):
        m = 1 << k
        n, r, p = m*m, scale*k*m, Q(1, 10*m)
        assert 2 <= r <= n and r-1 >= 240*k*m
        assert 3*n*2*p**3+Q(1, 16) < Q(1, 2)
        assert r*(r-1)*n*2*p**3+Q(1, 8) <= k*r
        assert p*r*(r-1)/2 >= 12*k*r
        assert n*r == scale*k*2**(3*k) and 2*r == 512*k*2**k
    # The stronger construction uses M = 4m and t = 8kM.
    # At k=1 a single edge suffices. For k>=2 use 2k <= 2^k and t>=64.
    assert Q(3, 4)**64 < Q(1, 16)
    assert sum(Q(7, 10)**j/factorial(j) for j in range(4)) > 2
    assert Q(7, 10)+Q(1, 4) == Q(19, 20) and Q(64, 20) >= 1+Q(1, 8)
    for k in (1, 2, 3, 7, 11, 12, 60, 255):
        m = 1 << k
        M = 4*m
        L, t, p = M*M, 8*k*M, Q(1, 4*M)
        assert 64 <= t <= L and t == 32*k*m and L*(t//2) == 256*k*m**3
        if k == 1:
            assert t == L
            continue
        assert Q(3*L, t*m) == Q(3, 2*k) <= Q(3, 4)
        assert 6*L*p**3 == Q(3, 32*M) and 6*L*p**3+Q(1, 16) < Q(1, 2)
        assert 4*(t*(t-1)//2)*L*p**3 <= Q(t*t, 32*M) == Q(k*t, 4)
        assert p*t*(t-1)/2 == k*t-k >= Q(19*k*t, 20)+Q(1, 8)
    print("Local lemma estimates and example sizes passed.")


def check_boundary_and_blowup():
    # The intermediate graph here is the complement of a five-cycle.
    # This tests the projection argument on a small instance, independently
    # of the probabilistic existence result.
    f = comp(graph(5, [(i, (i+1) % 5) for i in range(5)]))
    for r in (1, 2, 3):
        g = graph(5*r, [(u, v) for u, v in combinations(range(5*r), 2)
                        if f[u//r] >> (v//r) & 1])
        assert free5(g)
        assert max(bin(s).count("1") for s in subs(full(g)) if clique(g, s)) == 2
        assert max(bin(s).count("1") for s in subs(full(g)) if stable(g, s)) == 2*r
    for g in ((), graph(1, []), graph(3, [(0, 1)]), f):
        solver = Certificates(g)
        for vals in product((Z, Q(3, 5)), repeat=len(g)):
            w = max(sum_on(vals, s) for s in solver.cliques)
            cert = solver.color(vals)
            check_color(g, vals, cert, w)
            if not any(vals):
                assert not cert
            stats["boundary"] += 1
    assert stats["boundary"] == 43
    print("Three stable blow-ups and 43 boundary cases passed.")


def check_prescriptions():
    # For each subset S of the chosen clique, add an independent
    # witness with neighborhood S and weight b(Q-S). Test all integral
    # targets between the vertex demands and W^2 in total, then scale.
    yes = no = slack = 0
    for raw in ((), (0,), (1,), (1, 2), (1, 1, 1), (1, 2, 0), (1, 2, 2)):
        n, q = len(raw), (1 << len(raw))-1
        sets = list(subs(q))
        edges = list(combinations(range(n), 2))
        for j, s in enumerate(sets, n):
            edges.extend((j, i) for i in bits(s))
        g = graph(n+len(sets), edges)
        assert free5(g)
        eng = Certificates(g)
        b = tuple(Q(x, 3) for x in raw)
        b += tuple(sum_on(b, q ^ s) for s in sets)
        w = sum(raw)
        pairs = list(product(range(n), repeat=2))
        caps = [raw[i]*raw[j] for i, j in pairs]
        can = [(1 << i) | (1 << j) for i, j in pairs]
        for t in product(*(range(x*x, w*w+1) for x in raw)):
            if sum(t) > w*w:
                continue
            good = all(sum_on(t, s)+sum_on(raw, q ^ s)**2 <= w*w for s in sets)
            assert (ships(t, caps, can) is not None) == good
            if not good:
                no += 1
                continue
            target = tuple(Q(x, 9) for x in t)+(Z,)*len(sets)
            cert = eng.at_clique(b, q, target)
            for v, s in enumerate(sets, n):
                assert all(not (I >> v & 1) or not I & s for I in cert)
            assert sum((x for I, x in cert.items() if not (I & q)), Z) == Q(w*w-sum(t), 9)
            yes += 1
            slack += sum(t) < w*w
    assert yes > slack > 0 and no
    print("Clique prescriptions on split graphs:", yes, "feasible,", slack,
          "with slack,", no, "excluded by cuts.")


if __name__ == "__main__":
    check_interfaces()
    check_path_step()
    check_constants()
    check_ships()
    check_census()
    assert (stats["graphs"], stats["types"], stats["positive_pairs"]) == (1253, 873, 4)
    assert stats["outer"] == 1754
    check_larger()
    check_boundary_and_blowup()
    check_prescriptions()
    print("Exact arithmetic checks passed.", dict(stats))
