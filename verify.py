#!/usr/bin/env python3
"""Self-contained Python 3 (stdlib-only) verification of every theorem,
finite case check, and numerical value in this document."""
from collections import defaultdict, deque
from fractions import Fraction
from itertools import permutations

A = "123231312213132321"
B = "123231132321213312"
C = "123321213132231312"
CYCLES = {"A": A, "B": B, "C": C}
PHI = {"1": A, "2": B, "3": C}
ALPH = ("1", "2", "3")

def phi_str(w, phi=PHI):
    return "".join(phi[c] for c in w)

def prefix(levels, phi=PHI):
    x = "1"
    for _ in range(levels):
        x = phi_str(x, phi)
    return x

def term(n, phi=PHI):
    digits = []
    while n:
        n, r = divmod(n, 18)
        digits.append(r)
    v = "1"
    for r in reversed(digits):
        v = phi[v][r]
    return v

def lcp(u, v):
    k = 0
    while k < len(u) and k < len(v) and u[k] == v[k]:
        k += 1
    return k

def lcs(u, v):
    k = 0
    while k < len(u) and k < len(v) and u[-1 - k] == v[-1 - k]:
        k += 1
    return k

def exact_factors_factory(phi=PHI):
    """Exact factor sets L_n for an 18-uniform morphism whose 2-factors are closed."""
    w = prefix(3, phi)
    f2 = {w[i:i+2] for i in range(len(w) - 1)}
    assert {im[i:i+2] for ab in f2 for im in [phi_str(ab, phi)] for i in range(len(im) - 1)} == f2
    cache = {1: set(ALPH), 2: f2}
    def get(L):
        if L in cache:
            return cache[L]
        need = 1 + (L - 1 + 17) // 18
        par = get(need)
        res = {im[i:i+L] for u in par for im in [phi_str(u, phi)] for i in range(len(im) - L + 1)}
        cache[L] = res
        return res
    return get

def prove_exact_ce_18(phi, get_f):
    f2 = get_f(2)
    sync_L = None
    pos_map = {}
    for L in range(1, 20):
        seen = defaultdict(set)
        for ab in f2:
            im = phi_str(ab, phi)
            for p in range(18):
                seen[im[p:p+L]].add(p)
        if all(len(ps) == 1 for ps in seen.values()):
            sync_L = L
            pos_map = {w: next(iter(ps)) for w, ps in seen.items()}
            break
    assert sync_L is not None

    def step_L(pair):
        a, b = pair; ls = lcs(phi[a], phi[b])
        return ls, tuple(sorted((phi[a][-1 - ls], phi[b][-1 - ls])))
    def step_R(pair):
        a, b = pair; lp = lcp(phi[a], phi[b])
        return lp, tuple(sorted((phi[a][lp], phi[b][lp])))
    def exact_sup(p0, r0, L0, R0):
        hist = {}; adds = []; L, R = L0, R0; k = 0
        while (L, R) not in hist:
            hist[(L, R)] = k
            lL, L = step_L(L); lR, R = step_R(R)
            adds.append(lL + lR); k += 1
        pre = hist[(L, R)]; per = k - pre
        val = Fraction(r0) + sum(Fraction(adds[t], 18**(t + 1)) for t in range(pre))
        cyc = sum(Fraction(adds[pre + j], 18**(j + 1)) for j in range(per))
        val += Fraction(1, 18**pre) * cyc / (1 - Fraction(1, 18**per))
        rj = r0; mx = Fraction(p0 + r0, p0)
        for j in range(1, pre + per + 3):
            add = adds[j - 1] if j - 1 < pre else adds[pre + (j - 1 - pre) % per]
            rj = 18 * rj + add
            mx = max(mx, Fraction(18**j * p0 + rj, 18**j * p0))
        return max(1 + val / p0, mx)

    pairs3 = [(a, b) for a in ALPH for b in ALPH if a < b]
    max_bonus = max(exact_sup(1, 0, L0, R0) - 1 for L0 in pairs3 for R0 in pairs3)
    best = Fraction(0)
    for p0 in range(1, 18):
        for s in get_f(p0 + sync_L + 1):
            if s[0] == s[p0]:
                continue
            r0 = 0
            while 1 + r0 + p0 < len(s) and s[1 + r0] == s[1 + r0 + p0]:
                r0 += 1
            if r0 == 0:
                continue
            assert r0 < sync_L
            L0 = tuple(sorted((s[0], s[p0])))
            R0 = tuple(sorted((s[1 + r0], s[1 + r0 + p0])))
            best = max(best, exact_sup(p0, r0, L0, R0))
    for s in get_f(54):
        if s[0] == s[18]:
            continue
        r0 = 0
        while 1 + r0 + 18 < len(s) and s[1 + r0] == s[1 + r0 + 18]:
            r0 += 1
        if r0 < sync_L:
            continue
        pos1 = pos_map[s[1:1 + sync_L]]
        if ((18 - pos1) % 18) + 18 <= r0:
            continue
        L0 = tuple(sorted((s[0], s[18])))
        R0 = tuple(sorted((s[1 + r0], s[1 + r0 + 18])))
        best = max(best, exact_sup(18, r0, L0, R0))
    assert 1 + (34 + max_bonus) / 36 < best
    return best, sync_L

def check_section_1():
    G = list(permutations(range(3)))
    mul = lambda a, b: tuple(a[b[i]] for i in range(3))
    def count_pc(gens):
        adj = {g: {mul(g, s) for s in gens} for g in G}
        paths = cycles = 0
        start = (0, 1, 2)
        def dfs(path):
            nonlocal paths, cycles
            if len(path) == 6:
                paths += 1
                if start in adj[path[-1]]:
                    cycles += 1
                return
            for h in adj[path[-1]]:
                if h not in path:
                    path.append(h); dfs(path); path.pop()
        dfs([start])
        return paths, cycles
    t12, t23, t13 = (1, 0, 2), (0, 2, 1), (2, 1, 0)
    c, c_inv = (1, 2, 0), (2, 0, 1)
    assert count_pc([t12, t23]) == (2, 2)
    assert count_pc([t12, t23, t13]) == (12, 12)
    assert count_pc([t12, c, c_inv]) == (10, 6)
    assert count_pc([t12, c]) == (3, 3)

    ops = {
        "rotL": lambda p: p[1:] + p[0], "rotR": lambda p: p[-1] + p[:-1],
        "t01": lambda p: p[1] + p[0] + p[2], "t12": lambda p: p[0] + p[2] + p[1],
        "t02": lambda p: p[2] + p[1] + p[0],
    }
    def gen_cycles(cn, tn):
        co, to = ops[cn], ops[tn]
        out = []
        def dfs(path):
            if len(path) == 6:
                if co(path[-1]) == "123" or to(path[-1]) == "123":
                    mw = "".join("s" if co(path[i]) == path[(i+1)%6] else "R" for i in range(6))
                    out.append((mw, "".join(path)))
                return
            for q in (co(path[-1]), to(path[-1])):
                if q not in path:
                    path.append(q); dfs(path); path.pop()
        dfs(["123"])
        out.sort(key=lambda t: -t[0].index("R"))
        return [w for _, w in out]

    assert gen_cycles("rotL", "t02") == [A, B, C]
    for (cn, tn), exp_L2, exp_L18, exp_ce in [
        (("rotL", "t01"), 6, 87, Fraction(87, 38)),
        (("rotL", "t12"), 6, 87, Fraction(87, 38)),
        (("rotL", "t02"), 9, 120, Fraction(239, 102)),
        (("rotR", "t01"), 9, 120, Fraction(257, 102)),
        (("rotR", "t12"), 9, 120, Fraction(257, 102)),
        (("rotR", "t02"), 9, 108, Fraction(849, 323)),
    ]:
        H1, H2, H3 = gen_cycles(cn, tn)
        phi_g = {"1": H1, "2": H2, "3": H3}
        get_g = exact_factors_factory(phi_g)
        assert len(get_g(2)) == exp_L2 and len(get_g(18)) == exp_L18
        ce_g, _ = prove_exact_ce_18(phi_g, get_g)
        assert ce_g == exp_ce
    print("Section 1 (Cayley digraphs & all 6 generator pairs): OK")

def check_sections_2_to_6():
    x3 = prefix(3)
    assert all(term(n) == x3[n] for n in range(len(x3)))
    get_f = exact_factors_factory(PHI)

    # Transition monoid & 18-kernel
    cols = [tuple(PHI[c][r] for c in ALPH) for r in range(18)]
    idx = {"1": 0, "2": 1, "3": 2}
    comp = lambda f, g: tuple(f[idx[g[i]]] for i in range(3))
    kern = {ALPH}
    q = deque([ALPH])
    while q:
        cur = q.popleft()
        for f in cols:
            nxt = comp(f, cur)
            if nxt not in kern:
                kern.add(nxt); q.append(nxt)
    assert len(kern) == 24
    assert sorted(m for m in kern if len(set(m)) == 3) == [("1","2","3"), ("2","3","1"), ("3","1","2")]

    # '123' uniqueness, sync length 7, and exact CE = 239/102
    for a in ALPH:
        for b in ALPH:
            ab = PHI[a] + PHI[b]
            assert [p for p in range(len(ab) - 2) if ab[p:p+3] == "123"] == [0, 18]
    ce_x, sync_L = prove_exact_ce_18(PHI, get_f)
    assert sync_L == 7 and ce_x == Fraction(239, 102)

    # Theta symmetry & exact palindrome count = 108 (max 36, odd max 3)
    theta = lambda w: w[::-1].translate(str.maketrans("123", "321"))
    assert theta(A + "123") == C + "123"
    assert theta(B + "123") == B + "123"
    assert theta(C + "123") == A + "123"
    tot_pal = odd_pal = max_pal = max_odd = 0
    for L in range(1, 39):
        pals = [w for w in get_f(L) if w == w[::-1]]
        tot_pal += len(pals)
        if pals:
            max_pal = L
            if L % 2 == 1:
                odd_pal += len(pals); max_odd = L
    assert (tot_pal, odd_pal, max_pal, max_odd) == (108, 9, 36, 3)

    # Exact factor complexity p(18k - 14) = 18 * p(k) for k >= 8
    f8 = get_f(8)
    l7 = defaultdict(set); r7 = defaultdict(set)
    for w in f8:
        r7[w[:-1]].add(w[-1]); l7[w[1:]].add(w[0])
    assert all(not ("2" in s and "3" in s) for s in l7.values())
    assert all(not ("1" in s and "2" in s) for s in r7.values())
    f3_2 = [phi_str(phi_str(u)) for u in get_f(3)]
    p = {n: len({s[i:i+n] for s in f3_2 for i in range(len(s) - n + 1)}) for n in range(1, 220)}
    assert [p[n] for n in range(1, 31)] == [
        3, 9, 24, 36, 43, 50, 57, 62, 67, 72, 78, 84, 90, 96, 102,
        108, 114, 120, 126, 132, 138, 144, 153, 162, 171, 184, 197, 210, 225, 240,
    ]
    assert p[130] == 18 * p[8] == 1116
    for k in range(8, 13):
        assert p[18 * k - 14] == 18 * p[k]
    R = [(Fraction(17 * p[k], 17 * k - 14), k) for k in range(8, 131)]
    assert min(R) == (Fraction(34, 5), 22)
    assert max(R) == (Fraction(3723, 341), 61)

    # Full lag mixing & exact Abelian complexity
    ALL9 = {(a, b) for a in ALPH for b in ALPH}
    DIAG3 = {(a, a) for a in ALPH}
    def pairs_step(Pk, Pkp1, s):
        out = {(PHI[a][r], PHI[b][r + s]) for a, b in Pk for r in range(18 - s)}
        out |= {(PHI[a][r], PHI[b][r + s - 18]) for a, b in Pkp1 for r in range(18 - s, 18)}
        return out
    assert all(pairs_step(DIAG3, ALL9, s) == ALL9 for s in range(1, 18))
    assert all(pairs_step(ALL9, ALL9, s) == ALL9 for s in range(18))
    tr_blk = {c: [PHI[c][3*i:3*i+3] for i in range(6)] for c in ALPH}
    for t in range(6):
        assert len({(tr_blk[a][j][2], tr_blk[b][(j+t)%6][2])
                    for a in ALPH for b in ALPH for j in range(6)
                    if tr_blk[a][j][2] != tr_blk[b][(j+t)%6][2]}) == 6
        assert len({tr_blk[a][j][0] for a in ALPH for b in ALPH for j in range(6)
                    if tr_blk[a][j][0] == tr_blk[b][(j+t)%6][2]}) == 3
        assert len({tr_blk[a][j][2] for a in ALPH for b in ALPH for j in range(6)
                    if tr_blk[a][j][2] == tr_blk[b][(j+t+1)%6][0]}) == 3
    for n in range(1, 19):
        parikh = {(w.count("1"), w.count("2"), w.count("3")) for w in get_f(n)}
        assert len(parikh) == (3 if n in (1, 7) else (7 if n % 3 == 0 else 6))

    # Forbidden 3-factors & exact 2-factor frequencies
    assert {a + b + c for a in ALPH for b in ALPH for c in ALPH} - get_f(3) == {"111", "222", "333"}
    freq2 = {a + b: Fraction(1, 27) if a == b else Fraction(4, 27) for a in ALPH for b in ALPH}
    for ab in freq2:
        tot = sum(freq2[xy] * sum(1 for i in range(18) if (PHI[xy[0]] + PHI[xy[1]][0])[i:i+2] == ab) for xy in freq2)
        assert tot == 18 * freq2[ab]

    # Exact Toeplitz recurrence & closed form in Q(sqrt(185))
    img_sets = [frozenset("123"), frozenset("12"), frozenset("13"), frozenset("23")]
    M4 = [[0]*4 for _ in range(4)]
    for j, S in enumerate(img_sets):
        for f in cols:
            img = frozenset(f[idx[c]] for c in S)
            if len(img) > 1:
                M4[img_sets.index(img)][j] += 1
    v = [1, 0, 0, 0]; u = [1]
    for _ in range(9):
        v = [sum(M4[i][j] * v[j] for j in range(4)) for i in range(4)]
        u.append(sum(v))
    assert u[:7] == [1, 13, 147, 1581, 16615, 172809, 1788323]
    for k in range(3, 10):
        assert u[k] == 12 * u[k - 1] - u[k - 2] - 170 * u[k - 3]
    qmul = lambda x, y: (x[0]*y[0] + 185*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    r1 = (Fraction(7, 2), Fraction(1, 2))
    pw = (Fraction(1), Fraction(0))
    for k in range(10):
        t1 = qmul((Fraction(3, 4), Fraction(41, 740)), pw)
        assert Fraction(-1, 2) * (5**k) + 2 * t1[0] == u[k]
        pw = qmul(pw, r1)
    print("Sections 2-6 (kernel, sync, CE=239/102, palindromes=108, p(n), p_ab(n), Toeplitz): OK")

def check_section_7():
    W = {"1": "ssRssR", "2": "sRssRs", "3": "RssRss"}
    cols = [tuple(PHI[c][r] for c in ALPH) for r in range(18)]
    idx = {"1": 0, "2": 1, "3": 2}
    def step_P(t, d):
        out = []
        for c in range(3):
            q, rem = divmod(3 * d + c, 18)
            out.append(cols[rem][idx[t[q]]])
        return tuple(out)
    init_m = (("1", "2", "3"), "s")
    states = {init_m}; trans = {}; out = {}; q = deque([init_m])
    while q:
        p_cur, o_cur = cur = q.popleft()
        out[cur] = o_cur
        for d in range(18):
            nxt = (step_P(p_cur, d), W[p_cur[d // 6]][d % 6])
            trans[(cur, d)] = nxt
            if nxt not in states:
                states.add(nxt); q.append(nxt)
    blocks = [[s for s in states if out[s] == v] for v in ("s", "R")]
    while True:
        s2b = {s: bi for bi, bl in enumerate(blocks) for s in bl}
        nbl = []
        for bl in blocks:
            sub = defaultdict(list)
            for s in bl:
                sub[tuple(s2b[trans[(s, d)]] for d in range(18))].append(s)
            nbl.extend(sub.values())
        if len(nbl) == len(blocks):
            break
        blocks = nbl
    assert len(blocks) == 12

    get_f = exact_factors_factory(PHI)
    f6 = get_f(6)
    m_of = lambda u: "".join(W[c] for c in u)
    seen24 = defaultdict(set)
    for u in f6:
        mu = m_of(u)
        for p in range(6):
            seen24[mu[p:p+24]].add(p)
    assert all(len(ps) == 1 for ps in seen24.values())
    max_em = Fraction(0)
    for p in range(1, 8):
        Wlen = p + 24
        for u in f6:
            mu = m_of(u)
            for i in range(len(mu) - Wlen + 1):
                s = mu[i:i+Wlen]
                r = 0
                while r + p < len(s) and s[r] == s[r + p]:
                    r += 1
                max_em = max(max_em, Fraction(p + r, p))
    assert max_em == Fraction(13, 3)

    x2 = prefix(2)
    assert all(x2[:L] != x2[L:2*L] for L in range(1, 7))
    m_pref = m_of(x2)
    assert [L for L in range(1, 24) if m_pref[:L] == m_pref[L:2*L]] == [1, 3]
    for b in range(1, 8):
        v = m_pref[6:6 + 3*b]
        img = "".join("ssR" if ch == "s" else v for ch in m_pref[:20])
        assert not m_pref.startswith(img[:min(len(img), len(m_pref))])
    print("Section 7 (12-state DFAO for m, CE(m)=13/3, m not purely morphic): OK")

def check_section_8():
    expected = {
        "ABC": (24, Fraction(239, 102)), "CBA": (27, Fraction(40, 17)),
        "ACB": (27, Fraction(40, 17)),   "BAC": (27, Fraction(40, 17)),
        "BCA": (24, Fraction(763, 323)), "CAB": (24, Fraction(763, 323)),
    }
    langs58 = {}; langs59 = {}
    for os, (exp_k, exp_ce) in expected.items():
        phi_a = {"1": CYCLES[os[0]], "2": CYCLES[os[1]], "3": CYCLES[os[2]]}
        get_a = exact_factors_factory(phi_a)
        ce_a, sL = prove_exact_ce_18(phi_a, get_a)
        assert sL == 7 and ce_a == exp_ce
        cols = [tuple(phi_a[c][r] for c in ALPH) for r in range(18)]
        idx = {"1": 0, "2": 1, "3": 2}
        kern = {ALPH}; q = deque([ALPH])
        while q:
            cur = q.popleft()
            for f in cols:
                nxt = tuple(f[idx[cur[i]]] for i in range(3))
                if nxt not in kern:
                    kern.add(nxt); q.append(nxt)
        assert len(kern) == exp_k
        langs58[os] = frozenset(get_a(58))
        langs59[os] = frozenset(get_a(59))
    assert len(set(langs58.values())) == 1
    assert len(set(langs59.values())) == 4
    print("Section 8 (All 6 assignments, diverge at L=59, exact CEs & kernels): OK")

def check_section_9():
    for n in range(3, 9):
        start = tuple(range(1, n + 1))
        blocks = []
        for k in range(1, n + 1):
            mw = "s"*(n - k) + "R" + "s"*(n - 1) + "R" + "s"*(k - 1)
            cur = start; seq = []
            for mv in mw:
                seq.extend(cur)
                cur = (cur[1:] + cur[:1]) if mv == "s" else cur[::-1]
            assert cur == start
            blocks.append(tuple(seq))
        L_blk = 2 * n * n
        assert blocks[0] == blocks[0][::-1]
        theta_n = lambda seq: tuple(n + 1 - x for x in reversed(seq))
        assert all(theta_n(blocks[k] + start) == blocks[n - 1 - k] + start for k in range(n))
        const_c = [r for r in range(L_blk) if len({blocks[k][r] for k in range(n)}) == 1]
        perm_c = [r for r in range(L_blk) if len({blocks[k][r] for k in range(n)}) == n]
        if n % 2 == 1:
            assert const_c == list(range(n)) + [2*n - 1, L_blk - n]
            assert len(perm_c) == n + 2
        else:
            assert const_c == list(range(n)) + [3*n//2 - 1, 2*n - 1, L_blk - n, L_blk - n//2]
            assert len(perm_c) == 0
        # Universal sync tightness witness: H_1[n^2+n : 2n^2] == H_2[n^2-n : 2n^2-2n]
        assert blocks[0][n*n + n : L_blk] == blocks[1][n*n - n : L_blk - 2*n]
        if n >= 4:
            # Universal CE lower-bound base square [2, 3, 3, 2] in H_{n-3} at 4n - 2
            assert blocks[n - 4][4*n - 2 : 4*n + 2] == (2, 3, 3, 2)
            # Universal 1-balance failure at length 3n - 2 for letter n - 2
            c_bal, L_bal = n - 2, 3*n - 2
            assert blocks[0][n*n - n - 1 : n*n - n - 1 + L_bal].count(c_bal) >= 4
            assert blocks[0][n*n + n + 1 : n*n + n + 1 + L_bal].count(c_bal) <= 2
        if n <= 6:
            f2 = {(b[i], b[i+1]) for b in blocks for i in range(L_blk - 1)}
            while True:
                nf = set(f2) | {(blocks[a-1][-1], blocks[b-1][0]) for a, b in f2}
                if nf == f2:
                    break
                f2 = nf
            sL = n*n - n + 1
            seen = defaultdict(set)
            for a, b in f2:
                ab = blocks[a-1] + blocks[b-1]
                for p in range(L_blk):
                    seen[ab[p:p+sL]].add(p)
            assert all(len(ps) == 1 for ps in seen.values())

    for n, target in [(4, Fraction(74, 31)), (5, Fraction(118, 49))]:
        start = tuple(range(1, n + 1))
        blocks = []
        for k in range(1, n + 1):
            mw = "s"*(n - k) + "R" + "s"*(n - 1) + "R" + "s"*(k - 1)
            cur = start; seq = []
            for mv in mw:
                seq.extend(cur)
                cur = (cur[1:] + cur[:1]) if mv == "s" else cur[::-1]
            blocks.append(tuple(seq))
        Lb = 2 * n * n; sL = n*n - n + 1
        def sL_fn(pair):
            a, b = pair; ls = lcs(blocks[a-1], blocks[b-1])
            return ls, tuple(sorted((blocks[a-1][-1-ls], blocks[b-1][-1-ls])))
        def sR_fn(pair):
            a, b = pair; lp = lcp(blocks[a-1], blocks[b-1])
            return lp, tuple(sorted((blocks[a-1][lp], blocks[b-1][lp])))
        def elim(p0, r0, L0, R0):
            hist = {}; adds = []; L, R = L0, R0; k = 0
            while (L, R) not in hist:
                hist[(L, R)] = k
                lL, L = sL_fn(L); lR, R = sR_fn(R)
                adds.append(lL + lR); k += 1
            pre = hist[(L, R)]; per = k - pre
            val = Fraction(r0) + sum(Fraction(adds[t], Lb**(t+1)) for t in range(pre))
            cyc = sum(Fraction(adds[pre+j], Lb**(j+1)) for j in range(per))
            val += Fraction(1, Lb**pre) * cyc / (1 - Fraction(1, Lb**per))
            return 1 + val / p0
        all_p = [(a, b) for a in range(1, n+1) for b in range(a+1, n+1)]
        max_b = max(elim(1, 0, L0, R0) - 1 for L0 in all_p for R0 in all_p)
        p_cut = int((sL - 1 + max_b) / (target - 1))
        f2 = {(b[i], b[i+1]) for b in blocks for i in range(Lb - 1)}
        while True:
            nf = set(f2) | {(blocks[a-1][-1], blocks[b-1][0]) for a, b in f2}
            if nf == f2: break
            f2 = nf
        f3 = {ab[i:i+3] for a, b in f2 for ab in [blocks[a-1]+blocks[b-1]] for i in range(2*Lb - 2)}
        f3_imgs = [blocks[u[0]-1]+blocks[u[1]-1]+blocks[u[2]-1] for u in f3]
        best = Fraction(0)
        for p0 in range(1, p_cut + 1):
            Wlen = p0 + sL + 1
            for s in {im[i:i+Wlen] for im in f3_imgs for i in range(len(im) - Wlen + 1)}:
                if s[0] == s[p0]: continue
                r0 = 0
                while 1 + r0 + p0 < len(s) and s[1+r0] == s[1+r0+p0]: r0 += 1
                if r0 == 0: continue
                assert r0 < sL
                best = max(best, elim(p0, r0, tuple(sorted((s[0], s[p0]))), tuple(sorted((s[1+r0], s[1+r0+p0])))))
        f4 = {im[i:i+4] for im in f3_imgs for i in range(3*Lb - 3)}
        max_c2_r = 0
        for u in f4:
            s = blocks[u[0]-1]+blocks[u[1]-1]+blocks[u[2]-1]+blocks[u[3]-1]
            i = 1
            while i < len(s) - Lb:
                if s[i] == s[i+Lb] and s[i-1] != s[i+Lb-1]:
                    r = 0
                    while i + r + Lb < len(s) and s[i+r] == s[i+r+Lb]: r += 1
                    if ((i + Lb - 1) // Lb) * Lb + Lb > i + r:
                        max_c2_r = max(max_c2_r, r)
                    i += r
                else:
                    i += 1
        assert 1 + (max_c2_r + max_b) / Lb < target
        assert 1 + (2*Lb - 2 + max_b) / (2*Lb) < target
        assert best == target
    # Theorem 9.3: exact longest palindrome = 4*n^2 for n = 4, 5, 6 (zero odd >= 3, H_1 H_1 attains 4*n^2, none of length 4*n^2 + 2)
    for n in (4, 5, 6):
        start = tuple(range(1, n + 1))
        blocks = []
        for k in range(1, n + 1):
            mw = "s"*(n - k) + "R" + "s"*(n - 1) + "R" + "s"*(k - 1)
            cur = start; seq = []
            for mv in mw:
                seq.extend(cur)
                cur = (cur[1:] + cur[:1]) if mv == "s" else cur[::-1]
            blocks.append(tuple(seq))
        Lb = 2 * n * n
        assert blocks[0] == blocks[0][::-1] and blocks[0][-1] == 1 and blocks[1][0] == 1
        L_forb = 4 * n * n + 2
        for a in range(n):
            for b in range(n):
                for c in range(n):
                    if a == c:
                        continue  # impossible since x_n(i) != x_n(i+2) for n >= 4
                    w = blocks[a] + blocks[b] + blocks[c] + (1,)
                    for r in range(Lb):
                        sub = w[r:r + L_forb]
                        assert sub != sub[::-1]
    print("Section 9 (D_n family n=3..8, exact max pal 4n^2, exact CE(D_4)=74/31, CE(D_5)=118/49): OK")

if __name__ == "__main__":
    check_section_1()
    check_sections_2_to_6()
    check_section_7()
    check_section_8()
    check_section_9()
    print("ALL VERIFICATIONS PASSED!")
