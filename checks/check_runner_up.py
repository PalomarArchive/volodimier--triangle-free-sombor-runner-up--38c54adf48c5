#!/usr/bin/env python3
"""Finite part of the triangle-free runner-up argument. Standard Python 3.10+.

Run with python3 check_runner_up.py. Use --max-n 40 for a quick partial test.
All comparisons use integers. Equalities in the small graph classification
are checked via explicit graph isomorphisms, never by overlapping intervals.
"""
from argparse import ArgumentParser
from itertools import combinations, permutations
from math import comb, isqrt

SCALE = 10**12

def weight(squared_sum, k):
    # floor(SCALE * sqrt(squared_sum / k)), exact even after inner floor
    return isqrt(squared_sum * SCALE**2 // k)

def threshold(n):
    if n % 2 == 0:
        return n
    return 4 + (n >= 11) + (n >= 21) + (n >= 53)

def graph(n, parts, kind):
    if kind == "cycle":
        return frozenset(tuple(sorted((i, (i+1) % n))) for i in range(n))
    if kind == "move":
        parts -= 1
    edges = {(i, j) for i in range(parts) for j in range(parts, n)}
    if kind == "delete":
        edges.remove((0, parts))
    return frozenset(edges)

def copies(g, n):
    return {frozenset(tuple(sorted((p[i], p[j]))) for i,j in g)
            for p in permutations(range(n))}

def score(g, n):
    # Total truncated RMS for the connected induced subsets, by size.
    adj = [0]*n
    for i,j in g:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    degree2 = [x.bit_count()**2 for x in adj]
    result = [0]*(n+1)
    for mask in range(1,1<<n):
        k = mask.bit_count()
        if k == 1: continue
        reached = frontier = mask & -mask
        z = 0
        while frontier:
            v = frontier & -frontier
            frontier ^= v
            i = v.bit_length()-1
            z += degree2[i]
            fresh = adj[i] & mask & ~reached
            reached |= fresh
            frontier |= fresh
        if reached == mask:
            result[k] += weight(z,k)
    return result

def triangle_free_graphs(n):
    # Choose edges in order. Never extend a graph by closing a triangle.
    pairs = list(combinations(range(n),2))
    adj = [0]*n
    chosen = []
    def visit(start):
        yield frozenset(chosen)
        for t in range(start,len(pairs)):
            i,j = pairs[t]
            if adj[i] & adj[j]: continue
            adj[i] |= 1 << j
            adj[j] |= 1 << i
            chosen.append((i,j))
            yield from visit(t+1)
            chosen.pop()
            adj[i] ^= 1 << j
            adj[j] ^= 1 << i
    yield from visit(0)

def small(n):
    names = ['winner','move','delete']+(['cycle'] if n == 5 else [])
    g = {x:graph(n,n//2,x) for x in names}
    classes = {x:copies(g[x],n) for x in names}
    sc = {x:score(g[x],n) for x in names}
    count = 0
    for h in triangle_free_graphs(n):
        count += 1
        if h in classes['winner']: continue
        s = score(h,n)
        for k in range(2,n+1):
            target = ('cycle' if (n,k)==(5,4) else
                      'move' if k <= threshold(n) else 'delete')
            assert sc['winner'][k] > sc[target][k]+comb(n,k)
            if h not in classes[target]:
                assert sc[target][k] > s[k]+comb(n,k), (n,k,h)
    print(f"n={n}: checked {count:,} triangle-free labelled graphs",flush=True)

def candidates(n, choose):
    # Lower sums for F_k / sqrt(k), each within binom(n,k) integer units.
    a,b = n//2,(n+1)//2
    T,A,E = ([0]*(n+1) for _ in range(3))
    def row(x,i):
        return choose[x][i] if 0 <= i <= x else 0
    for k in range(2,n+1):
        for i in range(max(1,k-b-1),min(k,a+1)):
            j = k-i
            z = i*b*b + j*a*a
            u = weight(z,k)
            T[k] += row(a,i)*row(b,j)*u
            A[k] += row(a-1,i)*row(b+1,j)*weight(i*(b+1)**2+j*(a-1)**2,k)
            if j>b: continue
            # x,y are the endpoints of the missing edge. Count the choices
            # where neither, just x, just y, or both endpoints are selected.
            a0,a1 = row(a-1,i),row(a-1,i-1)
            b0,b1 = row(b-1,j),row(b-1,j-1)
            E[k] += (a0*b0*u + a1*b0*weight(z-2*b+1,k)
                    +a0*b1*weight(z-2*a+1,k))
            if i>=2 and j>=2:
                E[k] += a1*b1*weight(z-2*a-2*b+2,k)
    return T,A,E

def larger(n, choose):
    T,A,E = candidates(n, choose)
    h0 = n//2-1
    edges = n*n//4
    h1 = 6 if n%2 else 4
    for k in range(2,n+1):
        N = choose[n][k]
        x,y = (A[k],E[k]) if k<=threshold(n) else (E[k],A[k])
        assert x>y+N and T[k]>x+N, (n,k,"comparison")
        # Upper bound on n*(F(T)-F(A))/(sqrt(k)*N), numerator over SCALE*N.
        upper = n*(T[k]+N-A[k])
        if k==2:
            assert 2*(n-1)*upper < SCALE*N*n*min(h0,h1), (n,k,"pair")
        else:
            assert 4*upper < SCALE*N*(4*h1-1), (n,k,"further bipartite")
            assert 4*n*upper < SCALE*N*(4*n*h0+4*(edges-h0)-n), (n,k,"odd cycle")

def main(limit):
    if not __debug__: raise RuntimeError("Run without -O so assertions are active")
    if limit < 7: raise ValueError("Choose --max-n at least 7")
    table = [[comb(n,i) for i in range(n+1)] for n in range(limit+2)]
    for n in range(4,8):
        small(n)
        T,A,E = candidates(n,table)
        for name,values in zip(('winner','move','delete'),(T,A,E)):
            assert values == score(graph(n,n//2,name),n)
    for n in range(8,limit+1):
        larger(n,table)
        if n%50 == 0: print('Checked through',n,flush=True)
    print('PASS for all',sum(range(3,limit)),'(n,k) pairs from n=4 through',limit)
    print('Includes every reduction inequality needed in the finite range.')

if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--max-n",type=int,default=400)
    main(parser.parse_args().max_n)

