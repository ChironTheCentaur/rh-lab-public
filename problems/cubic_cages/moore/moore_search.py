#!/usr/bin/env python3
"""Size the Moore-graph leaf search for cubic graphs of girth 2d+1 on the Moore number of vertices.

Tree: root 0, BFS labels; leaves = depth-d vertices. Every completion adds edges only between leaves (inner vertices
are full), each leaf gets 2 more edges. Search leaf by leaf (least leaf with spare degree), trying every partner leaf
with spare degree, pruning when the new edge closes a cycle shorter than 2d+1 (BFS distance in the current graph).
Reports completions found and nodes visited. d=2 (Petersen, 10 vertices) MUST find >= 1; d=3 is the McGee question.
"""
import sys
from collections import deque


def tree(d):
    adj = {0: []}
    level = [0]
    nxt = 1
    for depth in range(1, d + 1):
        new = []
        for v in level:
            for _ in range(3 if depth == 1 else 2):
                adj[nxt] = [v]; adj[v].append(nxt); new.append(nxt); nxt += 1
        level = new
    return adj, level


def dist(adj, s, t, cap):
    seen = {s: 0}; q = deque([s])
    while q:
        x = q.popleft()
        if seen[x] >= cap: continue
        for y in adj[x]:
            if y not in seen:
                seen[y] = seen[x] + 1
                if y == t: return seen[y]
                q.append(y)
    return None


def search(d):
    g = 2 * d + 1
    adj, leaves = tree(d)
    nodes = 0; found = []
    def rec():
        nonlocal nodes
        nodes += 1
        open_ = [l for l in leaves if len(adj[l]) < 3]
        if not open_:
            found.append(sorted((a, b) for a in leaves for b in adj[a] if a < b and b in leaves)); return
        u = open_[0]
        for w in open_[1:]:
            if w in adj[u]: continue
            dd = dist(adj, u, w, g - 2)
            if dd is not None and dd + 1 < g: continue
            adj[u].append(w); adj[w].append(u)
            rec()
            adj[u].pop(); adj[w].pop()
    rec()
    return found, nodes


if __name__ == "__main__":
    for d in (2, 3):
        f, n = search(d)
        print(f"d={d} girth>={2*d+1}: completions={len(f)} nodes={n}")
