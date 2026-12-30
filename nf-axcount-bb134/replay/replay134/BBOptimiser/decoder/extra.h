// A relay can depend on another relay which, in a *different* context,
// uses the first one again.  NF130 has such a dependency.  Instead of
// requiring a topological order, propose the wiring simultaneously and
// validate each concrete path.  Decoder::all() bounds every individual walk.
#pragma once
#include "nf.h"

namespace extra_route {
// Seek a different maximum matching without changing pk.match.
// Each augmenting search uses a random starting edge on its adjacency list.
inline bool augment(int i, int tag, int *seen, int *match) {
    int n = pk.ne[i], k = pick(n);
    for (int z = 0; z < n; ++z) {
        int j = pk.edges[i][k];
        if (++k == n) k = 0;
        if (seen[j] == tag) continue;
        seen[j] = tag;
        if (!match[j] || augment(match[j], tag, seen, match)) {
            match[j] = i;
            return true;
        }
    }
    return false;
}

inline void matching(Decoder &d, bool randomise) {
    int *match = pk.match;
    // 'held' is scratch space, disjoint from pk.match and from the result.
    if (randomise) {
        match = d.held;
        fill(match, match + pk.top, 0);
        fill(d.ready, d.ready + pk.top, 0);
        for (int k = 0; k < pk.ns; ++k) {
            d.used[k] = pk.eligible[k];
            swap(d.used[k], d.used[pick(k+1)]);
        }
        for (int k = 0; k < pk.ns; ++k)
            augment(d.used[k], k+1, d.ready, match);
    }
    d.n = 0;
    for (int i = 0; i < pk.top; ++i) {
        d.partner[i] = 0;
        d.alias[i] = match[i] ? match[i] : i;
        if (!match[i]) {
            d.lab[i] = d.n;
            d.index[d.n++] = i;
        }
    }
    for (int j = V; j < pk.top; ++j) {
        if (int i = match[j]) {
            d.lab[j] = d.lab[i];
            d.partner[i] = j;
            d.partner[j] = i;
        }
    }
}

// A merged relay may dispatch through different forks depending on
// the grandparent bit. This option is tried when both bits are known.
inline int indirect(const Decoder &d, int i, int j, int b, bool randomise) {
    if (pk.prev[i] + pk.prev[j] != 3 || !pk.prev[i] || !pk.prev[j]) return -1;
    int x = pk.child[b][i], y = pk.child[b][j], result = -1, seen = 0;
    for (int z = 0; z < pk.ns; ++z) {
        int k = pk.eligible[z], other = d.partner[k];
        if (!other) continue;
        int a = pk.d[pk.prev[i] == 1 ? k : other].a;
        int c = pk.d[pk.prev[j] == 1 ? k : other].b;
        if (a == i || c == j || pk.child[b][a] != x || pk.child[b][c] != y) continue;
        if (!randomise) return k;
        if (!pick(++seen)) result = k;
    }
    return result;
}
} // namespace extra_route

// Precondition: pk.init(tree) and pk.lower() have run, in that order.
// Mode zero is deterministic and uses the first available direct relays.
// Positive modes vary the relay and matching choices using the batch RNG.
// Only consume d on success. A physical decoder still needs the TM checks.
inline bool reroute(Decoder &d, int mode) {
    if (pk.wrong) return false;
    extra_route::matching(d, (mode & 2) != 0);
    for (int q = V; q < d.n; ++q) {
        int i = d.index[q], j = d.partner[i];
        for (int b = 0; b <= 1; ++b) {
            int r = j ? d.relay(i,j,b,true,mode != 0) : 0;
            if (r < 0 || (r > 0 && (mode & 4))) {
                int v = extra_route::indirect(d,i,j,b,mode != 0);
                if (v >= 0) r = v;
            }
            if (r < 0) return false;
            d.next[q][b] = r ? -d.lab[r] : d.lab[pk.child[b][i]];
        }
    }
    d.entry = d.lab[pk.root];
    d.head = d.lab[pk.header];
    d.aux1 = -1;
    auto reset_ok = [&](int q) {
        d.aux1 = q;
        return d.run(q,0,3,4,S) && d.run(q,3,0,2,Z);
    };
    if (pk.reset < 0 || !reset_ok(d.lab[pk.reset])) {
        int q = V;
        for (; q < d.n; ++q)
            if (reset_ok(q)) break;
        if (q == d.n) {
            if (q >= M) return false;
            d.aux1 = d.n++;
            d.next[q][0] = S;
            d.next[q][1] = d.lab[pk.d[pk.header].a];
        }
    }
    d.aux2 = pk.compare < 0 ? -1 : d.lab[pk.compare];
    if (d.aux2 < 0 || !d.auxcompare(d.aux2)) {
        d.aux2 = -1;
        for (int q = V; q < d.n; ++q) {
            if (d.auxcompare(q)) { d.aux2 = q; break; }
        }
    }
    return d.all();
}
