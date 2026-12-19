// Optional finite search. See README.md for the restrictions on rewrites.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
constexpr int N = 165, limit = 480, windows = 4048;
struct Act { int write, direction, target; };
struct Config {
    int state, head;
    uint64_t tape;
    bool operator==(const Config&) const = default;
    int bit() const { return (tape >> head) & 1; }
    bool running() const { return state < N && head >= 0 && head < 50; }
    void step(Act a) {
        tape = (tape & ~(uint64_t(1) << head)) | (uint64_t(a.write) << head);
        head += a.direction;
        state = a.target;
    }
};
struct Visit { Config from, goal; int window, time; };
using Choice = array<Act, 2>;
Choice original[N];
vector<Visit> visits[N];
int first_visit[windows][N];

bool test(const vector<Visit>& cases, int x, int y, const Choice& choice) {
    for (const auto& e : cases) {
        Config c = e.from;
        bool pending = false;
        for (int t = 0; t < limit && c.running(); ++t) {
            bool merged = c.state == x || c.state == y;
            Act a = (merged ? choice : original[c.state])[c.bit()];
            // Keep this possibility if the second transition is still unknown.
            if (a.target < 0) { pending = true; break; }
            c.step(a);
        }
        if (!pending && !(c == e.goal)) return false;
    }
    return true;
}

int check_pair(int x, int y) {
    vector<Visit> cases[2];
    for (int q : {x,y}) for (auto& e : visits[q]) {
        // The original trace remains unchanged up to its first visit to x or y.
        int other = first_visit[e.window][q == x ? y : x];
        if (!other || e.time < other) cases[e.from.bit()].push_back(e);
    }
    vector<Act> possible[2];
    Choice r;
    for (int k : {0,1}) {
        r[1-k] = {0,0,-1};
        for (int u = 0; u < N; ++u) if (u != y)
            for (int w : {0,1}) for (int d : {-1,1}) {
                r[k] = {w,d,u};
                if (test(cases[k],x,y,r)) possible[k].push_back(r[k]);
            }
        if (x == 44 || y == 44) {
            r[k] = {0,-1,N};
            if (test(cases[k],x,y,r)) possible[k].push_back(r[k]);
        }
        if (possible[k].empty()) return 0;
    }
    int count = 0;
    for (auto a : possible[0]) for (auto b : possible[1]) {
        r = {a,b};
        if (test(cases[0],x,y,r) && test(cases[1],x,y,r)) {
            cout << "Candidate " << x << " " << y;
            for (auto f : r)
                cout << " " << f.write << (f.direction == 1 ? "R" : "L") << f.target;
            cout << endl;
            ++count;
        }
    }
    return count;
}

int main() {
    for (int q = 0; q < N; ++q) for (int b : {0,1}) {
        int i, k, w, u;
        char d;
        if (!(cin >> i >> k >> w >> d >> u) || i != q || k != b) return 2;
        original[q][b] = {w, d == 'R' ? 1 : -1, u};
    }
    Config c, goal;
    int n = 0;
    while (cin >> c.state >> c.head >> c.tape >> goal.state >> goal.head >> goal.tape) {
        if (n >= windows) return 2;
        int time = 0;
        while (c.running()) {
            if (++time > limit) return 2;
            int& first = first_visit[n][c.state];
            if (!first) {
                first = time;
                visits[c.state].push_back({c,goal,n,time});
            }
            c.step(original[c.state][c.bit()]);
        }
        if (!(c == goal)) return 2;
        ++n;
    }
    if (n != windows) return 2;
    vector<int> labels{1};
    for (int x = 27; x < N; ++x)
        if (x != 32 && x != 47 && x != 127) labels.push_back(x);
    int pairs = 0, solutions = 0;
    for (int x : labels) for (int y : labels) if (x < y) {
        ++pairs;
        solutions += check_pair(x,y);
    }
    cout << n << " windows, " << labels.size() << " labels, "
         << pairs << " pairs, " << solutions << " candidates.\n";
}
