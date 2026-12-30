// Rebuild the decoder using only the chosen rows and binary parse tree.
#include "BBOptimiser/decoder/nf.h"

int main() {
    std::string tag, tree;
    if (!(std::cin >> tag >> tree)) return 2;
    pl = true;   // plus can be reached from either side
    rng = 1;
    Tree t{};
    t.load(tree);
    auto word = tag;
    std::erase(word, ',');
    if (word != t.word() || !t.allowed() || t.depth[t.root] > 20) return 3;
    pk.init(t);
    const auto bound = pk.lower();
    if (pk.wrong || pk.unique - V != 50 || bound != 42) return 4;
    Decoder d{};
    d.make(1);
    if (d.cost() != 42 || !d.all()) return 5;
    d.output(tag, t);
}
