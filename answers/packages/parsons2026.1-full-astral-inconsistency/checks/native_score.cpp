// Test-only harness for the pinned ASTER objective classes, with oracle rooting.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <stdexcept>
#include <vector>

using score_t = long long;
#include "multitree.hpp"

using Labels = std::bitset<4>;

std::pair<int, Labels> read_tree(TripartitionInitializer& init) {
    int token;
    if (!(std::cin >> token)) throw std::runtime_error("incomplete rooted tree");
    int u = init.nodes[0].size();
    init.nodes[0].emplace_back();
    if (0 <= token && token < 4) {
        init.leafParent[0][token].push_back(u);
        return {u, Labels(1U << token)};
    }
    if (token != -1) throw std::runtime_error("invalid tree token");
    auto left = read_tree(init);
    auto right = read_tree(init);
    if (left.second.count() > right.second.count()) std::swap(left, right);
    auto& node = init.nodes[0][u];
    node.small = left.first;
    node.large = right.first;
    init.nodes[0][left.first].up = u;
    init.nodes[0][right.first].up = u;
    node.dup = (left.second & right.second).any();
    Labels together = left.second | right.second;
    if (node.dup) {
        const Labels extra = together & ~right.second;
        for (int s = 0; s < 4; ++s) {
            if (extra[s]) init.leafParent[0][s].push_back(u);
        }
    }
    return {u, together};
}

int main() {
    const std::array<std::array<int, 4>, 6> tripartitions = {{
        {{0,1,2,2}}, {{0,0,1,2}}, {{0,2,1,2}},
        {{0,1,0,2}}, {{0,2,2,1}}, {{0,1,2,0}}
    }};
    int n;
    if (!(std::cin >> n)) return 1;
    for (int i = 0; i < n; ++i) {
        TripartitionInitializer init;
        init.nodes.resize(1);
        init.leafParent = {{{}, {}, {}, {}}};
        read_tree(init);
        Quadrupartition quad(init);
        for (int species = 0; species < 4; ++species) quad.update(species, species);
        auto support = quad.score();
        Tripartition q(init);
        for (int j = 0; j < 3; ++j) {
            score_t score = 0;
            for (int side = 0; side < 2; ++side) {
                for (int species = 0; species < 4; ++species) {
                    q.update(tripartitions[2*j+side][species], species);
                }
                score += q.score();
            }
            if (score != support[j]) return 2;
            std::cout << score << (j == 2 ? '\n' : ' ');
        }
    }
}
