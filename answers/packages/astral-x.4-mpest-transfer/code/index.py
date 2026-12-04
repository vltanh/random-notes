"""Rooted binary tree indices and compact range counts."""

from bisect import bisect_left
from math import isfinite
import re


class Tree:
    def __init__(self, text):
        tokens = re.findall(r"[^(),:;\s]+|[(),:;]", text)
        self.children, self.label, self.length, self.parent, self.depth = [], [], [], [], []
        self.leaves, self.lo, self.hi, self.end = [], [], [], []
        cursor = 0

        def begin(parent):
            node = len(self.children)
            self.children.append([])
            self.label.append(None)
            self.length.append(0.0)
            self.parent.append(parent)
            self.depth.append(0 if parent < 0 else self.depth[parent] + 1)
            self.lo.append(len(self.leaves))
            self.hi.append(None)
            self.end.append(None)
            if parent >= 0:
                self.children[parent].append(node)
            return node

        def finish(node):
            nonlocal cursor
            if cursor < len(tokens) and tokens[cursor] == ":":
                value = float(tokens[cursor + 1])
                if not isfinite(value) or value < 0:
                    raise ValueError("expected finite nonnegative branch lengths")
                self.length[node] = value
                cursor += 2
            self.hi[node] = len(self.leaves)
            self.end[node] = len(self.children)

        stack = []
        try:
            while True:
                node = begin(stack[-1] if stack else -1)
                name = tokens[cursor]
                cursor += 1
                if name == "(":
                    stack.append(node)
                    continue
                if name in "(),:;" or "'" in name or '"' in name:
                    raise ValueError("expected plain unquoted leaf names")
                self.label[node] = name
                self.leaves.append(name)
                finish(node)

                while stack and tokens[cursor] == ")":
                    closed = stack.pop()
                    if len(self.children[closed]) != 2:
                        raise ValueError("expected a rooted binary tree")
                    cursor += 1
                    if cursor < len(tokens) and tokens[cursor] not in "),:;":
                        cursor += 1
                    finish(closed)
                if not stack:
                    break
                if len(self.children[stack[-1]]) != 1 or tokens[cursor] != ",":
                    raise ValueError("expected a rooted binary tree")
                cursor += 1
        except IndexError as error:
            raise ValueError("incomplete Newick tree") from error
        if tokens[cursor:] not in ([], [";"]):
            raise ValueError("unexpected trailing Newick tokens")
        self.children = [tuple(kids) for kids in self.children]
        self.node_by_name = {name: i for i, name in enumerate(self.label) if name is not None}
        if len(self.node_by_name) != len(self.leaves):
            raise ValueError("expected at most one lineage per species per locus")

        self.head = [0] * len(self.children)
        for node, kids in enumerate(self.children):
            if kids:
                heavy = max(kids, key=lambda child: self.end[child] - child)
                for child in kids:
                    self.head[child] = self.head[node] if child == heavy else child

    def lca(self, a, b):
        while self.head[a] != self.head[b]:
            if self.depth[self.head[a]] < self.depth[self.head[b]]:
                a, b = b, a
            a = self.parent[self.head[a]]
        return a if self.depth[a] <= self.depth[b] else b

    def sectors(self, paired):
        child = paired
        while self.parent[child] >= 0:
            ancestor = self.parent[child]
            a, b = self.children[ancestor]
            yield ancestor, b if a == child else a
            child = ancestor


class RankBits:
    """Store 64 bits per word and one cumulative count per word."""
    def __init__(self, flags):
        self.words = [0] * ((len(flags) + 63) // 64)
        for position, flag in enumerate(flags):
            if flag:
                self.words[position // 64] |= 1 << (position % 64)
        self.prefix = [0]
        for word in self.words:
            self.prefix.append(self.prefix[-1] + word.bit_count())

    def ones_before(self, stop):
        block, offset = divmod(stop, 64)
        if not offset:
            return self.prefix[block]
        return self.prefix[block] + (self.words[block] & ((1 << offset) - 1)).bit_count()


class Wavelet:
    """Count leaf positions lying in both a gene and a species interval."""
    def __init__(self, values):
        self.alphabet = sorted(set(values))
        compressed = {v: i for i, v in enumerate(self.alphabet)}
        self.width = max(1, (len(compressed) - 1).bit_length())
        self.levels = []
        order = [compressed[v] for v in values]
        for shift in range(self.width - 1, -1, -1):
            flags = [(value >> shift) & 1 for value in order]
            bins = [[], []]
            for value, flag in zip(order, flags):
                bins[flag].append(value)
            self.levels.append((len(bins[0]), RankBits(flags)))
            order = bins[0] + bins[1]

    def below(self, start, end, threshold):
        if threshold <= 0:
            return 0
        if threshold >= (1 << self.width):
            return end - start
        collected = 0
        for level, (nzeros, bits) in enumerate(self.levels):
            left1, right1 = bits.ones_before(start), bits.ones_before(end)
            left0, right0 = start - left1, end - right1
            if threshold & (1 << (self.width - 1 - level)):
                collected += right0 - left0
                start, end = nzeros + left1, nzeros + right1
            else:
                start, end = left0, right0
        return collected

    def rectangle(self, left, right, low, high):
        hi = bisect_left(self.alphabet, high)
        lo = bisect_left(self.alphabet, low)
        return self.below(left, right, hi) - self.below(left, right, lo)
