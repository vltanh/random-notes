"""Incremental exact search over enlarging species-cluster families."""

from collections import defaultdict
from heapq import heapify, heappop, heappush


class ClusterSearch:
    def __init__(self, full, score_tripartition):
        self.full = full
        self.clusters = {1 << i for i in range(full.bit_length()) if full & (1 << i)}
        self.graph = defaultdict(set)
        self.parents = defaultdict(set)
        self.scores = dict.fromkeys(self.clusters, 0)
        self.choices = {}
        self.weights = {}
        self.score_tripartition = score_tripartition

    def discover(self, new):
        """Enumerate transitions with at least one new parent or child."""
        added = defaultdict(set)

        def consider(parent, child):
            if child != parent and child & parent == child:
                other = parent ^ child
                if other in self.clusters:
                    added[parent].add(tuple(sorted((child, other))))

        for cluster in new:
            for other in self.clusters:
                consider(cluster, other)
                consider(other, cluster)
        return added

    def optimize_batch(self, clusters):
        new = (set(clusters) | {self.full}) - self.clusters
        if any(s <= 0 or s & self.full != s for s in new):
            raise ValueError("candidate cluster outside the species mask")
        self.clusters.update(new)
        added = self.discover(new)
        dirty = set()
        for parent, pairs in added.items():
            fresh = pairs - self.graph[parent]
            if fresh:
                dirty.add(parent)
                self.graph[parent].update(fresh)
                for a, b in fresh:
                    self.parents[a].add(parent)
                    self.parents[b].add(parent)

        pending = [(cluster.bit_count(), cluster) for cluster in dirty]
        heapify(pending)
        changed = 0
        visited = 0
        scored = 0
        while pending:
            _, parent = heappop(pending)
            dirty.remove(parent)
            visited += 1
            old = self.scores.get(parent, -1)
            best = old
            choice = self.choices.get(parent)
            for a, b in self.graph[parent]:
                if a not in self.scores or b not in self.scores:
                    continue
                parts = tuple(sorted((a, b, self.full ^ parent)))
                if parts not in self.weights:
                    self.weights[parts] = self.score_tripartition(parts)
                    scored += 1
                new_score = self.scores[a] + self.scores[b] + self.weights[parts]
                if new_score > best:
                    best, choice = new_score, (a, b)
            if best == old:
                continue
            self.scores[parent] = best
            self.choices[parent] = choice
            changed += 1
            for ancestor in self.parents[parent] - dirty:
                heappush(pending, (ancestor.bit_count(), ancestor))
                dirty.add(ancestor)
        return {"new_clusters": len(new), "visited_states": visited,
                "improved_states": changed, "new_tripartition_scores": scored}

    def tree(self, taxa):
        def render(cluster):
            if cluster not in self.choices:
                return taxa[cluster.bit_length() - 1]
            a, b = self.choices[cluster]
            return f"({render(a)},{render(b)})"

        if self.full not in self.scores:
            raise ValueError("cluster family contains no full species tree")
        return render(self.full) + ";"
