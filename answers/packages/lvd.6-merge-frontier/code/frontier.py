"""Exact depth versus Type V frontier for a rooted binary LvD tree."""
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Plan:
    component: tuple
    height: int
    type_v_count: int
    children: tuple = ()


class Tree:
    """Vertex numbers are stable preorder positions in a nested JSON tree."""
    def __init__(self, nested):
        self.adjacency = []
        self.leaf_names = {}
        self.edges = []

        def visit(item):
            vertex = len(self.adjacency)
            self.adjacency.append([])
            if isinstance(item, str) and item:
                self.leaf_names[vertex] = item
            else:
                if not isinstance(item, (list, tuple)) or len(item) != 2:
                    raise ValueError("nodes must be leaf names or binary child pairs")
                for child in item:
                    descendant = visit(child)
                    self.adjacency[vertex].append(descendant)
                    self.adjacency[descendant].append(vertex)
                    self.edges.append((vertex, descendant))
            return vertex

        self.root = visit(nested)
        if not self.edges or len(set(self.leaf_names.values())) != len(self.leaf_names):
            raise ValueError("a tree needs at least two distinct leaves")
        self.full_ports = [(1 << len(arms)) - 1 for arms in self.adjacency]
        self.whole = ((self.root, self.full_ports[self.root]),)

        self.directions = []
        self.arm_sizes = []
        for vertex, adjacent in enumerate(self.adjacency):
            first_step = [0] * len(self.adjacency)
            arm_sizes = []
            for port, next_vertex in enumerate(adjacent):
                bit = 1 << port
                todo = [(next_vertex, vertex)]
                for current, previous in todo:
                    first_step[current] = bit
                    todo.extend((other, current) for other in self.adjacency[current]
                                if other != previous)
                arm_sizes.append(len(todo))
            self.directions.append(first_step)
            self.arm_sizes.append(arm_sizes)

    def inside(self, signature, vertex):
        return all(vertex == boundary or ports & self.directions[boundary][vertex]
                   for boundary, ports in signature)

    def size(self, signature):
        omitted = sum(size for boundary, ports in signature
                      for i, size in enumerate(self.arm_sizes[boundary])
                      if not ports & (1 << i))
        return len(self.edges) - omitted

    def signatures(self):
        """Generate all A, B-boundary signatures using native LvD's forced root."""
        vertices = range(len(self.adjacency))
        for count in (1, 2):
            for boundaries in combinations(vertices, count):
                port_sets = [
                    [ports for ports in range(1, self.full_ports[v] + 1)
                     if v == self.root or ports != self.full_ports[v]]
                    for v in boundaries]
                for ports_a in port_sets[0]:
                    if count == 1:
                        signature = ((boundaries[0], ports_a),)
                        if boundaries[0] == self.root or not self.inside(signature, self.root):
                            yield signature
                        continue
                    a, b = boundaries
                    if not ports_a & self.directions[a][b]:
                        continue
                    for ports_b in port_sets[1]:
                        if not ports_b & self.directions[b][a]:
                            continue
                        signature = ((a, ports_a), (b, ports_b))
                        if self.root in boundaries or not self.inside(signature, self.root):
                            yield signature

    def splits(self, signature):
        """Enumerate legal joins whose connected parent has this signature."""
        for pivot, all_ports in enumerate(self.full_ports):
            if not self.inside(signature, pivot):
                continue
            ports = next((chosen for boundary, chosen in signature if boundary == pivot),
                         all_ports)
            if ports.bit_count() < 2:
                continue
            anchor = ports & -ports
            preferred = (ports - 1) & ports
            while preferred:
                if preferred & anchor:
                    left = [(pivot, preferred)]
                    right = [(pivot, ports ^ preferred)]
                    for boundary, chosen in signature:
                        if boundary == pivot:
                            continue
                        child = left if preferred & self.directions[pivot][boundary] else right
                        child.append((boundary, chosen))
                    if len(left) <= 2 and len(right) <= 2:
                        yield tuple(sorted(left)), tuple(sorted(right))
                preferred = (preferred - 1) & ports

    def edge_set(self, signature):
        """Identify the original edge leaves represented by a signature."""
        return tuple(edge for edge in self.edges if all(self.inside(signature, v) for v in edge))

    def minimum_by_height(self, maximum_height):
        if maximum_height < 0:
            raise ValueError("height must be nonnegative")
        by_size = sorted((self.size(signature), signature) for signature in self.signatures())
        cells = {signature: Plan(signature, 0, 0) for size, signature in by_size if size == 1}
        results = {0: cells.get(self.whole)}
        for height_cap in range(1, min(maximum_height, len(self.edges) - 1) + 1):
            next_cells = cells.copy()
            for size, signature in by_size:
                if size == 1:
                    continue
                if size > 1 << height_cap:
                    break
                current_best = cells.get(signature)
                if current_best is not None and current_best.type_v_count == 0:
                    continue
                for left, right in self.splits(signature):
                    if left not in cells or right not in cells:
                        continue
                    a, b = cells[left], cells[right]
                    type_v = a.type_v_count + b.type_v_count + int(len(left) == len(right) == 2)
                    height = 1 + max(a.height, b.height)
                    incumbent = next_cells.get(signature)
                    if incumbent is None or (type_v, height) < (incumbent.type_v_count, incumbent.height):
                        next_cells[signature] = Plan(signature, height, type_v, (a, b))
            cells = next_cells
            results[height_cap] = cells.get(self.whole)
            if results[height_cap] is not None and results[height_cap].type_v_count == 0:
                break
        return results

    def schedule(self, plan):
        """Return stable original edge IDs and nested legal merge records."""
        if not plan.children:
            edge, = self.edge_set(plan.component)
            return {"edge": edge}
        left, right = plan.children
        return {
            "type_v": len(left.component) == len(right.component) == 2,
            "children": [self.schedule(left), self.schedule(right)],
        }

    def longest_path(self):
        order = [(self.root, None, 0)]
        for node, parent, depth in order:
            order.extend((neighbour, node, depth + 1) for neighbour in self.adjacency[node]
                         if neighbour != parent)
        return max(depth for _, _, depth in order)


def improvements(minima):
    """Keep just the height budgets at which the optimum price improves."""
    pairs = []
    for height_cap, plan in minima.items():
        if plan is not None and (not pairs or plan.type_v_count < pairs[-1][1]):
            pairs.append((height_cap, plan.type_v_count))
    return pairs
