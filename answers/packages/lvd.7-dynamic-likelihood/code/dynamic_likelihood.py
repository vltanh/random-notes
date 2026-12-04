"""Exact conditional-likelihood cache for a rooted binary dynamic forest.

Supply any nonnegative transition matrices and unary likelihood vectors.
Arithmetic is exact when the values are integers or fractions.
"""
from collections import Counter


class Vertex:
    def __init__(self, label, unary, identity):
        self.label = label
        self.unary = unary
        self.transition = identity
        self.graph_parent = None
        self.children = set()
        self.left = None
        self.right = None
        self.parent = None
        self.virtual = {}
        self.first = self
        self.product = None

    def auxiliary_root(self):
        p = self.parent
        return p is None or (p.left is not self and p.right is not self)


class DynamicLikelihood:
    """Splay-based link/cut trees with ordered matrix products on preferred paths."""
    def __init__(self, states):
        if states < 1:
            raise ValueError("the state alphabet must be nonempty")
        self.states = states
        self.vertices = {}
        self.identity = tuple(tuple(int(i == j) for j in range(states)) for i in range(states))
        self.ones = (1,) * states
        self.work = Counter()

    def _vector(self, values):
        values = tuple(values)
        if len(values) != self.states or any(x < 0 for x in values):
            raise ValueError("expected a nonnegative likelihood vector on the state alphabet")
        return values

    def _matrix(self, values):
        values = tuple(self._vector(row) for row in values)
        if len(values) != self.states:
            raise ValueError("expected a square transition matrix on the state alphabet")
        return values

    def _multiply(self, left, right):
        self.work["matrix_products"] += 1
        columns = tuple(zip(*right, strict=True))
        return tuple(tuple(sum(a * b for a, b in zip(row, col, strict=True)) for col in columns)
                     for row in left)

    def _message(self, path):
        self.work["path_messages"] += 1
        return tuple(sum(row) for row in path.product)

    def _pull(self, node):
        self.work["node_refreshes"] += 1
        likelihood = node.unary
        for message in node.virtual.values():
            likelihood = tuple(a * b for a, b in zip(likelihood, message, strict=True))
        product = tuple(tuple(a * b for a, b in zip(row, likelihood, strict=True))
                        for row in node.transition)
        node.first = node
        if node.left is not None:
            product = self._multiply(node.left.product, product)
            node.first = node.left.first
        if node.right is not None:
            product = self._multiply(product, node.right.product)
        node.product = product

    def _rotate(self, node):
        self.work["rotations"] += 1
        parent = node.parent
        grandparent = parent.parent
        if not parent.auxiliary_root():
            if grandparent.left is parent:
                grandparent.left = node
            else:
                grandparent.right = node
        node.parent = grandparent
        if parent.left is node:
            parent.left = node.right
            if parent.left is not None:
                parent.left.parent = parent
            node.right = parent
        else:
            parent.right = node.left
            if parent.right is not None:
                parent.right.parent = parent
            node.left = parent
        parent.parent = node
        self._pull(parent)
        self._pull(node)

    def _splay(self, node):
        while not node.auxiliary_root():
            parent = node.parent
            if not parent.auxiliary_root():
                common_direction = (parent.left is node) == (parent.parent.left is parent)
                self._rotate(parent if common_direction else node)
            self._rotate(node)

    def _access(self, node):
        previous = None
        current = node
        while current is not None:
            self._splay(current)
            path_parent = current.parent
            outgoing = current.right
            if outgoing is not None:
                current.virtual[outgoing.first] = self._message(outgoing)
            if previous is not None:
                del current.virtual[previous.first]
                previous.parent = current
            current.right = previous
            self._pull(current)
            previous = current
            current = path_parent
            self.work["splice_steps"] += 1
        self._splay(node)

    def _root(self, node):
        self._access(node)
        leftmost = node.first
        self._splay(leftmost)
        return leftmost

    def add_vertex(self, label, unary=None):
        if label in self.vertices:
            raise ValueError("vertex identity already exists")
        weights = self.ones if unary is None else self._vector(unary)
        node = Vertex(label, weights, self.identity)
        self._pull(node)
        self.vertices[label] = node

    def set_unary(self, label, weights):
        node = self.vertices[label]
        weights = self._vector(weights)
        self._access(node)
        node.unary = weights
        self._pull(node)

    def set_transition(self, child_label, weights):
        child = self.vertices[child_label]
        if child.graph_parent is None:
            raise ValueError("a component root has no incoming transition")
        weights = self._matrix(weights)
        self._access(child)
        child.transition = weights
        self._pull(child)

    def link(self, parent_label, root_label, weights):
        parent = self.vertices[parent_label]
        root = self.vertices[root_label]
        weights = self._matrix(weights)
        if root.graph_parent is not None or len(parent.children) >= 2:
            raise ValueError("link requires a subtree root and room for another child")
        if self._root(parent) is root:
            raise ValueError("link would create a cycle")
        self._access(root)
        self._access(parent)
        root.transition = weights
        self._pull(root)
        root.parent = root.graph_parent = parent
        parent.children.add(root)
        parent.virtual[root] = self._message(root)
        self._pull(parent)

    def cut(self, child_label):
        child = self.vertices[child_label]
        parent = child.graph_parent
        if parent is None:
            raise ValueError("cannot remove an incoming edge from a root")
        self._access(child)
        child.left.parent = None
        child.left = None
        parent.children.remove(child)
        child.parent = child.graph_parent = None
        transition = child.transition
        child.transition = self.identity
        self._pull(child)
        return parent.label, transition

    def likelihood(self, any_vertex):
        """Sum the likelihood of the component containing this vertex."""
        node = self.vertices[any_vertex]
        self._access(node)
        return sum(self._message(node))
