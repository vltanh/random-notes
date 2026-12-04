#!/usr/bin/env python3
"""Summarize one query in a pplacer/SCAMPP jplace file using reported weights."""

import argparse
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path

from robust import MetricTree, uncapped


def newick_tokens(string):
    """Read jplace edge annotations, skipping bracketed Newick comments."""
    index = 0
    reserved = '(),:;{}[]'
    while index < len(string):
        ch = string[index]
        if ch.isspace():
            index += 1
        elif ch == '[':
            depth = 1
            index += 1
            while index < len(string) and depth:
                depth += (string[index] == '[') - (string[index] == ']')
                index += 1
            if depth:
                raise ValueError('unterminated Newick comment')
        elif ch in "'\"":
            quote = ch
            index += 1
            label = []
            while index < len(string):
                ch = string[index]
                index += 1
                if ch != quote:
                    label.append(ch)
                elif index < len(string) and string[index] == quote:
                    label.append(ch)
                    index += 1
                else:
                    break
            else:
                raise ValueError('unterminated quoted Newick label')
            yield 'label', ''.join(label)
        elif ch in reserved:
            yield ch, ch
            index += 1
        else:
            start = index
            while index < len(string) and not string[index].isspace() and string[index] not in reserved:
                index += 1
            yield 'label', string[start:index]


def parse_edges(string):
    """Read numbered edges from a rooted, possibly multifurcating jplace tree."""
    tokens = iter(newick_tokens(string))
    look = next(tokens, ('end', None))
    stack = []
    edges = {}
    next_node = 0

    def take(kind):
        nonlocal look
        if look[0] != kind:
            raise ValueError(f'expected {kind} in the jplace tree, got {look[0]}')
        answer = look[1]
        look = next(tokens, ('end', None))
        return answer

    def finish(node, parent):
        nonlocal next_node
        if look[0] == 'label':
            take('label')
        length = None
        if look[0] == ':':
            take(':')
            length = Fraction(take('label'))
        edge = None
        if look[0] == '{':
            take('{')
            edge = int(take('label'))
            take('}')
        if parent is None:
            if edge is None:
                return
            if length is None:
                length = Fraction(0)
        if edge is None or length is None or length < 0 or edge in edges:
            raise ValueError('every metric edge needs a distinct id and nonnegative length')
        if parent is None:
            parent = next_node
            next_node += 1
        edges[edge] = parent, node, length

    need_subtree = True
    while True:
        if need_subtree:
            parent = stack[-1] if stack else None
            node = next_node
            next_node += 1
            if look[0] == '(':
                take('(')
                stack.append(node)
                continue
            if look[0] not in ('label', ':'):
                raise ValueError('missing leaf or clade in jplace tree')
            finish(node, parent)
            need_subtree = False
        elif look[0] == ',' and stack:
            take(',')
            need_subtree = True
        elif look[0] == ')' and stack:
            take(')')
            node = stack.pop()
            finish(node, stack[-1] if stack else None)
        elif not stack and look[0] in (';', 'end'):
            while look[0] == ';':
                take(';')
            if look[0] != 'end':
                raise ValueError('unexpected trailing material in jplace tree')
            return edges
        else:
            raise ValueError('malformed jplace tree')


def summarize(data, name, outside=0, weight_field='like_weight_ratio', top=None):
    """Return a minimax location and risk over the entire reported backbone.

    The jplace field is used as supplied within the evaluated population.
    `outside` is a sensitivity parameter for mass outside that population.
    `top` may additionally censor the returned list without renormalizing it.
    """
    outside = Fraction(outside)
    if not 0 <= outside <= 1 or top is not None and top < 1:
        raise ValueError('outside must be in [0,1] and top must be positive')
    edges = parse_edges(data['tree'])
    fields = data['fields']
    i_edge, i_distal, i_weight = (fields.index(k) for k in ('edge_num', 'distal_length', weight_field))
    queries = []
    for group in data['placements']:
        names = group.get('n', []) + [k for k, _ in group.get('nm', [])]
        if name in names:
            queries.append(group['p'])
    if len(queries) != 1:
        raise ValueError('each queried name must occur in exactly one placement group')
    rows = sorted(queries[0], key=lambda row: row[i_weight], reverse=True)
    tol = Fraction(1, 10**9)
    if any(row[i_weight] < 0 for row in rows):
        raise ValueError('placement weights cannot be negative')
    normalizer = sum(Fraction(row[i_weight]) for row in rows)
    if normalizer > 1 + tol:
        raise ValueError('returned weights sum to more than one')
    rounding_rescale = normalizer if abs(normalizer - 1) <= tol else Fraction(1)
    if top is not None:
        rows = rows[:top]
    by_edge = defaultdict(lambda: defaultdict(Fraction))
    for row in rows:
        eid = int(row[i_edge])
        length = edges[eid][2]
        distal = Fraction(row[i_distal])
        if distal < -tol or distal > length + tol:
            raise ValueError(f'placement distance outside edge {eid}')
        distal = min(length, max(Fraction(0), distal))
        by_edge[eid][distal] += Fraction(row[i_weight]) * (1 - outside) / rounding_rescale
    retained = sum(w for positions in by_edge.values() for w in positions.values())
    links = []
    point_to_native = {}
    piece_to_native = {}
    known = defaultdict(Fraction)
    next_node = max((u for edge in edges.values() for u in edge[:2]), default=0) + 1
    for eid, (parent, child, length) in edges.items():
        points = by_edge[eid]
        point_to_native.setdefault(parent, (eid, length))
        point_to_native.setdefault(child, (eid, Fraction(0)))
        known[child] += points.get(0, 0)
        if length:
            known[parent] += points.get(length, 0)
        prev_node, prev_pos = child, Fraction(0)
        for distal in sorted(x for x in points if 0 < x < length) + [length]:
            if distal == length:
                node = parent
            else:
                node = next_node
                next_node += 1
                known[node] += points[distal]
                point_to_native[node] = eid, distal
            links.append((prev_node, node, distal - prev_pos))
            piece_to_native[prev_node, node] = eid, prev_pos, distal
            piece_to_native[node, prev_node] = eid, distal, prev_pos
            prev_node, prev_pos = node, distal
    graph = MetricTree(links)
    output = uncapped(graph, {u: w for u, w in known.items() if w}, 1 - retained)

    def native(p):
        if p.u == p.v:
            if p.u not in point_to_native:
                return {'vertex': p.u}
            eid, distal = point_to_native[p.u]
        else:
            eid, lower, upper = piece_to_native[p.u, p.v]
            length = graph.adj[p.u][p.v]
            distal = lower + (upper - lower) * p.offset / length
        return {'edge_num': eid, 'distal_length': float(distal)}

    return {
        'query': name,
        'retained_weight': float(retained),
        'omitted_weight': float(1 - retained),
        'assumed_outside_weight': float(outside),
        'representative': native(output.representative),
        'possible_support_center': native(output.center),
        'possible_support_diameter': float(output.diameter),
        'best_case_distance': float(output.lower_risk),
        'worst_case_distance': float(output.upper_risk),
        'sensitivity': [{'near': native(a), 'far': native(b), 'critical_omitted_weight': float(u)}
                        for a, b, u in output.transitions],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('jplace', type=Path)
    parser.add_argument('query')
    parser.add_argument('--outside-fraction', default=Fraction(0), type=Fraction)
    parser.add_argument('--weight-field', default='like_weight_ratio')
    parser.add_argument('--top', type=int)
    args = parser.parse_args()
    data = json.loads(args.jplace.read_text(), parse_float=Fraction)
    print(json.dumps(summarize(data, args.query, args.outside_fraction, args.weight_field, args.top), indent=2))


if __name__ == '__main__':
    main()
