"""Affine coordinate data for the positive-image tests.

The cases 0, 4 and 5 reuse the coordinate forms of research PR #1915,
pinned at a5292337e7732a8789a155437e70c6f6c3b1f291.
"""

import sympy as sp

u = sp.symbols("u_1:16")
CHERRIES = ("AB DE", "AB CE", "AB CD", "AC DE", "AC BE", "AC BD",
            "AD CE", "AD BE", "AD BC", "AE CD", "AE BD", "AE BC",
            "BC DE", "BD CE", "BE CD")
REFLECTION = str.maketrans("ABCDE", "AEDCB")


def reflected_index(name):
    reflected = ["".join(sorted(cherry.translate(REFLECTION))) for cherry in name.split()]
    return CHERRIES.index(" ".join(sorted(reflected)))


SWAP = {symbol: u[reflected_index(cherries)] for symbol, cherries in zip(u, CHERRIES)}

AFFINE = {0: ('-u_2 + u_3',
     '-u_5 + u_6',
     '-u_10 + u_11 + u_7 - u_8',
     'u_1 + 2*u_10 + u_12 + 3*u_13 + 2*u_2 - u_4 + 4*u_5 + 2*u_7 + 2*u_8 - u_9 - 1',
     'u_1 + 2*u_10 + u_12 + 3*u_14 + 2*u_2 + 2*u_4 + u_5 - u_7 + 2*u_8 + 2*u_9 - 1',
     '-u_14 + u_15'),
 1: ('-u_2 + u_3',
     '-u_5 + u_6',
     '-u_10 + u_11 + u_7 - u_8',
     'u_1 + 2*u_10 + u_12 + 2*u_2 + 2*u_4 + 4*u_5 - u_7 + 2*u_8 + 2*u_9 - 1',
     'u_13 - u_4 + u_7 - u_9',
     'u_14 - u_5',
     'u_15 - u_5'),
 4: ('-u_2 + u_3',
     '-u_5 + u_6',
     '-u_10 + u_11 + u_7 - u_8',
     'u_1 + 2*u_10 + u_12 + 3*u_13 + 2*u_2 - u_4 + 4*u_5 + 2*u_7 + 2*u_8 - u_9 - 1',
     'u_1 + 2*u_10 + u_12 + 3*u_14 + 2*u_2 + 2*u_4 + u_5 - u_7 + 2*u_8 + 2*u_9 - 1',
     '-u_14 + u_15'),
 5: ('-u_2 + u_3',
     '-u_5 + u_6',
     '-u_10 + u_11 + u_7 - u_8',
     'u_1 + 2*u_10 + u_12 + 3*u_13 + 2*u_2 - u_4 + 4*u_5 + 2*u_7 + 2*u_8 - u_9 - 1',
     'u_1 + 2*u_10 + u_12 + 3*u_14 + 2*u_2 + 2*u_4 + u_5 - u_7 + 2*u_8 + 2*u_9 - 1',
     '-u_14 + u_15'),
 6: ('-u_2 + u_3',
     '-u_5 + u_6',
     '-u_7 + u_8',
     '-u_10 + u_11',
     'u_1 + 2*u_10 + u_12 + 3*u_13 + 2*u_2 - u_4 + 4*u_5 + 4*u_7 - u_9 - 1',
     'u_1 + 2*u_10 + u_12 + 3*u_14 + 2*u_2 + 2*u_4 + u_5 + u_7 + 2*u_9 - 1',
     '-u_14 + u_15')}

COORDINATES = {0: ('3*u_10 - 3*u_11 - 3*u_15 + 9*u_6 + 6*u_8 + 3*u_9',
     '3*u_10 + 3*u_15 + 3*u_3 + 3*u_6 + 3*u_8',
     'u_1 + 2*u_13 + 4*u_15 + 2*u_3 - 6*u_6 - u_8 - 2*u_9',
     '3*u_10 - 3*u_11 - 3*u_15 + 12*u_6 + 6*u_8',
     '6*u_15 + 3*u_3 - 9*u_6',
     '3*u_13 + 3*u_15 - 3*u_6 - 3*u_9',
     '6*u_15 - 6*u_6',
     '3*u_10 - 3*u_11 - 3*u_15 + 18*u_6',
     '-15*u_10 + 15*u_11 + 15*u_15'),
 1: ('6*u_10 - 6*u_11 - 9*u_15 + 6*u_8 + 3*u_9',
     '3*u_10 + 6*u_15 + 3*u_3 + 3*u_8',
     'u_1 - 3*u_10 + 3*u_11 + 2*u_13 + 13*u_15 + 2*u_3 - u_8 - 2*u_9',
     '6*u_10 - 6*u_11 - 6*u_15 + 6*u_8',
     '-3*u_10 + 3*u_11 + 12*u_15 + 3*u_3',
     '-3*u_10 + 3*u_11 + 3*u_13 + 15*u_15 - 3*u_9',
     '-3*u_10 + 3*u_11 + 15*u_15',
     '15*u_10 - 15*u_11 + 15*u_15'),
 4: ('9*u_10 - 9*u_11 - 9*u_15 + 9*u_6 + 6*u_8 + 3*u_9',
     '3*u_10 + 3*u_15 + 3*u_3 + 3*u_6 + 3*u_8',
     'u_1 - 6*u_10 + 6*u_11 + 2*u_13 + 10*u_15 + 2*u_3 - 6*u_6 - u_8 - 2*u_9',
     '9*u_10 - 9*u_11 - 9*u_15 + 12*u_6 + 6*u_8',
     '-6*u_10 + 6*u_11 + 12*u_15 + 3*u_3 - 9*u_6',
     '-6*u_10 + 6*u_11 + 3*u_13 + 9*u_15 - 3*u_6 - 3*u_9',
     '-6*u_10 + 6*u_11 + 12*u_15 - 6*u_6',
     '9*u_10 - 9*u_11 - 9*u_15 + 18*u_6',
     '-9*u_10 + 9*u_11 + 9*u_15'),
 5: ('18*u_10 - 18*u_11 - 18*u_15 + 9*u_6 + 6*u_8 + 3*u_9',
     '3*u_10 + 3*u_15 + 3*u_3 + 3*u_6 + 3*u_8',
     'u_1 - 15*u_10 + 15*u_11 + 2*u_13 + 19*u_15 + 2*u_3 - 6*u_6 - u_8 - 2*u_9',
     '18*u_10 - 18*u_11 - 18*u_15 + 12*u_6 + 6*u_8',
     '-15*u_10 + 15*u_11 + 21*u_15 + 3*u_3 - 9*u_6',
     '-15*u_10 + 15*u_11 + 3*u_13 + 18*u_15 - 3*u_6 - 3*u_9',
     '18*u_10 - 18*u_11 - 18*u_15 + 18*u_6',
     '-15*u_10 + 15*u_11 + 21*u_15 - 6*u_6',
     '-15*u_10 + 15*u_11 + 15*u_15'),
 6: ('9*u_15 - 3*u_6 + 6*u_8 + 3*u_9',
     '3*u_11 + 3*u_15 + 3*u_3 + 3*u_6 + 3*u_8',
     'u_1 + 2*u_13 - 8*u_15 + 2*u_3 + 6*u_6 - u_8 - 2*u_9',
     '3*u_13 - 9*u_15 + 9*u_6 - 3*u_9',
     '9*u_15 + 6*u_8',
     '-6*u_15 + 3*u_3 + 3*u_6',
     '-6*u_15 + 6*u_6',
     '15*u_15')}

def affine_coordinates(archive_index):
    return ([sp.sympify(expression) for expression in AFFINE[archive_index]],
            [sp.sympify(expression) for expression in COORDINATES[archive_index]])
