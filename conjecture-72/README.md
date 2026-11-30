# WOWII Conjecture 72: a 17-vertex counterexample

**Conjecture.** For every connected graph G,

    tree(G) >= ceil( avg_ecc(G) + maxl(G)/3 )

- tree(G): the largest number of vertices of an induced tree
- avg_ecc(G): the average eccentricity
- maxl(G): the largest independence number of a vertex neighbourhood

The statement is the one in `FormalConjectures/WrittenOnTheWallII/GraphConjecture72.lean`.

The conjecture was already known to be false. [Issue #7662](https://github.com/google-deepmind/formal-conjectures/issues/7662) and [PR #7666](https://github.com/google-deepmind/formal-conjectures/pull/7666) give a 31-vertex, 312-edge counterexample and make no claim about the minimum order. The graphs here are smaller. They were found independently, before I saw that work.

## The 17-vertex graph (43 edges)

`ce72_n17_edges.txt`:

    0-1 0-2 0-3 0-4 1-2 1-3 1-4 2-3 2-4 3-4 0-5 1-5 2-5 3-5 4-5 5-6 5-7 5-8 6-9 7-9 8-9 9-10 9-11
    10-12 10-13 10-14 10-15 10-16 11-12 11-13 11-14 11-15 11-16 12-13 12-14 12-15 12-16 13-14 13-15
    13-16 14-15 14-16 15-16

The structure, from one end to the other:
- the clique {0,...,4}
- vertex 5, joined to every vertex of that clique
- the independent set {6,7,8}, each joined to 5
- vertex 9, joined to 6, 7 and 8
- the independent pair {10,11}, each joined to 9
- the clique {12,...,16}, joined completely to 10 and 11

| | value | why |
|---|---|---|
| tree | 6 | An induced tree uses at most 2 vertices of a clique. Through 9 it takes at most 2 on the right side and at most 3 on the left. Without 9 it has at most 5. The path 0-5-6-9-10-12 attains 6. |
| maxl | 5 | Vertex 9's neighbours 6, 7, 8, 10, 11 are pairwise non-adjacent. No vertex does better. |
| sum of eccentricities | 74 | Clique vertices have eccentricity 5, vertex 5 has 4, vertices 6, 7, 8 have 3, vertex 9 has 3, and 10, 11 have 4. |

So avg_ecc + maxl/3 = 74/17 + 5/3 = 307/51 ≈ 6.02. The ceiling is 7, but tree = 6.

**Family.** With the two end cliques of sizes x and y, tree = 6 and maxl = 5 stay the same, and the eccentricities sum to 5(x+y) + 24 over x+y+7 vertices. The conjecture fails exactly when x + y ≥ 10. For example, `python3 ce72b.py 5 5` reports FAILS and `python3 ce72b.py 4 5` (16 vertices) reports HOLDS.

## The 19-vertex graph (74 edges)

Two cliques of 7. Each clique is joined completely to its own pair of non-adjacent gate vertices, and one centre vertex is adjacent to all four gates. Here tree = 5, maxl = 4, avg_ecc = 70/19, and 70/19 + 4/3 ≈ 5.02. These are the same parameters as the 31-vertex graph. Run `python3 ce72.py 7`; the file is `ce72_n19_edges.txt`.

## Checks

1. `ce72.py` and `ce72b.py`: networkx only. They search vertex subsets by size for induced trees.
2. An independent bitmask checker in Python, plus a C checker, cross-checked on all graphs up to 7 vertices (see `../search`).
3. `CE72.lean`: plain Lean 4 (v4.33.1), no Mathlib. It proves tree ≤ 6, that a 6-vertex induced tree exists, that the eccentricity sum is 74, the 5-leaf star, and the final inequality. `tree_le_six` uses `native_decide`; the rest are kernel-checked. `#print axioms` shows no `sorry`.

**Limitation:** `CE72.lean` uses its own bitmask definitions. Connecting it to the Mathlib `SimpleGraph` statement in Formal Conjectures is not done yet.

## How small can a counterexample be?

- No connected graph on 10 or fewer vertices is a counterexample. This was checked exhaustively.
- Blowing up a vertex of maximum eccentricity into a clique of true twins leaves tree, maxl and every eccentricity unchanged, and raises the average eccentricity. Over every connected skeleton on 10 or fewer vertices, the smallest counterexample obtainable this way has 17 vertices.
- A counterexample on 11–16 vertices whose twin-reduced skeleton has 11 or more vertices is **not** ruled out. So "17 is the minimum" is open.
