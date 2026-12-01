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
3. **`CE72M.lean`: a Mathlib-checked certificate against the Formal Conjectures statement.** It proves `CE72.not_conjecture72`, which is exactly the negation of `conjecture72Statement` in `FormalConjectures/WrittenOnTheWallII/GraphConjecture72.lean`, using the repository's own definitions `largestInducedTreeSize`, `averageEccentricity` and `indepNeighborsCard`. No `sorry` and no `native_decide`: `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. Checked with Lean 4.33.1 and the Mathlib version pinned by Formal Conjectures (`lake env lean CE72M.lean` from a Formal Conjectures checkout, about 45 seconds).
   - The method is adapted from Jonas J. Gebendorfer's certificate for the 31-vertex graph (Apache 2.0). An induced tree uses at most one vertex of each clique, so it projects onto a 9-vertex skeleton, where `decide` checks every subset. The eccentricity lower bounds come from two 1-Lipschitz distance potentials.
4. `CE72.lean`: the earlier self-contained Lean 4 file with bitmask definitions (no Mathlib; `tree_le_six` uses `native_decide`). Superseded by `CE72M.lean`.

## How small can a counterexample be? 17 is the minimum

**Every connected graph on at most 16 vertices satisfies the conjecture**, so 17 is the smallest order of a counterexample. This is a computer-assisted proof; the argument, the code, the counts at each level and SHA-256 checksums are in [`minimality/`](minimality/).

In short: a counterexample on n ≤ 16 vertices must satisfy 2·tree < 3·diam − 1 and 3(S + (16 − n)·diam) > 16(2·tree + 1), where S is the eccentricity sum. Both conditions survive deleting a well-chosen leaf of a breadth-first tree, so every candidate grows from the 5-vertex path inside that class. The class has 1,241,948 graphs at 16 vertices, and none of them is a counterexample.

A second family fails from 18 vertices: K_x – a – {3 independent} – c – {3 independent} – b – K_y, consecutive layers completely joined, has tree 7, maxl 6, diameter 6 and fails exactly when x + y ≥ 9.
