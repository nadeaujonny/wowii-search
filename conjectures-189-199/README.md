# Conjectures 189 and 199: partial results (December 2026)

Both are stated in Lean in Formal Conjectures and are still open.

- **189.** If G is connected with n > 1 and max_v distEven(v) ≤ 1 + σ(G), then G has a Hamiltonian path. distEven(v) counts the vertices at even distance from v, including v itself. σ(G) is the second-smallest degree.
- **199.** If G is connected with n > 1 and tree(G) − 2 ≤ κ(G), then G has a Hamiltonian path. tree(G) is the order of a largest induced tree, and κ(G) is the vertex connectivity.

## Prior work (read this first)

- [Issue #8744](https://github.com/google-deepmind/formal-conjectures/issues/8744) checks both conjectures on every connected graph with at most 11 vertices. It also notes that 189 holds for diameter ≤ 2 by Ore's theorem, and that by Chvátal–Erdős a counterexample to 199 needs α ≥ κ + 2.
- [PR #8949](https://github.com/google-deepmind/formal-conjectures/pull/8949) proves 199 in Lean when κ ≤ 1.

Everything below is in addition to those.

## 199: graphs with tree(G) ≤ 4 have no counterexample on at most 12 vertices

Graphs with no induced tree on t + 1 vertices form a class that is closed under deleting a non-cut vertex. So every connected member can be grown from a smaller one by adding a vertex (`../search/tk.c`, mode `gen`). A counterexample with tree t needs κ ≥ t − 2 and α ≥ t. The table counts the class members that satisfy both and are checked for a Hamiltonian path (`t199.c`).

| n | class size (tree ≤ 4) | κ ≥ t − 2 and α ≥ t | counterexamples |
|---|---|---|---|
| 11 | 240,991 | 593 | 0 |
| 12 | 2,473,191 | 2,050 | 0 |

The class grows about 10× per vertex because clique blow-ups stay inside it, so this only reaches one vertex past the exhaustive bound. Validation: generating with no tree limit reproduces the counts of connected graphs through 8 vertices. The tree distribution reproduces the numbers of trees. The filters agree with an independent networkx version (`xc199.py`) on all graphs with 7 and 8 vertices. The Hamiltonian-path routine agrees with a brute-force search on 400 random 11-vertex graphs.

`a199_11.c` cross-checks #8744 for n = 11 and tree 6. That case forces an independent 6-set whose vertices each see at least 4 of the other 5. Up to permuting the 6-set there are 473,088 such graphs. 30,400 of them have no Hamiltonian path, and none of those satisfies the hypothesis.

## 199: split graphs

**Lemma.** Let G be a connected split graph with clique K (k vertices) and independent set I (m vertices). If m ≥ k + 2, then tree(G) ≥ κ(G) + 3, so G does not satisfy the hypothesis of 199.

*Proof.* Let d = κ(G) ≥ 1. Every vertex of I has degree at least d. For x ∈ K let D_x = N(x) ∩ I. Suppose tree(G) ≤ d + 2. Two kinds of induced tree bound the sets D_x:

- The star on x and D_x gives |D_x| ≤ d + 1.
- For distinct x, y ∈ K, the double star on the edge xy with leaves (D_x \ D_y) ∪ (D_y \ D_x) gives |D_x Δ D_y| ≤ d.

For i ∈ I let a_i = |N(i)| ≥ d. Then md ≤ Σ a_i = Σ |D_x| ≤ k(d + 1). So the total excess Σ (a_i − d) is at most k(d + 1) − (k + 2)d = k − 2d. Hence 2d ≤ k and d ≤ a_i ≤ k − d.

Count pairs: Σ_{x<y} |D_x Δ D_y| = Σ_i a_i(k − a_i). Each term is at least d(k − d) ≥ dk/2, so the sum is at least m·dk/2. The sum is also at most C(k, 2)·d. So m ≤ k − 1, a contradiction. ∎

**Lean proof.** The lemma is formally proved in Lean 4 + Mathlib, using the exact Formal Conjectures definitions of tree(G) and κ(G): [nadeaujonny/wowii-199-split-graphs](https://github.com/nadeaujonny/wowii-199-split-graphs). There is no `sorry`, and the proof uses only Lean's standard axioms. It also builds inside Formal Conjectures with `lake build --wfail`. It has been submitted to the [Palomar](https://palomar-registry.org/) registry.

Brute-force check (`split199x.py`): every split graph with (k, m) = (3, 5), (3, 6), (4, 6), 40,146 graphs in all, violates the hypothesis.

This rules out the simplest way to have no Hamiltonian path: too many independent vertices for the clique to separate. Non-traceable split graphs with m ≤ k + 1 are not covered.

## 189: cliques separated by a small cut

**Lemma.** Let S ⊆ V(G) be a set of vertices that each have a neighbour outside S. Suppose G − S consists of c ≥ |S| + 2 cliques Q_1, …, Q_c, each with at least |S| + 1 vertices, and within each Q_i all vertices have the same neighbours in S. Then max_v distEven(v) > 1 + σ(G), so G does not satisfy the hypothesis of 189.

Such a G has no Hamiltonian path. This is the construction that disproved Conjecture 72 (large cliques of twins hanging off a small skeleton), so the lemma says that route cannot work for 189.

*Proof.* Let s = |S| and let m be the smallest clique size. The smallest clique has at least 2 vertices of degree at most m − 1 + s, so σ ≤ m − 1 + s. Since the vertices of a clique are twins, every vertex outside Q_j is at the same distance from all of Q_j. If some vertex had two other cliques Q_j, Q_l at even distance, its distEven would be at least 1 + |Q_j| + |Q_l| ≥ 1 + m + s + 1 > 1 + σ. So every vertex has at most one other clique at even distance. Consequences:

1. No vertex of S touches three cliques.
2. The cliques that share a neighbour in S pair up as a matching. Call each pair, and each unpaired clique, a *group*. Let there be p pairs and u unpaired cliques, so g = p + u groups and c = 2p + u.
3. Let xy be an edge inside S where x and y touch cliques of different groups. Then the cliques touched by y are at distance 2 from x, so y touches only one clique, and likewise x. Call such vertices *loop vertices*. A loop vertex has only one clique at distance 2 from it, so all its links to other groups go to one group.

G is connected, so the groups are linked into a connected structure. A spanning tree of that structure has g − 1 links, and each link needs two loop vertices that serve no other tree link. Each pair also needs its own shared S-vertex. So s ≥ p + 2(g − 1). Combined with c ≥ s + 2 this gives 2p + u ≥ 3p + 2u, so g = p + u ≤ 0. That is a contradiction. ∎

The proof uses the assumption that every vertex of S touches a clique. `s189f.py` drops that assumption, allowing S-vertices that only relay between other S-vertices. It searches every skeleton with |S| ≤ 10 and c = |S| + 2, and with |S| ≤ 9 and c = |S| + 3, under the necessary conditions above. No connected skeleton survives. `s189.py` is the version without relay vertices, and `v189.py` checks its distance and degree code against networkx on random blow-ups. `lem189.py` tests the lemma directly on 2,579 random connected instances.

## Reproduce

```
gcc -O2 -march=native -o tk ../search/tk.c
gcc -O2 -march=native -o t199 t199.c
echo 0 > k4_1.txt && ./grow199.sh 4 2 12      # about 10 minutes on 2 cores
gcc -O2 -march=native -o a199_11 a199_11.c && ./a199_11
python3 split199x.py; python3 s189f.py 12 10; python3 lem189.py
```
