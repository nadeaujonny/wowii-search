# wowii-search

Computer searches for counterexamples to open graph conjectures from Fajtlowicz's *Written on the Wall II* (WOWII), as stated in Lean in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/WrittenOnTheWallII`).

## Results (November–December 2026)

| Conjecture | Result here | Status elsewhere |
|---|---|---|
| **72** | **False. Counterexamples on 17 and 19 vertices, and 17 is the minimum order** (computer-assisted proof; [details](conjecture-72/), [minimality](conjecture-72/minimality/)) | Already disproved with a 31-vertex graph ([issue #7662](https://github.com/google-deepmind/formal-conjectures/issues/7662)), with no minimum claimed. |
| 84 | No counterexample among all connected graphs up to 11 vertices | Proved in a preprint by J. Gebendorfer |
| 133 | No counterexample up to 15 vertices (only C4-free graphs need checking; see below) | Open. Special cases in Lean: [#8701](https://github.com/google-deepmind/formal-conjectures/issues/8701), [PR #9055](https://github.com/google-deepmind/formal-conjectures/pull/9055) |
| 40 | No counterexample up to 10 vertices | Open. Status note: [#4702](https://github.com/google-deepmind/formal-conjectures/issues/4702) |
| 189 | No counterexample up to 10 vertices or in clique blow-ups of skeletons up to 9 vertices. **Proof that the clique-blow-up construction cannot work** ([details](conjectures-189-199/)) | Open. Checked to 11 vertices in [#8744](https://github.com/google-deepmind/formal-conjectures/issues/8744) |
| 199 | No counterexample up to 10 vertices, **or with tree ≤ 4 up to 12 vertices**. **Split-graph lemma, proved in Lean** ([repo](https://github.com/nadeaujonny/wowii-199-split-graphs)): if the independent side has at least 2 more vertices than the clique, the hypothesis fails ([details](conjectures-189-199/)) | Open. Checked to 11 vertices in [#8744](https://github.com/google-deepmind/formal-conjectures/issues/8744); κ ≤ 1 proved in Lean, [PR #8949](https://github.com/google-deepmind/formal-conjectures/pull/8949) |

Also: the open **total-domination conjectures** 232, 233, 235, 241, 242, 247, 252, 253, 255, 256, 267, 268, 269, 271, 281, 290, 300, 302, 304 and 305 hold on every connected graph with at most 10 vertices ([details](total-domination/)).

"Open" means still tagged `research open` in Formal Conjectures as of 2026-12-03.

Notes:
- **133.** If G contains a 4-cycle, the statement reduces to path ≥ rad + 1, which follows from the Erdős–Saks–Sós bound on induced paths. So only C4-free graphs need checking. `c4.c` generates them; its counts match OEIS A077269 through 14 vertices.
- **Blow-ups.** Replacing a vertex by a clique of true twins keeps many invariants fixed. Scanning these blow-ups tests infinite families at once. This is how the conjecture 72 examples were found and shrunk.

## Contents

- `conjecture-72/`: the counterexamples, two independent Python checkers, and a Lean 4 + Mathlib certificate (`CE72M.lean`) that disproves the Formal Conjectures statement with the 17-vertex graph.
  - `conjecture-72/minimality/`: the proof that no counterexample has 16 or fewer vertices (`gen72.c`, reproduce recipe, counts, checksums).
- `total-domination/`: about 20 open total-domination conjectures (232–305) checked on every connected graph up to 10 vertices, with evidence for how to read λ.
- `conjectures-189-199/`: two lemmas that rule out the natural constructions for 189 and 199, a search of 199 over graphs with small induced trees, and the code.
- `fonollosa-min-modulus/`: a side result outside WOWII. Fonollosa's minimum-modulus conjecture ([arXiv 2607.08366](https://arxiv.org/abs/2607.08366), Conjecture 1) checked exhaustively for n = 8, with uniqueness of the minimal sets for n ≤ 8.
- `search/`: research code.
  - `wowii.c`: generator for isomorphism-free connected graphs. Its counts were checked against the known sequence 1, 1, 2, 6, 21, 112, 853, 11117, 261080. It also contains checkers for all six conjectures and the blow-up scans.
  - `c4.c`: generator for C4-free graphs (used for conjecture 133).
  - `tk.c`: generator for graphs with no large induced tree (conjecture 84 experiments; class generator for 199).
  - `sa.c`: simulated annealing on each conjecture's slack.
  - `*.py`: reference checker, cross-checks, and slack statistics.
- `oeis/`: literal re-implementations of some OEIS conjecture statements, used to audit their Lean formalizations.

Build: `gcc -O2 -march=native -o wowii wowii.c` (same for the other C files; `sa.c` also needs `-lm`). The C programs are terse research code. The modes are listed in each `main()`.

## Other results

- **Fonollosa's minimum-modulus conjecture holds for n = 8** (the paper certifies n ≤ 7). No 8 residues are valid mod N for N < 248, and at N = 248 every valid set is an affine image of {0, 1, 3, ..., 127}. See [`fonollosa-min-modulus/`](fonollosa-min-modulus/).

## How this was done

The search code, the Lean file and the analysis were written with Claude (Anthropic), directed by Jonathan Nadeau. Every reported counterexample was confirmed by at least two independent programs and by Lean; the conjecture 72 certificate is checked against Mathlib and the Formal Conjectures definitions. Corrections are welcome: please open an issue.

## License

MIT
