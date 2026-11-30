# wowii-search

Computer searches for counterexamples to open graph conjectures from Fajtlowicz's *Written on the Wall II* (WOWII), as stated in Lean in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/WrittenOnTheWallII`).

## Results (November 2026)

| Conjecture | Result here | Status elsewhere |
|---|---|---|
| **72** | **False. Counterexamples on 17 and 19 vertices** ([details](conjecture-72/)) | Already disproved with a 31-vertex graph ([issue #7662](https://github.com/google-deepmind/formal-conjectures/issues/7662)). The examples here are smaller. |
| 84 | No counterexample among all connected graphs up to 11 vertices | Proved in a preprint by J. Gebendorfer |
| 133 | No counterexample up to 15 vertices (only C4-free graphs need checking; see below) | No resolution found |
| 40 | No counterexample up to 10 vertices | No resolution found |
| 189 | No counterexample up to 10 vertices, plus clique blow-ups of all skeletons up to 9 vertices | No resolution found |
| 199 | No counterexample up to 10 vertices, plus clique blow-ups of all skeletons up to 9 vertices | No resolution found |

"No resolution found" means a web search turned up nothing. It does not mean nobody has one.

Notes:
- **133.** If G contains a 4-cycle, the statement reduces to path ≥ rad + 1, which follows from the Erdős–Saks–Sós bound on induced paths. So only C4-free graphs need checking. `c4.c` generates them; its counts match OEIS A077269 through 14 vertices.
- **Blow-ups.** Replacing a vertex by a clique of true twins keeps many invariants fixed. Scanning these blow-ups tests infinite families at once. This is how the conjecture 72 examples were found and shrunk.

## Contents

- `conjecture-72/`: the counterexamples, two independent Python checkers, and a self-contained Lean 4 certificate.
- `search/`: research code.
  - `wowii.c`: generator for isomorphism-free connected graphs. Its counts were checked against the known sequence 1, 1, 2, 6, 21, 112, 853, 11117, 261080. It also contains checkers for all six conjectures and the blow-up scans.
  - `c4.c`: generator for C4-free graphs (used for conjecture 133).
  - `tk.c`: experiments on graphs with no large induced tree (conjecture 84).
  - `sa.c`: simulated annealing on each conjecture's slack.
  - `*.py`: reference checker, cross-checks, and slack statistics.
- `oeis/`: literal re-implementations of some OEIS conjecture statements, used to audit their Lean formalizations.

Build: `gcc -O2 -march=native -o wowii wowii.c` (same for the other C files; `sa.c` also needs `-lm`). The C programs are terse research code. The modes are listed in each `main()`.

## How this was done

The search code, the Lean file and the analysis were written with Claude (Anthropic), directed by Jonathan Nadeau. Every reported counterexample was confirmed by at least two independent programs and by Lean. Corrections are welcome: please open an issue.

## License

MIT
