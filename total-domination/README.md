# Written on the Wall II: open total-domination conjectures, checked to 10 vertices

About 35 conjectures in the total-domination sections of *Written on the Wall II* (DeLaViña) are listed as open. Formal Conjectures pull requests [#8787](https://github.com/google-deepmind/formal-conjectures/pull/8787) and [#8825](https://github.com/google-deepmind/formal-conjectures/pull/8825) are formalizing about 20 of them. This folder checks those statements on **every connected graph with at most 10 vertices** (11,663,400 graphs at n = 10). The PR's own check covered orders 2–7 plus 48 selected larger graphs.

## Result

Under the readings used in those PRs, every one of these holds on all connected graphs with at most 10 vertices:

232, 233, 235, 241 (trees), 242 (trees), 247 (regular), 252 (C4-free), 253 (girth ≥ 5), 255, 256, 267 (girth ≥ 5), 268, 269 (C4-free), 271, 281, 290, 300, 302, 304, 305.

Full counts, including how many graphs make each bound tight, are in `results_n10.txt` and `results_n9.txt`.

## Readings

- γt is the total domination number. B is the set of vertices of maximum eccentricity, and ecc(B) = max over v of dist(v, B). C is the set of centre vertices, A the minimum-degree vertices, M the maximum-degree vertices. These follow the Formal Conjectures definitions (`eccSet`, `maxEccentricityVertices`, `distavg`, `distAvgSet`, `distMaxSet`, `havelHakimiZeroStep`).
- λ (in 281, 300, 302, 304) is local independence **in the complement**, as in PR #8825.
- N(e) in 255–256 is |N(u) ∪ N(v)| over edges uv of G. In 304–305 it is the complement version, as in Formal Conjectures 309 and PR #8788.
- 268 and 269 ("distavg(C)") are checked in both readings: the average over pairs of centres, and the average distance from all vertices to C.

**Evidence for the complement reading of λ.** The non-complement readings of λ fail on small graphs, and Graffiti's conjectures were consistent with its small-graph database. 302 with λ = local independence of G, or with λ = adjacency eigenvalue, fails on the 8-vertex spider with legs 1, 3, 3 (γt = 5 > 3 + 1). It also fails on the whole family of spiders with legs 1, 3, …, 3 (`v302.py`). 300 with λ = local independence of G fails on two 10-vertex graphs, and with λ = eigenvalue it fails on the 6-cycle. Under the complement reading all of these hold. In the same way, the G reading of N(e) in 304–305 fails from 6–7 vertices, and the complement reading holds.

## Checks

`tdom.c` computes γt by subset enumeration and the other invariants directly. `xtdom.py` recomputes γt, the minimum even-distance count, the complement local-independence frequencies and the matching number with networkx. It agrees on all 853 connected 7-vertex graphs.

```
gcc -O2 -march=native -o wowii ../search/wowii.c
gcc -O2 -march=native -o tdom tdom.c -lm
echo 0 > g1.txt; for N in 2 3 4 5 6 7 8 9; do ./wowii gen $N g$((N-1)).txt | sort -u > g$N.txt; done
./tdom check 9 g9.txt          # all 9-vertex graphs, seconds
./tdom ext 10 g9.txt 2 0 & ./tdom ext 10 g9.txt 2 1 & wait   # all 10-vertex graphs, about 10 minutes
```
