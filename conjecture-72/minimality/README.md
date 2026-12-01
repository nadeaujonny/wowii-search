# Conjecture 72: the smallest counterexample has 17 vertices

**Result.** Every connected graph on at most 16 vertices satisfies WOWII Conjecture 72, and the 17-vertex graph in `../` breaks it. So 17 is the minimum order of a counterexample. This is a computer-assisted proof; the argument and the checks are below.

Conjecture 72 (as stated in Formal Conjectures): for connected G, `tree(G) >= ceil(avg_ecc(G) + maxl(G)/3)`.

## Why a finite search settles it

Write n = vertices, t = largest induced tree, m = maxl, D = diameter, S = sum of eccentricities. Always t >= D + 1, t >= m + 1 and S <= nD. A counterexample has 3S + nm > 3nt, which forces

- (C) `2t < 3D - 1`, and
- (C16) `3(S + (16 - n) D) > 16 (2t + 1)` whenever n <= 16.

Take two vertices a, b at distance D and a breadth-first tree from a. Deleting a leaf other than a and b keeps the graph connected and keeps d(a, b) = D, so the diameter cannot drop. The tree number cannot grow, and the eccentricity sum drops by at most D. A short calculation shows both (C) and (C16) survive the deletion. Repeating it reaches a path. So every counterexample on at most 16 vertices is built from the path P5 by adding one vertex at a time without ever leaving the class (C) + (C16).

`gen72 sgen` generates exactly that class, level by level, with isomorph rejection. `gen72 chk` tests each graph for a counterexample.

## Results

| vertices | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| graphs in the class | 1 | 5 | 17 | 81 | 337 | 1,245 | 4,260 | 14,735 | 50,855 | 162,615 | 470,814 | 1,241,948 |
| counterexamples | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

About 1.5 hours on 2 cores in total.

## Checks

- Without the class filter the generator reproduces the numbers of connected graphs on 3 to 9 vertices (2, 6, 21, 112, 853, 11117, 261080).
- The larger class (C) alone was generated completely to 13 vertices (7,199,826 graphs). Filtering it by (C16) gives the same lists as `sgen` for 5 to 13 vertices, and the (C) class grown level by level equals the one filtered from all connected graphs for 6 to 10 vertices.
- tree, maxl and the eccentricity sum agree with the independent checker `wowii.c` on all 64,962 class graphs with 9 to 11 vertices, and with a Python brute force on a random sample at 14 vertices.
- The search finds the 17- and 19-vertex counterexamples again.
- Isomorph rejection can only create duplicates, never drop graphs: a code is the adjacency matrix of a labelled copy.

## Reproduce

```
export LC_ALL=C
gcc -O2 -march=native -o gen72 gen72.c
echo 1 > a2.txt
./gen72 all 3 a2.txt | sort -u > a3.txt
./gen72 all 4 a3.txt | sort -u > a4.txt
./gen72 gen 5 a4.txt | sort -u > s5.txt          # P5, the only connected 5-vertex graph of diameter 4
for N in $(seq 6 16); do ./gen72 sgen $N s$((N-1)).txt 16 | sort -u > s$N.txt; done
for N in $(seq 5 16); do ./gen72 chk $N s$N.txt 16; done
```

(`sgen N FILE 16 K R` processes every K-th input line starting at R, for splitting the last levels across cores.)

Search code written with Claude (Anthropic); results reviewed by Jonathan Nadeau.

## SHA-256 of the code lists (`LC_ALL=C sort -u` output, one hex code per line)

```
s5.txt  1 lines  bc2e90bba948e88904d91f18baf5d2d8f2cb4cad6783fe777cb9e5d224f7304f
s6.txt  5 lines  094f6080e6c0e20d3a3e4b7909fb91e16646add60623c63222e9a7b93a584426
s7.txt  17 lines  ca668b97fe5ab67611cceb075a57b2337ec761aea45c9b2a469fe994bb0eae83
s8.txt  81 lines  b54f1e2952d11010aff9a917a6bbffef4eaa2657c934c75a4f0e8ac15271af1a
s9.txt  337 lines  a10ff0cb91fd7aa32990d768225d2f9115af2649231e74e3777405013524d55c
s10.txt  1245 lines  9b8ebfea73cc59c02842defdbd3d7feaaf52dd90681a6dfc009bcd877830911a
s11.txt  4260 lines  70d23e5c0914e5c5bfc6e7f82cb648533604e8f084aa3bfa8b6e1ef25bb8454f
s12.txt  14735 lines  cae75fb10c7f2f75e2c63b34ab972fa679ec38b98ae45e0586959ca48a87497f
s13.txt  50855 lines  b6726b6aba57f203f18cfb0f2054f45222368109b8c5c12422e2c26be793fe86
s14.txt  162615 lines  f95fb3a9e139bc855c3c6dc245a977e482985760661e73f1792e5b245b16eb8f
s15.txt  470814 lines  bb687f4fcbcf67af1391e51cc22c450f8c6b463a42d981349c1145bf186a543d
s16.txt  1241948 lines  3003b8e0c443b1650473f4def734b7bda323d6141ca4f2ec983b0eeab3f745cc
```
