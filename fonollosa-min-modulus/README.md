# Fonollosa's minimum-modulus conjecture: exhaustive check for n <= 8

Conjecture 1 of arXiv 2607.08366 (Formal Conjectures: `Arxiv/2607.08366/MinModulus.lean`, `min_modulus`):
for n >= 2, no set of n residues mod N is valid when N < 2^n - 2^floor(log2 n).
A set A is valid mod N when summing each element once is the only way to reach sum(A) with n elements
(repeats allowed).

**Result (2026-11-30):** true for every n <= 8. The least valid modulus is 2, 6, 12, 28, 60, 124, 248 for
n = 2..8, attained by {0, 1, 3, 7, ..., 2^(n-1) - 1}. The author's repository reports the conjecture
CP-certified for n <= 7; n = 8 is new, and n <= 7 is re-checked here by an independent method.

**Uniqueness at the minimum (also exhaustive, n <= 8):** at N = 2^n - 2^floor(log2 n) every valid set is
an affine image x -> ux + c of the super-increasing set. For n = 3..8 the normalised search finds
2, 4, 6, 6, 10, 12 valid sets, all in a single affine class (`orbits.py`). The paper reports this from
non-exhaustive searches for n <= 13.

## Method (`minmod.c`)

- A is invalid iff there are disjoint R (a nonempty subset of A) and P (a multiset on A minus R) with
  |P| = |R| and sum(P) = sum(R) mod N. So validity passes to subsets, and it is invariant under x -> ux + c
  for every unit u.
- Normal form: if g is the smallest gcd(a - b, N) over pairs in A, an affine map sends A to a set
  containing 0 and g (g divides N), with every pairwise difference still of gcd >= g. The search runs
  over these sets only, one divisor g at a time.
- Incremental test: for the current set keep, for each k in [-n, n], the bitset of values sum(P) - sum(R)
  with |P| - |R| = k. A new element x breaks validity iff x is in the k = +1 set or -p*x is in the
  k = -p set for some p >= 1. Update cost: about n^2 bitset rotations per node.
- Since no valid 7-set exists below N = 124, and validity passes to subsets, n = 8 only needs
  N = 124..247.

## Checks

- Valid-set counts agree with a Python brute force (`brute.py`) on 17 (n, N) cases, n = 3..5,
  N up to 200 (covering multi-word bitsets).
- The affine-normalised search agrees with the plain search on existence for n = 3..6 and all
  N up to 2^n + 4.
- Reproduces the known minima for n <= 7, including 124 for n = 7.

## Files

- `results_n2to6.txt`, `results_n7.txt`, `results_n8.txt`: one line per (n, N) with node counts.
- `orbits.py`: groups the valid sets printed with `ALLSETS=1 ./minmod n N N affine` into affine classes.
- n = 8 took about 25 minutes on 2 laptop cores (N = 247 alone: about 3 minutes).

## Side observation

The valid moduli are not an interval. For n = 4, 5, 6 the valid N up to 2^n are
{12, 14, 15, 16}, {28, 30, 31, 32}, {60, 62, 63, 64}: the value 2^n - 2^floor(log2 n) + 1 is skipped.

## n = 9

Would need N = 248..503. Cost grows roughly like N^5 (N = 250: about 1 minute; N = 300: over
100 seconds), so the full range is on the order of 100 hours with this method. Not attempted.

Search code written with Claude (Anthropic).
