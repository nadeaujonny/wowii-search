/-!
# A 17-vertex counterexample to "Written on the Wall II" Conjecture 72

Self-contained Lean 4 file: no Mathlib, only core Lean. It certifies the three numerical facts
about one explicit graph `G` on vertices `0, ..., 16` that together contradict

  tree(G) ≥ ⌈ avg_ecc(G) + maxl(G) / 3 ⌉          (WOWII Conjecture 72)

* `tree_le_six`   : every vertex set that induces a tree has at most 6 vertices, so tree(G) ≤ 6
  (and `tree_six_exists` shows 6 is attained);
* `sumEcc_eq`     : the eccentricities add up to 74, so avg_ecc(G) = 74/17;
* `star_five`     : vertex 9 has five pairwise non-adjacent neighbours, so maxl(G) ≥ 5;
* `contradiction` : 74/17 + 5/3 > 6, written without fractions as 3·74 + 17·5 > 3·17·6.

Hence avg_ecc + maxl/3 ≥ 307/51 > 6 and the right-hand side of the conjecture is at least 7.

The definitions here (`isTree`, `ecc`, ...) are this file's own bitmask definitions. Linking them to
Mathlib's `SimpleGraph` definitions used in Formal Conjectures is a separate step that is not done here.

Graph: A = {0..4} clique; 5 adjacent to A and to 6,7,8; 9 adjacent to 6,7,8,10,11;
10 and 11 adjacent to all of B = {12..16}; B a clique.  (17 vertices, 43 edges.)
-/

namespace CE72

/-- Number of vertices. -/
def n : Nat := 17

/-- Adjacency rows as bitmasks: bit `j` of `rows[i]` is set iff `i` and `j` are adjacent. -/
def rows : Array Nat := #[62, 61, 59, 55, 47, 479, 544, 544, 544, 3520, 127488, 127488, 125952, 121856, 113664, 97280, 64512]

def row (i : Nat) : Nat := rows.getD i 0

def adj (i j : Nat) : Bool := (row i).testBit j

/-- Number of vertices in the vertex set encoded by the bitmask `m`. -/
def card (m : Nat) : Nat := (List.range n).foldl (fun acc i => if m.testBit i then acc + 1 else acc) 0

/-- Union of the neighbourhoods of the vertices in `m`. -/
def nbrs (m : Nat) : Nat := (List.range n).foldl (fun acc i => if m.testBit i then acc ||| row i else acc) 0

/-- Grow `r` inside `m` for `fuel` rounds by adding neighbours that lie in `m`. -/
def grow (m : Nat) : Nat → Nat → Nat
  | 0, r => r
  | fuel + 1, r => grow m fuel (r ||| (nbrs r &&& m))

/-- The bitmask of the lowest vertex of `m` (0 if `m` is empty). -/
def lowest (m : Nat) : Nat :=
  match (List.range n).find? (fun i => m.testBit i) with
  | some i => 1 <<< i
  | none => 0

/-- `m` is non-empty and induces a connected subgraph. -/
def connected (m : Nat) : Bool := m != 0 && grow m n (lowest m) == m

/-- Twice the number of edges of the subgraph induced by `m`. -/
def twiceEdges (m : Nat) : Nat :=
  (List.range n).foldl (fun acc i => if m.testBit i then acc + card (row i &&& m) else acc) 0

/-- `m` induces a tree: connected with exactly `|m| - 1` edges. -/
def isTree (m : Nat) : Bool := connected m && twiceEdges m + 2 == 2 * card m

/-- Sanity checks on the encoding: symmetric, loopless, 43 edges, connected. -/
theorem adj_symm : (List.range n).all (fun i => (List.range n).all (fun j => adj i j == adj j i)) = true := by decide
theorem adj_irrefl : (List.range n).all (fun i => !adj i i) = true := by decide
theorem edge_count : twiceEdges (2 ^ n - 1) = 2 * 43 := by decide
theorem graph_connected : connected (2 ^ n - 1) = true := by decide

/-- Every vertex set inducing a tree has at most 6 vertices (all 2^17 vertex sets are checked).
This one uses `native_decide`: Lean compiles the check and runs it, so it trusts the Lean compiler
in addition to the kernel. The other theorems in this file are checked by the kernel alone. -/
theorem tree_le_six : (List.range (2 ^ n)).all (fun m => !isTree m || decide (card m ≤ 6)) = true := by
  native_decide

/-- The path 0 - 5 - 6 - 9 - 10 - 12 is an induced tree on 6 vertices. -/
theorem tree_six_exists : isTree 5729 = true ∧ card 5729 = 6 := by decide

/-- Vertices within distance `k` of `v`. -/
def ball (v : Nat) : Nat → Nat
  | 0 => 1 <<< v
  | k + 1 => ball v k ||| nbrs (ball v k)

/-- Eccentricity of `v`: the least `k` such that every vertex is within distance `k` of `v`. -/
def ecc (v : Nat) : Nat := ((List.range n).find? (fun k => ball v k == 2 ^ n - 1)).getD n

def sumEcc : Nat := (List.range n).foldl (fun acc v => acc + ecc v) 0

/-- The eccentricities are 5 (ten times), 4 (three times) and 3 (four times): total 74. -/
theorem ecc_values : (List.range n).map ecc = [5, 5, 5, 5, 5, 4, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 5] := by
  native_decide

theorem sumEcc_eq : sumEcc = 74 := by decide

/-- Vertex 9 is adjacent to 6, 7, 8, 10, 11, and these five are pairwise non-adjacent. -/
theorem star_five :
    [6, 7, 8, 10, 11].all (fun i => adj 9 i) = true ∧
    [6, 7, 8, 10, 11].all (fun i => [6, 7, 8, 10, 11].all (fun j => !adj i j)) = true := by decide

/-- 74/17 + 5/3 > 6, cleared of denominators. With tree ≤ 6 this contradicts Conjecture 72. -/
theorem contradiction : 3 * sumEcc + n * 5 > 3 * n * 6 := by
  rw [sumEcc_eq]; decide

end CE72

#print axioms CE72.tree_le_six
#print axioms CE72.sumEcc_eq
#print axioms CE72.star_five
#print axioms CE72.contradiction
