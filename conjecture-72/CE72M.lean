/-
WOWII Conjecture 72: a 17-vertex counterexample, checked against the Formal Conjectures
definitions (`largestInducedTreeSize`, `averageEccentricity`, `indepNeighborsCard`).

Jonathan Nadeau, with Claude (Anthropic), December 2026.

The proof strategy and several lemmas are adapted from Jonas J. Gebendorfer's certificate for the
31-vertex counterexample (https://github.com/RhudeJJJJ/formal-conjectures, `Proofs/WOWII72`,
Apache License 2.0): projection of an induced tree onto a small skeleton checked by `decide`,
and eccentricity lower bounds from 1-Lipschitz potentials. Changes: a second clique with two
attachment vertices, a cut obstruction, and the 17-vertex graph. No `native_decide`.

The graph, vertices 0..16:
  A = {0..4} clique, joined to 5;  5 joined to S = {6,7,8};  S joined to 9;
  9 joined to T = {10,11};  T joined to the clique B = {12..16}.
tree = 6, max λ = 5 (vertex 9), eccentricity sum 74, so ⌈74/17 + 5/3⌉ = 7 > 6.
-/
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CE72

open SimpleGraph Finset

/-! ## The graph -/

/-- One-directional edge rule; `relation` takes it in either direction. -/
def rel0 (i j : Fin 17) : Prop :=
  (i.val < 5 ∧ j.val < 5) ∨
  (i.val < 5 ∧ j.val = 5) ∨
  (i.val = 5 ∧ 6 ≤ j.val ∧ j.val ≤ 8) ∨
  (i.val = 9 ∧ 6 ≤ j.val ∧ j.val ≤ 8) ∨
  (i.val = 9 ∧ 10 ≤ j.val ∧ j.val ≤ 11) ∨
  (10 ≤ i.val ∧ i.val ≤ 11 ∧ 12 ≤ j.val) ∨
  (12 ≤ i.val ∧ 12 ≤ j.val)

def relation (i j : Fin 17) : Prop :=
  i.val ≠ j.val ∧ (rel0 i j ∨ rel0 j i)

def H : SimpleGraph (Fin 17) where
  Adj := relation
  symm := ⟨by intro i j h; exact ⟨fun e => h.1 e.symm, h.2.symm⟩⟩
  loopless := ⟨by intro i; simp [relation]⟩

instance : DecidableRel H.Adj := by
  intro i j
  unfold H relation rel0
  infer_instance

set_option maxRecDepth 1000000 in
/-- Sanity check: 43 edges. -/
theorem edge_count : (Finset.univ.filter (fun p : Fin 17 × Fin 17 => p.1 < p.2 ∧ H.Adj p.1 p.2)).card = 43 := by
  decide

/-! ## Generic lemmas -/

/-- An acyclic graph has no triangle. -/
theorem no_triangle {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  classical
  have ht : G.IsNClique 3 ({a,b,c} : Finset V) :=
    G.is3Clique_triple_iff.mpr ⟨hab, hca.symm, hbc⟩
  exact hG.cliqueFree (by decide) _ ht

/-- Two distinct two-edge paths would form a four-cycle. -/
theorem no_four_cycle {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  classical
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  let q : G.Walk a c := .cons hda.symm (.cons hcd.symm .nil)
  have hp : p.IsPath := by simp [p, Walk.cons_isPath_iff, hab.ne, hbc.ne, hac]
  have hq : q.IsPath := by simp [q, Walk.cons_isPath_iff, hda.ne.symm, hcd.ne.symm, hac]
  have he := hG.subsingleton_path a c |>.elim (⟨p,hp⟩ : G.Path a c) ⟨q,hq⟩
  have hs := congrArg (fun w : G.Path a c => w.val.snd) he
  exact hbd (by simpa [p, q, Walk.snd] using hs)

/-- A walk that enters a set `S` from outside, where `S` can only be left through `C`,
visits `C`. -/
theorem walk_hits_set {V : Type*} {G : SimpleGraph V} {S C : Set V}
    (hS : ∀ ⦃u v⦄, u ∈ S → u ∉ C → G.Adj u v → v ∈ S) {u v : V}
    (p : G.Walk u v) (hu : u ∉ S) (hv : v ∈ S) : ∃ c ∈ p.support, c ∈ C := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons u w v huw p ih =>
    by_cases hw : w ∈ S
    · by_cases hwC : w ∈ C
      · exact ⟨w, List.mem_cons_of_mem u p.start_mem_support, hwC⟩
      · exact (hu (hS hw hwC huw.symm)).elim
    · obtain ⟨c, hc, hcC⟩ := ih hw hv
      exact ⟨c, List.mem_cons_of_mem u hc, hcC⟩

/-- A connected induced set that meets `S` and its outside contains a vertex of `C`. -/
theorem exit_mem {s : Finset (Fin 17)} (ht : (H.induce (s : Set (Fin 17))).Connected)
    {S C : Set (Fin 17)} (hS : ∀ ⦃u v⦄, u ∈ S → u ∉ C → H.Adj u v → v ∈ S)
    {a z : Fin 17} (ha : a ∈ s) (hz : z ∈ s) (haS : a ∈ S) (hzS : z ∉ S) :
    ∃ c ∈ s, c ∈ C := by
  classical
  obtain ⟨p⟩ := ht ⟨z,hz⟩ ⟨a,ha⟩
  obtain ⟨c, hc, hcC⟩ := walk_hits_set hS
    (p.map (SimpleGraph.Embedding.induce (G := H) (s : Set (Fin 17))).toHom) hzS haS
  rw [Walk.support_map] at hc
  obtain ⟨w, _, hw⟩ := List.mem_map.mp hc
  change w.val = c at hw
  exact ⟨c, hw ▸ Finset.mem_coe.mp w.property, hcC⟩

/-! ## Facts about the graph, checked by `decide` -/

set_option maxRecDepth 1000000 in
theorem closedA : ∀ u v : Fin 17, u.val ≤ 5 → u ≠ 5 → H.Adj u v → v.val ≤ 5 := by decide

set_option maxRecDepth 1000000 in
theorem closedB : ∀ u v : Fin 17, 10 ≤ u.val → u ≠ 10 → u ≠ 11 → H.Adj u v → 10 ≤ v.val := by
  decide

set_option maxRecDepth 1000000 in
theorem closedL : ∀ u v : Fin 17, u.val ≤ 9 → u ≠ 9 → H.Adj u v → v.val ≤ 9 := by decide

set_option maxRecDepth 1000000 in
theorem cliqueA_edges : ∀ i j : Fin 17, i.val < 5 → j.val < 5 → i ≠ j → H.Adj i j := by decide

set_option maxRecDepth 1000000 in
theorem cliqueB_edges : ∀ i j : Fin 17, 12 ≤ i.val → 12 ≤ j.val → i ≠ j → H.Adj i j := by decide

set_option maxRecDepth 1000000 in
theorem cliqueA_attachment : ∀ i : Fin 17, i.val < 5 → H.Adj i 5 := by decide

set_option maxRecDepth 1000000 in
theorem cliqueB_attachment : ∀ i w : Fin 17, 12 ≤ i.val → (w = 10 ∨ w = 11) → H.Adj i w := by
  decide

/-! ## Projection onto the 9-vertex skeleton -/

def project (i : Fin 17) : Fin 9 :=
  ⟨if i.val < 5 then 0 else if 12 ≤ i.val then 8 else i.val - 4, by split_ifs <;> omega⟩

def embed (i : Fin 9) : Fin 17 :=
  ⟨if i.val = 0 then 0 else if i.val = 8 then 12 else i.val + 4, by split_ifs <;> omega⟩

def small : SimpleGraph (Fin 9) := H.comap embed

instance : DecidableRel small.Adj := fun i j =>
  inferInstanceAs (Decidable (H.Adj (embed i) (embed j)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem project_equal : ∀ i j : Fin 17,
    project i = project j ↔ (i = j ∨ (i.val < 5 ∧ j.val < 5) ∨ (12 ≤ i.val ∧ 12 ≤ j.val)) := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem project_adj : ∀ i j : Fin 17, project i ≠ project j →
    (H.Adj i j ↔ small.Adj (project i) (project j)) := by decide

set_option maxRecDepth 1000000 in
theorem project_left : ∀ v : Fin 17, (project v).val ≤ 4 → v.val ≤ 8 := by decide

set_option maxRecDepth 1000000 in
theorem project_right : ∀ v : Fin 17, 6 ≤ (project v).val → 10 ≤ v.val := by decide

theorem project_nine : project 9 = 5 := by decide

/-- A finite obstruction to being an induced tree in the skeleton: an isolated vertex, a cut
(both sides present but not the centre), a triangle, or a four-cycle. -/
def Obstruction (s : Finset (Fin 9)) : Prop :=
  (∃ a ∈ s, ∀ b ∈ s, ¬ small.Adj a b) ∨
  ((5 : Fin 9) ∉ s ∧ (∃ a ∈ s, a.val ≤ 4) ∧ (∃ b ∈ s, 6 ≤ b.val)) ∨
  (∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, small.Adj a b ∧ small.Adj b c ∧ small.Adj c a) ∨
  (∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
    a ≠ c ∧ b ≠ d ∧ small.Adj a b ∧ small.Adj b c ∧ small.Adj c d ∧ small.Adj d a)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem small_obstruction : ∀ s : Finset (Fin 9), 6 < s.card → Obstruction s := by
  unfold Obstruction
  decide

/-! ## The tree bound -/

theorem neighbour_in_set {s : Finset (Fin 17)} (hc : (H.induce (s : Set (Fin 17))).Connected)
    (hs : 1 < s.card) (a : Fin 17) (ha : a ∈ s) : ∃ b ∈ s, H.Adj a b := by
  classical
  obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne hs a
  obtain ⟨p⟩ := hc ⟨a,ha⟩ ⟨b,hb⟩
  cases p with
  | nil => exact (hba rfl).elim
  | @cons _ c _ hac _ => exact ⟨c.val, c.property, hac⟩

/-- A tree that leaves clique A uses at most one of its vertices. -/
theorem cliqueA_injective {s : Finset (Fin 17)} (ht : (H.induce (s : Set (Fin 17))).IsTree)
    (hz : ∃ z ∈ s, ¬ z.val < 5) :
    ∀ a ∈ s, ∀ b ∈ s, a.val < 5 → b.val < 5 → a = b := by
  classical
  intro a ha b hb haA hbA
  by_contra hab
  obtain ⟨z, hzs, hzA⟩ := hz
  have h5 : (5 : Fin 17) ∈ s := by
    by_cases hz5 : z = 5
    · simpa [hz5] using hzs
    · obtain ⟨c, hcs, hcC⟩ := exit_mem (S := {v | v.val ≤ 5}) (C := {5}) ht.connected
        (fun u v hu hne hadj => closedA u v hu hne hadj) ha hzs
        (show a.val ≤ 5 by omega)
        (by
          show ¬ z.val ≤ 5
          have : z.val ≠ 5 := fun he => hz5 (Fin.ext he)
          omega)
      rw [Set.mem_singleton_iff] at hcC
      simpa [hcC] using hcs
  exact no_triangle ht.isAcyclic
    (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨5,h5⟩)
    (cliqueA_edges a b haA hbA hab) (cliqueA_attachment b hbA) (cliqueA_attachment a haA).symm

/-- A tree that leaves clique B uses at most one of its vertices. -/
theorem cliqueB_injective {s : Finset (Fin 17)} (ht : (H.induce (s : Set (Fin 17))).IsTree)
    (hz : ∃ z ∈ s, ¬ 12 ≤ z.val) :
    ∀ a ∈ s, ∀ b ∈ s, 12 ≤ a.val → 12 ≤ b.val → a = b := by
  classical
  intro a ha b hb haB hbB
  by_contra hab
  obtain ⟨z, hzs, hzB⟩ := hz
  have hw : ∃ w ∈ s, (w = 10 ∨ w = 11) := by
    by_cases hzT : z = 10 ∨ z = 11
    · exact ⟨z, hzs, hzT⟩
    · obtain ⟨c, hcs, hcC⟩ := exit_mem (S := {v | 10 ≤ v.val}) (C := {10, 11}) ht.connected
        (fun u v hu hne hadj => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
          exact closedB u v hu hne.1 hne.2 hadj) ha hzs
        (show 10 ≤ a.val by omega)
        (by
          show ¬ 10 ≤ z.val
          have h10 : z.val ≠ 10 := fun he => hzT (Or.inl (Fin.ext he))
          have h11 : z.val ≠ 11 := fun he => hzT (Or.inr (Fin.ext he))
          omega)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcC
      exact ⟨c, hcs, hcC⟩
  obtain ⟨w, hws, hwT⟩ := hw
  exact no_triangle ht.isAcyclic
    (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨w,hws⟩)
    (cliqueB_edges a b haB hbB hab) (cliqueB_attachment b w hbB hwT)
    (cliqueB_attachment a w haB hwT).symm

/-- Every induced tree of the 17-vertex graph has at most six vertices. -/
theorem tree_card_le_six (s : Finset (Fin 17))
    (ht : (H.induce (s : Set (Fin 17))).IsTree) : s.card ≤ 6 := by
  classical
  by_contra hn
  have hs : 6 < s.card := by omega
  by_cases hallA : ∀ a ∈ s, a.val < 5
  · obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp (show 2 < s.card by omega)
    exact no_triangle ht.isAcyclic (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨c,hc⟩)
      (cliqueA_edges a b (hallA a ha) (hallA b hb) hab)
      (cliqueA_edges b c (hallA b hb) (hallA c hc) hbc)
      (cliqueA_edges c a (hallA c hc) (hallA a ha) hac.symm)
  by_cases hallB : ∀ a ∈ s, 12 ≤ a.val
  · obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp (show 2 < s.card by omega)
    exact no_triangle ht.isAcyclic (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨c,hc⟩)
      (cliqueB_edges a b (hallB a ha) (hallB b hb) hab)
      (cliqueB_edges b c (hallB b hb) (hallB c hc) hbc)
      (cliqueB_edges c a (hallB c hc) (hallB a ha) hac.symm)
  have hzA : ∃ z ∈ s, ¬ z.val < 5 := by
    by_contra hnz
    apply hallA
    intro z hz
    by_contra hlt
    exact hnz ⟨z,hz,hlt⟩
  have hzB : ∃ z ∈ s, ¬ 12 ≤ z.val := by
    by_contra hnz
    apply hallB
    intro z hz
    by_contra hlt
    exact hnz ⟨z,hz,hlt⟩
  have hqA := cliqueA_injective ht hzA
  have hqB := cliqueB_injective ht hzB
  have hinj : Set.InjOn project (s : Set (Fin 17)) := by
    intro a ha b hb he
    rcases (project_equal a b).mp he with he | he | he
    · exact he
    · exact hqA a ha b hb he.1 he.2
    · exact hqB a ha b hb he.1 he.2
  have hcard : (s.image project).card = s.card := Finset.card_image_iff.mpr hinj
  have hfaith {a b : Fin 17} (ha : a ∈ s) (hb : b ∈ s) :
      small.Adj (project a) (project b) ↔ H.Adj a b := by
    by_cases hab : a = b
    · subst b; simp
    · exact (project_adj a b (fun he => hab (hinj ha hb he))).symm
  have hobs := small_obstruction (s.image project) (by omega)
  rcases hobs with hiso | hcut | htri | hfour
  · obtain ⟨a,ha,hiso⟩ := hiso
    obtain ⟨a',ha',hea⟩ := Finset.mem_image.mp ha
    obtain ⟨b',hb',hab⟩ := neighbour_in_set ht.connected (by omega) a' ha'
    have hadj := (hfaith ha' hb').mpr hab
    exact hiso (project b') (Finset.mem_image.mpr ⟨b',hb',rfl⟩) (by simpa [hea] using hadj)
  · obtain ⟨h5, ⟨a,ha,haL⟩, ⟨b,hb,hbR⟩⟩ := hcut
    obtain ⟨a',ha',hea⟩ := Finset.mem_image.mp ha
    obtain ⟨b',hb',heb⟩ := Finset.mem_image.mp hb
    have haL' : a'.val ≤ 8 := project_left a' (by rw [hea]; exact haL)
    have hbR' : 10 ≤ b'.val := project_right b' (by rw [heb]; exact hbR)
    obtain ⟨c, hcs, hcC⟩ := exit_mem (S := {v | v.val ≤ 9}) (C := {9}) ht.connected
      (fun u v hu hne hadj => closedL u v hu hne hadj) ha' hb'
      (show a'.val ≤ 9 by omega) (show ¬ b'.val ≤ 9 by omega)
    rw [Set.mem_singleton_iff] at hcC
    subst hcC
    exact h5 (Finset.mem_image.mpr ⟨9, hcs, project_nine⟩)
  · obtain ⟨a,ha,b,hb,c,hc,hab,hbc,hca⟩ := htri
    obtain ⟨a',ha',hea⟩ := Finset.mem_image.mp ha
    obtain ⟨b',hb',heb⟩ := Finset.mem_image.mp hb
    obtain ⟨c',hc',hec⟩ := Finset.mem_image.mp hc
    exact no_triangle ht.isAcyclic (a := ⟨a',ha'⟩) (b := ⟨b',hb'⟩) (c := ⟨c',hc'⟩)
      ((hfaith ha' hb').mp (by simpa [hea,heb] using hab))
      ((hfaith hb' hc').mp (by simpa [heb,hec] using hbc))
      ((hfaith hc' ha').mp (by simpa [hec,hea] using hca))
  · obtain ⟨a,ha,b,hb,c,hc,d,hd,hac,hbd,hab,hbc,hcd,hda⟩ := hfour
    obtain ⟨a',ha',hea⟩ := Finset.mem_image.mp ha
    obtain ⟨b',hb',heb⟩ := Finset.mem_image.mp hb
    obtain ⟨c',hc',hec⟩ := Finset.mem_image.mp hc
    obtain ⟨d',hd',hed⟩ := Finset.mem_image.mp hd
    have hac' : (⟨a',ha'⟩ : (s : Set (Fin 17))) ≠ ⟨c',hc'⟩ := by
      intro he
      have hv := congrArg (fun v : (s : Set (Fin 17)) => project v.val) he
      exact hac (by simpa [hea,hec] using hv)
    have hbd' : (⟨b',hb'⟩ : (s : Set (Fin 17))) ≠ ⟨d',hd'⟩ := by
      intro he
      have hv := congrArg (fun v : (s : Set (Fin 17)) => project v.val) he
      exact hbd (by simpa [heb,hed] using hv)
    exact no_four_cycle ht.isAcyclic hac' hbd'
      ((hfaith ha' hb').mp (by simpa [hea,heb] using hab))
      ((hfaith hb' hc').mp (by simpa [heb,hec] using hbc))
      ((hfaith hc' hd').mp (by simpa [hec,hed] using hcd))
      ((hfaith hd' ha').mp (by simpa [hed,hea] using hda))

theorem tree_upper : largestInducedTreeSize H ≤ 6 := by
  unfold largestInducedTreeSize
  apply csSup_le'
  rintro n ⟨s, rfl, hs⟩
  exact tree_card_le_six s hs

/-! ## Connectivity and eccentricities -/

set_option maxRecDepth 1000000 in
theorem hub : ∀ x : Fin 17,
    H.Adj x 9 ∨ H.Adj x 6 ∨ H.Adj x 5 ∨ H.Adj x 10 ∨ x = 9 := by decide

theorem connected : H.Connected := by
  have h6 : H.Reachable 6 9 := (show H.Adj 6 9 by decide).reachable
  have h5 : H.Reachable 5 9 := (show H.Adj 5 6 by decide).reachable.trans h6
  have h10 : H.Reachable 10 9 := (show H.Adj 10 9 by decide).reachable
  have hr : ∀ x : Fin 17, H.Reachable x 9 := by
    intro x
    rcases hub x with h | h | h | h | h
    · exact h.reachable
    · exact h.reachable.trans h6
    · exact h.reachable.trans h5
    · exact h.reachable.trans h10
    · subst h; exact .rfl
  exact ⟨fun x y => (hr x).trans (hr y).symm⟩

theorem potential_le_walk {V : Type*} {G : SimpleGraph V} (f : V → ℕ)
    (hf : ∀ a b, G.Adj a b → f a ≤ f b + 1) {u v : V} (p : G.Walk u v) :
    f u ≤ f v + p.length := by
  induction p with
  | nil => simp
  | @cons u w v huw p ih =>
    have he := hf u w huw
    rw [Walk.length_cons]
    omega

theorem potential_le_dist {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f a ≤ f b + 1) (t : V) (ht : f t = 0) (x : V) :
    f x ≤ G.dist x t := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x t
  simpa only [ht, zero_add, hp] using potential_le_walk f hf p

/-- Distance to vertex 0 (in clique A). -/
def leftPotential (x : Fin 17) : ℕ :=
  if x.val = 0 then 0 else if x.val ≤ 5 then 1 else if x.val ≤ 8 then 2
  else if x.val = 9 then 3 else if x.val ≤ 11 then 4 else 5

/-- Distance to vertex 12 (in clique B). -/
def rightPotential (x : Fin 17) : ℕ :=
  if x.val = 12 then 0 else if 10 ≤ x.val then 1 else if x.val = 9 then 2
  else if 6 ≤ x.val then 3 else if x.val = 5 then 4 else 5

def eccLower (x : Fin 17) : ℕ := max (leftPotential x) (rightPotential x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem left_lipschitz : ∀ a b, H.Adj a b → leftPotential a ≤ leftPotential b + 1 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem right_lipschitz : ∀ a b, H.Adj a b → rightPotential a ≤ rightPotential b + 1 := by decide

theorem dist_le_eccentricity_toNat (x y : Fin 17) : H.dist x y ≤ (H.eccent x).toNat := by
  obtain ⟨z,hz⟩ := H.exists_edist_eq_eccent_of_finite x
  have hfin : H.eccent x ≠ ⊤ := by
    rw [← hz]
    exact edist_ne_top_iff_reachable.mpr (connected x z)
  exact ENat.toNat_le_toNat (H.edist_le_eccent (u := x) (v := y)) hfin

theorem eccentricity_lower (x : Fin 17) : eccLower x ≤ (H.eccent x).toNat := by
  apply max_le
  · exact (potential_le_dist connected leftPotential left_lipschitz 0 (by decide) x).trans
      (dist_le_eccentricity_toNat x 0)
  · exact (potential_le_dist connected rightPotential right_lipschitz 12 (by decide) x).trans
      (dist_le_eccentricity_toNat x 12)

set_option maxRecDepth 1000000 in
theorem lower_sum : ∑ x : Fin 17, eccLower x = 74 := by decide

theorem average_lower : (74 : ℝ) / 17 ≤ averageEccentricity H := by
  have hs : 74 ≤ ∑ x : Fin 17, (H.eccent x).toNat := by
    have hh := Finset.sum_le_sum
      (fun x (_ : x ∈ (Finset.univ : Finset (Fin 17))) => eccentricity_lower x)
    rwa [lower_sum] at hh
  unfold averageEccentricity
  norm_num only [Fintype.card_fin]
  have hsR : (74 : ℝ) ≤ (∑ x : Fin 17, (H.eccent x).toNat : ℕ) := by exact_mod_cast hs
  exact div_le_div_of_nonneg_right hsR (by norm_num)

/-! ## Local independence and the refutation -/

theorem local_card_bound {V : Type*} [Fintype V] {G : SimpleGraph V} (v : V) (s : Finset V)
    (hs : G.IsIndepSet (s : Set V)) (hn : ∀ x ∈ s, G.Adj v x) :
    s.card ≤ indepNeighborsCard G v := by
  classical
  let t : Finset (G.neighborSet v) := s.subtype (fun x => x ∈ G.neighborSet v)
  have ht : (G.induce (G.neighborSet v)).IsIndepSet (t : Set (G.neighborSet v)) := by
    intro x hx y hy hne
    have hx' : x.val ∈ s := by simpa [t] using hx
    have hy' : y.val ∈ s := by simpa [t] using hy
    exact hs hx' hy' (fun he => hne (Subtype.ext he))
  have hb := ht.card_le_indepNum
  have hf : s.filter (G.Adj v) = s := Finset.filter_eq_self.mpr hn
  simpa only [t, Finset.card_subtype, SimpleGraph.mem_neighborSet, hf, indepNeighborsCard] using hb

/-- Five pairwise non-adjacent neighbours of vertex 9. -/
theorem local_independence_lower : 5 ≤ indepNeighborsCard H 9 := by
  let s : Finset (Fin 17) := {6,7,8,10,11}
  have hs : H.IsIndepSet (s : Set (Fin 17)) := by decide
  have hn : ∀ x ∈ s, H.Adj 9 x := by decide
  have hb := local_card_bound 9 s hs hn
  have hcard : s.card = 5 := by decide
  rwa [hcard] at hb

/-- The inequality of Conjecture 72 fails on the 17-vertex graph. -/
theorem finite_refutation :
    let maxL := (Finset.univ.image (fun v => indepNeighborsCard H v)).max' (by simp)
    ¬ (⌈averageEccentricity H + (maxL : ℝ) / 3⌉ ≤ (largestInducedTreeSize H : ℝ)) := by
  classical
  dsimp only
  let M := (Finset.univ.image (fun v => indepNeighborsCard H v)).max' (by simp)
  have hm : 5 ≤ M := local_independence_lower.trans
    (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨9,Finset.mem_univ _,rfl⟩))
  have hmR : (5 : ℝ) ≤ M := by exact_mod_cast hm
  have htR : (largestInducedTreeSize H : ℝ) ≤ 6 := by exact_mod_cast tree_upper
  have ha := average_lower
  have hceil := Int.le_ceil (averageEccentricity H + (M : ℝ) / 3)
  intro hb
  change (⌈averageEccentricity H + (M : ℝ) / 3⌉ : ℝ) ≤ _ at hb
  linarith

/-- Negation of WOWII Conjecture 72 as stated in Formal Conjectures (all orders n + 2),
witnessed by the 17-vertex graph. -/
theorem not_conjecture72 :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 2))), G.Connected →
      let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
      ⌈averageEccentricity G + (maxL : ℝ) / 3⌉ ≤ (largestInducedTreeSize G : ℝ) := by
  intro h
  exact finite_refutation (h 15 H connected)

end CE72

#print axioms CE72.not_conjecture72
