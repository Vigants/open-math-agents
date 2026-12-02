import FormalConjectures.ErdosProblems.«590»

/-!
Specker (1957): `ω ^ n` does not arrow `(ω ^ n, 3)` for `n ≥ 3`.
Model `ω ^ (m + 3)` as the lex product `ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ (ω ^ m).ToType` (with `ULift`). Blue edges come
from Specker's relation on the partial sums `p₀ ≤ p₁ ≤ p₂` of the first three coordinates
(`p₁ x < p₀ y ≤ p₂ x < p₁ y`), which is triangle free by `omega` over the three possible orientations.
A red set of type `ω ^ n` gives a strictly monotone `f : T → T` with image in it; if some fiber had
bounded next coordinate, squeezing the fibers together with partial sums `∑ N i` of the bounds gives a
strictly monotone map below a fixed point, contradicting `StrictMono.id_le`. This yields the two fibers
needed for a blue edge in the image.
Reused from the incumbent proof: the lexicographic `ULift ℕ` product model of `ω ^ n` and its type
computation, transporting along the order isomorphism `e` from `Ordinal.type_eq` with the blue graph
pulled back by `comap e`, Specker's blue relation on partial sums, the choice of a large fiber over
`(a₀, a₁)` and a large fiber over `b₀ > p₁ x`, and bounding fibers via finite sums of chosen bounds.
New here: the `StrictMono.id_le` contradiction replacing the order type estimates, a single
`ToType` tail, and the cardinality-three step via `Set.encard_eq_three`.
-/

namespace OMA.E590

open Ordinal

universe u

abbrev T (m : ℕ) := ULift.{u} ℕ ×ₗ ULift.{u} ℕ ×ₗ ULift.{u} ℕ ×ₗ (ω ^ m : Ordinal.{u}).ToType

def c0 {Y : Type u} (x : ULift.{u} ℕ ×ₗ Y) : ℕ := (ofLex x).1.down

lemma lt1 {Y : Type u} [LT Y] {x y : ULift.{u} ℕ ×ₗ Y} :
    x < y ↔ c0 x < c0 y ∨ c0 x = c0 y ∧ (ofLex x).2 < (ofLex y).2 := by
  rw [Prod.Lex.lt_iff, ULift.ext_iff]; rfl

lemma sl (N : ℕ → ℕ) {a b c : ℕ} (h : c < N a) (hab : a < b) :
    ∑ i ∈ Finset.range a, N i + c < ∑ i ∈ Finset.range b, N i := by
  have := Finset.sum_le_sum_of_subset (f := N) (Finset.range_subset_range.2 (by omega : a + 1 ≤ b))
  rw [Finset.sum_range_succ] at this
  omega

def R {m : ℕ} (x y : T.{u} m) : Prop :=
  c0 x + c0 (ofLex x).2 < c0 y ∧ c0 y ≤ c0 x + c0 (ofLex x).2 + c0 (ofLex (ofLex x).2).2 ∧
    c0 x + c0 (ofLex x).2 + c0 (ofLex (ofLex x).2).2 < c0 y + c0 (ofLex y).2

lemma L2 {m : ℕ} (f : T.{u} m → T.{u} m) (hf : StrictMono f) :
    ∃ b, ∀ N, ∃ z, c0 (f z) = b ∧ N ≤ c0 (ofLex (f z)).2 := by
  by_contra! h
  choose N hN using h
  obtain ⟨x⟩ := nonempty_toType_iff.2 (pow_pos omega0_pos m).ne'
  have := (show StrictMono fun z => toLex (ULift.up.{u} 0, toLex (ULift.up.{u}
      (∑ i ∈ Finset.range (c0 (f z)), N i + c0 (ofLex (f z)).2), (ofLex (ofLex (f z)).2).2)) by
    intro z w hzw
    have hz := hN _ z rfl
    have h := hf hzw
    rw [lt1, lt1] at h
    refine Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 ?_⟩)
    rcases h with h | ⟨h1, h | ⟨h2, h⟩⟩
    · exact .inl ((sl N hz h).trans_le (Nat.le_add_right _ _))
    · exact .inl (by simp only [h1, ULift.up_lt]; omega)
    · exact .inr ⟨by rw [h1, h2], h⟩).id_le (toLex (ULift.up 1, toLex (ULift.up 0, toLex (ULift.up 0, x))))
  exact Nat.not_succ_le_zero 0 (Prod.Lex.monotone_fst _ _ this)

lemma L1 {m : ℕ} (f : T.{u} m → T.{u} m) (hf : StrictMono f) :
    ∃ a b, ∀ N, ∃ z, c0 (f z) = a ∧ c0 (ofLex (f z)).2 = b ∧ N ≤ c0 (ofLex (ofLex (f z)).2).2 := by
  by_contra! h
  choose N hN using h
  obtain ⟨x⟩ := nonempty_toType_iff.2 (pow_pos omega0_pos m).ne'
  have := (show StrictMono fun z => toLex (ULift.up.{u} 0, toLex ((ofLex (f z)).1, toLex (ULift.up.{u}
      (∑ i ∈ Finset.range (c0 (ofLex (f z)).2), N (c0 (f z)) i + c0 (ofLex (ofLex (f z)).2).2),
      (ofLex (ofLex (ofLex (f z)).2).2).2))) by
    intro z w hzw
    have hz := hN _ _ z rfl rfl
    have h := hf hzw
    rw [lt1, lt1, lt1] at h
    refine Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 ?_⟩)
    rcases h with h | ⟨h1, h | ⟨h2, h | ⟨h3, h⟩⟩⟩
    · exact .inl h
    · refine .inr ⟨ULift.ext _ _ h1, Prod.Lex.toLex_lt_toLex.2 (.inl ?_)⟩
      rw [h1] at hz ⊢
      exact (sl _ hz h).trans_le (Nat.le_add_right _ _)
    · exact .inr ⟨ULift.ext _ _ h1, Prod.Lex.toLex_lt_toLex.2
        (.inl (by simp only [h1, h2, ULift.up_lt]; omega))⟩
    · exact .inr ⟨ULift.ext _ _ h1, Prod.Lex.toLex_lt_toLex.2 (.inr ⟨by rw [h1, h2, h3], h⟩)⟩).id_le
      (toLex (ULift.up 1, toLex (ULift.up 0, toLex (ULift.up 0, x))))
  exact Nat.not_succ_le_zero 0 (Prod.Lex.monotone_fst _ _ this)

lemma core {m : ℕ} (f : T.{u} m → T.{u} m) (hf : StrictMono f) : ∃ x y, R (f x) (f y) := by
  obtain ⟨a, b, ha⟩ := L1 f hf
  obtain ⟨c, hc⟩ := L2 (fun z => f (toLex (ULift.up (a + b + 1 + c0 z), (ofLex z).2))) (hf.comp fun z w h => by
    rw [lt1] at h
    exact Prod.Lex.toLex_lt_toLex.2 (h.imp (Nat.add_lt_add_left · _) fun h => ⟨by rw [h.1], h.2⟩))
  obtain ⟨z, rfl, -⟩ := hc 0
  have h0 : a + b + 1 + c0 z ≤ c0 (f (toLex (ULift.up (a + b + 1 + c0 z), (ofLex z).2))) :=
    Prod.Lex.monotone_fst _ _ (hf.id_le (toLex (ULift.up (a + b + 1 + c0 z), (ofLex z).2)))
  obtain ⟨x, hx1, hx2, hx⟩ := ha (c0 (f (toLex (ULift.up (a + b + 1 + c0 z), (ofLex z).2))))
  obtain ⟨y, hy, hy'⟩ := hc (c0 (f x) + c0 (ofLex (f x)).2 + c0 (ofLex (ofLex (f x)).2).2)
  exact ⟨x, toLex (ULift.up (a + b + 1 + c0 y), (ofLex y).2), by unfold R; omega⟩

end OMA.E590

open OMA.E590 Ordinal in
theorem OMA.solution : type_of% @Erdos590.erdos_590.variants.ge_three_false := by
  intro n hn hram
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hT : typeLT (T m) = ω ^ (m + 3) := by
    show (typeLT (ω ^ m : Ordinal).ToType) * ω * ω * ω = _
    rw [type_toType, pow_succ, pow_succ, pow_succ]
  obtain ⟨e⟩ := type_eq.1 ((type_toType _).trans hT.symm)
  rcases hram _ ((SimpleGraph.fromRel R).comap e) isCompl_compl.symm with ⟨s, hcl, hs⟩ | ⟨s, hcl, hs⟩
  · obtain ⟨i⟩ := type_eq.1 (hs.trans hT.symm)
    obtain ⟨z, w, h⟩ := core (fun z => e (i.symm z)) fun a b h => e.map_rel_iff.2 (i.symm.map_rel_iff.2 h)
    have hne : e (i.symm z) ≠ e (i.symm w) := fun hh => by simp only [R, hh] at h; omega
    exact (hcl (i.symm z).2 (i.symm w).2 fun hh => hne (by rw [hh])).2 ⟨hne, .inl h⟩
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
      (Set.encard_eq_three (s := s)).1 (by simp [← Set.toENat_cardinalMk, hs])
    have h1 := (hcl (by simp) (by simp) hab).2
    have h2 := (hcl (by simp) (by simp) hac).2
    have h3 := (hcl (by simp) (by simp) hbc).2
    unfold R at h1 h2 h3
    omega
