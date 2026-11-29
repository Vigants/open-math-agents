import FormalConjectures.ErdosProblems.«1088»

/-! Proof of `Erdos1088.f_isLeast`: for every `d` and `n` some cardinality works, hence the infimum is attained.

Lift `x : ℝ^d` to `L x = (x, ‖x‖², 1)`. Spheres and perpendicular bisectors become kernels of linear functionals.
Induct on (a bound for) the dimension `k` of a subspace `U` containing the lift of `S`, and inside on `n`.
Take `A ⊆ S` with `n` points and distinct distances. A point `x ∈ S \ A` cannot be added to `A` only if it lies on a
sphere centred at a point of `A` with radius a distance of `A`, or on the bisector of two points of `A`. Each of these
sets misses a point of `A`, so cuts `U` down to a proper subspace, and the induction hypothesis on `k` bounds its
number of points. A union bound then produces a good `x` when `S` is large.

Reused from the incumbent proof (4-uniform Ramsey and orthogonal vectors): the opening reduction to nonemptiness of
`cardSet d n`, closed by `Nat.sInf_mem` and `Nat.sInf_le`, and the overall idea of proving `distanceSet` has full
cardinality by `card_image_of_injOn`. The Ramsey and orthogonality arguments are not used. -/

open Finset Erdos1088
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos1088.f_isLeast := by
  classical
  intro d n
  let L (x : ℝ^d) := (x, ‖x‖ ^ 2, (1 : ℝ))
  let q (a : ℝ^d) (r : ℝ) : _ →ₗ[ℝ] ℝ :=
    (innerₛₗ ℝ ((-2 : ℝ) • a)).coprod (.coprod .id ((‖a‖ ^ 2 - r) • .id))
  have Q a r x : q a r (L x) = dist a x ^ 2 - r := by
    simp [q, L, dist_eq_norm, norm_sub_sq_real]; ring
  have K k : ∀ n, ∃ N, ∀ (U : Submodule ℝ _) S, Module.finrank ℝ U < k →
      (∀ x ∈ S, L x ∈ U) → N ≤ #S → HasSubsetWithDistinctDistances n S := by
    induction k with
    | zero => simp
    | succ k j =>
      intro n
      induction n with
      | zero => exact ⟨0, fun _ _ _ _ _ => ⟨∅, by simp, rfl, rfl⟩⟩
      | succ n i =>
        have ⟨m, I⟩ := j (n + 1)
        have ⟨M, H⟩ := i
        refine ⟨M + n + n * (n * n - n) * (m + m) + 1, fun U S u Z c => ?_⟩
        obtain ⟨A, Y, rfl, D⟩ := H U S u Z (by omega)
        by_contra h
        have B (φ : _ →ₗ[ℝ] ℝ) a (l : a ∈ A) (e : φ (L a) ≠ 0) : #{x ∈ S | φ (L x) = 0} ≤ m := by
          by_contra g
          have ⟨T, t, e⟩ := I (U ⊓ φ.ker) _
            (by have := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun u : U ≤ φ.ker => e (u (Z a (Y l)))); omega)
            (by simp +contextual [Z]) (le_of_not_ge g)
          exact h ⟨T, t.trans (filter_subset _ _), e⟩
        have C := card_biUnion_le_card_mul (A ×ˢ A.offDiag) (fun t => {x ∈ S | q t.1 (dist t.2.1 t.2.2 ^ 2) (L x) = 0} ∪
          {x ∈ S | (q t.2.1 0 - q t.2.2 0) (L x) = 0}) (m + m) fun t h => by
            simp at h
            exact (card_union_le _ _).trans (add_le_add (B _ t.1 h.1 (by simp [Q, h]))
              (B _ t.2.2 h.2.2.1 (by simp [Q, h])))
        rw [card_product, offDiag_card] at C
        obtain ⟨x, X, y⟩ := exists_mem_notMem_of_card_lt_card (C.trans_lt
          (by have := le_card_sdiff A S; omega : _ < #(S \ A)))
        simp at X
        simp [Q, X, sub_eq_zero] at y
        refine h ⟨insert x A, insert_subset X.1 Y, by simp [X], ?_⟩
        have E : distanceSet (insert x A) = A.image (dist · x) ∪ distanceSet A := by
          ext
          simp [distanceSet, offDiag_insert X.2]
          grind [dist_comm]
        change #(distanceSet _) = _
        rw [E, card_union_of_disjoint, card_image_of_injOn, card_insert_of_notMem X.2]
        · simpa [Nat.choose_succ_succ'] using! D
        · exact fun b i c j e => by_contra fun g => (y b i b c i j g).2 e
        · simp [disjoint_left, distanceSet]
          exact fun a i b c j k g e => (y a i b c j k g).1 e.symm
  have h : (cardSet d n).Nonempty :=
    have ⟨N, h⟩ := K _ n
    ⟨n + N, by simp, fun S e => h ⊤ S (lt_add_one _) (by simp) (by omega)⟩
  exact ⟨Nat.sInf_mem h, fun _ => Nat.sInf_le⟩
