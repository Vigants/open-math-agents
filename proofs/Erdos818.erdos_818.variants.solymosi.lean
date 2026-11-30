import FormalConjectures.ErdosProblems.«818»

/-!
Solymosi's geometric sum-product bound (Adv. Math. 2009), in a shortened form.

Argument: cast `A` into the reals. For a sign `s` with `#A ≤ 3 * #(P s)`, let `L l` be the set of
abscissae `x` in `P s` (the elements with `0 < s * x`) with `l * x ∈ A`. If `r ≤ #(L l)` for all
slopes in `D` and for a larger slope `a`, then `q` gives `#D * r ^ 2` sums lying in
`(A + A) × (A + A)` below the line of slope `a`, by induction on the largest slope. Peeling off the
least popular slope (`induction_on_min_value`) then bounds `∑ #(L l) ^ 2` by a harmonic number,
which replaces the dyadic pigeonholing. The multiplicative energy `E(P s, A)` is at most that sum.

Reused from the incumbent proof (same import, same overall proof of Solymosi): restriction to
elements of one sign with `#A ≤ 3 * #P` (there by `wlog` and negation, here by the sign `s`), the
bound `le_card_mul_mul_mulEnergy` together with the bound of the energy by the sum of squares of the
slope classes via `card_le_card_of_injOn`, the injection of sums of points on consecutive slopes into
the square of the sumset, the bound of a slope class by the abscissae, the use of
`Real.log_two_gt_d9` and `Real.log_le_log` for the logarithm, and the final arithmetic with a constant
`(C * K ^ 2)⁻¹` type and cancellation of `#A ^ 2`. New here: real slopes without casts or
`orderEmbOfFin`, the sign parameter, asymmetric energy `E(P, A)`, the two Finset inductions,
the harmonic sum.
-/
open Finset Pointwise

theorem OMA.solution : type_of% @Erdos818.erdos_818.variants.solymosi := by
  intro K hK
  refine ⟨(36 * (K ^ 2 + 1))⁻¹, by positivity, fun A => ?_⟩
  have f B := card_image_of_injective B (Int.castRingHom ℝ).injective_int
  rw [← f A, ← f (A + A), ← f (A * A), image_add, image_mul]
  generalize A.image (Int.castRingHom ℝ) = A
  intro h0 hK
  let P (s : ℝ) := {x ∈ A | 0 < s * x}
  obtain ⟨s, t⟩ : ∃ s, #A ≤ 3 * #(P s) := by
    by_contra! h
    have : A ⊆ insert 0 (P 1 ∪ P (-1)) := by grind
    grind [card_le_card this, h 1, h (-1)]
  let L l := {x ∈ P s | l * x ∈ A}
  have q r (D : Finset ℝ) : (∀ x ∈ D, r ≤ #(L x)) → ∀ a, r ≤ #(L a) → (∀ x ∈ D, x < a) →
      #D * (r * r) ≤ #{z ∈ (A + A) ×ˢ (A + A) | 0 < s * z.1 ∧ s * z.2 ≤ a * (s * z.1)} := by
      refine D.induction_on_max (by simp) fun b D u v h a k w => ?_
      rw [forall_mem_insert] at h w
      have g := card_image_of_injOn (s := L b ×ˢ L a)
        (f := fun x => (x.1 + x.2, b * x.1 + a * x.2)) fun ⟨x, y⟩ _ ⟨z, w⟩ _ h => by
          simp at h
          grind
      rw [card_product] at g
      rw [card_insert_of_notMem fun h => (u b h).false, add_mul, one_mul]
      refine (add_le_add (v h.2 b h.1 u) ((Nat.mul_le_mul h.1 k).trans g.ge)).trans
        ((card_union_of_disjoint ?_).ge.trans
          (card_le_card (union_subset (fun z h => ?_) (image_subset_iff.2 fun x h => ?_))))
      · rw [disjoint_right, forall_mem_image]
        simp [L, P]
        intros
        nlinarith
      all_goals
        simp [L, P] at h ⊢
        and_intros <;> first | nlinarith | grind [add_mem_add]
  have m D : ∑ l ∈ D, (#(L l) : ℝ) ^ 2 ≤ (K ^ 2 + 1) * #A ^ 2 * harmonic #D := by
      refine D.induction_on_min_value (fun l => #(L l)) (by simp) fun a D h g k => ?_
      have H := insert_nonempty a D
      have u : ∀ x ∈ insert a D, #(L a) ≤ #(L x) := by simpa using g
      have v := (q _ _ (by grind) _ (u _ (max'_mem _ H))
        fun x => lt_max'_of_mem_erase_max' _ H).trans (card_filter_le _ _)
      have w : #(L a) ≤ #A := by grind
      simp [card_erase_of_mem, max'_mem, h] at v
      rify at v w
      simp [h, harmonic_succ, mul_add, ← div_eq_mul_inv]
      grw [k, add_comm, add_le_add_iff_left, le_div_iff₀ (by positivity)]
      nlinarith
  have e : mulEnergy (P s) A ≤ ∑ l ∈ A / A, #(L l) ^ 2 := by
    simp only [sq, ← card_product, ← card_sigma]
    refine card_le_card_of_injOn (fun x => ⟨x.2.1 / x.1.2, x.1.2, x.1.1⟩) ?_ ?_
    · rintro ⟨⟨a, c⟩, b, d⟩ h
      simp [L, P, -coe_div] at h ⊢
      have := div_mem_div h.1.2.1 h.1.1.2.1
      grind [mul_zero]
    · rintro ⟨⟨a, c⟩, b, d⟩ h ⟨⟨_, _⟩, _, _⟩ i g
      simp [P, mul_pos_iff] at h i g
      grind
  have k := (le_card_mul_mul_mulEnergy _ A).trans
    (Nat.mul_le_mul (card_le_card (mul_subset_mul_right (filter_subset _ _))) e)
  have l := card_div_le (s := A) (t := A)
  have n : 0 < #(A / A) := by grind [card_pos, div_nonempty]
  rify at h0 t k l n
  have o := Real.log_le_log n l
  rw [← sq, Real.log_pow] at o
  have p : (harmonic #(A / A) : ℝ) ≤ 4 * Real.log #A := by
    linarith [harmonic_le_one_add_log #(A / A), Real.log_two_gt_d9, Real.log_le_log two_pos h0]
  grw [m, p] at k
  rw [div_le_iff₀ (Real.log_pos (by linarith)), inv_mul_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (#A : ℝ) ^ 2)
  linarith only [k, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) t 2) (sq_nonneg (#A : ℝ))]
