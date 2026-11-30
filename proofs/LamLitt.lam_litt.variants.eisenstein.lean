import FormalConjectures.LittProblems.«1»

/-! Eisenstein's theorem on algebraic power series, shortened from the incumbent proof, which follows
@LordMike (#706) and @joshuadc11 (#15808).

Reused from the incumbent: choosing an annihilating polynomial `P` of minimal degree, so that
`P'(f) ≠ 0` (a constant `P` being impossible); taking `m` the order of `P'(f)` and `u` its leading
coefficient; letting `N` be a product of denominators including those of `u⁻¹` and of the first
`m + 1` coefficients of `f`, so that these lie in `ℤ[1/N]` (with the same formula); strong induction
on the coefficient index `k`, the case `k ≤ m` being immediate; the truncation `g` of `f` below
degree `k`, with `X ^ k` dividing the difference; `binomExpansion`; comparing coefficients of
`X ^ (k + m)`; and solving for the `k`-th coefficient by multiplying by `-u⁻¹`.

Changes: `f` is first made algebraic over `ℤ[X]`, so the coefficients of `P` need no denominators;
the expansion is made around `f` rather than around `g`, so `P'(f) = X ^ m * U` is used directly and
everything factors as `X ^ (k + m) * (U * y + X * _)`, with no antidiagonal sum; `g` is the image of
a power series over `A = ℤ[1/N]`, so `P(g)` has coefficients in `A` by naturality of `aeval`. -/

open Polynomial hiding X coeff coeff_X_pow_mul'
open PowerSeries

theorem OMA.solution : type_of% @LamLitt.lam_litt.variants.eisenstein := by
  intro f hf
  replace hf : IsAlgebraic ℤ[X] f := by
    let _ := Polynomial.algebra ℤ ℚ
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic _ (nonZeroDivisors ℤ)
    have : IsScalarTower ℤ[X] ℚ[X] ℚ⟦X⟧ := .of_algebraMap_eq fun p => by
      ext; simp [algebraMap_apply']
    exact hf.restrictScalars _
  obtain ⟨P, ⟨h0, hP⟩, hm⟩ := exists_minimalFor_of_wellFoundedLT
    (fun P : ℤ[X][X] => P ≠ 0 ∧ aeval f P = 0) degree hf
  obtain ⟨m, U, hU, hD⟩ : ∃ m, ∃ U : ℚ⟦X⟧, constantCoeff U ≠ 0 ∧ X ^ m * U = aeval f (derivative P) :=
    ⟨_, _, constantCoeff_divXPowOrder_eq_zero_iff.not.2 fun h => by
      have l := degree_derivative_lt h0
      refine (hm ⟨fun e => h0 ?_, h⟩ l.le).not_gt l
      obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (derivative_eq_zero.1 e)
      rw [aeval_C] at hP
      have : c = 0 := by
        ext n
        simpa [algebraMap_apply'] using congr(coeff n $hP)
      simp [this], X_pow_order_mul_divXPowOrder⟩
  obtain ⟨N, hN, hu, hc⟩ : ∃ N, N ≠ 0 ∧ (constantCoeff U)⁻¹.den ∣ N ∧
      ∀ k ≤ m, (coeff k f).den ∣ N :=
    ⟨_ * ∏ i ∈ Finset.range (m + 1), (coeff i f).den, mul_ne_zero (Rat.den_nz _)
      (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _), dvd_mul_right _ _, fun k h =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_range_succ_iff.2 h)) _⟩
  let A := LamLitt.ℤAdjoinInvNat N
  have hR (q : ℚ) : q.den ∣ N → q ∈ A := by
    rintro ⟨c, rfl⟩
    have : q = (q.num * c : ℤ) * (1 / (q.den * c : ℕ)) := by
      push_cast
      rw [← q.mul_den_eq_num]
      have := q.den_nz
      have := right_ne_zero_of_mul hN
      field_simp
    rw [this]
    exact mul_mem (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin rfl)
  have : IsScalarTower ℤ[X] A⟦X⟧ ℚ⟦X⟧ := .of_algebraMap_eq fun p => by
    ext; rfl
  refine ⟨N, fun k => k.strong_induction_on fun k ih => ?_⟩
  obtain hk | hk := le_or_gt k m
  · exact hR _ (hc k hk)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hk
  let q : A⟦X⟧ := .mk fun n => if h : n < k then ⟨_, ih n h⟩ else 0
  have hq n : coeff n (algebraMap _ ℚ⟦X⟧ q) = if n < k then coeff n f else 0 := by
    simp [q, algebraMap_apply'']
    split_ifs <;> rfl
  obtain ⟨y, hy⟩ := X_pow_dvd_iff.2 fun i (h : i < k) =>
    show coeff i (algebraMap _ ℚ⟦X⟧ q - f) = 0 by simp [hq, h]
  have hk := congr(coeff k $hy)
  obtain ⟨K, hK⟩ := binomExpansion (P.map (algebraMap _ ℚ⟦X⟧)) f (algebraMap _ _ q - f)
  rw [add_sub_cancel] at hK
  simp only [derivative_map, eval_map_algebraMap, hP, zero_add, aeval_algebraMap_apply, ← hD, hy] at hK
  rw [show X ^ m * U * (X ^ k * y) + K * (X ^ k * y) ^ 2 =
    X ^ (k + m) * (U * y + X * (X ^ j * K * y ^ 2)) by subst hj; ring] at hK
  have h := congr(coeff (k + m) $hK)
  simp [hq, coeff_X_pow_mul'] at hk
  simp [algebraMap_apply'', coeff_X_pow_mul', ← hk] at h
  simpa [h, hU] using neg_mem (mul_mem (hR _ hu) (coeff (k + m) (aeval q P)).2)
