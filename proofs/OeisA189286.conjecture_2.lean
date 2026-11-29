import FormalConjectures.OEIS.«189286»

/-! For large `n`, `64 ^ n ≤ n ^ 3 * a n` (keep the last term) and `a n ≤ n ^ 3 * 64 ^ n` (Vandermonde);
take `n`-th roots and use `n ^ (1 / n) → 1`. Same two bounds as the earlier proof by @Genbox, cruder constants. -/

open Filter OeisA189286 Finset

theorem OMA.solution : type_of% @OeisA189286.conjecture_2 := by
  have u k : (6 * k).choose (3 * k) ≤ 64 ^ k := by
    simpa [pow_mul] using Nat.choose_le_two_pow (6 * k) (3 * k)
  have v k m : tTerm k * tTerm m ≤ 64 ^ (k + m) * (3 * (k + m)).choose (k + m) := by
    have w := single_le_sum (f := fun i : ℕ × ℕ => (3 * k).choose i.1 * (3 * m).choose i.2)
      (fun _ _ => Nat.zero_le _) (by simp : (k, m) ∈ antidiagonal (k + m))
    rw [← Nat.add_choose_eq, ← mul_add] at w
    have := Nat.mul_le_mul (Nat.mul_le_mul (u k) (u m)) w
    rw [← pow_add] at this
    unfold tTerm
    norm_cast
    exact (by ring : _ = _).trans_le this
  have H : ∀ᶠ n : ℕ in atTop, (64 ^ n : ℝ) ≤ n ^ 3 * a n ∧ a n ≤ (n ^ 3 * 64 ^ n : ℝ) := by
    filter_upwards [eventually_ge_atTop 13] with n h
    have h : (13 : ℚ) ≤ n := mod_cast h
    have c : (0 : ℚ) < (3 * n).choose n := mod_cast Nat.choose_pos (by omega)
    have d : 0 < (2 * (n : ℚ) - 1) * (3 * n).choose n := mul_pos (by linarith) c
    suffices (64 ^ n : ℚ) ≤ n ^ 3 * a n ∧ a n ≤ n ^ 3 * 64 ^ n by exact_mod_cast this
    rw [a, ← mul_div_assoc, le_div_iff₀ d, div_le_iff₀ d]
    constructor
    · have l : (64 ^ n : ℚ) ≤ (6 * n + 1) * (6 * n).choose (3 * n) := by
        have := Nat.four_pow_le_two_mul_add_one_mul_central_binom (3 * n)
        rw [pow_mul, ← mul_assoc] at this
        norm_num at this
        exact_mod_cast this
      have s := single_le_sum (f := fun k => tTerm k * tTerm (n - k))
        (fun k _ => by unfold tTerm; positivity) (self_mem_range_succ n)
      calc
        _ ≤ (6 * n + 1) * ((6 * n).choose (3 * n) : ℚ) * ((2 * n - 1) * (3 * n).choose n) := by gcongr
        _ = ((6 * n + 1) * (2 * n - 1)) * (((6 * n).choose (3 * n) : ℚ) * (3 * n).choose n) := by ring
        _ ≤ n ^ 3 * (((6 * n).choose (3 * n) : ℚ) * (3 * n).choose n) := by gcongr; nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℚ))]
        _ ≤ _ := by gcongr; simpa [tTerm] using s
    · refine (sum_le_card_nsmul _ _ (64 ^ n * (3 * n).choose n : ℚ) fun k j => ?_).trans ?_
      · simpa [Nat.add_sub_of_le (mem_range_succ_iff.1 j)] using v k (n - k)
      · have : (n + 1 : ℚ) ≤ n ^ 3 * (2 * n - 1) :=
          (by linarith : _ ≤ 2 * (n : ℚ) - 1).trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith)))
        have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (64 ^ n * (3 * n).choose n : ℚ))
        simp
        linarith
  have e := tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have J : ∀ᶠ n : ℕ in atTop, 64 / ((n : ℝ) ^ (1 / (n : ℝ))) ^ 3 ≤ (a n : ℝ) ^ (1 / (n : ℝ)) ∧
      (a n : ℝ) ^ (1 / (n : ℝ)) ≤ ((n : ℝ) ^ (1 / (n : ℝ))) ^ 3 * 64 := by
    filter_upwards [H, eventually_gt_atTop 0] with n ⟨h, k⟩ p
    have q : ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 64 := by
      rw [one_div, Real.pow_rpow_inv_natCast (by simp) p.ne']
    have z : (0 : ℝ) ≤ a n :=
      (mul_nonneg_iff_of_pos_left (by positivity)).1 ((by positivity : (0 : ℝ) ≤ 64 ^ n).trans h)
    rw [div_le_iff₀' (by positivity), Real.rpow_pow_comm (by simp), ← Real.mul_rpow (by simp) z]
    refine ⟨q.symm.trans_le (by gcongr), ?_⟩
    rw [← q, ← Real.mul_rpow (by simp) (by simp)]
    gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [div_eq_mul_inv] using ((e.pow 3).inv₀ (by simp)).const_mul 64)
    (by simpa using (e.pow 3).mul_const 64) (J.mono fun _ h => h.1) (J.mono fun _ h => h.2)
