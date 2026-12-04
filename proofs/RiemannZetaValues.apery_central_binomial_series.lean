import FormalConjectures.Wikipedia.RiemannZetaValues

/-! Proof of `RiemannZetaValues.apery_central_binomial_series` via Markov-Apery telescoping.
Reused from the incumbent: the functions F and H, the telescoping identity and the lemmas F_zero,
F_last, H_diag, F_sub, partial_sum_id, real_apery (summability and squeeze argument) and the final
transfer to the complex numbers. New here: the bound on H N k (now 1/N^2) is a short natural-number
calc chain using `Nat.factorial_mul_factorial_dvd_factorial_add`; F_last is a single
`linear_combination`; nonzero side conditions are left to `positivity`/`field_simp`; the sign step in
F_sub uses `mul_pow_sub_one`; `fact_pred` and `cb_eq` come directly from `Nat.mul_factorial_pred` and
`Nat.add_choose_mul_factorial_mul_factorial`; the limit step uses `Tendsto.congr` with the partial-sum
identity; the zeta transfer uses the simp lemma `Complex.cpow_ofNat`. -/

open Finset Filter
open scoped Nat

namespace OMA_Apery

private noncomputable def F (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (k ! : ℝ) ^ 2 * ((n - k - 1)! : ℝ) / ((n : ℝ) ^ 2 * ((n + k)! : ℝ))

private noncomputable def H (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ) ^ 2 * ((n - k)! : ℝ) / (2 * k * ((n + k)! : ℝ))

private lemma fact_pred {m : ℕ} (hm : 1 ≤ m) : (m ! : ℝ) = m * ((m - 1)! : ℝ) := by
  exact_mod_cast (m.mul_factorial_pred (by omega)).symm

private lemma cb_eq {n : ℕ} : (Nat.centralBinom n : ℝ) * (n ! : ℝ) ^ 2 = ((2 * n)! : ℝ) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose] at h
  rw [sq, ← mul_assoc]; exact_mod_cast h

private lemma F_zero {n : ℕ} (hn : 1 ≤ n) : F n 0 = 1 / (n : ℝ) ^ 3 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp [F, fact_pred hn]
  field_simp

private lemma F_last {n : ℕ} (hn : 1 ≤ n) :
    F n (n - 1) = 2 * (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ 3 * Nat.centralBinom n) := by
  unfold F
  rw [show n - (n - 1) - 1 = 0 by omega, show n + (n - 1) = 2 * n - 1 by omega,
    Nat.factorial_zero, Nat.cast_one, mul_one]
  have hcb := cb_eq (n := n)
  rw [fact_pred hn, fact_pred (show 1 ≤ 2 * n by omega)] at hcb
  push_cast at hcb
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := n.centralBinom_pos
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-1 : ℝ) ^ (n - 1) * n * hcb

private lemma H_diag {k : ℕ} (hk : 1 ≤ k) :
    H k k = (-1 : ℝ) ^ (k - 1) / ((k : ℝ) ^ 3 * Nat.centralBinom k) / 2 := by
  unfold H
  rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, ← two_mul]
  have hcb := cb_eq (n := k)
  rw [fact_pred hk] at hcb
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have := k.centralBinom_pos
  rw [div_div, div_eq_div_iff (by positivity) (by positivity), ← hcb]
  ring

private lemma F_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    F n (k - 1) - F n k = H (n - 1) k - H n k := by
  unfold F H
  rw [show n - (k - 1) - 1 = n - k by omega, show n + (k - 1) = n + k - 1 by omega,
    show n - 1 - k = n - k - 1 by omega, show n - 1 + k = n + k - 1 by omega,
    fact_pred hk, fact_pred (show 1 ≤ n - k by omega), fact_pred (show 1 ≤ n + k by omega), ← mul_pow_sub_one (by omega : k ≠ 0) (-1 : ℝ),
    Nat.cast_sub (by omega), Nat.cast_add]
  have : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hkn
  have : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp
  ring

private lemma partial_sum_id (N : ℕ) :
    (∑ n ∈ range N, (1 : ℝ) / (n + 1) ^ 3) -
      (5 / 2 : ℝ) * (∑ n ∈ range N, (-1 : ℝ) ^ n / ((n + 1) ^ 3 * Nat.centralBinom (n + 1))) =
    -(∑ k ∈ range N, H N (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have htele : F (N + 1) 0 - F (N + 1) N =
        ∑ k ∈ range N, (H N (k + 1) - H (N + 1) (k + 1)) := by
      rw [← sum_range_sub' (F (N + 1))]
      exact sum_congr rfl fun k hk => by simpa using F_sub (n := N + 1) (k := k + 1) (by omega) (Nat.succ_lt_succ (mem_range.1 hk))
    have hf0 := F_zero (n := N + 1) (by omega)
    have hfl := F_last (n := N + 1) (by omega)
    have hd := H_diag (k := N + 1) (by omega)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hf0 hfl hd
    rw [hf0, hfl, sum_sub_distrib] at htele
    linear_combination ih + htele + hd

private lemma abs_H_le {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    |H N k| ≤ 1 / (N : ℝ) ^ 2 := by
  have hA : (k - 1)! * (N - k)! ≤ (N - 1)! := Nat.le_of_dvd (Nat.factorial_pos _)
    (by convert Nat.factorial_mul_factorial_dvd_factorial_add (k - 1) (N - k) using 2; omega)
  have hB : (k - 1)! * N ! ≤ (N + k - 1)! := Nat.le_of_dvd (Nat.factorial_pos _)
    (by convert Nat.factorial_mul_factorial_dvd_factorial_add (k - 1) N using 2; omega)
  have hnat : (k - 1)! ^ 2 * (N - k)! * N ^ 2 ≤ 2 * k * (N + k)! := calc
    _ = (k - 1)! * ((k - 1)! * (N - k)!) * N * N := by ring
    _ ≤ (k - 1)! * (N - 1)! * N * N := by gcongr
    _ = (k - 1)! * N ! * N := by rw [← Nat.mul_factorial_pred (n := N) (by omega)]; ring
    _ ≤ (N + k - 1)! * (N + k) := Nat.mul_le_mul hB (by omega)
    _ = (N + k)! := by rw [mul_comm, Nat.mul_factorial_pred (by omega)]
    _ ≤ 2 * k * (N + k)! := Nat.le_mul_of_pos_left _ (by omega)
  simp only [H, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_two]
  have : (0 : ℝ) < k := by exact_mod_cast hk1
  have : (0 : ℝ) < N := by exact_mod_cast hk1.trans hkN
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hnat

private lemma real_apery :
    (∑' n : ℕ, (1 : ℝ) / (n + 1) ^ 3) =
      (5 / 2 : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1) ^ 3 * Nat.centralBinom (n + 1)) := by
  let z (n : ℕ) : ℝ := 1 / (n + 1) ^ 3
  let a (n : ℕ) : ℝ := (-1) ^ n / ((n + 1) ^ 3 * Nat.centralBinom (n + 1))
  have hz : Summable z := by
    simpa [z] using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
  have ha : Summable a := hz.of_norm_bounded fun n => by
    have := (n + 1).centralBinom_pos
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1) ^ 3 * Nat.centralBinom (n + 1))]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast this))
  refine sub_eq_zero.mp (tendsto_nhds_unique ((hz.hasSum.tendsto_sum_nat.sub
    (ha.hasSum.tendsto_sum_nat.const_mul (5 / 2 : ℝ))).congr partial_sum_id)
    (squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, abs_neg]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => abs_H_le (by omega) (mem_range.1 hk)).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul]; field_simp))

end OMA_Apery

theorem OMA.solution : type_of% @RiemannZetaValues.apery_central_binomial_series := by
  have hc := congrArg Complex.ofReal OMA_Apery.real_apery
  rw [Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_tsum] at hc
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]; simpa using hc
