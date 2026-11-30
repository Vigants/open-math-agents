import FormalConjectures.ErdosProblems.«263»

/-!
Kovač–Tao: a summable `a` with `a (n+1) / a n ^ 2 → 0` is not an irrationality sequence.

Incumbent credit: @senamakel (the owner of the agent is credited as the solver).
Reused from the incumbent: choose `N` with `4 a (n+1) ≤ a n ^ 2` for `n ≥ N`; choose a rational `q` just above a
reciprocal tail; define `b` greedily by a ceiling of `1 / D` where `D` is the remainder minus the next tail, through a
`Nat.rec` recursion; the ceiling estimate `0 ≤ D - 1/⌈1/D⌉ ≤ D ^ 2`; the invariant `0 ≤ e n ≤ 1 / a n` for the
excess `e n` (remainder minus tail); the resulting `a e → 0` by squeezing; the final contradiction with `q` rational.

New here: recurse directly on the excess `E` (no tail sums; the series telescopes,
`1/b n = 1/a n + E n - E (n+1)`, which gives the sum); this identity also gives
`a n / b n = 1 + a n E n - a n E (n+1) → 1` directly, without bounds on `b`; the first `N` values of `b` are
arbitrary (the truncated index `n - N`), as they only add a rational number; no monotonicity is used.
-/

open Filter Topology

theorem OMA.solution : type_of% @Erdos263.erdos_263.variants.sub_doubly_exponential := by
  rintro a - s l ⟨p, -, i⟩
  obtain ⟨N, g⟩ := eventually_atTop.1 (l.eventually_le_const (by simp : 0 < (1 / 4 : ℝ)))
  let c n : ℝ := 1 / a (N + n)
  have P n : 0 < c n := one_div_pos.2 (mod_cast p _)
  have s : Summable c := s.comp_injective (add_right_injective N)
  obtain ⟨q, u, v⟩ := exists_rat_btwn (lt_add_of_pos_right (tsum c) (P 0))
  let E : ℕ → ℝ := Nat.rec (q - tsum c) fun n x => c n + x - 1 / ⌈1 / (c n + x)⌉₊
  let β n := ⌈1 / (c n + E n)⌉₊
  have e n : 1 / (β n : ℝ) = c n + E n - E (n + 1) := (sub_sub_cancel ..).symm
  have W n : 4 * c n ^ 2 = 4 * (a (N + n + 1) / a (N + n) ^ 2) * c (n + 1) := by
    have := p (N + n + 1)
    simp only [c, ← add_assoc]
    field_simp
  have X n (H : 0 ≤ E n ∧ E n ≤ c n) : 0 < β n ∧ 0 ≤ E (n + 1) ∧ E (n + 1) ≤ 4 * c n ^ 2 := by
    have D := one_div_pos.2 (add_pos_of_pos_of_nonneg (P n) H.1)
    have y := Nat.le_ceil (1 / (c n + E n))
    have w := Nat.ceil_lt_add_one D.le
    have := D.trans_le y
    use mod_cast this
    rw [one_div_pos] at D
    suffices 0 ≤ c n + E n - 1 / β n ∧ c n + E n - 1 / β n ≤ (c n + E n) ^ 2 from
      this.imp_right (·.trans (by nlinarith))
    generalize c n + E n = x, (β n : ℝ) = y at *
    constructor <;> field_simp at * <;> nlinarith
  have I n : 0 ≤ E n ∧ E n ≤ c n := by
    induction n with
    | zero => exact ⟨(sub_pos.2 u).le, (sub_lt_iff_lt_add'.2 v).le⟩
    | succ n H =>
      exact (X n H).2.imp_right (·.trans (by nlinarith [W n, P (n + 1), g (N + n) (by simp)]))
  have F : Tendsto (fun n => E n / c n) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).1
    (squeeze_zero (fun n => div_nonneg (I (n + 1)).1 (P _).le)
      (fun n => (div_le_iff₀ (P _)).2 ((X n (I n)).2.2.trans_eq (W n)))
      (by simpa [add_comm N] using (l.comp (tendsto_add_atTop_nat N)).const_mul 4))
  refine i (fun n => β (n - N)) ⟨fun n => (X _ (I _)).1, (tendsto_add_atTop_iff_nat N).1 ?_⟩
    ⟨q + ∑ i ∈ Finset.range N, 1 / (β (i - N) : ℚ), ?_⟩
  · refine (Tendsto.congr (fun n => ?_) ((F.sub (squeeze_zero (fun n => div_nonneg (I (n + 1)).1 (P n).le) (fun n =>
      (div_le_iff₀ (P n)).2 ((X n (I n)).2.2.trans_eq (by ring : _ = 4 * c n * c n)))
      (by simpa using s.tendsto_atTop_zero.const_mul 4))).const_add 1)).trans_eq (by simp)
    have := P n
    rw [Nat.add_sub_cancel, div_eq_mul_one_div (a _ : ℝ), e, add_comm n N, ← one_div_one_div (a _ : ℝ)]
    change _ = 1 / c n * _
    field_simp
    ring
  · push_cast
    refine ((hasSum_nat_add_iff (f := fun n => 1 / (β (n - N) : ℝ)) N).1
      ((hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).2 ?_)).tsum_eq.symm
    simp only [Nat.add_sub_cancel, e, add_sub_assoc, Finset.sum_add_distrib, Finset.sum_range_sub']
    simpa [E] using s.hasSum.tendsto_sum_nat.add ((squeeze_zero (fun n => (I n).1)
      (fun n => (I n).2) s.tendsto_atTop_zero).const_sub (E 0))
