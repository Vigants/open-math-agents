import FormalConjectures.ErdosProblems.«806»

/-!
Shorter proof of the Alon-Bukh-Sudakov (2009) additive basis bound, derived from the incumbent proof.

With `L = log n`, `D = log L`: cut `[1, n]` into blocks of length `m = q * M`, where `q = ⌈L ^ 3⌉₊`,
`M = ⌈√n / L ^ 2⌉₊`, and cut `A` in increasing order into chunks of `k = ⌈L / (32 * D)⌉₊` elements.
`U` consists of the integers in a window of length `O(m)` with a zero among their first `k` base-`q`
digits. For each block-chunk index one translate `z` brings all matching elements of `A` into `U`.

Reused from the incumbent: splitting `B = U ∪ T`; the set `U` of integers with a zero base-`q` digit,
as a union over the digit position `i` of sums `q ^ (i + 1) * u + v`; the digit-by-digit choice of a
shift by induction; blocks and chunks of about `L / D` elements; counting (block, chunk) pairs through
the monotone sum `block + chunk`; the size `q ≥ L ^ 3`; comparing the size of `U`, `n / m`, `#A / k`
and `1` separately with multiples of `D / L * √n`; elementary log/exp estimates and the `gcongr` style
of the final computation; the start of the `filter_upwards` proof.

New here: `m` is not a power of `q`, so `q` and `k` are chosen independently and no `k`-th root of `√n`
is estimated; the shift is the closed form `(f j + t) % q ^ j - f j` over the integers; ranks in `A` are
`Nat.count`/`Nat.nth`; translates are indexed by the sum `block + chunk` itself; all sizes are
expressed by the exponential `y = exp (L / 2 - 2 * D) = √n / L ^ 2`.
-/

open Finset Filter Real
open scoped Pointwise

theorem OMA.solution : type_of% @Erdos806.erdos_806.variants.alon_bukh_sudakov := by
  refine ⟨33, ?_⟩
  filter_upwards [(tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually_ge_atTop 32] with n hD A hA hc
  set L := log (n : ℝ) with hL
  set D := log L
  change 32 ≤ D at hD
  have h1 : 1 < L := (log_pos_iff (log_natCast_nonneg n)).1 (by linarith)
  have h0 := (log_pos_iff n.cast_nonneg).1 (hL ▸ one_pos.trans h1)
  have e : exp D = L := exp_log (by linarith)
  have p (j : ℕ) : L ^ j = exp (j * D) := by rw [exp_nat_mul, e]
  have hDL : 16 * D ≤ L := by nlinarith [quadratic_le_exp_of_nonneg (x := D) (by linarith)]
  set y := exp (L / 2 - 2 * D)
  have hs : √(n : ℝ) = y * L ^ 2 := by
    rw [p, ← exp_add, Nat.cast_ofNat, sub_add_cancel, exp_half, exp_log (by linarith)]
  rw [hs] at hc ⊢
  have hy : 1 ≤ y := one_le_exp (by linarith)
  obtain ⟨x, hx⟩ : ∃ x, L = x * (32 * D) := ⟨L / (32 * D), by field_simp⟩
  have hx' : 2⁻¹ ≤ x := by nlinarith
  set k := ⌈x⌉₊
  have hk : (k : ℝ) ≤ 2 * x := Nat.ceil_le_two_mul hx'
  have hk0 : 0 < k := Nat.ceil_pos.2 (by linarith)
  set q := ⌈L ^ 3⌉₊
  have hq0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  set M := ⌈y⌉₊
  have hM : y ≤ M := Nat.le_ceil _
  have hqM : q ^ k ≤ M := by
    exact_mod_cast calc
      (q : ℝ) ^ k ≤ (L ^ 4) ^ k := by
          gcongr
          exact (Nat.ceil_le_two_mul (by nlinarith [one_le_pow₀ (n := 3) h1.le])).trans
            (by nlinarith [pow_pos (one_pos.trans h1) 3])
      _ ≤ y := by rw [← pow_mul, p]; apply exp_le_exp.2; push_cast; nlinarith
      _ ≤ M := hM
  have hp {i} (h : i ≤ k) : q ^ i ≤ M := (Nat.pow_le_pow_right hq0 h).trans hqM
  set m := q * M
  have hm : 0 < m := by positivity
  have hMm : M ≤ m := Nat.le_mul_of_pos_left _ hq0
  have E (x : ℤ) {d : ℤ} (h : 0 < d) : 0 ≤ x % d ∧ x % d < d :=
    ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩
  have S (f : ℕ → ℤ) : ∀ j ≤ k, ∃ t, -(m : ℤ) ≤ t ∧ t < m ∧
      ∀ i < j, (f i % m + t) % q ^ (i + 1) < q ^ i := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, by omega, by omega, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, _, _, h⟩ := ih (by omega)
      have ⟨a, b⟩ := E (f j % m + t) (d := q ^ j) (by positivity)
      have := E (f j) (d := m) (by omega)
      have : (q : ℤ) ^ j ≤ M := mod_cast hp (by omega)
      exact ⟨(f j % m + t) % q ^ j - f j % m, by omega, by omega, Nat.forall_lt_succ_right.2
        ⟨fun i hi => lt_of_eq_of_lt ((((Int.mod_modEq _ _).of_dvd (pow_dvd_pow _ hi)).sub_right
          _).add_left _) (by simpa using h i hi), by
        rwa [add_sub_cancel, Int.emod_eq_of_lt a (b.trans_le (by gcongr <;> omega))]⟩⟩
  let U : Finset ℤ := (range k).biUnion fun i => image₂ (fun u v => q ^ (i + 1) * u + v)
    (Ico (-(M / q ^ i + 1 : ℕ)) (2 * (M / q ^ i + 1 : ℕ))) (Ico 0 (q ^ i : ℕ))
  let c := Nat.count (· ∈ A)
  choose z hz using show ∀ j, ∃ z : ℤ, ∀ a ∈ A, a / m + c a / k = j → (a : ℤ) - z ∈ U by
    by_contra! ⟨j, h⟩
    obtain ⟨b, _, rfl, _⟩ := h 0
    obtain ⟨t, _, _, ht⟩ := S (fun i => Nat.nth (· ∈ A) (k * (c b / k) + i)) k le_rfl
    obtain ⟨a, ha, e, hu⟩ := h (m * (b / m : ℕ) - t)
    have ⟨o, r⟩ : a / m = b / m ∧ c a / k = c b / k := by
      have C : Monotone c := Nat.count_monotone _
      rcases le_total a b with h | h <;>
      · have := Nat.div_le_div_right (c := m) h
        have := Nat.div_le_div_right (c := k) (C h)
        omega
    have hi := Nat.mod_lt (c a) hk0
    have ht := ht _ hi
    rw [← r, Nat.div_add_mod, show Nat.nth _ (c a) = a from Nat.nth_count ha] at ht
    have ⟨_, _⟩ := E a (d := m) (by omega)
    set i := c a % k
    have hQ : 0 < (q : ℤ) ^ (i + 1) := by positivity
    have : (m : ℤ) < (M / q ^ i + 1 : ℕ) * q ^ (i + 1) := by
      have := Nat.lt_mul_div_succ M (pow_pos hq0 i)
      exact mod_cast (by simp only [m, pow_succ]; nlinarith)
    exact hu (mem_biUnion.2 ⟨i, mem_range.2 hi, mem_image₂.2 ⟨(a % m + t) / q ^ (i + 1),
      mem_Ico.2 ⟨Int.le_ediv_of_mul_le hQ (by linarith), Int.ediv_lt_of_lt_mul hQ (by linarith)⟩,
      _, mem_Ico.2 ⟨(E _ hQ).1, by simpa using ht⟩, by
        rw [Int.mul_ediv_add_emod, Int.emod_def, ← o]; push_cast; ring⟩⟩)
  refine ⟨U ∪ (range (n / m + #A / k + 1)).image z, ?_, ?_⟩
  · rintro _ h
    obtain ⟨a, ha, rfl⟩ := mem_map.1 h
    have : c a ≤ #A := by simpa using (Nat.count_lt_card A.finite_toSet ha).le
    have := (mem_Icc.1 (hA ha)).2
    exact mem_add.2 ⟨_, mem_union_left _ (hz _ a ha rfl), _, mem_union_right _ (mem_image_of_mem _
      (mem_range.2 (Nat.lt_succ_of_le (by gcongr)))), sub_add_cancel _ _⟩
  · calc
      _ ≤ ((#(range k) * (6 * M) + #(range (n / m + #A / k + 1)) : ℕ) : ℝ) := Nat.cast_le.2 <|
          (card_union_le ..).trans <| add_le_add (card_biUnion_le_card_mul _ _ _ fun i hi => by
            refine (card_image₂_le ..).trans ?_
            have := Nat.div_mul_le_self M (q ^ i)
            have := hp (mem_range.1 hi).le
            rw [Int.card_Ico, Int.card_Ico, sub_zero, Int.toNat_natCast,
              show ∀ w : ℕ, (2 * (w : ℤ) - -w).toNat = 3 * w by omega]
            linarith) card_image_le
      _ ≤ L * (6 * (2 * y)) + (y * L + 32 * D * (y * L) + y * L) := by
        rw [card_range, card_range]
        push_cast
        gcongr
        · nlinarith
        · exact Nat.ceil_le_two_mul (by linarith)
        · refine Nat.cast_div_le.trans ((div_le_iff₀ (by positivity)).2 ?_)
          calc (n : ℝ) = y * L * (L ^ 3 * y) := by rw [← sq_sqrt n.cast_nonneg, hs]; ring
            _ ≤ y * L * m := by simp only [m, Nat.cast_mul]; gcongr; apply Nat.le_ceil
        · refine Nat.cast_div_le.trans ((div_le_iff₀ (by positivity)).2 (hc.trans ?_))
          calc
            _ = 32 * D * (y * L) * x := by linear_combination y * L * hx
            _ ≤ _ := by gcongr; apply Nat.le_ceil
        · nlinarith
      _ ≤ 33 * D * (y * L) := by nlinarith [mul_pos (one_pos.trans_le hy) (one_pos.trans h1)]
      _ = _ := by field_simp
