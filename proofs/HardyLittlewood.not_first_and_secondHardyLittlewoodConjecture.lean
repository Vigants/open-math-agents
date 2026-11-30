import FormalConjectures.Wikipedia.HardyLittlewood

/-!
Richards' theorem (1974): the first and second Hardy–Littlewood conjectures are incompatible.

Reused from the incumbent proof: the overall argument and Engelsma's admissible 447-tuple of diameter
3158; kernel verification of admissibility for `q ≤ 447` and of `π(3159) ≤ 446`; pigeonhole for `q > 447`;
`numResidues = 447` for `q > 3158`, hence an `O(1/q²)` bound (by Bernoulli's inequality) and a nonzero
singular series; positivity of the logarithmic integral; `isBigO_symm.eq_zero_imp` to get one
constellation; and the final contradiction of `π(p - 1 + 3159) ≤ π(p - 1) + π(3159)`.

New here: the tuple is not stored but sieved. It is the set of `x < 3159` with `x + A` coprime to
`113!`, where `A` is a single Chinese-remainder constant, and it is enumerated by `orderEmbOfFin`.
A class missed mod `q` is certified for all `1 < q ≤ 447` (no primality test) by `q ∤ ∏ (x + c)`.
Primes up to 3159 are counted by one coprimality test with a factorial. The factor bound uses
`(1 - x)^n (1 + x)^n ≤ 1` with Bernoulli twice, replacing exponential estimates, and
`tprod_one_add_ne_zero_of_summable` replaces the logarithm argument for the singular series.
-/

open Asymptotics Filter HardyLittlewood

def S := (Finset.range 3159).filter fun x => (x + 18462233895296255796184974840205512784046991911).Coprime (Nat.factorial 113)

theorem hS : S.card = 447 := by decide +kernel

theorem hB {x : ℝ} (n : ℕ) (h : 0 < x) (j : x < 1) (g : n * x ≤ 1) : |(1 - n * x) / (1 - x) ^ n - 1| ≤ n ^ 2 * x ^ 2 := by
  have A := one_add_mul_le_pow (a := -x) (by linarith) n
  have C : (1 + -x) ^ n * (1 + x) ^ n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have D : 0 < (1 + -x) ^ n := pow_pos (by linarith) _
  rw [sub_eq_add_neg 1 x, div_sub_one D.ne', abs_div, abs_of_pos D, div_le_iff₀ D, abs_of_nonpos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := x) (by linarith) n) D.le).trans C) (sub_nonneg.2 g)]

theorem OMA.solution : type_of% @HardyLittlewood.not_first_and_secondHardyLittlewoodConjecture := by
  classical
  intro H J
  let m := S.orderEmbOfFin hS
  have a := S.orderEmbOfFin_mem hS
  have b x (h : x ∈ S) : ∃ i, m i = x := (S.range_orderEmbOfFin hS).ge h
  have u : ∀ x ∈ S, x < 3159 ∧ Even x := by decide +kernel
  have T := tprod_one_add_ne_zero_of_summable (f := fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} =>
      (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ Nat.succ 446 - 1)
    (fun q => by
      have : NeZero q.1 := ⟨q.2.1.ne_zero⟩
      have v k (h : k < q.1) : 1 - (k : ℝ) / q.1 ≠ 0 := sub_ne_zero.2 ((div_lt_one (mod_cast pos_of_gt h)).2 (mod_cast h)).ne'
      rw [add_sub_cancel]
      exact div_ne_zero (v _ ((Set.ncard_lt_card fun e => by
        have s := Set.range_eq_univ.1 e
        obtain ⟨c, _, h⟩ := (by decide +kernel : ∀ q ≤ 447, 1 < q → ∃ c < q, ¬q ∣ ∏ x ∈ S, (x + c)) q (by simpa using Nat.card_le_card_of_surjective _ s) q.2.1.one_lt
        obtain ⟨i, hi⟩ := s (-c)
        exact h (((ZMod.natCast_eq_zero_iff (m i + c) _).1 (by push_cast; exact add_eq_zero_iff_eq_neg.2 hi)).trans (Finset.dvd_prod_of_mem (· + c) (a i)))).trans_eq (Nat.card_zmod q)))
        (pow_ne_zero _ (mod_cast v 1 q.2.1.one_lt)))
    (.norm <| (((Real.summable_nat_pow_inv.2 one_lt_two).comp_injective Subtype.val_injective).mul_left
        (447 ^ 2)).of_norm_bounded_eventually <| (Subtype.val_injective.tendsto_cofinite.eventually (p := (3158 < ·))
      (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop 3158)).mono fun q hb => by
        have w : Nat.numResidues q m = 447 :=
          (Set.ncard_range_of_injective fun i j h => m.injective
            (CharP.natCast_injOn_Iio _ q.1 ((u _ (a i)).1.trans_le hb) ((u _ (a j)).1.trans_le hb) h)).trans (by simp)
        have l : (3158 : ℝ) < q.1 := mod_cast hb
        have := inv_anti₀ (by norm_num) l.le
        rw [w]
        simpa [div_eq_mul_inv] using hB 447 (x := (q.1 : ℝ)⁻¹) (by positivity) (by linarith) (by norm_num; linarith))
  simp only [add_sub_cancel] at T
  obtain ⟨p, -, -, hp⟩ : ∃ p, IsPrimeConstellation m p := by
    obtain ⟨i, hi⟩ := b 0 (by decide +kernel)
    obtain ⟨n, h, hn⟩ := ((H (k := 446) m (Nat.le_zero.1 <| (m.monotone i.zero_le).trans_eq hi) (fun i _ => (u _ (a i)).2)
      m.injective).isBigO_symm.eq_zero_imp.and (eventually_gt_atTop 2)).exists
    by_contra! N
    have hn : (2 : ℝ) < n := mod_cast hn
    have l x (h : (2 : ℝ) ≤ x) : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le h)
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) T)
      (intervalIntegral.intervalIntegral_pos_of_pos_on
        (ContinuousOn.intervalIntegrable_of_Icc hn.le fun x h => (continuousAt_const.div
          ((Real.continuousAt_log (two_pos.trans_le h.1).ne').pow _) (pow_pos (l x h.1) _).ne').continuousWithinAt)
        (fun x h => one_div_pos.2 (pow_pos (l x h.1.le) _)) hn).ne'
      (h <| Nat.cast_eq_zero.2 <| Nat.count_iff_forall_not.2 fun _ _ h => N _ h.1)
  have b x (h : x ∈ S) : (p + x).Prime := by obtain ⟨i, rfl⟩ := b x h; exact hp i
  have := (b 0 (by decide +kernel)).two_le
  have := (b 2 (by decide +kernel)).eq_two_or_odd
  obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
  have h : Nat.count Nat.Prime _ ≤ Nat.count Nat.Prime _ + Nat.count Nat.Prime 3160 := J (x := c) (y := 3159) (by omega) (by norm_num)
  rw [add_right_comm c, Nat.count_add, Nat.count_eq_card_filter_range _ 3159] at h
  have := Finset.card_le_card fun x h => Finset.mem_filter.2 ⟨Finset.mem_range.2 (u x h).1, b x h⟩
  have := (Nat.count_mono_left fun k _ h => ⟨h.one_lt, h.coprime_factorial_of_lt (n := min (k - 1) 56) (by have := h.one_lt; omega)⟩ : Nat.count Nat.Prime 3160 ≤ Nat.count (fun n => 1 < n ∧ n.Coprime (Nat.factorial (min (n - 1) 56))) _).trans (by decide +kernel : _ ≤ 446)
  rw [hS] at *
  omega
