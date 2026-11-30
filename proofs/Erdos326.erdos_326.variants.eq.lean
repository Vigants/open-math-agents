import FormalConjectures.ErdosProblems.«326»

/-! A Cassels-type thin additive basis of order 2 with `a n / n ^ 2 → 1 / 900`.

Reused from the incumbent proof: a Cassels-type basis made of multiples of `2 ^ k` and `2 ^ k + 1`
at dyadic scales; the bound on the number of grid elements in each block between consecutive
squares; padding every block to a constant number of elements with `exists_subsuperset_card_eq` and
enumerating it by `orderEmbOfFin`; the definition of `a n` through `n / C`, `n % C`; strict
monotonicity within and across blocks; locating a grid element by `Nat.sqrt`; the representation
of `n` by a multiple of `d + 1` in the residue class of `n` mod `d`; `isAddBasisOfOrder_two_iff`;
and the squeeze for the limit.

New here: the blocks are `[900 m², 900 (m+1)²)`, long enough for 900 elements already at `m = 0`,
so there is no initial cutoff. The grid scale is attached to the block (`g m`), and the grid of
a block is an explicit image of a product of size at most `300 * 3`, so no injectivity argument is
needed. The multiple of `2 * g + 1` is taken one scale below that of `n`, and the other summand
is located using only monotonicity of `g` under divisibility. The limit is computed by one
lemma for both sides, from `tendsto_nat_floor_mul_div_atTop`. -/

open Filter Finset Nat

theorem OMA.solution : type_of% @Erdos326.erdos_326.variants.eq := by
  let g m := 16 * 2 ^ Nat.log 2 m
  choose U w t c using fun m => exists_subsuperset_card_eq (n := 900)
    (inter_subset_right (s₁ := (range 300 ×ˢ {1, g m, 2 * g m + 1}).image fun p => p.2 * (900 * m ^ 2 / p.2 + p.1))
      (s₂ := Ico (900 * m ^ 2) (900 * (m + 1) ^ 2)))
    ((card_le_card inter_subset_left).trans (card_image_le.trans (by grw [card_product, card_le_three]; simp))) (by simp; grind)
  let e m := (U m).orderEmbOfFin (c m)
  let a n := e (n / 900) (.ofNat 900 n)
  have b n := mem_Ico.1 (t _ (orderEmbOfFin_mem _ (c (n / 900)) (.ofNat 900 n)))
  have f {x D} (d : D ∣ x) (h : x < 16 ∧ D = 1 ∨ D = g (sqrt (x / 900)) ∨ D = 2 * g (sqrt (x / 900)) + 1) : x ∈ Set.range a := by
    have k := sqrt_le' (x / 900)
    have l := lt_succ_sqrt' (x / 900)
    generalize sqrt _ = m at *
    obtain ⟨q, d⟩ := d
    have := lt_pow_succ_log_self one_lt_two m
    have s : 8 * m + 8 ≤ g m := by grind
    have l : x < 900 * (m + 1) ^ 2 := by grind
    have r : 0 < D ∧ x < 900 * m ^ 2 + 299 * D := by rcases h with h | h | h <;> constructor <;> nlinarith
    have := lt_mul_div_succ (900 * m ^ 2) r.1
    have o : 900 * m ^ 2 / D ≤ q := Nat.div_le_of_le_mul (by omega)
    have : q < 900 * m ^ 2 / D + 300 := by by_contra; nlinarith
    obtain ⟨i, u⟩ : x ∈ Set.range (e m) := by
      rw [range_orderEmbOfFin]
      apply w
      simp only [mem_inter, mem_image, mem_Ico, mem_product, mem_range, mem_insert, mem_singleton]
      exact ⟨⟨(q - 900 * m ^ 2 / D, D), by omega, by simp [o, d]⟩, by omega, l⟩
    obtain ⟨n, v⟩ := (divModEquiv 900).surjective (m, i)
    cases v
    exact ⟨n, u⟩
  have l (c : ℕ) : Tendsto (fun n : ℕ => (900 * (n / 900 + c) ^ 2 : ℕ) / (n ^ 2 : ℝ)) atTop (nhds 900⁻¹) := by
    convert ((((tendsto_nat_floor_mul_div_atTop (a := (900⁻¹ : ℝ)) (by simp)).comp tendsto_natCast_atTop_atTop).add (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))).pow 2).const_mul 900 using 2
    · simp [← add_div, div_pow, mul_div_assoc, inv_mul_eq_div, floor_div_ofNat]
    · norm_num
  refine ⟨a, strictMono_nat_of_lt_succ fun n => ?_, Set.isAddBasisOfOrder_two_iff.2 fun n => ?_, _, by simp,
    tendsto_of_tendsto_of_tendsto_of_le_of_le (l 0) (l 1) (fun n => ?_) fun n => ?_⟩
  · by_cases h : n / 900 = (n + 1) / 900
    · simp only [a, ← h]
      exact (e _).strictMono (show n % 900 < (n + 1) % 900 by omega)
    · exact (b n).2.trans_le (.trans (by gcongr; omega) (b (n + 1)).1)
  · suffices h : ∃ b ≤ n, b ∈ Set.range a ∧ b ≡ n [MOD g (sqrt (n / 900))] by
      obtain ⟨b, h, r, e⟩ := h
      refine ⟨b, r, n - b, f (.trans ?_ ((modEq_iff_dvd' h).1 e)) (.inr (.inl rfl)), add_sub_of_le h⟩
      dsimp [g]; gcongr; simp
    have k := sqrt_le' (n / 900)
    generalize sqrt _ = m at *
    rcases h : Nat.log 2 m with _ | j
    · exact ⟨n % 16, mod_le _ _, f (one_dvd _) (.inl ⟨mod_lt _ (by simp), rfl⟩), by simp [g, h, mod_modEq]⟩
    have i : 2 ^ j * 2 ≤ m := Nat.pow_le_of_le_log (by grind [log_zero_right]) h.ge
    have : 0 < 2 ^ j := by simp
    rw [show g m = 32 * 2 ^ j by grind]
    have := mod_lt n (show 32 * 2 ^ j > 0 by omega)
    set r := n % (32 * 2 ^ j)
    refine ⟨(32 * 2 ^ j + 1) * (r + 32 * 2 ^ j), ?_, f (dvd_mul_right _ _) (.inr (.inr ?_)), by simp [ModEq, add_mul, r]⟩
    · have := Nat.pow_le_pow_left i 2
      have : 900 * m ^ 2 ≤ n := by omega
      nlinarith
    · dsimp [g]
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := j) (le_sqrt'.2 _) (sqrt_lt'.2 _)]
      · ring
      · rw [Nat.le_div_iff_mul_le] <;> nlinarith
      · rw [Nat.div_lt_iff_lt_mul, pow_succ 2] <;> nlinarith
  all_goals dsimp; gcongr
  all_goals grind
