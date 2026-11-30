import FormalConjectures.ErdosProblems.«357»

/-! Pigeonhole on consecutive blocks, arranged dyadically.

Positive lower density gives `A j ≤ (c + 1) * j` for all `j ≥ N`.  For each `i ≤ m` and each
`k < 4 ^ m` take the block of consecutive indices that starts at `N + k / 2 ^ i` and has
`2 ^ i + k % 2 ^ i + 1` elements.  The length and the start recover `i` (a base-2 logarithm) and `k`,
so the `(m + 1) * 4 ^ m` blocks are different, yet every block sum is at most
`8 * (c + 1) * 4 ^ m < m * 4 ^ m`.  Hence two different blocks have equal sums.

Credit: reused from the incumbent proof by @dk8827: positive lower density implies linear growth
(through `eventually_lt_of_lt_liminf`, boundedness of the liminf by positivity, evaluation of the
partial density at `A j`, and identification of `Set.range A ∩ Set.Iio (A j)` with
`A '' Set.Iio j`); counting too many distinct consecutive sums below a common bound, with the number
of starting positions inversely proportional to the block length and starts shifted by `N`; the bound
of a block sum by length times its largest term; order-connectedness of the blocks, and recovery
of start and length from an interval.  The dyadic parametrisation replaces the
harmonic sums, the factorial and the dependent-sum family of the incumbent. -/
open Filter Finset

theorem OMA.solution : type_of% @Erdos357.erdos_357.variants.infinite_set_lower_density := by
  intro A M D
  by_contra h
  obtain ⟨c, hc⟩ := exists_nat_one_div_lt ((Set.lowerDensity_nonneg _ _).lt_of_ne' h)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (M.tendsto_atTop.eventually (eventually_lt_of_lt_liminf hc
    (isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun _ => by positivity))))
  have hA j (hj : N ≤ j) : A j ≤ (c + 1) * j := by
    by_contra! q
    have e : Set.range A ∩ Set.Iio (A j) = A '' Set.Iio j := by
      rw [← Set.image_preimage_eq_range_inter]
      simp [Set.preimage, M.lt_iff_lt, Set.Iio]
    have := hN j hj
    simp [Set.partialDensity, e, Set.ncard_image_of_injective _ M.injective] at this
    rw [lt_div_iff₀ (mod_cast q.bot_lt), inv_mul_lt_iff₀ (by positivity)] at this
    norm_cast at this
    omega
  obtain ⟨m, hm⟩ : ∃ m, m = 8 * (c + 1) + N + 1 := ⟨_, rfl⟩
  have L i k : Nat.log 2 (2 ^ i + k % 2 ^ i) = i :=
    Nat.log_eq_of_pow_le_of_lt_pow (by simp) (by have := Nat.mod_lt k i.two_pow_pos; omega)
  obtain ⟨⟨i, k⟩, -, ⟨j, l⟩, -, n, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (m + 1) ×ˢ range (4 ^ m)) (t := range (m * 4 ^ m))
    (f := fun (i, k) => ∑ u ∈ Icc (N + k / 2 ^ i) (N + k / 2 ^ i + (2 ^ i + k % 2 ^ i)), A u)
    (by simp) (fun ⟨i, k⟩ h => by
      simp at h ⊢
      have := Nat.mod_lt k i.two_pow_pos
      refine (sum_le_card_nsmul _ _ ((c + 1) * (N + k / 2 ^ i + 2 * 2 ^ i)) fun u hu => ?_).trans_lt ?_
      · simp at hu
        exact (hA u (le_of_add_le_left hu.1)).trans (Nat.mul_le_mul_left _ (by omega))
      · have p := Nat.pow_le_pow_right two_pos h.1
        have := Nat.div_mul_le_self k (2 ^ i)
        have := m.lt_two_pow_self
        have a := Nat.mul_le_mul p (by omega : N ≤ 2 ^ m)
        have b := Nat.mul_le_mul p p
        rw [(by simp [← mul_pow] : 4 ^ m = 2 ^ m * 2 ^ m)] at *
        calc _ ≤ 2 * 2 ^ i * ((c + 1) * (N + k / 2 ^ i + 2 * 2 ^ i)) :=
              Nat.mul_le_mul_right _ (by simp; omega)
          _ = (c + 1) * (2 * (2 ^ i * N) + 2 * (k / 2 ^ i * 2 ^ i) + 4 * (2 ^ i * 2 ^ i)) := by ring
          _ ≤ (c + 1) * (8 * (2 ^ m * 2 ^ m)) := by gcongr; omega
          _ < _ := by nlinarith)
  have e := D (by simp [Set.ordConnected_Icc]) (by simp [Set.ordConnected_Icc]) e
  simp [← coe_inj, Set.Icc_eq_Icc_iff] at e
  grind [L i k, L j l, Nat.div_add_mod k (2 ^ i), Nat.div_add_mod l (2 ^ j)]
