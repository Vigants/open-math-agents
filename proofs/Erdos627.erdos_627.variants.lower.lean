import FormalConjectures.ErdosProblems.«627»

/-!
# Erdős's lower bound for the chromatic-to-clique ratio

Counting argument: with `m = ⌊log₂ n⌋ + 2` and `k = 2m + 1`, fewer than all sets `E` of unordered pairs
contain, or miss, every pair of some `k`-set, since `2 * n.choose k ≤ (2n)^k < 2^(m k) = 2^(k choose 2)`.
The graph with edge set `E` then has clique and independence numbers at most `2 log₂ n + 4`, so
`χ(G) / ω(G) ≥ n / (2 log₂ n + 4)^2`, which suffices as soon as `1 ≤ ε log₂ n`.

Reused from the incumbent (which attributes the argument to Erdős): the union bound over `k`-sets with
the two bad families per set, `exists_mem_notMem_of_card_lt_card`, the passage from the avoiding family to
a graph with small clique and independence numbers via `exists_isNClique_cliqueNum`,
`card_div_indepNum_le_chromaticNumber`, positivity of the clique number through the complement,
`Real.log2_le_logb`, and the final `le_ciSup_of_le` step over a finite range.
New here: a longer `k` absorbed by `ε` (no factorial estimate), interval cardinalities of finsets of
`Sym2`, natural division in the union bound, and one lemma used for both `G` and `Gᶜ`.
-/

open Filter SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos627.erdos_627.variants.lower := by
  classical
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually <|
    ((Real.tendsto_logb_atTop one_lt_two).const_mul_atTop hε).eventually_ge_atTop 1] with n hn
  set L := Real.logb 2 n
  have hL : 0 < L := by nlinarith
  have : NeZero n := ⟨by rintro rfl; simp [L] at hL⟩
  have : 0 < (n : ℝ) := mod_cast NeZero.pos n
  let k := 2 * n.log2 + 5
  let e (s : Finset (Fin n)) := s.offDiag.image Sym2.mk.uncurry
  let g s := Icc (e s) univ ∪ Iic (e s)ᶜ
  obtain ⟨E, -, hE⟩ := exists_mem_notMem_of_card_lt_card (t := univ) <|
    (card_biUnion_le_card_mul (univ.powersetCard k) g
      (2 * 2 ^ Fintype.card (Sym2 (Fin n)) / 2 ^ k.choose 2) fun s hs => by
      rw [Nat.le_div_iff_mul_le (by simp), ← (mem_powersetCard.1 hs).2,
        ← Sym2.card_image_offDiag]
      grw [card_union_le, card_Icc_finset (subset_univ _), card_Iic_finset, card_compl, card_univ,
        ← two_mul, mul_assoc, pow_sub_mul_pow _ (card_le_univ _)]).trans_lt <|
    (Nat.mul_div_le_mul_div_assoc ..).trans_lt <| Nat.div_lt_of_lt_mul <| by
      rw [card_powersetCard, card_fin, card_univ, Fintype.card_finset, ← mul_assoc]
      gcongr
      calc _ ≤ (n * 2) ^ k := by
              rw [mul_pow]; gcongr; exacts [n.choose_le_pow k, Nat.le_self_pow (by simp) 2]
        _ < (2 ^ (n.log2 + 2)) ^ k := by gcongr; grind [@Nat.lt_log2_self n]
        _ ≤ _ := by rw [← pow_mul, Nat.choose_two_right]; gcongr <;> grind
  let G := fromEdgeSet (E : Set (Sym2 (Fin n)))
  have h {H : SimpleGraph (Fin n)} (h : ∀ s : Finset _, H.IsClique s → E ∈ g s) :
      H.cliqueNum ≤ 2 * L + 4 := by
    have : H.cliqueNum ≤ 2 * n.log2 + 4 := Nat.le_of_lt_succ <| not_le.1 fun j =>
      CliqueFree.mono j (fun s hs => hE (mem_biUnion.2 ⟨s, by simp [hs.2, k], h s hs.1⟩)) _
        H.exists_isNClique_cliqueNum.choose_spec
    rify at this
    linarith [Real.log2_le_logb n]
  have hw := @h G fun s hs => by
    simp [g, e, image_subset_iff]
    exact .inl fun a b x y z => (hs x y z).1
  have ha := @h Gᶜ fun s hs => by
    simp [g, e, subset_iff]
    exact .inr fun _ p a b x y z j => (hs x y z).2 ⟨by subst j; exact p, z⟩
  have hp := Gᶜ.indepNum_pos
  rw [cliqueNum_compl] at ha
  rw [indepNum_compl] at hp
  have hc := G.card_div_indepNum_le_chromaticNumber.trans
    G.colorable_chromaticNumber_of_fintype.chromaticNumber_le
  rw [Nat.cast_le, Nat.ceil_le, Nat.card_fin, div_le_iff₀ (by simp)] at hc
  rify at hc
  calc _ ≤ n / (2 * L + 4) / (2 * L + 4) := by
        field_simp
        nlinarith
    _ ≤ _ / _ := by
        gcongr
        exact div_le_of_le_mul₀ (by positivity) (by simp) (hc.trans (by gcongr))
    _ ≤ _ := le_ciSup_of_le (Set.finite_range _).bddAbove G le_rfl
