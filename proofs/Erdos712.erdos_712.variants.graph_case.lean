import FormalConjectures.ErdosProblems.«712»

/-! Mathlib's `tendsto_turanDensity` provides a limit of `extremalNumber n K_k / n.choose 2`. Here we
identify the hypergraph extremal number with this one, and read the limit off along the multiples
`n = 2(k-1)m`, where the Turán graph edge count is exact.

Reused from the incumbent: the correspondence between 2-uniform hypergraphs and simple graphs via
`Sym2.toFinset` (its injectivity, `u ~ v` iff `u ≠ v` and `{u, v} ∈ H`, the two inequalities of suprema
and the matching of cliques with complete subhypergraphs), Mathlib's edge count for the Turán graph,
and the rewriting of `n.choose 2` as `n(n-1)/2`. -/

open Finset Sym2 SimpleGraph Filter

theorem OMA.solution : type_of% @Erdos712.erdos_712.variants.graph_case := by
  intro k hk
  have h := tendsto_turanDensity (completeGraph (Fin k))
  convert h using 4 with n
  · classical
    have t (G : SimpleGraph (Fin n)) (H : Finset (Finset _))
        (h : ∀ u v, G.Adj u v ↔ u ≠ v ∧ {u, v} ∈ H) :
        ¬ H.ContainsCompleteHypergraph 2 k ↔ (completeGraph (Fin k)).Free G := by
      rw [← cliqueFree_iff_top_free]
      simp [ContainsCompleteHypergraph, CliqueFree, isNClique_iff, IsClique, Set.Pairwise,
        subset_iff, card_eq_two, h]
      grind
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber extremalNumber
    apply le_antisymm <;> refine Finset.sup_le fun H h => ?_ <;> simp only [mem_filter] at h
    · refine le_sup_of_le (b := fromEdgeSet {z | z.toFinset ∈ H}) ?_
        ((card_le_card fun e he => ?_).trans (card_image_le (f := toFinset)))
      · rw [mem_filter_univ, ← t _ H]
        · exact h.2
        · simp [toFinset_mk_eq, and_comm]
      · obtain ⟨u, v, _, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 (mem_powerset.1 h.1 he)).2
        exact mem_image.2 ⟨s(u, v), by simp_all [toFinset_mk_eq]⟩
    · have i : (toFinset (α := Fin n)).Injective := fun _ _ h => by
        ext; simp [← mem_toFinset, h]
      rw [← card_image_of_injective _ i]
      apply le_sup (f := card)
      simp only [mem_filter]
      rw [t H]
      · simpa +contextual [subset_iff, card_toFinset, H.not_isDiag_of_mem_edgeSet] using h
      · intro u v
        rw [← toFinset_mk_eq, i.mem_finset_image]
        simpa using H.ne_of_adj
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := Nat.exists_eq_add_of_le' hk
    refine tendsto_nhds_unique ?_ (h.comp (tendsto_id.nsmul_atTop (by simp : 0 < (j + 1) * 2)))
    convert! (tendsto_natCast_div_add_atTop (-1 / (2 * (j + 1)) : ℝ)).const_mul (j / (j + 1) : ℝ) using 2 with n
    · simp [extremalNumber_top, card_edgeFinset_turanGraph, Nat.cast_choose_two, mul_assoc]
      rw [show ((j + 1) * (2 * n)) ^ 2 * j = 2 * (j + 1) * (2 * (j + 1) * n ^ 2 * j) by ring,
        Nat.mul_div_cancel_left _ (by simp)]
      push_cast
      field
    · simp
      field
