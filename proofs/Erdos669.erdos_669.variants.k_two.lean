import FormalConjectures.ErdosProblems.«669»

/-! Every line determined by `S` is the affine span of a two-element subset of `S`, which gives the upper
bound. For the lower bound take `n` points of the unit circle (infinite, because it is connected and has two
points): by `Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair` a line through two of them contains no
third one, so the span is injective on two-element subsets and each such line has exactly two points.

Reused from the previous proof of this theorem: lines as the image of `S.powersetCard 2` under the affine span,
the upper bound by `csSup_le'` and the cardinality of an image, the statement `P U ∩ S = U` for two-element
subsets `U`, the injectivity and exact count deduced from it, `le_csSup` with `lineCountsExactly_bddAbove`,
and `erdos_669.variants.exactly_le_atLeast` to close the chain of inequalities. New: the circle with its
second-intersection lemma in place of an explicit parabola, the determined lines written as
`linesWithAtLeastPointsFor 0`, and a direct injection bound in place of a set equality. -/

open Erdos669 EuclideanGeometry Finset

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.k_two := by
  intro n
  let P (U : Finset ℝ²) := affineSpan ℝ (U : Set ℝ²)
  have a (S : Finset ℝ²) : linesWithAtLeastPointsFor 0 S = P '' S.powersetCard 2 := by
    ext
    simp [P, linesWithAtLeastPointsFor, card_eq_two, insert_subset_iff]
    grind
  have b : maxLinesAtLeast 2 n ≤ n.choose 2 := csSup_le' (by
    rintro _ ⟨S, rfl, rfl⟩
    rw [← card_powersetCard, ← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard fun _ h ↦ (a S).subset ⟨h.1, zero_le⟩).trans Set.ncard_image_le)
  obtain ⟨S, h, rfl⟩ := ((isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) (0 : ℝ²) 1).infinite_of_nontrivial
    ⟨.single 0 1, by simp, .single 1 1, by simp, fun h ↦ by simpa using congr($h 0)⟩).exists_subset_card_eq n
  have i U (j : U ∈ S.powersetCard 2) : (P U ∩ S : Set ℝ²) = U := by
    simp only [mem_powersetCard, card_eq_two] at j
    obtain ⟨u, p, q, m, rfl⟩ := j
    have k {z} (v : z ∈ line[ℝ, p, q]) := (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair (s := ⟨0, 1⟩) (h (u (by simp))) v).2
    exact Set.Subset.antisymm (fun z ⟨v, w⟩ ↦ by
      grind [k (right_mem_affineSpan_pair ℝ p q) (h (u (by simp))), k (by simpa [P] using v) (h w)])
      (Set.subset_inter (subset_affineSpan ℝ _) u)
  have : S.card.choose 2 ≤ maxLinesExactly 2 S.card := le_csSup_of_le (lineCountsExactly_bddAbove 2 _) ⟨S, rfl, rfl⟩ (by
    rw [← card_powersetCard, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn P
      (fun U j ↦ ⟨((a S).superset ⟨U, j, rfl⟩).1, by rw [i U j]; simp_all⟩)
      (fun U j V k h ↦ by rw [← coe_inj, ← i U j, ← i V k, h])
      ((Set.toFinite _).subset fun _ h ↦ (a S).subset ⟨h.1, zero_le⟩))
  grind [erdos_669.variants.exactly_le_atLeast 2 S.card]
