import FormalConjectures.ErdosProblems.«500»

/-! Average over all colourings `f : Fin n → Fin 3`. Let the edges of the 3-graph of `f` be the triples whose
sum of weights `2 ^ f i` has cube 0 or 1 mod 7. (With weights 1, 2, 4 these are exactly the rainbow triples
and the triples with colours `c, c, c + 1`.) A finite check over the colourings of four points shows that
each such 3-graph is tetrahedron-free. A triple is an edge for 15 of its 27 colour patterns (shift invariance
of the sum over all `f`), so some colouring has at least `5/9 * n.choose 3` edges, for every `n`.

Reused from the previous proof (which names no author): Turán's three-class construction (it is also in
the problem statement), the idea of reading off the edges by class from a colouring into `Fin 3`,
removing one vertex of a 4-set to contradict a tetrahedron, and bounding the extremal number below with
`le_sup (f := card)` through `mem_filter`, `mem_powerset` and `filter_subset`.
The fixed residue colouring, the counting injection and the asymptotic estimates are not used. -/

open Finset

abbrev W {n} (f : Fin n → Fin 3) e := (∑ i ∈ e, 2 ^ (f i).1) ^ 3 % 7 < 2

theorem OMA.solution : type_of% @Erdos500.erdos_500.variants.lower_bound := by
  refine fun ε _ ↦ .of_forall fun n ↦ ?_
  have H := sum_comm.trans_le (sum_le_card_nsmul univ
    (fun f : Fin n → _ ↦ ∑ e ∈ powersetCard 3 univ, if W f e then 1 else 0)
    (Hypergraph.cliqueExtremalNumber n 3 4) fun f _ ↦ by
      rw [← card_filter]
      refine le_sup (f := card) ((@mem_filter _ _ (Classical.decPred _) _ _).2
        ⟨mem_powerset.2 (filter_subset _ _), fun ⟨S, hS, h⟩ ↦ ?_⟩)
      have ⟨j, hj⟩ := (by decide +kernel : ∀ q, ∃ j : Fin 4, ¬ W q {j}ᶜ) (f ∘ S.orderEmbOfFin hS)
      have := @h (map (S.orderEmbOfFin hS).toEmbedding {j}ᶜ)
      simp_all [card_compl, subset_iff]
      omega)
  have K := card_nsmul_le_sum (powersetCard 3 univ)
    (fun e : Finset (Fin n) ↦ #{f | W f e} * 27) (15 * 3 ^ n) fun e he ↦ by
    simp at he
    let g := e.orderEmbOfFin he
    let φ (q : Fin 3 → _) := if W q univ then 1 else 0
    have t p : ∑ f, φ (f ∘ g + p) = ∑ f, φ (f ∘ g) := by
      obtain ⟨q, rfl⟩ := g.injective.surjective_comp_right p
      exact Equiv.sum_comp (.addRight q) (φ <| · ∘ g)
    have c : ∑ p, ∑ f, φ (f ∘ g + p) = _ := sum_comm
    have u f : ∑ p, φ (f ∘ g + p) = 15 :=
      (Equiv.sum_comp (.addLeft _) φ).trans (by decide +kernel)
    rw [← map_orderEmbOfFin_univ e he]
    simp [t, u] at c
    simp [φ, g, -map_orderEmbOfFin_univ] at c ⊢
    linarith
  simp [← sum_mul] at H K
  rify at H K
  refine le_of_mul_le_mul_left (a := 3 ^ n) ?_ (by positivity)
  linarith [(by positivity : 0 ≤ 3 ^ n * (ε * n.choose 3))]
