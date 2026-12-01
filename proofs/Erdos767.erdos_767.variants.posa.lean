import FormalConjectures.ErdosProblems.«767»

/-!
Upper bound: induction on `n` through `G.comap v.succAbove`, where `v` starts a longest path; a vertex
of degree at least three there would give a chorded cycle. The base `n = 4` sums the adjacency matrix,
since a 4-cycle with a chord is excluded. `T` transports chorded cycles along graph embeddings.
Lower bound: the complete bipartite graph on `Fin 2 ⊕ Fin (n - 2)`, moved to `Fin n` by `overFinIso`.

Reused from the incumbent proof: closing a path from `u` to a neighbour `x` into a cycle with chord `u y`
(its lemma `L`, with the `cons_isCycle_iff` construction); the longest-path argument for a vertex of
degree at most two, including extension of the path by an outside neighbour and cutting it with
`takeUntil`; the excluded chorded 4-cycle on four vertices; the extremal graph `K_{2,n-2}` and the
argument that a degree-two vertex on a cycle has both its edges on it, via
`ncard_neighborSet_toSubgraph_eq_two`; and the assembly with `IsGreatest.csSup_eq`.
New here: the induction on `Fin n` in place of vertex subsets, the transport lemma, the base case by the
degree sum, and Mathlib's longest path and bipartite edge count.
-/

open SimpleGraph Walk Erdos767 Finset

theorem OMA.solution : type_of% @Erdos767.erdos_767.variants.posa := fun n hn => by
  classical
  have T {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
      HasCycleWithIncidentChords G 1 → HasCycleWithIncidentChords H 1 := fun ⟨_, c, hc, _, hg, h⟩ =>
    ⟨_, c.map f.toHom, hc.map f.injective, _, f.injective.comp hg, fun i => have ⟨a, b, _, d⟩ := h i
      ⟨f.toHom.map_adj a, fun x => b ((List.mem_map_of_injective (Sym2.map.injective f.injective)).1 (edges_map f.toHom c ▸ x)),
        start_mem_support _, support_map f.toHom c ▸ List.mem_map_of_mem d⟩⟩
  have L {m} {G : SimpleGraph (Fin m)} (hG : ¬HasCycleWithIncidentChords G 1) {u w x y} (p : G.Walk u w)
      (hp : p.IsPath) (h : G.Adj u x) (k : G.Adj u y) (hx : x ∈ p.support) (hy : y ∈ p.support) :
      y = x ∨ y = p.snd ∨ x = p.snd := by
    wlog i : y ∈ (p.takeUntil x hx).support generalizing x y
    · grind [takeUntil_eq_take, support_copy, support_take, List.mem_take_iff_idxOf_lt]
    rw [← snd_takeUntil h.ne' p hx]
    by_contra! r
    have q := hp.takeUntil hx
    exact hG ⟨u, .cons h (p.takeUntil x hx).reverse, (cons_isCycle_iff _ _).2 ⟨q.reverse, by simpa using r.2.2 ∘ q.eq_snd_of_mem_edges⟩,
      fun _ => y, Function.injective_of_subsingleton _, fun _ => ⟨k, by simpa [r, h.ne] using r.2.1 ∘ q.eq_snd_of_mem_edges, by simp, by simp [i]⟩⟩
  have h (G : SimpleGraph (Fin n)) (hG : ¬HasCycleWithIncidentChords G 1) : #G.edgeFinset ≤ 2 * n - 4 := by
    induction n, hn using Nat.le_induction with
    | base =>
      have C a b c d (h : G.Adj a b) (i : G.Adj b c) (j : G.Adj c d) (k : G.Adj a d) (l : G.Adj a c) : b = d := by
        by_contra e
        simpa [j.ne, i.ne', Ne.symm e] using L hG (.cons h (.cons i (.cons j .nil))) (by simp [*, G.ne_of_adj]) k l (by simp) (by simp)
      have := G.two_mul_card_edgeFinset
      simp only [card_filter, Fintype.sum_prod_type, Fin.sum_univ_four] at this
      grind (splits := 20) [G.adj_comm, G.irrefl]
    | succ m _ ih =>
      obtain ⟨v, w, p, hp, hm⟩ := exists_isPath_forall_isPath_length_le_length G
      have : G.degree v ≤ 2 := le_of_not_gt fun d => by
        have N y (h : G.Adj v y) : y ∈ p.support := by_contra fun hn => by
          simpa using hm _ _ (.cons h.symm p) (hp.cons hn)
        have := two_lt_card.1 d
        simp at this
        grind
      have := (Iso.card_edgeFinset_eq (G' := G.induce {v}ᶜ) (.comap (finSuccAboveEquiv v) _)).ge.trans
        (ih _ (hG ∘ T (.comap v.succAboveEmb G)))
      rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet] at this
      omega
  have f := (completeBipartiteGraph (Fin 2) (Fin (n - 2))).overFinIso (n := n) (by simp; omega)
  refine IsGreatest.csSup_eq ⟨⟨_, fun x => ?_, f.card_edgeFinset_eq.symm.trans ?_⟩, fun m ⟨G, hG, e⟩ => e ▸ h G hG⟩
  · obtain ⟨v, c, hc, f, -, hf⟩ := T f.symm.toEmbedding x
    have key a b (hs : .inr b ∈ c.support) : s(.inr b, .inl a) ∈ c.edges :=
      adj_toSubgraph_iff_mem_edges.1 ((Set.eq_of_subset_of_ncard_le (s := c.toSubgraph.neighborSet (.inr b))
        (t := .range .inl) (fun x hx => by
          cases x <;> simpa using c.toSubgraph.adj_sub hx) (by
        simp [hc.ncard_neighborSet_toSubgraph_eq_two hs, Set.ncard_range_of_injective Sum.inl_injective])).ge ⟨a, rfl⟩)
    have := hf 0
    generalize f 0 = w at this
    cases v <;> cases w <;> grind [completeBipartiteGraph_adj, Sym2.eq_swap, isChord_sym2Mk]
  · apply ENat.natCast_inj.1
    simp [← Set.encard_coe_eq_coe_finsetCard, encard_edgeSet_completeBipartiteGraph]
    norm_cast
    omega
