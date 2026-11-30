import FormalConjectures.ErdosProblems.«1182»

/-! F(n) ≥ n - 1: a connected graph on n vertices with at most n - 1 edges is a tree, and every tree T
is 3-good by Chvátal's theorem R(K₃, T) = 2n - 1, proved inline.

Reused from the previous accepted proof: the overall plan (le_F, connected with at most n - 1 edges
implies tree by the edge count, IsLeast.csInf_eq, Chvátal's theorem); the binomial estimate by
choose_succ_succ'; the split of the upper bound according to whether some vertex has C-degree at
least n, with its C-neighbourhood then being a clique of Cᶜ; greedy embedding leaf by leaf with a
fresh non-neighbour found by counting; and the whole lower bound (Fin N ↪ Fin 2 × Fin (n - 1), the
complete bipartite graph between the two blocks, constancy of the block along walks).

New here: the greedy embedding is for forests on the fixed vertex set Fin n, by induction on the graph
under deletion of one leaf edge (u, p.snd), instead of on trees over varying vertex types. A
leaf u is an end of a longest path p. The embedding of the smaller forest is corrected with
Function.update at u, which is isolated there, so no induced subgraphs, no connectedness of the
remainder and no separate embedding lemma are needed. The clique case injects Fin n directly into
the neighbour set. -/

open SimpleGraph Walk Finset

theorem OMA.solution : type_of% @Erdos1182.erdos_1182.variants.F_ge_pred := by
  classical
  intro n hn
  refine Erdos1182.le_F (by cases n <;> simp [Nat.choose_succ_succ']) fun T hT hE =>
    IsLeast.csInf_eq ⟨fun C => or_iff_not_imp_left.2 fun h => ?_, fun N hN => ?_⟩
  · have hi := (isTree_iff_connected_and_card.2 ⟨hT, by
      grind [hT.card_vert_le_card_edgeSet_add_one, Nat.card_fin, Nat.card_coe_set_eq]⟩).2
    by_cases! hv : ∃ v, n ≤ C.degree v
    · obtain ⟨v, hv⟩ := hv
      have ⟨f⟩ : Nonempty (Fin n ↪ C.neighborSet v) :=
        Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, card_neighborSet_eq_degree])
      have i := Subtype.val_injective.comp f.injective
      exact ⟨⟨⟨_, fun {a b} k => C.isClique_compl.2 (isIndepSet_neighborSet_of_triangleFree C
        (not_imp_comm.1 (not_cliqueFree_iff_top_isContained 3).1 h) v) (f a).2 (f b).2 (i.ne k.ne)⟩, i⟩⟩
    clear hT hE
    induction T using WellFoundedLT.induction with | ind T ih
    by_cases e : T = ⊥
    · exact ⟨⟨⟨Fin.castLE (by omega), by simp [e]⟩, Fin.castLE_injective (by omega)⟩⟩
    have ⟨a, b, k⟩ := ne_bot_iff_exists_adj.1 e
    have ⟨u, v, p, hp, hm⟩ := exists_isPath_forall_isPath_length_le_length T (N := ⟨a⟩)
    have hk := p.adj_snd (not_nil_iff_lt_length.2 (hm _ _ _ (Path.singleton k).2))
    have hu w (k : T.Adj u w) : w = p.snd := hi.eq_snd_of_adj_start hp k (by_contra fun s =>
      (hm _ _ _ (hp.cons s (h := k.symm))).not_gt (by simp))
    have ⟨f⟩ := ih _ ⟨deleteEdges_le {s(u, p.snd)}, fun h => by simpa using h _ _ hk⟩ (hi.anti (deleteEdges_le _))
    have ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card (t := univ)
      (((card_union_le ((univ.erase u).image f) _).trans_lt
        (add_lt_add_of_le_of_lt card_image_le (hv (f p.snd)))).trans_eq (by simp; omega))
    have hf x y := f.toHom.map_adj (v := x) (w := y)
    have i x y := f.injective (a₁ := x) (a₂ := y)
    refine ⟨⟨⟨Function.update f u w, fun {x y} k => ?_⟩, fun x y k => ?_⟩⟩ <;>
      simp [Function.update_apply] at * <;>
      grind [T.adj_comm, C.adj_comm, T.irrefl]
  · by_contra! l
    have e := (Fin.castLEEmb (by omega : N ≤ 2 * (n - 1))).trans finProdFinEquiv.symm.toEmbedding
    rcases hN ((⊤ : SimpleGraph (Fin 2)).comap fun v => (e v).1) with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · have := Fin.le_of_injective (fun i => (e (f i)).1)
        fun i j h => by_contra fun k => f.toHom.map_adj k h
      omega
    · have k i j : (e (f i)).1 = (e (f j)).1 := (hT.1 i j).elim fun w => by
        induction w with
        | nil => rfl
        | cons h _ ih => exact (not_ne_iff.1 (f.toHom.map_adj h).2).trans ih
      have := Fin.le_of_injective (fun i => (e (f i)).2)
        fun i j h => f.injective (e.injective (Prod.ext (k i j) h))
      omega
