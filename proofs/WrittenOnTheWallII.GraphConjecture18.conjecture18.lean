import FormalConjectures.WrittenOnTheWallII.GraphConjecture18

/-! Formalization of Benny John's bound, shortened from the incumbent by @Deldor14.
Let `s` be a maximum independent set. `K`: an independent `k`-set outside `s`, together with `s`, induces a
bipartite graph, so `indepNum + k` is at most the bipartite number `indepNum + r`. `H`: if `a` has maximum
degree and `a` is in `s` or `b` is not, then `d = dist a b` satisfies `d <= r^2`. For `d >= 2` start with two
nonadjacent vertices outside `s` (either `a, b`, or two neighbours of `a`) and add, along a geodesic, one
vertex outside `s` from each of the consecutive pairs of layers spaced three apart. This gives `(d+4)/3`
vertices at once, so no further split on small distances is needed.
Reused from @Deldor14's incumbent: the two-colouring of the union of two independent sets and the `sSup` bound;
the distances along a geodesic by `length_eq_dist_of_subwalk`; the pairs of consecutive positions three layers
apart and the separation by `diff_dist_adj`; the two nonadjacent neighbours of a maximum-degree vertex (closed
neighbourhood strictly contained in that of the first geodesic vertex); the case split on which endpoint is in
`s`; and the ceiling of the square root step. New: one uniform selection of `(d+4)/3` vertices covering the
short and long cases together, and bounding every pair by `r^2`, so no maximizing pair is extracted. -/

open SimpleGraph in
theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture18.conjecture18 := by
  intro V _ _ _ G _ hc
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have I u (hu : u ∈ s) v (h : G.Adj u v) : v ∉ s := fun hv => hs.1 hu hv h.ne h
  have K k (f : ℕ → V) (h : ∀ i < k, f i ∉ s ∧ ∀ j < k, f i = f j ∨ G.Adj (f i) (f j) → i = j) :
      G.indepNum + k ≤ G.largestInducedBipartiteSubgraphSize := by
    refine le_csSup ⟨Fintype.card V, fun _ ⟨z, _, hz⟩ => hz ▸ z.card_le_univ⟩
      ⟨s ∪ (Finset.range k).image f, (induce_isBipartite_iff_exists_coloring G _).2
        ⟨fun v => if v ∈ s then 0 else 1, ?_⟩, ?_⟩
    · grind [SimpleGraph.irrefl]
    · rw [Finset.card_union_of_disjoint, hs.2, Finset.card_image_of_injOn, Finset.card_range]
      · grind [Set.InjOn]
      · grind [Finset.disjoint_left]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (K 0 (fun _ => hc.nonempty.some) (by simp))
  have H a b (ha : G.degree a = G.maxDegree) (h : a ∈ s ∨ b ∉ s) : G.dist a b ≤ r ^ 2 := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
    have A i (h : i < G.dist a b) := p.adj_getVert_succ (i := i) (by omega)
    have P i (h : i ≤ G.dist a b) : G.dist a (p.getVert i) = i := by
      grind [length_eq_dist_of_subwalk hp (p.isSubwalk_take i), Walk.take_length]
    have N u v (h : u = v ∨ G.Adj u v) : G.dist a u ≤ G.dist a v + 1 := by
      grind [Adj.diff_dist_adj]
    by_cases hd : G.dist a b ≤ 1
    · have := K (G.dist a b) (fun _ => if a ∈ s then b else a) (by grind [dist_eq_one_iff_adj])
      grind [Nat.le_self_pow two_ne_zero r]
    obtain ⟨x, y, e, h⟩ : ∃ x y e, x ∉ s ∧ y ∉ s ∧ x ≠ y ∧ ¬ G.Adj x y ∧ G.dist a x ≤ e ∧
        (e = 0 ∧ G.dist a y = G.dist a b ∨ e = 1 ∧ G.dist a y = 1) := by
      by_cases a ∈ s
      · by_contra h
        have Q u v (hu : G.Adj a u) (hv : G.Adj a v) : u = v ∨ G.Adj u v := by
          by_contra
          exact h ⟨u, v, 1, by grind [dist_eq_one_iff_adj]⟩
        have hx : G.Adj a (p.getVert 1) := by simpa using A 0 (by omega)
        have := Finset.card_le_card (show insert a (insert (p.getVert 2) (G.neighborFinset a)) ⊆
          insert (p.getVert 1) (G.neighborFinset (p.getVert 1)) by
            intro w; grind [mem_neighborFinset, adj_comm, A 1])
        grind [card_neighborFinset_eq_degree, G.degree_le_maxDegree (p.getVert 1), mem_neighborFinset,
          P 2, SimpleGraph.irrefl, dist_eq_one_iff_adj]
      · exact ⟨a, b, 0, by grind [dist_eq_one_iff_adj]⟩
    let F i := if i = 0 then x else if i = 1 then y else
      if p.getVert (3*i-4+e) ∈ s then p.getVert (3*i-4+e+1) else p.getVert (3*i-4+e)
    have L i (h : i < (G.dist a b + 4) / 3) : F i ∉ s ∧
        (2 ≤ i → 3*i-4+e ≤ G.dist a (F i) ∧ G.dist a (F i) ≤ 3*i-3+e) := by
      have := A (3*i-4+e)
      grind
    have := K _ F fun i hi => ⟨(L i hi).1, fun j hj h => by
      grind [L i hi, L j hj, N _ _ h, N _ _ (h.imp .symm .symm), adj_comm]⟩
    nlinarith [show G.dist a b + 2 ≤ 3 * r by omega, show 2 ≤ r by omega]
  have : ⌈√(G.distMaxSet {v | G.degree v = G.maxDegree} : ℝ)⌉ ≤ (r : ℤ) := by
    refine Int.ceil_le.2 (Real.sqrt_le_iff.2 ⟨by simp, ?_⟩)
    norm_cast
    refine Finset.sup_le fun ⟨a, b⟩ h => ?_
    simp at h
    grind [SimpleGraph.dist_comm]
  rw [b, hr]
  norm_cast
  omega
