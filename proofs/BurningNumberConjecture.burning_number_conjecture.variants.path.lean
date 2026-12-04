import FormalConjectures.Paper.BurningNumberConjecture

/-! Same argument as the incumbent (jacklarmer’s proof), restructured: square-block covering with centres min(r*r+r, n-1) for the upper bound, and the interval count (sum of 2r+1 = m^2) for the lower bound. Reused from the incumbent: the walk-induction distance lower bound, the step-towards-b induction for the upper distance bound, the ceiling/sqrt characterisation hc, the Fin.rev indexing of intervals, and the odd-sum lemma. Changes: the lower distance bound is stated for an arbitrary walk (applied to a shortest one from the reachability witness), Nat.sqrt_le / Nat.sqrt_le_add replace nlinarith, the minimal burning sequence is taken straight from Nat.sInf_mem, simp closes the rev bookkeeping, and omega handles Fin equalities directly. -/

open SimpleGraph BurningNumberConjecture Finset

theorem OMA.solution : type_of% @BurningNumberConjecture.burning_number_conjecture.variants.path := by
  intro n hn
  let P := pathGraph n
  have hdl {a b : Fin n} (p : P.Walk a b) : a.1 ≤ b + p.length ∧ b.1 ≤ a + p.length := by
    induction p with | nil => simp | cons h _ ih => have := pathGraph_adj.1 h; simp; omega
  have upper (r : ℕ) (a b : Fin n) (h : a.1 ≤ b + r ∧ b.1 ≤ a + r) : P.dist a b ≤ r := by
    induction r generalizing b with
    | zero => simp [show a = b by omega]
    | succ r ih =>
      if e : a = b then simp [e] else
      let c : Fin n := ⟨if b < a then b + 1 else b - 1, by split <;> omega⟩
      have := ih c (by dsimp [c]; split <;> omega)
      have := (show P.Adj c b from pathGraph_adj.2 (by dsimp [c]; split <;> omega)).diff_dist_adj (u := a)
      omega
  let k := ⌈Real.sqrt n⌉₊
  have hc (t : ℕ) : k ≤ t ↔ n ≤ t ^ 2 := by
    rw [Nat.ceil_le, Real.sqrt_le_left t.cast_nonneg]; norm_cast
  have hcov : k ∈ {j | ∃ x : Fin j → Fin n, IsBurningSequence P x} := by
    let c (i : Fin k) : Fin n := ⟨min (i.rev * i.rev + i.rev) (n - 1), by omega⟩
    use c; intro v
    let r : Fin k := ⟨v.1.sqrt, Nat.sqrt_lt'.2 (v.2.trans_le ((hc k).1 le_rfl))⟩
    use r.rev, pathGraph_preconnected n _ _
    have := Nat.sqrt_le v.1
    have := Nat.sqrt_le_add v.1
    have := upper r (c r.rev) v (by simp [c, r]; omega)
    simp; omega
  refine le_antisymm (Nat.sInf_le hcov) ((hc _).2 ?_)
  obtain ⟨x, hx⟩ := Nat.sInf_mem ⟨k, hcov⟩
  let I (r : Fin _) := Icc ((x r.rev).1 - r.1) ((x r.rev).1 + r.1)
  have hsub : range n ⊆ univ.biUnion I := fun v hv => by
    obtain ⟨i, h, hi⟩ := hx ⟨v, mem_range.1 hv⟩
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
    have := hdl p
    simp [I]; use i.rev; simp at *; omega
  have hsum (t : ℕ) : ∑ j : Fin t, (2 * j.1 + 1) = t ^ 2 := by
    induction t <;> simp_all [Fin.sum_univ_castSucc]; ring
  exact (card_range n ▸ card_le_card hsub).trans <| card_biUnion_le.trans <|
    (sum_le_sum fun r _ => by simp [I]; omega).trans (hsum _).le
