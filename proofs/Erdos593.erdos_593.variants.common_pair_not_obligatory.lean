import FormalConjectures.ErdosProblems.«593»

/-!
Credit: the target family of hypergraphs (the edges are the triangles of a complete graph on `X`, triangles meeting
in at most one vertex), the diagonal choice of a point `z` of a power set `X` of a type `H` of codes outside the range
of the `H`-indexed nodes, choosing each node to realise the colours prescribed by its code (possible because `z`
does), the passage from a countable colour class to `ℕ` through `csInf_mem`, and the reading of `not_cp`
(apply linearity to the images of {0,1,2} and {0,1,3}) are all reused from the incumbent proof.

Argument. Identify the pair {x, y} with `x + y` in the Boolean group `H → ZMod 2`; edges are the 3-sets with
sum zero, so linearity is immediate: φ 0 + φ 1 + φ 2 = 0 = φ 0 + φ 1 + φ 3 contradicts injectivity.
Instead of a recursion along ω₁ and a pigeonhole argument, `H` is the W-type whose nodes are a set of colours
together with one child for each colour. Given a colouring in ℕ and `z` outside the range of `F`, let the code `w`
have one child `n` with `n` the colour of `F n + z`, for each colour `n` that occurs. Then `x = F w` satisfies
colour (F n + x) = n for each such n; for `n` the colour of `x + z` the triangle F n, x, z is monochromatic.
-/

open Set Function

theorem OMA.solution : type_of% @Erdos593.erdos_593.variants.common_pair_not_obligatory := by
  classical
  let H := WType fun s : Set ℕ => s
  let G : UniformHypergraph (H → ZMod 2) 3 :=
    ⟨⟨univ, {E | E.encard = 3 ∧ ∑ᶠ x ∈ E, x = 0}, by simp⟩, rfl, fun _ h => h.1⟩
  intro h
  obtain ⟨φ, i, j⟩ := h _ G <| by
    by_contra! q
    obtain ⟨C, e, f, p⟩ := (csInf_mem ⟨_, _, rfl, id, G.isProperColoring_of_injective (by decide) injective_id⟩ : G.chromaticCardinal ∈ _)
    obtain ⟨g, o⟩ := Cardinal.mk_le_aleph0_iff.1 (e.trans_le q)
    let P (s : Set ℕ) (p : s → H → ZMod 2) x := ∀ n, p n ≠ x ∧ g (f (p n + x)) = n
    let F : H → H → ZMod 2 := WType.elim _ fun t => Classical.epsilon (P t.1 t.2)
    let z h := F h h + 1
    have r a : F a ≠ z := fun e => by simpa [z] using congrFun e a
    let k h := g (f (F h + z))
    let w : H := .mk _ (rangeSplitting k)
    have c := apply_rangeSplitting k
    have s : P _ (F ∘ rangeSplitting k) (F w) := Classical.epsilon_spec ⟨z, fun n => ⟨r _, c n⟩⟩
    obtain ⟨a, b⟩ := s ⟨_, w, rfl⟩
    have c := o (c ⟨_, w, rfl⟩)
    have b := o b
    have m := r w
    have l := r (rangeSplitting k ⟨_, w, rfl⟩)
    simp only [comp] at a b
    generalize F (rangeSplitting k ⟨_, w, rfl⟩) = d at *
    generalize F w = x at *
    obtain ⟨u, rfl | rfl | rfl, v, rfl | rfl | rfl, n⟩ := p {d + x, d + z, x + z} (by
      have t : d + z ≠ x + z := by simpa
      refine ⟨encard_eq_three.2 ⟨_, _, _, by simpa, by simpa [add_comm d], t, rfl⟩, ?_⟩
      rw [finsum_mem_insert _ (by simp_all [add_comm d]) (toFinite _), finsum_mem_pair t]
      ext
      simp
      grind) <;> simp [b, c] at n
  have t := (j ⟨_, ⟨{0, 1, 2}, by decide, rfl⟩, rfl⟩).2.trans (j ⟨_, ⟨{0, 1, 3}, by decide, rfl⟩, rfl⟩).2.symm
  simp only [finsum_mem_image i.injOn, finsum_mem_coe_finset] at t
  simp [i.eq_iff] at t
