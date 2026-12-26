import Mathlib

/-!
# How many ordered quadruples are needed to cover every ranking? Determine f(4) for Property O

Source: https://arxiv.org/abs/2612.16926
(R. P. Barbosa, The minimum number of edges in 3-digraphs with Property O, Section 1, Definition 1,
and Section 6: determine f(4); the notion is due to Duffus, Kay and Rödl)
Credit: @Vigants

The problem: let `V` be a finite set and `E` a collection of ordered quadruples `(a, b, c, d)` of
pairwise distinct elements of `V`, no two different quadruples having the same underlying
four-element set. `E` has Property O if for every strict total order `<` on `V` some
`(a, b, c, d) ∈ E` satisfies `a < b < c < d` (the entries need not be consecutive). `f(4)` is the
minimum of `|E|` over all such `V` and `E` with Property O. Determine `f(4)`.

Conventions:
- A finite vertex set is `Fin m`, for every `m : ℕ`. Every finite set `V` is in bijection with
  `Fin |V|`, and a bijection carries quadruples, underlying sets and strict total orders across, so
  the minimum over all finite `V` equals the minimum over all `Fin m`.
- An ordered quadruple of pairwise distinct elements is an injective map `e : Fin 4 ↪ Fin m`
  (`Function.Embedding`), the quadruple being `(e 0, e 1, e 2, e 3)`. `E` is a `Finset` of them;
  its underlying four-element set is `Set.range e`. The condition that different quadruples have
  different underlying sets is `IsOriented E`.
- Strict total orders on `Fin m` are modelled by rank bijections `σ : Equiv.Perm (Fin m)`: the order
  is `x < y ↔ σ x < σ y`. Every strict total order on a finite set of size `m` arises from exactly one
  such `σ` (the position of each element in the order), and each `σ` gives a strict total order.
  The quadruple `e` is consistent with the order `σ` (that is, `e 0 < e 1 < e 2 < e 3` in it) iff
  `fun i => σ (e i)` is strictly increasing on `Fin 4` (`StrictMono`). This is `PropertyO E`.
- `f4` is the infimum (in `ℕ`) of the sizes `E.card` of such families. The set is nonempty (the
  construction of Kronenberg, Kusch, Lamaison, Micek and Tran, arXiv:1703.09767, Theorem 1.3, has 60
  quadruples), so the infimum is the least element, i.e. the minimum `f(4)`.

Which part is stated: the source asks for the value of `f(4)` and gives no conjectured value; neither
arXiv:1703.09767 nor arXiv:2612.16926 conjectures one. Statement files here cannot carry an answer
placeholder, so, as for other "determine the value" statements with no conjectured answer (e.g.
`superpermutation-eight-symbol-minimum`), `main` records the known bounds `25 ≤ f(4) ≤ 60`
(arXiv:1703.09767, Theorem 1.3: `k! + 1 ≤ f(k) ≤ (⌊k/2⌋ + 1) k! - ⌊k/2⌋ (k-1)!` for `k ≥ 3`).
The exact value is the open question. For `k = 3` the upper bound, `10`, is exact
(arXiv:2612.16926, Theorem 2).
-/

namespace OMA.S_how_many_ordered_quadruples_are_needed_to_cover_every_rankin_p_0034

/-- No two different quadruples of `E` have the same underlying four-element set. -/
def IsOriented {m : ℕ} (E : Finset (Fin 4 ↪ Fin m)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, Set.range e₁ = Set.range e₂ → e₁ = e₂

/-- Property O: for every strict total order on `Fin m`, given by its rank bijection `σ`
(`x < y ↔ σ x < σ y`), some quadruple `(e 0, e 1, e 2, e 3)` of `E` is increasing in that order. -/
def PropertyO {m : ℕ} (E : Finset (Fin 4 ↪ Fin m)) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), ∃ e ∈ E, StrictMono (fun i => σ (e i))

/-- `f(4)`: the least number of quadruples in a family with distinct underlying sets and Property O,
over all finite vertex sets `Fin m`. -/
noncomputable def f4 : ℕ :=
  sInf {n : ℕ | ∃ (m : ℕ) (E : Finset (Fin 4 ↪ Fin m)), IsOriented E ∧ PropertyO E ∧ E.card = n}

theorem main : 25 ≤ f4 ∧ f4 ≤ 60 := by
  sorry

end OMA.S_how_many_ordered_quadruples_are_needed_to_cover_every_rankin_p_0034
