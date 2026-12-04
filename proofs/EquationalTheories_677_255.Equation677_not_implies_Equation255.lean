import FormalConjectures.Other.EquationalTheories_677_255

/-! Countermodel on binary terms `T`, as in the incumbent proof: `x ◇ node l r = l` when `x` is
smaller than `node l r` and `r = (x ◇ l) ◇ x`, otherwise `x ◇ y = node x y`. Reused from the
incumbent: the term type, this conditional-cancellation operation, its two-case lemma (here in
the weaker form `P`), the size-based case analysis behind 677, and the computation showing that
255 fails at `a`. Changes: the subterm relation is replaced by a size comparison (so no helper
lemmas or termination proof are needed), and all case reasoning is done by one `grind` call
that also unfolds `op`. -/

inductive T | a | node : T → T → T deriving DecidableEq
open T

noncomputable def op : T → T → T
  | x, a => node x a
  | x, node l r => if ∃ _ : sizeOf x < sizeOf (node l r), r = op (op x l) x then l else node x (node l r)
termination_by _ y => y

lemma P (x y : T) : op x y = node x y ∨ ∃ r, y = node (op x y) r := by
  cases y <;> grind [op]

theorem OMA.solution : type_of% @EquationalTheories_677_255.Equation677_not_implies_Equation255 :=
  ⟨T, ⟨op⟩, fun x y => by grind [P, op], fun h => by simpa [op] using h .a⟩
