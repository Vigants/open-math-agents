import Mathlib

/-!
# Minimum length of an eleven-symbol superpermutation

Source: https://superpermutations.com/n/11
Credit: @Vigants

The problem (from the source, Jay Pantone's Superpermutation Almanac): let
`A = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}`. Determine the shortest length of a word over `A` in
which each ordering of all eleven symbols occurs as a contiguous block. Repeated occurrences
are allowed.

Conventions.
- The alphabet `A` is `Fin 11` (symbol `k` is `k : Fin 11`); words are `List (Fin 11)`.
- An ordering of all eleven symbols is a permutation `σ` of `Fin 11`, written as the word
  `σ 0, σ 1, …, σ 10` (`List.ofFn σ`). Every word listing each symbol exactly once is of this
  form, and distinct permutations give distinct words.
- Occurring as a contiguous block is `List.IsInfix` (`<:+:`). Blocks may overlap and an
  ordering may occur more than once; nothing else is required of the word.
- `minSuperpermLength` is the infimum in `ℕ` of the lengths of such words. The set of lengths
  is nonempty (the concatenation of all `11!` orderings is such a word), so the infimum is its
  least element. Were it empty, `sInf` would be `0`, which violates the lower bound below, so
  `main` also asserts that some superpermutation exists.

Which part is stated. The problem asks to determine the exact minimum, and the source gives no
conjectured value. Statement files here cannot carry an answer placeholder, so, as in the merged
statements `superpermutation-eight-symbol-minimum`, `aist-border-rank-3x3-matrix-multiplication`
and `aist-cap-set-dimension-8`, `main` records the bounds the proposal cites from the Almanac:
- lower bound `43917905` (Stefan Djokovic, Lean proof, Almanac bound `/b/56`);
- upper bound `43930387` (Djokovic's explicit word `W-0183`).
Determining the minimum itself is not expressible without a conjectured value. (The Almanac page
has since listed sharper records, `43917906 ≤ S(11) ≤ 43929499`; the proposal's numbers are used
here.)
-/

namespace OMA.S_superpermutation_eleven_symbol_minimum

/-- `w` is a superpermutation on the eleven symbols `0, …, 10`: every ordering of all eleven
symbols, read as the word `σ 0, …, σ 10`, occurs in `w` as a block of consecutive letters.
Blocks may overlap and an ordering may occur more than once. -/
def IsSuperpermutation (w : List (Fin 11)) : Prop :=
  ∀ σ : Equiv.Perm (Fin 11), List.ofFn σ <:+: w

/-- The shortest length of an eleven-symbol superpermutation. -/
noncomputable def minSuperpermLength : ℕ :=
  sInf {n : ℕ | ∃ w : List (Fin 11), IsSuperpermutation w ∧ w.length = n}

/-- The bounds recorded in the proposal from the Superpermutation Almanac:
`43917905 ≤ S(11) ≤ 43930387`. -/
theorem main : 43917905 ≤ minSuperpermLength ∧ minSuperpermLength ≤ 43930387 := by
  sorry

end OMA.S_superpermutation_eleven_symbol_minimum
