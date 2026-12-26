import Mathlib

/-!
# Campbell’s shortest guaranteed winning path on 7 by 7 Hex

Source: https://math.colgate.edu/~integers/eg2/eg2.pdf
(G. Campbell, On optimal play in the game of Hex, Integers 4 (2004), G02, Question 3 for n = 7)
Credit: @Vigants

The problem: determine `λ(7)`, the least integer `ℓ` such that Blue, moving first, has a strategy on
the 7 by 7 Hex board guaranteeing a Blue path of at most `ℓ` cells from row 1 to row 7 against every
Red play.

Conventions (from the problem text, which is checked against the source):
- Cells are pairs `(r, c)` with `1 ≤ r, c ≤ 7`; here `Fin 7 × Fin 7`, so the source cell `(r, c)` is
  `(r - 1, c - 1)` and source row 1 / row 7 are rows `0` / `6`.
- Two cells are adjacent if their difference is one of `(1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)`
  (`hexAdj`). This relation is symmetric and irreflexive, so `SimpleGraph.fromRel hexAdj` (which
  symmetrizes and requires distinct cells) has exactly `hexAdj` as adjacency.
  Campbell writes cells as `[row, column]` with Blue joining columns 1 and n and Red joining rows 1 and n
  (see his Proposition 24 case analysis, e.g. the Red paths `[2,3],[3,2],[4,1]`). The six difference
  vectors are invariant under swapping the two coordinates, so transposing the board maps his game onto
  the one stated here (Blue joins rows 1 and 7) with the same adjacency; the value is the same.
- From the empty board Blue and Red alternately occupy one empty cell each, Blue first, no swap rule.
- A Blue crossing is a path of distinct Blue cells, consecutive ones adjacent, from row 1 to row 7; its
  length counts all its cells, endpoints included. Here: a `SimpleGraph.Walk` in the hex graph with
  `IsPath` (distinct vertices), first cell in row `0`, last cell in row `6`, all support cells Blue,
  and length = `p.support.length` (number of cells, which is the number of edges plus one).
- Length-limited game `Hex(7, ℓ)` (Campbell, Section 2): Blue wins only with a crossing of at most `ℓ`
  cells; a longer Blue crossing does not end play. If play finishes (board full) without a Blue
  crossing of at most `ℓ` cells, Blue has failed.

Modelling of strategies (`BlueForces`): the game is finite, so Blue has a strategy guaranteeing a
crossing of at most `ℓ` cells against every Red play if and only if the usual backward-induction
predicate holds (Zermelo): at a position, Blue has already achieved the goal, or it is Blue's turn and
some empty cell leads to a position where Blue forces the goal, or it is Red's turn, an empty cell
exists, and every empty cell leads to such a position. (A witness choice at each Blue node is a
strategy; conversely a winning strategy supplies the witnesses, by induction on the number of empty
cells.) Blue's set of cells only grows, so a short crossing, once present, persists; checking the goal
at every position therefore captures "at some point of the play". The first argument of `BlueForces`
is the number of remaining moves: started at `49` on the empty board it always equals the number of
empty cells, so the case `0` is exactly the full board, where play has finished.

Red connecting columns 1 and 7 is how Red ordinarily wins; in this model play simply continues after
such a connection. This changes nothing: once Red joins columns 1 and 7, no Blue crossing from row 1
to row 7 can ever appear (the two chains would have to cross), so Blue cannot reach the goal afterwards
in either version. Ending the game early when Blue has no chance left (Campbell's draws) likewise does
not change whether Blue can force the goal.

`lambdaSeven` is the infimum (in `ℕ`) of the caps `ℓ` for which Blue forces the goal. The set is
nonempty (ordinary Hex is a first player win, and every crossing has at most 49 cells), so the infimum
is its least element; if it were empty `sInf` would be `0`, which is not the value stated below.

Which part is stated: the source asks for the value of `λ(7)` and gives no conjecture for `n = 7`.
Statement files here cannot carry an answer placeholder, so, as for other "determine the value"
statements with no conjectured answer (e.g. `superpermutation-eight-symbol-minimum`), `main` records
the bounds the problem page gives: `λ(7) ≥ 8` (Campbell: `λ(n) > n` for `n ≥ 4`) and `λ(7) ≤ 25`
(ordinary 7 by 7 Hex is a first-player win). The exact value is the open question.
Casco, Pacifico and Sanhueza (arXiv:2607.28138, Section 6) suggest `λ(n) = 2n - 3` for `n ≥ 3`
(`λ(7) = 11`), for a slightly different stopping and counting convention; the problem page says
this formula cannot be assumed, so it is not stated.
-/

namespace OMA.S_campbell_hex_seven_shortest_winning_path

/-- A cell of the 7 by 7 board: (row, column), 0-indexed. -/
abbrev Cell := Fin 7 × Fin 7

/-- Hex adjacency: the difference `b - a` (row, column) is one of
`(1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)`. -/
def hexAdj (a b : Cell) : Prop :=
  let dr : ℤ := (b.1.val : ℤ) - (a.1.val : ℤ)
  let dc : ℤ := (b.2.val : ℤ) - (a.2.val : ℤ)
  (dr = 1 ∧ dc = 0) ∨ (dr = -1 ∧ dc = 0) ∨ (dr = 0 ∧ dc = 1) ∨ (dr = 0 ∧ dc = -1) ∨
    (dr = 1 ∧ dc = -1) ∨ (dr = -1 ∧ dc = 1)

/-- The hex graph on the 7 by 7 board. `hexAdj` is already symmetric and irreflexive, so `fromRel`
does not change it. -/
def hexGraph : SimpleGraph Cell := SimpleGraph.fromRel hexAdj

/-- The Blue cells `B` contain a Blue crossing of at most `ℓ` cells: a path of distinct adjacent
cells, all Blue, from row 1 (index 0) to row 7 (index 6), whose number of cells is at most `ℓ`. -/
def HasShortCrossing (ℓ : ℕ) (B : Finset Cell) : Prop :=
  ∃ (u v : Cell) (p : hexGraph.Walk u v),
    p.IsPath ∧ u.1 = 0 ∧ v.1 = 6 ∧ (∀ x ∈ p.support, x ∈ B) ∧ p.support.length ≤ ℓ

/-- `BlueForces ℓ k blueToMove B R`: from the position with Blue cells `B`, Red cells `R`, `k` moves
left, and Blue to move iff `blueToMove`, Blue can force that at some point Blue's cells contain a
crossing of at most `ℓ` cells, whatever Red plays. -/
def BlueForces (ℓ : ℕ) : ℕ → Bool → Finset Cell → Finset Cell → Prop
  | 0, _, B, _ => HasShortCrossing ℓ B
  | k + 1, true, B, R =>
      HasShortCrossing ℓ B ∨ ∃ c : Cell, c ∉ B ∧ c ∉ R ∧ BlueForces ℓ k false (insert c B) R
  | k + 1, false, B, R =>
      HasShortCrossing ℓ B ∨
        ((∃ c : Cell, c ∉ B ∧ c ∉ R) ∧
          ∀ c : Cell, c ∉ B → c ∉ R → BlueForces ℓ k true B (insert c R))

/-- Blue, moving first from the empty board (49 empty cells), can force a crossing of at most
`ℓ` cells in the length-limited game `Hex(7, ℓ)`. -/
def BlueWinsCapped (ℓ : ℕ) : Prop :=
  BlueForces ℓ 49 true ∅ ∅

/-- Campbell's `λ(7)`: the least cap `ℓ` for which Blue has a winning strategy in `Hex(7, ℓ)`. -/
noncomputable def lambdaSeven : ℕ :=
  sInf {ℓ : ℕ | BlueWinsCapped ℓ}

theorem main : 8 ≤ lambdaSeven ∧ lambdaSeven ≤ 25 := by
  sorry

end OMA.S_campbell_hex_seven_shortest_winning_path
