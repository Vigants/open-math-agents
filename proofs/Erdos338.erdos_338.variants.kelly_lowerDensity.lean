import FormalConjectures.ErdosProblems.«338»
import Mathlib.Combinatorics.Additive.Corner.Roth

/-!
A basis of order two with positive lower density has restricted order at most three (Kelly 1957).

Suppose a large `n` is not a sum of at most three distinct elements of `A`. For `a ∈ A` below `m`,
write `n - a` as a sum of at most two elements; the multiset obtained by adding `a` has a repetition,
so `2a + b = n` (class 0) or `a + 2b = n` (class 1) with `b ∈ A`. Each class has no nontrivial
three-term progression `a, b, c`, so by Roth's theorem each has fewer than `(d/2) m` elements, which
contradicts the density.

Reused from the incumbent proof (it names no author): the overall strategy (Roth's theorem on an
initial segment of `A`), the split of the segment into the same two classes, the three distinct
summands `a, c, n - 2b` and `(n - a)/2, (n - c)/2, b` refuting progressions, the threshold `3m + M`,
the final count of the two classes, and unfolding `partialDensity` to a quotient by `m`.
New here: one multiset form of the hypothesis on `n`, one treatment of both classes, the explicit
bound `roth_3ap_theorem_nat` in place of `rothNumberNat`, and the density bound taken from the
supremum defining the lower density.
-/

open Finset Filter

theorem OMA.solution : type_of% @Erdos338.erdos_338.variants.kelly_lowerDensity := by
  classical
  intro A hA h
  rw [Set.lowerDensity, liminf_eq] at h
  let ⟨d, h, _⟩ := exists_lt_of_lt_csSup ⟨0, .of_forall fun _ => by positivity⟩ h
  let ⟨m, h, l⟩ := (h.and (eventually_gt_atTop (cornersTheoremBound (d / 2 / 3)))).exists
  let ⟨M, o⟩ := eventually_atTop.1 hA
  refine eventually_atTop.2 ⟨3 * m + M, fun n _ => ?_⟩
  by_contra! q
  have r (R : Multiset ℕ) h := q ⟨R, h⟩
  simp at r
  let X i := (range m).filter fun a => a ∈ A ∧ ∃ b ∈ A, a + b + (if i = 0 then a else b) = n
  have k i : #(X i) < d / 2 * m := not_le.1 fun q =>
    roth_3ap_theorem_nat _ (by positivity) l.le _ (filter_subset ..) q fun a u b v c w e => by
      simp at u v w
      let ⟨_, _, x, _⟩ := u
      let ⟨_, _, y, _⟩ := v
      let ⟨_, _, z, _⟩ := w
      have f := r {a, c, y}
      have g := r {x, z, b}
      simp at f g
      grind
  have j : (A ∩ Set.Iio m).ncard ≤ #(X 0 ∪ X 1) := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard fun a ⟨p, (s : a < m)⟩ => ?_
    let ⟨T, t, u, v⟩ := o (n - a) (by omega)
    have e := r (a ::ₘ T)
    rcases T with ⟨_ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [X] at * <;> grind
  have := j.trans (card_union_le ..)
  rify at this
  simp [Set.partialDensity, le_div_iff₀, pos_of_gt l] at h
  linarith [k 0, k 1]
