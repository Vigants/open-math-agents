import FormalConjectures.ErdosProblems.«338»

/-!
Kelly's theorem: a basis of order 2 has restricted order at most 4.

Put `B = A ∪ {0}`; every `n ≥ T` is a sum of two elements of `B`. Let `m` be large and bad, that is,
not a sum of at most four distinct elements of `A`. Then (`K`) whenever `m` is a sum of four elements of
`B`, two of them are equal and nonzero. Applying this to `p`, `q` and a representation of `m - p - q`
gives (`L`): `m - 2p - q`, `m - p - 2q` or `(m - p - q) / 2` is in `B`.
(`F`) for `p` odd and `q` even in `B`, not both small, `m - 2p - q` and `p + q / 2` are in `B`.
(`N`) no large `v ∈ B` is divisible by 4: `F` twice puts `p + v` in `B`, and
`(m - 2p - v) + p + (p + v) = m`.
(`G`) a large odd element `p` would give `2(p - o) ∈ B` for a small odd `o`, against `N`. So two
suitable odd numbers, 1 and 3 mod 4, are odd plus 2 mod 4, with odd summands `p`, `p'` of different
residues mod 4, and `F` for `p, q` and `p', q` gives a large multiple of 4 in `B`.

Credit: the mathematical argument, and the steps (half_mem), (no_mult_four), (diff_mem), (odd_compl),
(above) and the final residue argument are those of the earlier proof credited to @rorcores.
New here: working in `A ∪ {0}`, which merges the four goodness lemmas into `K` and the case analyses
into `L`, and the absolute bounds on the auxiliary elements that replace the case splits.
-/

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @Erdos338.erdos_338.variants.kelly := by
  intro A h
  obtain ⟨T, h⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨999 * T + 999, fun m u => by_contra fun b => ?_⟩
  obtain ⟨B, i⟩ : ∃ B : Set ℕ, ∀ t, t ∈ B ↔ t = 0 ∨ t ∈ A := ⟨insert 0 A, fun _ => .rfl⟩
  obtain ⟨O, k⟩ : ∃ x : B, x.1 = 0 := ⟨⟨0, by simp [i]⟩, rfl⟩
  have R n (_ : T ≤ n) : ∃ x y : B, (x + y : ℕ) = n := by
    obtain ⟨⟨_ | ⟨x, _ | ⟨y, l⟩⟩⟩, f, j, e⟩ := h n ‹_› <;> simp at f j e
    · exact ⟨O, O, by omega⟩
    · exact ⟨⟨x, (i x).2 (.inr f)⟩, O, by simp [e, k]⟩
    · exact ⟨⟨x, by simp [*]⟩, ⟨y, by simp [*]⟩, by simp_all⟩
  have S (a) (s : Finset ℕ) (f : a ∈ s → a = 0) : ∑ x ∈ insert a s, x = a + ∑ x ∈ s, x := by
    by_cases a ∈ s <;> simp_all
  have K (x y z w : B) (e : (x + y + z + w : ℕ) = m) : ¬((x.1 = y → x.1 = 0) ∧ (x.1 = z → x.1 = 0) ∧
      (x.1 = w → x.1 = 0) ∧ (y.1 = z → y.1 = 0) ∧ (y.1 = w → y.1 = 0) ∧ (z.1 = w → z.1 = 0)) := by
    intro f
    refine b ⟨({x.1, y.1, z.1, w.1} : Finset ℕ).erase 0, fun t j =>
      ((i t).1 (by simp at j; rcases j with ⟨_, rfl | rfl | rfl | rfl⟩ <;> simp)).resolve_left
        (Finset.ne_of_mem_erase j), Finset.card_erase_le.trans
      Finset.card_le_four, ?_⟩
    rw [Finset.sum_erase (a := 0) _ rfl, S, S, S] <;> simp <;> omega
  have L (p q : B) (_ : p.1 + q + T < m) (_ : p.1 = q → p.1 = 0) : ∃ z : B,
      z.1 + 2 * p + q = m ∧ 0 < p.1 ∨ z.1 + p + 2 * q = m ∧ 0 < q.1 ∨ 2 * z.1 + p + q = m := by
    obtain ⟨x, y, e⟩ := R (m - p - q) (by omega)
    have := K x y p q (by omega)
    by_contra! g
    have := g x
    have := g y
    omega
  obtain ⟨a, _⟩ := L O O (by omega) (by omega)
  have F (p q : B) (_ : p.1 % 2 = 1 ∧ q.1 % 2 = 0 ∧ T < p.1 + q ∧ 9 * (p.1 + q) < m) :
      ∃ y s : B, y.1 + 2 * p + q = m ∧ 2 * s.1 = 2 * p + q := by
    obtain ⟨y, _⟩ := L p q (by omega) (by omega)
    obtain ⟨s, _⟩ := L y O (by omega) (by omega)
    exact ⟨y, s, by omega, by omega⟩
  have E n (_ : T ≤ n) (_ : n % 2 = 1) : ∃ x y : B, (x + y : ℕ) = n ∧ x.1 % 2 = 1 := by
    obtain ⟨x, y, _⟩ := R n ‹_›
    by_cases x.1 % 2 = 1
    · exact ⟨x, y, by omega⟩
    · exact ⟨y, x, by omega⟩
  obtain ⟨o, t, _⟩ := E (2 * T + 1) (by omega) (by omega)
  have N (v : B) (_ : v.1 % 4 = 0) (_ : T < v.1) : 20 * T + 20 < v.1 := by
    by_contra
    obtain ⟨y, s, _⟩ := F o v (by omega)
    obtain ⟨_, r, _⟩ := F s v (by omega)
    have := K y o r O (by omega)
    omega
  have G n (_ : n % 2 = 1) (_ : 6 * T + 5 ≤ n) (_ : n ≤ 6 * T + 7) :
      ∃ p q : B, (p + q : ℕ) = n ∧ q.1 % 4 = 2 ∧ p.1 ≤ 3 * T + 1 := by
    obtain ⟨p, q, _⟩ := E n (by omega) ‹_›
    have : p.1 ≤ 3 * T + 1 := by
      by_contra
      obtain ⟨y, _⟩ := F p O (by omega)
      obtain ⟨z, _⟩ := L y o (by omega) (by omega)
      have := N z
      omega
    have := N q
    exact ⟨p, q, by omega⟩
  obtain ⟨p, q, _⟩ := G (6 * T + 5) (by omega) (by omega) (by omega)
  obtain ⟨c, d, _⟩ := G (6 * T + 7) (by omega) (by omega) (by omega)
  obtain ⟨_, s, _⟩ := F p q (by omega)
  obtain ⟨_, r, _⟩ := F c q (by omega)
  have := N s
  have := N r
  omega
