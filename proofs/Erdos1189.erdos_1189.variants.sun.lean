import FormalConjectures.ErdosProblems.«1189»

/-! Sun's irreducible covering set for an odd prime `p`, with `n = p - 1`.

Reused from the incumbent proof (credited there to @vkascheev): the covering that uses the class of `2 ^ k`
modulo `2 ^ (k + 1)` and the classes `0` modulo `2 ^ t`, varying with `t` modulo `p`, for the moduli
`2 ^ t * p`; the induction showing that an integer missed by the powers of two is divisible by `2 ^ n`;
the integer `r` avoiding one class modulo each power of two; reassigning the class of `2 ^ n * p` to a missing
power of two; the classification of the divisors; and pigeonhole on the `p` moduli divisible by `p`.

New here: the class of `2 ^ t * p` is just `2 ^ n * t`, so no Chinese remainder theorem and no modular inverse is
needed. `r` is built from its lowest bit, and so that every `r + 2 ^ n * x` avoids the powers of two.
If `N` covers, then sending `x < p` to the `i` such that `2 ^ i * p` covers `r + 2 ^ n * x` is an injection
from `Fin p` to itself, hence a surjection. So all `2 ^ i * p` lie in `N`, the missing modulus is a power of two,
and the class used at `i = n` contradicts the reassignment. -/

theorem OMA.solution : type_of% @Erdos1189.erdos_1189.variants.sun := by
  have v n : ∀ b : ℕ → ℤ, ∃ r : ℤ, ∀ k < n, ∀ x : ℤ, ¬2 ^ (k + 1) ∣ r + 2 ^ n * x - b k := by
    induction n with
    | zero => simp
    | succ n h =>
      intro b
      obtain ⟨q, h⟩ := h fun k => (b (k + 1) - b 0 - 1) / 2
      use 2 * q + b 0 + 1
      rintro (_ | k) _ x ⟨w, g⟩ <;> simp only [pow_succ', pow_zero, mul_assoc] at g
      · omega
      · exact h k (by omega) x ⟨w, by simp only [pow_succ', mul_assoc]; omega⟩
  intro p hp o
  have c k : ¬p ∣ 2 ^ k := fun h => hp.ne_one ((o.coprime_two_right.pow_right k).eq_one_of_dvd h)
  have l := hp.pos
  generalize hn : p - 1 = n
  generalize hM : Finset.filter (1 < ·) _ = M
  have w d : d ∈ M ↔ d ∣ 2 ^ n * p ∧ 1 < d := by simp [← hM, hp.ne_zero]
  constructor
  · refine ⟨fun d h => ((w d).1 h).2,
      fun d => if p ∣ d then 2 ^ n * (d / p).log2 else (d / 2 : ℕ), fun z => ?_⟩
    by_contra! h
    have t k (u : k ≤ n) : (2 : ℤ) ^ k ∣ z := by
      induction k with
      | zero => simp
      | succ k i =>
        obtain ⟨q, rfl⟩ := i (by omega)
        obtain ⟨y, rfl | rfl⟩ := q.even_or_odd'
        · exact ⟨y, by ring⟩
        · cases h (2 ^ (k + 1)) ((w _).2 ⟨(pow_dvd_pow 2 u).mul_right p, by simp⟩)
            (Int.modEq_iff_dvd.2 ⟨-y, by simp [c]; simp [pow_succ]; ring⟩)
    obtain ⟨q, rfl⟩ := t n le_rfl
    obtain ⟨t, g, f⟩ := Int.existsUnique_equiv_nat q (Int.natCast_pos.2 l)
    have g := pow_dvd_pow 2 (show t ≤ n by omega)
    exact h (2 ^ t * p) ((w _).2 ⟨mul_dvd_mul_right g p, one_lt_mul Nat.one_le_two_pow hp.one_lt⟩)
      (Int.modEq_iff_dvd.2 (by simpa [l, mul_sub] using mul_dvd_mul (Int.natCast_dvd_natCast.2 g) f.symm.dvd))
  · rintro N ⟨s, g⟩ ⟨-, a, h⟩
    have e {d} (h : d ∈ M) : (∃ k < p, d = 2 ^ k * p) ∨ ∃ k < n, d = 2 ^ (k + 1) := by
      obtain ⟨h, _⟩ := (w d).1 h
      obtain ⟨_, _, u, v, rfl⟩ := Nat.dvd_mul.1 h
      obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 u
      obtain rfl | rfl := (Nat.dvd_prime hp).1 v
      · cases k <;> grind
      · exact .inl ⟨k, by omega, rfl⟩
    obtain ⟨m, i, j⟩ := Finset.not_subset.1 g
    obtain ⟨r, u⟩ := v n fun k => if 2 ^ (k + 1) = m then a (2 ^ n * p) else a (2 ^ (k + 1))
    have (x : Fin p) : ∃ i : Fin p, 2 ^ i.1 * p ∈ N ∧
        ((2 ^ i.1 * p : ℕ) : ℤ) ∣ r + 2 ^ n * x - a (2 ^ i.1 * p) := by
      obtain ⟨d, y, z⟩ := h (r + 2 ^ n * x)
      obtain ⟨k, b, rfl⟩ | ⟨k, b, rfl⟩ := e (s y)
      · exact ⟨⟨k, b⟩, y, z.symm.dvd⟩
      · cases u k b x (by simpa [show ¬2 ^ (k + 1) = m from fun h => j (h ▸ y)] using z.symm.dvd)
    choose f y z using this
    have q : f.Surjective := Finite.surjective_of_injective fun x t b => by
      have i := z t
      rw [← b] at i
      have h := (dvd_mul_left p _).natCast.trans (dvd_sub (z x) i)
      simp only [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub, ← mul_sub] at h
      exact Fin.ext ((Int.natCast_modEq_iff.1 (Int.modEq_iff_dvd.2
        ((Int.Prime.dvd_mul' hp h).resolve_left (mod_cast c n)))).symm.eq_of_lt_of_lt x.2 t.2)
    obtain ⟨k, b, rfl⟩ | ⟨k, b, rfl⟩ := e i
    · obtain ⟨x, t⟩ := q ⟨k, b⟩
      exact j (by simpa [t] using y x)
    · obtain ⟨x, t⟩ := q ⟨n, by omega⟩
      have := z x
      rw [t] at this
      exact u k b x (by simpa using ((pow_dvd_pow 2 b).mul_right p).natCast.trans this)
