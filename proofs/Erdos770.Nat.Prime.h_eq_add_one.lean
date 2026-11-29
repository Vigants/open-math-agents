import FormalConjectures.ErdosProblems.«770»

/-! If a prime `q` divides the gcd `G k` then `q > k`, so `1, …, k` are distinct roots of `x ^ n = 1`
mod `q` and `k ≤ n`. If `n + 1 = x * y` is composite, a prime dividing `G n` also divides `G (n + 1)`. -/

open Finset

theorem OMA.solution : type_of% @Erdos770.Nat.Prime.h_eq_add_one := by
  intro n hn
  let G k := ((Icc 2 k).image fun i => i ^ n - 1).gcd id
  have D q k : q ∣ G k ↔ ∀ i, 2 ≤ i → i ≤ k → (i : ZMod q) ^ n = 1 := by
    simp only [G, Finset.dvd_gcd_iff, forall_mem_image, mem_Icc, and_imp, id]
    refine forall_congr' fun i => forall₂_congr fun h _ => ?_
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pred (by positivity), sub_eq_zero, Nat.cast_pow]
  have A {q k} (p : q.Prime) (d : q ∣ G k) : k ≤ n := by
    have := Fact.mk p
    rw [D] at d
    have l : k < q := by
      by_contra! h
      simpa [show n ≠ 0 by omega] using d q p.two_le h
    have := card_le_card_of_injOn (s := Icc 1 k) (t := (Polynomial.nthRoots n (1 : ZMod q)).toFinset) (↑)
      (fun i h => by
        simp [Polynomial.mem_nthRoots (show 0 < n by omega)] at *
        obtain rfl | j := h.1.eq_or_lt
        · simp
        · exact d i j h.2)
      fun a u b v e => by
        simp at u v
        have := congrArg ZMod.val e
        rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
    simpa using this.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n _))
  constructor
  · intro h
    by_contra c
    obtain ⟨q, p, d⟩ := Nat.exists_prime_and_dvd (n := G n) fun e => by
      have : Erdos770.h n ≤ n := sInf_le ⟨mod_cast hn, e⟩
      rw [h] at this
      norm_cast at this
      omega
    refine (A p ((D q (n + 1)).2 fun i a b => ?_)).not_gt n.lt_succ_self
    rw [D] at d
    obtain b | rfl := Nat.le_or_eq_of_le_succ b
    · exact d i a b
    · obtain ⟨x, ⟨y, e⟩, u, v⟩ := Nat.exists_dvd_of_not_prime2 (by omega) c
      have : 2 ≤ y := by
        by_contra!
        interval_cases y <;> omega
      rw [n.succ_eq_add_one, e, Nat.cast_mul, mul_pow, d x u (by omega), d y this (by nlinarith), one_mul]
  · intro p
    refine le_antisymm (sInf_le ⟨mod_cast (by omega : 2 < n + 1), Nat.eq_one_iff_not_exists_prime_dvd.2
      fun q p d => (A (k := n + 1) p d).not_gt n.lt_succ_self⟩) (le_sInf fun m ⟨a, b⟩ => ?_)
    cases m with
    | top => exact le_top
    | coe k =>
      by_contra c
      norm_cast at c
      have := Fact.mk p
      have : n + 1 ∣ 1 := b ▸ (D (n + 1) k).2 fun i u v => by
        simpa using ZMod.pow_card_sub_one_eq_one (p := n + 1) (a := i) (by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      simp at this
      omega
