import FormalConjectures.ErdosProblems.«942»

/-!
Every natural number $n$ for which the point with all coordinates $1$ of the compact torus
$\prod_p \mathbb{R} / p^{3/2}\mathbb{Z}$ ($p$ over the primes) has $n$-th multiple close to $0$ lies
within distance $1$ of a multiple $z_p p^{3/2}$ for each $p$ in a chosen set of $2k$ primes. Zero is a
cluster point of the multiples of any element of a compact group
(`mapClusterPt_zero_atTop_nsmul`), so there are arbitrarily large such $n = m + 1$. Hence the
$2k$ distinct powerful numbers $p (p z_p)^2 = p^3 z_p^2$ lie strictly between $m^2$ and $(m + 2)^2$,
so $h(m) + h(m + 1) \ge 2k$ and one of $h(m)$, $h(m + 1)$ is at least $k$.

Reused from the incumbent proof: the overall strategy (near-coincidences within $1$ of $n$ of
multiples of $p^{3/2}$ for $2k$ primes, giving powerful numbers $p^3 z_p^2$ in two consecutive
intervals, the bound $2k \le h(m) + h(m + 1)$ and the conclusion from it), the reduction of `limsup = ⊤`
through `ENat.eq_top_iff_forall_ge`, the count by `card_union_le` and `card_le_card_of_injOn`, the
proof of powerfulness through `Prime.dvd_of_dvd_pow` and `pow_dvd_pow_of_dvd`, and distinctness by
the parity of the $p$-adic factorization exponent. New here: the incumbent's explicit pigeonhole on
fractional parts, its scale $Q$, its floors and its enumeration of primes by `nth` are replaced by
recurrence in the compact group and the norm formula on `AddCircle`.
-/

open Nat Filter Erdos942.erdos_942 in
theorem OMA.solution : type_of% @Erdos942.erdos_942.variants.limsup := by
  refine ENat.eq_top_iff_forall_ge.2 fun k => le_limsup_of_frequently_le' fun e => ?_
  have ⟨N, e⟩ := eventually_atTop.1 e
  have ⟨t, c⟩ := Infinite.exists_subset_card_eq Primes (2 * k)
  have _ (p : Primes) : Fact ((0 : ℝ) < p * √p) := ⟨by have := p.2.pos; positivity⟩
  have ⟨m + 1, l, b⟩ := ((mapClusterPt_zero_atTop_nsmul fun p : Primes =>
    ((1 : ℝ) : AddCircle (p * √p))).frequently <| t.eventually_all.2 fun p _ =>
      ((continuous_apply p).norm.tendsto 0).eventually_lt_const
        (by simp : _ < (1 : ℝ))).forall_exists_of_atTop (N + 1)
  have B p (i : p ∈ t) : ∃ z : ℕ, m ^ 2 < p * (p * z) ^ 2 ∧ p * (p * z) ^ 2 < (m + 2) ^ 2 := by
    have := b p i
    simp only [Pi.smul_apply, ← AddCircle.coe_nsmul, AddCircle.norm_eq, abs_lt, nsmul_one,
      cast_succ] at this
    generalize round (_ : ℝ) = z at this
    use z.natAbs
    rify
    rw [show (p * (p * |(z : ℝ)|) ^ 2 : ℝ) = (z * (p * √p)) ^ 2 by simp [mul_pow]; ring]
    constructor <;> gcongr <;> linarith
  choose! z B using B
  have : 2 * k ≤ h m + h (m + 1) := by
    refine c ▸ (Finset.card_le_card_of_injOn (fun p => p * (p * z p) ^ 2) (fun p i => ?_)
      fun p i q j w => ?_).trans (Finset.card_union_le _ _)
    · have : Powerful (p * (p * z p) ^ 2) := fun q h =>
        have ⟨h, d, _⟩ := mem_primeFactors.1 h
        (pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow (n := 3) (d.trans ⟨z p, by ring⟩)) 2).mul_left _
      simp
      grind
    · have v p (i : p ∈ t) : z p ≠ 0 := fun o => by simpa [o] using (B p i).1
      have := congr(($w).factorization p)
      simp [Nat.factorization_mul, p.2.ne_zero, q.2.ne_zero, v p i, v q j, p.2.factorization,
        q.2.factorization, Finsupp.single_apply] at this
      exact Subtype.ext (by grind)
  simp at e
  grind
