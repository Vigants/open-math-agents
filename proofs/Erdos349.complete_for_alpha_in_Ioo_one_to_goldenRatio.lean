import FormalConjectures.ErdosProblems.«349»

/-!
Let `a` be the Pisot root of `x^5 - x^3 - x^2 - x - 1` near 1.534, and let `v = 3u + 1` be the integer
solution of the corresponding recurrence with initial values 1 (the constant 1 solves the recurrence
modulo 3, since the polynomial takes the value -3 at 1). Remove the dominant part `c * a^n` from `v`; the
error `e` satisfies the quartic recurrence of the cofactor of `x - a`. A nine-step consequence expresses
`e (n + 9)` through `e n, ..., e (n + 3)` with absolute coefficient sum at most 0.96, so `e` tends to 0.
After a shift of the index, `(2 / 3) c a^n` lies in the interval `[2u, 2u + 1)`, so every floor is even.

Reused from the incumbent proof: the overall strategy (an algebraic integer below the golden ratio and a
scale for which every floor is even), the parity obstruction to completeness, obtaining the root by the
intermediate value theorem, using an integer sequence of constant nonzero residue because the polynomial
is nonzero at 1 (there: at 2) modulo a small integer, scaling it by 2 / modulus so that the floor is twice
an integer, killing the remaining error by a contraction and an index shift (exponent shift `m`), and the
finite triangle-inequality estimates and `Int.floor_eq_iff` endgame. New here: the Pisot recurrence and
the nine-step contraction, replacing Chebyshev polynomials, damping and Lagrange interpolation.
-/
def OMA.u : ℕ → ℤ
  | n + 5 => u (n + 3) + u (n + 2) + u (n + 1) + u n + 1
  | _ => 0

theorem OMA.solution : type_of% @Erdos349.complete_for_alpha_in_Ioo_one_to_goldenRatio := by
  intro g
  obtain ⟨a, ⟨l, r⟩, h⟩ := intermediate_value_Icc (show (1.534 : ℝ) ≤ 1.5342 by norm_num)
    (f := fun x ↦ x ^ 5 - x ^ 3 - x ^ 2 - x - 1) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
  dsimp only at h
  obtain ⟨x, X, Y, Z⟩ : ∃ x > 0, x < 1 ∧ 0 ≤ x + 12 + 3 * a ^ 4 - 3 * a ^ 3 - 6 * a ^ 2 - 3 * a :=
    ⟨0.96, by norm_num, by norm_num, by nlinarith [sq_nonneg (a ^ 2 - 2.35)]⟩
  have b : 0 ≤ 3 * a ^ 2 - 7 := by nlinarith
  have D : 0 < 5 * a ^ 4 - 3 * a ^ 2 - 2 * a - 1 := by nlinarith
  obtain ⟨c, p, o⟩ : ∃ c > 0, c * (5 * a ^ 4 - 3 * a ^ 2 - 2 * a - 1) = a ^ 4 + a ^ 3 - a - 2 :=
    ⟨_, div_pos (by nlinarith) D, div_mul_cancel₀ _ D.ne'⟩
  obtain ⟨e, i⟩ : ∃ e : ℕ → ℝ, ∀ n, e n = 3 * u n + 1 - c * a ^ n := ⟨_, fun _ ↦ rfl⟩
  have q n : e (n + 5) = e (n + 3) + e (n + 2) + e (n + 1) + e n := by
    simp only [i, u]
    push_cast
    linear_combination -c * a ^ n * h
  have E n : e (n + 4) + a * e (n + 3) + (a ^ 2 - 1) * e (n + 2) + (a ^ 3 - a - 1) * e (n + 1) +
      (a ^ 4 - a ^ 2 - a - 1) * e n = 0 := by
    induction n with
    | zero =>
      norm_num [i, u]
      linear_combination -o
    | succ n t => linear_combination a * t + q n - e n * h
  let B := ∑ i ∈ .range 9, |e i|
  have O : 0 ≤ B := by positivity
  have A {i j} (t : i ≤ j) : B * x ^ j ≤ B * x ^ i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one X.le Y.le t) O
  have H n : |e n| ≤ B * x ^ (n / 9) := by
    induction n using Nat.strongRecOn with | _ n t
    obtain f | f := lt_or_ge n 9
    · simpa [Nat.div_eq_of_lt f] using
        Finset.single_le_sum (f := (|e ·|)) (by simp) (Finset.mem_range.2 f)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' f
    have J (y : ℝ) n (z : 0 ≤ y) (_ : m ≤ n ∧ n < m + 4 := by omega) :=
      (abs_le.1 ((t n (by omega)).trans (A (i := m / 9) (by omega)))).imp
        (mul_le_mul_of_nonneg_left · z) (mul_le_mul_of_nonneg_left · z)
    have ⟨_, _⟩ := J (5 + 3 * a + 3 * a ^ 2 - 3 * a ^ 4) m (by nlinarith)
    have ⟨_, _⟩ := J (3 * a ^ 3 - 3 * a - 6) (m + 1) (by nlinarith only [l, b])
    have ⟨_, _⟩ := J (3 * a ^ 2 - 7) (m + 2) b
    have ⟨_, _⟩ := J (3 * a - 4) (m + 3) (by linarith)
    rw [Nat.add_div_right _ (by simp), pow_succ, abs_le]
    constructor <;> linarith [q (m + 4), q (m + 2), q (m + 1), q m, E m,
      mul_nonneg Z (show 0 ≤ B * x ^ (m / 9) by positivity)]
  obtain ⟨k, f⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one X.le Y).const_mul
    B).eventually_lt_const (u := 1 / 2) (by norm_num)).exists
  obtain ⟨b, j⟩ := Filter.eventually_atTop.1 (g (2 / 3 * c * a ^ (9 * k)) a (by positivity)
    ⟨by linarith, by linarith [Real.lt_sqrt_of_sq_lt (show (2.1 : ℝ) ^ 2 < 5 by norm_num)]⟩)
  obtain ⟨s, t, z⟩ := j (2 * max b 0 + 1) (by omega)
  have : 2 ∣ ∑ x ∈ s, x := Finset.dvd_sum fun x y ↦ by
    obtain ⟨n, rfl⟩ := t y
    have := abs_lt.1 ((H (9 * k + n)).trans_lt ((A (by omega)).trans_lt f))
    rw [i, pow_add] at this
    exact ⟨u (9 * k + n), Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith)⟩
  omega
