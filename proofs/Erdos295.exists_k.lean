import FormalConjectures.ErdosProblems.«295»

/-! `P K x`: `x` is a sum of distinct unit fractions with denominators above `K`. Greedy descent on the
numerator gives `P K (a / b)` when `a * K < b`. If `P (N + 1) 1` failed, this would never apply while
subtracting `1 / (N + 2)`, `1 / (N + 3)`, … from `1`, so the harmonic series would converge.
Builds on the greedy descent of the earlier proofs by @eitanteperman and @jacklarmer. -/

open Finset

def P (K : ℕ) (x : ℝ) := ∃ S : Finset ℕ, (∀ s ∈ S, K < s) ∧ ∑ s ∈ S, (1 / s : ℝ) = x

lemma I {K d x} (h : K < d) : P d (x - 1 / d) → P K x := fun ⟨S, k, e⟩ =>
  ⟨insert d S, by simpa [h] using fun s j => h.trans (k s j), by
    rw [sum_insert fun j => (k d j).false, e]; ring⟩

lemma E (a : ℕ) : ∀ b K : ℕ, 0 < K → a * K < b → P K (a / b) := by
  induction a using Nat.strong_induction_on with | _ a i => ?_
  intro b K k h
  rcases a.eq_zero_or_pos with rfl | z
  · exact ⟨∅, by simp⟩
  have u := Nat.div_add_mod (b + a - 1) a
  have v := Nat.mod_lt (b + a - 1) z
  have w := Nat.le_mul_of_pos_right a k
  set d := (b + a - 1) / a
  have q : K < d := by
    by_contra! j
    have := Nat.mul_le_mul_left a j
    omega
  have hb : (b : ℝ) ≠ 0 := by norm_cast; omega
  have hd : (d : ℝ) ≠ 0 := by norm_cast; omega
  refine I q ?_
  convert i (a * d - b) (by omega) (b * d) d (by omega) (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp

theorem OMA.solution : type_of% @Erdos295.exists_k := by
  intro N
  obtain ⟨S, k, e⟩ : P (N + 1) 1 := by
    by_contra h
    have H m : ∃ a b : ℕ, 0 < b ∧ 1 - ∑ i ∈ range m, 1 / ((i + (N + 2) : ℕ) : ℝ) = a / b ∧
        ¬ P (m + (N + 1)) (a / b) := by
      induction m with
      | zero => exact ⟨1, 1, by simpa using h⟩
      | succ m i =>
        obtain ⟨a, b, p, e, n⟩ := i
        have := not_lt.1 (mt (E a b _ (by omega)) n)
        have t : ((a * (m + (N + 2)) - b : ℕ) : ℝ) / (b * (m + (N + 2)) : ℕ) =
            a / b - 1 / (m + (N + 2) : ℕ) := by
          rw [Nat.cast_sub (by nlinarith)]
          push_cast
          field_simp
        refine ⟨a * (m + (N + 2)) - b, b * (m + (N + 2)), by positivity, by rw [t, sum_range_succ, ← e]; ring, ?_⟩
        rw [t, add_right_comm]
        exact mt (I (by omega)) n
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff (N + 2)).1
      (summable_of_sum_range_le (c := 1) (fun _ => by positivity) fun m => ?_))
    obtain ⟨a, b, -, e, -⟩ := H m
    have : (0 : ℝ) ≤ a / b := by positivity
    linarith
  let f := S.orderIsoOfFin rfl
  exact ⟨S.card, fun i => f i, fun i => (Nat.le_succ N).trans (k _ (f i).2).le, f.strictMono,
    (Fintype.sum_equiv f.toEquiv _ (fun s => (1 / (s : ℕ) : ℝ)) fun _ => rfl).trans
      ((sum_coe_sort S fun s => (1 / s : ℝ)).trans e)⟩
