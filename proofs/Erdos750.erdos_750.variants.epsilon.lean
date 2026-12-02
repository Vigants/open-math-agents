import FormalConjectures.ErdosProblems.«750»

/-! Shift graphs on increasing (n+3)-tuples (vertices lifted with ULift), all ideas from the incumbent
proof credited to @Genbox: infinite chromatic number by induction, colouring a tuple by the palette of
colours of its one-step extensions and gluing two consecutive tuples with Fin.cons; independent sets as
directed cuts given by the parity of the position of the minimum label under a random permutation of
the labels, the swap symmetry showing the minimum position is uniform, and averaging over
(permutation, bit) pairs. Changes here: Function.argmin replaces the hand-made minimum, one uniqueness
lemma handles prefix, suffix and swap, interior positions are Finset.Ioo, the averaging needs no extra
factor, and the finite set is taken as a Finset coercion. -/
open Finset Function Equiv Fin.NatCast

namespace Erdos750Shift

universe u

abbrev V (n : ℕ) := ULift.{u} {f : Fin (n + 1) → ℕ // StrictMono f}

def F {n : ℕ} (v w : V n) : Prop :=
  v.1.1 0 < w.1.1 0 ∧ ∀ i : Fin n, v.1.1 i.succ = w.1.1 i.castSucc

def G (n : ℕ) : SimpleGraph (V n) where
  Adj v w := F v w ∨ F w v
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => h.elim (·.1.false) (·.1.false)⟩

theorem chi (n : ℕ) : ∀ {α : Type} [Finite α], (G.{u} n).Coloring α → False := by
  induction n with
  | zero =>
    intro α _ c
    exact @not_finite ℕ _ (Finite.of_injective (fun a => c ⟨⟨fun _ => a, fun _ _ _ => by omega⟩⟩)
      fun a b h => by_contra fun e => c.valid ((Nat.lt_or_gt_of_ne e).imp (⟨·, nofun⟩) (⟨·, nofun⟩)) h)
  | succ n ih =>
    intro α _ c
    let P (v : V n) := c '' {z | ∀ i, z.1.1 i.castSucc = v.1.1 i}
    have H {v w} (h : F v w) (e : P v = P w) : False := by
      obtain ⟨z, hz, hc⟩ : c ⟨⟨Fin.cons (v.1.1 0) w.1.1, Fin.strictMono_cons.2
          ⟨fun j => h.1.trans_le (w.1.2.monotone (Fin.zero_le j)), w.1.2⟩⟩⟩ ∈ P w :=
        e ▸ Set.mem_image_of_mem c fun i => i.cases rfl fun j => (h.2 j).symm
      exact c.valid (.inr ⟨h.1.trans_le (hz 0).ge, fun i => (hz i).symm⟩) hc
    exact ih (.mk P fun h e => h.elim (H · e) (H · e.symm))

theorem key {n m : ℕ} {f : Fin (n + 3) → Fin m} (hf : Injective f) :
    (n + 1) * Fintype.card (Perm (Fin m)) ≤ (n + 3) * #{q : Perm (Fin m) × Fin 2 |
      (argmin fun i : Fin (n + 2) => q.1 (f i.castSucc)).1 % 2 = q.2 ∧
        (argmin fun i : Fin (n + 2) => q.1 (f i.succ)).1 % 2 ≠ q.2} := by
  classical
  have U {k} [Nonempty (Fin k)] {e : Fin k → Fin (n + 3)} (he : Injective e) {p : Perm (Fin m)} {i}
      (hi : e i = argmin fun j => p (f j)) : argmin (fun j => p (f (e j))) = i :=
    he (hf (p.injective ((argmin_le (fun j => p (f (e j))) i).antisymm (hi ▸ argmin_le (fun j => p (f j)) _))))
  have hc (i j : Fin (n + 3)) : #{p : Perm (Fin m) | argmin (fun k => p (f k)) = i} =
      #{p : Perm (Fin m) | argmin (fun k => p (f k)) = j} :=
    card_equiv (Equiv.mulRight (swap (f i) (f j))) fun p => by
      simp only [mem_filter, mem_univ, true_and, coe_mulRight, Perm.mul_apply, hf.swap_apply]
      rw [U (swap i j).injective (swap_apply_self i j _), swap_apply_eq_iff, swap_apply_right]
  calc (n + 1) * Fintype.card (Perm (Fin m))
      = (n + 3) * (#(Ioo 0 (Fin.last (n + 2))) * #{p : Perm (Fin m) | argmin (fun k => p (f k)) = 0}) := by
        rw [← card_univ, card_eq_sum_card_fiberwise (s := univ) fun p _ =>
          mem_univ (argmin fun k => p (f k)), sum_const_nat fun j _ => hc j 0]
        simp [mul_left_comm]
    _ = (n + 3) * #{p : Perm (Fin m) | argmin (fun k => p (f k)) ∈ Ioo 0 (Fin.last (n + 2))} := by
        rw [← sum_card_fiberwise_eq_card_filter, sum_const_nat fun j _ => hc j 0]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card_of_injOn
        (fun p => (p, ⟨(argmin fun i : Fin (n + 2) => p (f i.castSucc)).1 % 2, Nat.mod_lt _ two_pos⟩))
        (fun p hp => by
          obtain ⟨h1, h2⟩ := mem_Ioo.1 (mem_filter.1 hp).2
          obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 h2.ne
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h1.ne'
          have := congrArg Fin.val (hi.trans hj.symm)
          simp only [mem_coe, mem_filter, mem_univ, true_and, U (Fin.succ_injective _) hj,
            U (Fin.castSucc_injective _) hi]
          simp at this
          omega)
        fun _ _ _ _ h => congrArg Prod.fst h)

theorem indep {n : ℕ} (s : Finset (V.{u} (n + 2))) :
    ∃ t ⊆ s, (G (n + 2)).IsIndepSet (t : Set _) ∧ (n + 1) * #s ≤ 2 * (n + 3) * #t := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, ∀ v ∈ s, ∀ i, v.1.1 i ≤ m := ⟨_, fun v hv i => (v.1.2.monotone i.le_last).trans
    (le_sup (f := fun v : V (n + 2) => v.1.1 (Fin.last _)) hv)⟩
  have H := sum_le_sum fun (v : V (n + 2)) (hv : v ∈ s) => key (m := m + 1) (f := fun i => (v.1.1 i : Fin (m + 1)))
    fun i j h => v.1.2.injective (by
      simpa [Fin.ext_iff, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hm v hv _))] using h)
  obtain ⟨q, -, hq⟩ := exists_le_of_sum_le (univ_nonempty (α := Perm (Fin (m + 1)) × Fin 2))
    (f := fun _ => (n + 1) * #s) (g := fun q => 2 * (n + 3) * #(s.filter fun v : V (n + 2) =>
      (argmin fun i : Fin (n + 2) => q.1 (v.1.1 i.castSucc)).1 % 2 = q.2 ∧
        (argmin fun i : Fin (n + 2) => q.1 (v.1.1 i.succ)).1 % 2 ≠ q.2)) (by
    rw [sum_const, ← mul_sum] at H
    rw [sum_const, ← mul_sum]
    simp only [card_filter] at H ⊢
    rw [sum_comm] at H
    simp only [smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin] at H ⊢
    nlinarith [H])
  exact ⟨_, filter_subset _ _, fun v hv w hw _ h => h.elim
    (fun h => (mem_filter.1 hv).2.2 (by simp only [h.2]; exact (mem_filter.1 hw).2.1))
    fun h => (mem_filter.1 hw).2.2 (by simp only [h.2]; exact (mem_filter.1 hv).2.1), hq⟩

end Erdos750Shift

theorem OMA.solution : type_of% @Erdos750.erdos_750.variants.epsilon := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨_, Erdos750Shift.G (n + 2), ?_, fun m S hm hS => ?_⟩
  · by_contra h
    obtain ⟨k, ⟨c⟩⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.1 h
    exact Erdos750Shift.chi _ c
  obtain ⟨s, rfl⟩ := (show S.Finite from Set.finite_of_ncard_pos (by omega)).exists_finset_coe
  obtain ⟨t, hts, ht, h⟩ := Erdos750Shift.indep s
  refine ⟨t, coe_subset.2 hts, ht, ?_⟩
  rw [Set.ncard_coe_finset] at hS ⊢
  subst hS
  have h1 : (1 : ℝ) < n * ε := by exact_mod_cast (div_lt_iff₀ hε).1 hn
  have h2 : ((n + 1 : ℕ) : ℝ) * #s ≤ 2 * (n + 3 : ℕ) * #t := by exact_mod_cast h
  rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
  push_cast at *
  nlinarith [mul_le_mul_of_nonneg_right h1.le (Nat.cast_nonneg (α := ℝ) #s),
    mul_nonneg ε.2 (Nat.cast_nonneg (α := ℝ) #s), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
