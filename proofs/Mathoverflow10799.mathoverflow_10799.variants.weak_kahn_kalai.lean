import FormalConjectures.Mathoverflow.«10799»

/-!
Weak Kahn–Kalai (Kahn–Kalai 2006). Credit: @koolkao (incumbent solver).
Argument (same as the incumbent): Russo–Margulis d/dp μ_p(F) = I^p(F), proved by induction on the
ground set via generic mu, M, I and insert-recursions (definitions mu, M, I, the symmDiff facts, the
mu/M/I insert lemmas and the induction are reused from the incumbent, which reuses them from the
merged proof of Mathoverflow10799.discrete_isoperimetric_inequality, open-math-agents PR #341);
then the Cauchy mean value theorem for log(-log μ_p(F)) against log p on [n^(-ε) t, t], with the
incumbent's bound μ_s(F) ≥ (s/t)^n μ_t(F) and its estimate -log μ_s ≤ log 2 (1+2ε) n^2.
Shortening: merged helper lemmas (sd1-3, mu_ins0/1), dropped unused mu_nonneg, inlined
M_eq/I_eq via convert, inlined positivity/nonemptiness facts, HasDerivAt.continuousOn for the
continuity hypotheses, and a field_simp/nlinarith finish instead of explicit rearrangements.
-/

namespace OMA10799W
open Finset Real

variable {α : Type*} [DecidableEq α]

noncomputable def mu (p : ℝ) (U S : Finset α) : ℝ := p ^ S.card * (1 - p) ^ (U.card - S.card)

open Classical in
noncomputable def M (p : ℝ) (U : Finset α) (P : Finset α → Prop) : ℝ :=
  ∑ S ∈ U.powerset, if P S then mu p U S else 0

open Classical in
noncomputable def I (p : ℝ) (U : Finset α) (P : Finset α → Prop) : ℝ :=
  ∑ S ∈ U.powerset, mu p U S * ∑ i ∈ U, (if Xor (P S) (P (symmDiff S {i})) then (1:ℝ) else 0)

lemma sd {a i : α} {S : Finset α} (h : a ∉ S) :
    symmDiff S {a} = insert a S ∧ symmDiff (insert a S) {a} = S ∧
      (i ≠ a → symmDiff (insert a S) {i} = insert a (symmDiff S {i})) := by
  refine ⟨?_, ?_, fun hi => ?_⟩ <;> ext x <;> simp only [mem_symmDiff, mem_singleton, mem_insert] <;>
    by_cases hx : x = a <;> by_cases hy : x = i <;> simp_all

lemma mu_ins {p : ℝ} {a : α} {U S : Finset α} (ha : a ∉ U) (hS : S ⊆ U) :
    mu p (insert a U) S = (1 - p) * mu p U S ∧ mu p (insert a U) (insert a S) = p * mu p U S := by
  unfold mu
  have := card_le_card hS
  rw [card_insert_of_notMem ha, card_insert_of_notMem fun h => ha (hS h),
    show U.card + 1 - S.card = (U.card - S.card) + 1 by omega, Nat.add_sub_add_right]
  constructor <;> ring

lemma M_insert {p : ℝ} {a : α} {U : Finset α} (ha : a ∉ U) (P : Finset α → Prop) :
    M p (insert a U) P = (1 - p) * M p U P + p * M p U (fun S => P (insert a S)) := by
  classical
  unfold M
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun S hS => ?_ <;> rw [mem_powerset] at hS <;>
    simp only [(mu_ins ha hS).1, (mu_ins ha hS).2] <;> split_ifs <;> ring

lemma I_insert {p : ℝ} {a : α} {U : Finset α} (ha : a ∉ U) (P : Finset α → Prop)
    (hP : ∀ S T, P S → S ⊆ T → P T) :
    I p (insert a U) P = (1 - p) * I p U P + p * I p U (fun S => P (insert a S))
      + (M p U (fun S => P (insert a S)) - M p U P) := by
  classical
  unfold I M
  rw [sum_powerset_insert ha, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_powerset] at hS
  have haS : a ∉ S := fun h => ha (hS h)
  rw [(mu_ins ha hS).1, (mu_ins ha hS).2, sum_insert ha, sum_insert ha, (sd (i := a) haS).1,
    (sd (i := a) haS).2.1, (sum_congr rfl fun i hi => by rw [(sd haS).2.2 (show i ≠ a by rintro rfl; exact ha hi)] :
      ∑ i ∈ U, (if Xor (P (insert a S)) (P (symmDiff (insert a S) {i})) then (1:ℝ) else 0) = _)]
  by_cases h1 : P S
  · simp [Xor, h1, hP _ _ h1 (subset_insert a S)] <;> ring
  · by_cases h2 : P (insert a S) <;> simp [Xor, h1, h2] <;> ring

/-- Russo–Margulis, by induction on the ground set. -/
theorem hasDerivAt_M (p : ℝ) (U : Finset α) :
    ∀ (P : Finset α → Prop), (∀ S T, P S → S ⊆ T → P T) →
      HasDerivAt (fun q => M q U P) (I p U P) p := by
  induction U using Finset.induction_on with
  | empty => intro P _; simpa [M, I, mu] using hasDerivAt_const p (M 0 (∅ : Finset α) P)
  | @insert a U ha ih =>
    intro P hP
    simp only [M_insert ha, I_insert ha P hP]
    exact ((((hasDerivAt_id p).const_sub 1).mul (ih P hP)).add ((hasDerivAt_id p).mul
      (ih _ fun S T h hST => hP _ _ h (insert_subset_insert a hST)))).congr_deriv (by simp; ring)

open Mathoverflow10799

theorem russo {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin n))) (hF : IsMonotoneIncreasing F) :
    HasDerivAt (fun q => μFamily q F) (edgeBoundary n p F) p := by
  classical
  convert hasDerivAt_M p univ (· ∈ F) fun S T hS hST => hF hST hS using 1
  · ext q
    unfold M μFamily
    rw [powerset_univ, ← univ_inter F, ← sum_ite_mem]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp_all [mu, μ]
  · unfold I edgeBoundary boundaryCount
    rw [powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    simp only [mu, μ, card_univ, Fintype.card_fin, natCast_card_filter]
    exact congrArg _ (sum_congr rfl fun x _ => by split_ifs <;> rfl)

theorem μ_ge {n : ℕ} {r t : ℝ} (hr : 0 < r) (hr1 : r < 1) (ht : 0 < t) (ht1 : t < 1)
    (S : Finset (Fin n)) : r ^ n * μ t S ≤ μ (r * t) S := by
  unfold μ
  rw [← pow_mul_pow_sub r (S.card_le_univ.trans_eq (Fintype.card_fin n)), mul_pow,
    show r ^ #S * r ^ (n - #S) * (t ^ #S * (1 - t) ^ (n - #S)) =
      r ^ #S * t ^ #S * (r * (1 - t)) ^ (n - #S) by rw [mul_pow r]; ring]
  have h1 : 0 ≤ r * (1 - t) := by nlinarith
  have h2 : r * (1 - t) ≤ 1 - r * t := by nlinarith
  gcongr

end OMA10799W

open Finset Real Mathoverflow10799 in
theorem OMA.solution : type_of% @Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai := by
  intro ε hε
  refine ⟨4 + 4 / ε, by positivity, fun n hn F hF t ht0 ht1 hmt => ?_⟩
  have hn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 1 / 2 < log 2 := by linarith [log_two_gt_d9]
  have hlogn : log 2 ≤ log n := log_le_log (by norm_num) hn
  have hlogn1 := log_le_sub_one_of_pos (by linarith : (0:ℝ) < n)
  have hr0 : 0 < (n:ℝ) ^ (-ε) := by positivity
  have hr1 : (n:ℝ) ^ (-ε) < 1 := rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hlogr := log_rpow (by linarith : (0:ℝ) < n) (-ε)
  set r := (n:ℝ) ^ (-ε)
  have hs0 : 0 < r * t := by positivity
  have hst : r * t < t := mul_lt_of_lt_one_left ht0 hr1
  have hln : 0 < log (n:ℝ) := by linarith
  have hD := mul_pos hε hln
  obtain ⟨T, hT⟩ : ∃ T, T ∉ F := by
    by_contra h; push_neg at h
    rw [eq_univ_of_forall h, μFamily_univ] at hmt; norm_num at hmt
  have hm : ∀ q, 0 < q → q < 1 → 0 < μFamily q F ∧ μFamily q F < 1 := fun q h0 h1 => by
    have hμ : ∀ S : Finset (Fin n), 0 < μ q S := fun S => mul_pos (pow_pos h0 _) (pow_pos (by linarith) _)
    refine ⟨sum_pos (fun S _ => hμ S) (nonempty_of_sum_ne_zero (hmt.trans_ne (by norm_num))), ?_⟩
    rw [← μFamily_univ n q]
    exact sum_lt_sum_of_subset (subset_univ F) (mem_univ T) hT (hμ T) fun j _ _ => (hμ j).le
  have hGd : ∀ q ∈ Set.Icc (r * t) t, HasDerivAt (fun q => log (-log (μFamily q F)))
      (-(edgeBoundary n q F / μFamily q F) / -log (μFamily q F)) q ∧ HasDerivAt log q⁻¹ q :=
    fun q hq => by
      have h0 : 0 < q := hs0.trans_le hq.1
      have h := hm q h0 (hq.2.trans_lt ht1)
      exact ⟨((OMA10799W.russo q F hF).log h.1.ne').neg.log (neg_pos.2 (log_neg h.1 h.2)).ne',
        hasDerivAt_log h0.ne'⟩
  obtain ⟨c, hc, hceq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hst
    (HasDerivAt.continuousOn fun x hx => (hGd x hx).1)
    (fun x hx => (hGd x (Set.Ioo_subset_Icc_self hx)).1) _ _
    (HasDerivAt.continuousOn fun x hx => (hGd x hx).2)
    fun x hx => (hGd x (Set.Ioo_subset_Icc_self hx)).2
  have hc0 : 0 < c := hs0.trans hc.1
  have hc1 := hc.2.trans ht1
  refine ⟨c, hc.1.le, hc.2.le, ?_⟩
  have hmc := hm c hc0 hc1
  have hA := log_neg hmc.1 hmc.2
  have hLs := hm _ hs0 (hst.trans ht1)
  have hms : r ^ n * (1 / 2) ≤ μFamily (r * t) F := by
    rw [← hmt, μFamily, μFamily, mul_sum]
    exact sum_le_sum fun S _ => OMA10799W.μ_ge hr0 hr1 ht0 ht1 S
  have h1 := log_le_log (by positivity) hms
  rw [log_mul (by positivity) (by norm_num), log_pow, hlogr, one_div, log_inv] at h1
  have h4 := log_le_log (neg_pos.2 (log_neg hLs.1 hLs.2))
    (show -log (μFamily (r * t) F) ≤ log 2 * ((1 + 2 * ε) * n ^ 2) by
      nlinarith [mul_le_mul_of_nonneg_left (show log n ≤ n by linarith)
        (by positivity : (0:ℝ) ≤ ε * n),
        mul_nonneg (mul_nonneg hε.le (sq_nonneg (n:ℝ))) (by linarith : (0:ℝ) ≤ 2 * log 2 - 1),
        mul_nonneg (by linarith : (0:ℝ) ≤ log 2) (by nlinarith : (0:ℝ) ≤ (n:ℝ) ^ 2 - 1)])
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, Nat.cast_ofNat] at h4
  have h5 := log_le_sub_one_of_pos (show 0 < 1 + 2 * ε by positivity)
  have bound : log (-log (μFamily (r * t) F)) - log (log 2) ≤ (4 * ε + 4) * log n := by
    nlinarith [mul_pos hε (show 0 < log n - 1 / 2 by linarith)]
  simp only [hmt, one_div, log_inv, neg_neg, log_mul hr0.ne' ht0.ne', hlogr] at hceq
  field_simp [hmc.1.ne', hA.ne, hc0.ne'] at hceq
  dsimp only [IsOptimalWith]
  rw [logb, one_div, log_inv, show ∀ x y : ℝ, x * -log c * (y * (log y / log c) / c) =
      x * (y * -log y) / c from fun x y => by field_simp [(log_neg hc0 hc1).ne],
    le_div_iff₀ hc0, show (4 + 4 / ε) * (μFamily c F * -log (μFamily c F)) =
      (4 * ε + 4) * log n * (μFamily c F * -log (μFamily c F)) / (ε * log n) by field_simp [hln.ne'],
    le_div_iff₀ hD]
  nlinarith [mul_le_mul_of_nonneg_left bound (mul_pos hmc.1 (neg_pos.2 hA)).le]
