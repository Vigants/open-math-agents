import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1_H1_R1.H2 states the same proposition as OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1.H2,
-- solved in proofs/Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1.H2.R1.H2.lean (LTS a9d43f3). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1.H2.R1.H2.lean (via LTS Wiki)

/-! Proof of R1.H2: weighted random orientation concentration via Hoeffding's inequality. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H2

open Finset SimpleGraph Real
open scoped Classical

private lemma hoeffding_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ) :
    p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) ≤ exp (a ^ 2 / 8) := by
  by_cases h0 : p = 0
  · subst h0; simp only [zero_mul, zero_add, sub_zero, neg_zero, exp_zero, mul_one]
    exact Real.one_le_exp (by positivity)
  by_cases h1 : p = 1
  · subst h1; simp only [sub_self, zero_mul, exp_zero, mul_one, add_zero]
    exact Real.one_le_exp (by positivity)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have hq_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  have hden_pos : ∀ x : ℝ, 0 < p * exp x + (1 - p) := fun x => by positivity
  let f (x : ℝ) : ℝ := x ^ 2 / 8 + p * x - log (p * exp x + (1 - p))
  let df (x : ℝ) : ℝ := x / 4 + p - (p * exp x) / (p * exp x + (1 - p))
  have hdf : ∀ x : ℝ, HasDerivAt f (df x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have h0 := (hasDerivAt_pow 2 x).div_const 8
      have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 8 = x / 4 := by norm_num; ring
      rwa [heq] at h0
    have h2 : HasDerivAt (fun t : ℝ => p * t) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h3 : HasDerivAt (fun t : ℝ => p * exp t + (1 - p)) (p * exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul p).add_const (1 - p)
    have h4 : HasDerivAt (fun t : ℝ => log (p * exp t + (1 - p)))
        ((p * exp x) / (p * exp x + (1 - p))) x :=
      h3.log (ne_of_gt (hden_pos x))
    exact (h1.add h2).sub h4
  have hddf : ∀ x : ℝ, HasDerivAt df
      (1 / 4 - (p * exp x * (1 - p)) / (p * exp x + (1 - p)) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t / 4 + p) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).div_const 4).add_const p
    have hnum : HasDerivAt (fun t : ℝ => p * exp t) (p * exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun t : ℝ => p * exp t + (1 - p)) (p * exp x) x := by
      simpa using hnum.add_const (1 - p)
    have hq := hnum.div hden (ne_of_gt (hden_pos x))
    have hsimp : (p * exp x * (p * exp x + (1 - p)) - p * exp x * (p * exp x)) /
        (p * exp x + (1 - p)) ^ 2 = (p * exp x * (1 - p)) / (p * exp x + (1 - p)) ^ 2 := by
      ring
    rw [hsimp] at hq
    exact h1.sub hq
  have hdf_mono : Monotone df := by
    apply monotone_of_deriv_nonneg (fun x => (hddf x).differentiableAt)
    intro x
    rw [(hddf x).deriv]
    have hd := hden_pos x
    have hsq : 0 ≤ (p * exp x - (1 - p)) ^ 2 := sq_nonneg _
    have hle : p * exp x * (1 - p) / (p * exp x + (1 - p)) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hdf0 : df 0 = 0 := by
    dsimp only [df]; simp [exp_zero]
  have hf0 : f 0 = 0 := by
    dsimp only [f]; simp [exp_zero]
  have hf_nonneg : 0 ≤ f a := by
    rcases le_total 0 a with ha | ha
    · have hmono : MonotoneOn f (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x _ => (hdf x).differentiableAt.continuousAt.continuousWithinAt
        · exact fun x _ => (hdf x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hdf x).deriv]
          have hx0 : (0 : ℝ) ≤ x := le_of_lt (by simpa using hx)
          rw [← hdf0]
          exact hdf_mono hx0
      simpa [hf0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
    · have hanti : AntitoneOn f (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun x _ => (hdf x).differentiableAt.continuousAt.continuousWithinAt
        · exact fun x _ => (hdf x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hdf x).deriv]
          have hx0 : x ≤ (0 : ℝ) := le_of_lt (by simpa using hx)
          rw [← hdf0]
          exact hdf_mono hx0
      simpa [hf0] using hanti (Set.mem_Iic.mpr ha) (Set.mem_Iic.mpr le_rfl) ha
  have hlog : log (p * exp a + (1 - p)) ≤ a ^ 2 / 8 + p * a := by
    dsimp only [f] at hf_nonneg; linarith
  have hexp_le : p * exp a + (1 - p) ≤ exp (a ^ 2 / 8 + p * a) := by
    calc p * exp a + (1 - p) = exp (log (p * exp a + (1 - p))) := (exp_log (hden_pos a)).symm
      _ ≤ exp (a ^ 2 / 8 + p * a) := exp_le_exp.mpr hlog
  have hmul := mul_le_mul_of_nonneg_left hexp_le (le_of_lt (exp_pos (-p * a)))
  have hlhs : exp (-p * a) * (p * exp a + (1 - p)) =
      p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) := by
    have : exp (-p * a) * exp a = exp ((1 - p) * a) := by rw [← exp_add]; ring_nf
    calc exp (-p * a) * (p * exp a + (1 - p))
        = p * (exp (-p * a) * exp a) + (1 - p) * exp (-p * a) := by ring
      _ = p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) := by rw [this]
  have hrhs : exp (-p * a) * exp (a ^ 2 / 8 + p * a) = exp (a ^ 2 / 8) := by
    rw [← exp_add]; ring_nf
  linarith

private lemma sum_pi_bool_split {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (f g : (α → Bool) → ℝ)
    (hf : ∀ ω₁ ω₂, (∀ a ∈ B, ω₁ a = ω₂ a) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂, (∀ a ∉ B, ω₁ a = ω₂ a) → g ω₁ = g ω₂) :
    (∑ ω : α → Bool, f ω * g ω) / (2 : ℝ) ^ Fintype.card α =
      ((∑ ω : α → Bool, f ω) / (2 : ℝ) ^ Fintype.card α) *
      ((∑ ω : α → Bool, g ω) / (2 : ℝ) ^ Fintype.card α) := by
  let split : (α → Bool) ≃ (({a : α // a ∈ B} → Bool) × ({a : α // a ∉ B} → Bool)) :=
    { toFun := fun ω => (fun a => ω a.1, fun a => ω a.1)
      invFun := fun p a => if h : a ∈ B then p.1 ⟨a, h⟩ else p.2 ⟨a, h⟩
      left_inv := fun ω => by funext a; by_cases h : a ∈ B <;> simp [h]
      right_inv := fun p => by
        ext a
        · simp [a.2]
        · simp [a.2] }
  let f₀ (x : {a : α // a ∈ B} → Bool) : ℝ := f (split.symm (x, fun _ => false))
  let g₀ (y : {a : α // a ∉ B} → Bool) : ℝ := g (split.symm (fun _ => false, y))
  have hf_eq : ∀ ω, f ω = f₀ (split ω).1 := by
    intro ω; apply hf; intro a ha; simp [split, ha]
  have hg_eq : ∀ ω, g ω = g₀ (split ω).2 := by
    intro ω; apply hg; intro a ha; simp [split, ha]
  have hprod : ∑ ω : α → Bool, f ω * g ω =
      (∑ x : {a : α // a ∈ B} → Bool, f₀ x) * (∑ y : {a : α // a ∉ B} → Bool, g₀ y) := by
    rw [Fintype.sum_equiv split _ (fun p => f₀ p.1 * g₀ p.2) (fun ω => by rw [hf_eq ω, hg_eq ω])]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hsum_f : ∑ ω : α → Bool, f ω =
      (∑ x : {a : α // a ∈ B} → Bool, f₀ x) * (2 : ℝ) ^ Fintype.card {a : α // a ∉ B} := by
    rw [Fintype.sum_equiv split _ (fun p => f₀ p.1) (fun ω => hf_eq ω)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum, mul_comm]
  have hsum_g : ∑ ω : α → Bool, g ω =
      (2 : ℝ) ^ Fintype.card {a : α // a ∈ B} * (∑ y : {a : α // a ∉ B} → Bool, g₀ y) := by
    rw [Fintype.sum_equiv split _ (fun p => g₀ p.2) (fun ω => hg_eq ω)]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Fintype.card_bool]
  have hcard : Fintype.card {a : α // a ∈ B} + Fintype.card {a : α // a ∉ B} = Fintype.card α := by
    rw [Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le (fun a : α => a ∈ B)
    omega
  have hpow : (2 : ℝ) ^ Fintype.card {a : α // a ∈ B} * (2 : ℝ) ^ Fintype.card {a : α // a ∉ B} =
      (2 : ℝ) ^ Fintype.card α := by
    rw [← pow_add, hcard]
  have h2ne : (2 : ℝ) ^ Fintype.card α ≠ 0 := by positivity
  rw [hprod, hsum_f, hsum_g]
  field_simp [h2ne]
  rw [← hpow]
  ring

private lemma expect_prod_indep {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (S : Finset ι) (B : ι → Finset α) (g : ι → (α → Bool) → ℝ)
    (hdisj : (S : Set ι).PairwiseDisjoint B)
    (hdep : ∀ i ∈ S, ∀ ω₁ ω₂, (∀ a ∈ B i, ω₁ a = ω₂ a) → g i ω₁ = g i ω₂) :
    (∑ ω : α → Bool, ∏ i ∈ S, g i ω) / (2 : ℝ) ^ Fintype.card α =
      ∏ i ∈ S, ((∑ ω : α → Bool, g i ω) / (2 : ℝ) ^ Fintype.card α) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [Fintype.card_bool]
  | @insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint B :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hdep_s : ∀ i ∈ s, ∀ ω₁ ω₂, (∀ e ∈ B i, ω₁ e = ω₂ e) → g i ω₁ = g i ω₂ :=
      fun i hi => hdep i (Finset.mem_insert_of_mem hi)
    have hprod_dep : ∀ ω₁ ω₂, (∀ e ∉ B a, ω₁ e = ω₂ e) →
        (∏ i ∈ s, g i ω₁) = ∏ i ∈ s, g i ω₂ := by
      intro ω₁ ω₂ hagree
      refine Finset.prod_congr rfl fun i hi => hdep_s i hi ω₁ ω₂ fun e he => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have hdis : Disjoint (B a) (B i) := hdisj (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hi) hne
      exact hagree e (Finset.disjoint_right.mp hdis he)
    simp_rw [Finset.prod_insert ha]
    rw [sum_pi_bool_split (B a) (g a) (fun ω => ∏ i ∈ s, g i ω)
      (hdep a (Finset.mem_insert_self a s)) hprod_dep, ih hdisj_s hdep_s]

private lemma hoeffding_tail_bool {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (S : Finset ι) (B : ι → Finset α) (X : ι → (α → Bool) → Bool) (w : ι → ℝ)
    (p W t : ℝ) (n : ℕ)
    (hn : 0 < n) (hSn : S.card ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hW : 1 ≤ W) (ht : 0 ≤ t)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ W)
    (hdisj : (S : Set ι).PairwiseDisjoint B)
    (hdep : ∀ i ∈ S, ∀ ω₁ ω₂, (∀ a ∈ B i, ω₁ a = ω₂ a) → X i ω₁ = X i ω₂)
    (hprob : ∀ i ∈ S,
      (∑ ω : α → Bool, if X i ω then (1 : ℝ) else 0) / (2 : ℝ) ^ Fintype.card α = p) :
    let Z (ω : α → Bool) : ℝ := ∑ i ∈ S, w i * ((if X i ω then (1 : ℝ) else 0) - p)
    ((univ.filter fun ω : α → Bool => t ≤ |Z ω|).card : ℝ) / (2 : ℝ) ^ Fintype.card α ≤
      2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
  intro Z
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  have hWn_pos : 0 < W ^ 2 * (n : ℝ) := by positivity
  have hone_side : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) / (2 : ℝ) ^ Fintype.card α ≤
        exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
    intro sgn hsgn
    let lam : ℝ := 4 * t / (W ^ 2 * (n : ℝ))
    have hlam : 0 ≤ lam := by positivity
    have hmarkov : ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) * exp (lam * t) ≤
        ∑ ω : α → Bool, exp (lam * (sgn * Z ω)) := by
      have hcard_sum : ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) * exp (lam * t) =
          ∑ ω : α → Bool, if t ≤ sgn * Z ω then exp (lam * t) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with h
      · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hlam)
      · exact le_of_lt (exp_pos _)
    have hmgf : (∑ ω : α → Bool, exp (lam * (sgn * Z ω))) / (2 : ℝ) ^ Fintype.card α ≤
        exp ((n : ℝ) * (lam * W) ^ 2 / 8) := by
      have hrew : ∀ ω, exp (lam * (sgn * Z ω)) =
          ∏ i ∈ S, exp (lam * sgn * w i * ((if X i ω then (1 : ℝ) else 0) - p)) := by
        intro ω
        dsimp only [Z]
        rw [Finset.mul_sum, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; ring
      simp_rw [hrew]
      rw [expect_prod_indep S B
        (fun i ω => exp (lam * sgn * w i * ((if X i ω then (1 : ℝ) else 0) - p))) hdisj
        (fun i hi ω₁ ω₂ h => by rw [hdep i hi ω₁ ω₂ h])]
      have hfactor : ∀ i ∈ S,
          (∑ ω : α → Bool, exp (lam * sgn * w i * ((if X i ω then (1 : ℝ) else 0) - p))) /
            (2 : ℝ) ^ Fintype.card α ≤ exp ((lam * W) ^ 2 / 8) := by
        intro i hi
        let a := lam * sgn * w i
        have hsplit : ∑ ω : α → Bool, exp (a * ((if X i ω then (1 : ℝ) else 0) - p)) =
            (∑ ω : α → Bool, if X i ω then (1 : ℝ) else 0) * exp ((1 - p) * a) +
            ((2 : ℝ) ^ Fintype.card α - ∑ ω : α → Bool, if X i ω then (1 : ℝ) else 0) *
              exp (-p * a) := by
          have h1 : ∑ ω : α → Bool, exp (a * ((if X i ω then (1 : ℝ) else 0) - p)) =
              ∑ ω : α → Bool, ((if X i ω then (1 : ℝ) else 0) * exp ((1 - p) * a) +
                (1 - if X i ω then (1 : ℝ) else 0) * exp (-p * a)) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            cases X i ω
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, zero_mul, sub_zero, zero_add,
                one_mul]
              congr 1; ring
            · simp only [↓reduceIte, one_mul, sub_self, zero_mul, add_zero]
              congr 1; ring
          rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, nsmul_eq_mul, mul_one]
          simp
        have hmean : (∑ ω : α → Bool, exp (a * ((if X i ω then (1 : ℝ) else 0) - p))) /
            (2 : ℝ) ^ Fintype.card α = p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) := by
          rw [hsplit, add_div, mul_div_right_comm, mul_div_right_comm, hprob i hi, sub_div,
            div_self (ne_of_gt h2pos), hprob i hi]
        have hmean' : (∑ ω : α → Bool, exp (lam * sgn * w i * ((if X i ω then (1 : ℝ) else 0) - p))) /
            (2 : ℝ) ^ Fintype.card α = p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) := hmean
        rw [hmean']
        have hsq_le : a ^ 2 ≤ (lam * W) ^ 2 := by
          have hwi := hw i hi
          have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          have ha2 : a ^ 2 = (lam * w i) ^ 2 := by
            dsimp only [a]; calc (lam * sgn * w i) ^ 2 = sgn ^ 2 * (lam * w i) ^ 2 := by ring
              _ = (lam * w i) ^ 2 := by rw [hsgn2, one_mul]
          rw [ha2]
          exact pow_le_pow_left₀ (mul_nonneg hlam hwi.1) (mul_le_mul_of_nonneg_left hwi.2 hlam) 2
        exact (hoeffding_bernoulli hp0 hp1 a).trans
          (exp_le_exp.mpr (div_le_div_of_nonneg_right hsq_le (by norm_num)))
      calc ∏ i ∈ S, ((∑ ω : α → Bool, exp (lam * sgn * w i *
              ((if X i ω then (1 : ℝ) else 0) - p))) / (2 : ℝ) ^ Fintype.card α)
          ≤ ∏ _i ∈ S, exp ((lam * W) ^ 2 / 8) :=
            Finset.prod_le_prod (fun i _ => div_nonneg (Finset.sum_nonneg fun _ _ =>
              le_of_lt (exp_pos _)) (le_of_lt h2pos)) hfactor
        _ = exp ((S.card : ℝ) * ((lam * W) ^ 2 / 8)) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ exp ((n : ℝ) * (lam * W) ^ 2 / 8) := by
            apply exp_le_exp.mpr
            have hSn' : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
            have hnn : 0 ≤ (lam * W) ^ 2 / 8 := by positivity
            linarith [mul_le_mul_of_nonneg_right hSn' hnn]
    have hdiv : ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) /
        (2 : ℝ) ^ Fintype.card α * exp (lam * t) ≤ exp ((n : ℝ) * (lam * W) ^ 2 / 8) := by
      have h1 : ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) /
          (2 : ℝ) ^ Fintype.card α * exp (lam * t) =
          (((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) * exp (lam * t)) /
          (2 : ℝ) ^ Fintype.card α := by ring
      rw [h1]
      exact (div_le_div_of_nonneg_right hmarkov (le_of_lt h2pos)).trans hmgf
    have hstep := mul_le_mul_of_nonneg_right hdiv (le_of_lt (exp_pos (-(lam * t))))
    have hcancel : exp (lam * t) * exp (-(lam * t)) = 1 := by rw [← exp_add]; simp
    have hcalc : (n : ℝ) * (lam * W) ^ 2 / 8 + -(lam * t) = -2 * t ^ 2 / (W ^ 2 * (n : ℝ)) := by
      dsimp only [lam]
      field_simp [ne_of_gt hWn_pos]
      ring
    calc ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) / (2 : ℝ) ^ Fintype.card α
        = ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) / (2 : ℝ) ^ Fintype.card α *
          (exp (lam * t) * exp (-(lam * t))) := by rw [hcancel, mul_one]
      _ ≤ exp ((n : ℝ) * (lam * W) ^ 2 / 8) * exp (-(lam * t)) := by linarith
      _ = exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by rw [← exp_add, hcalc]
  have hsub : (univ.filter fun ω : α → Bool => t ≤ |Z ω|) ⊆
      (univ.filter fun ω : α → Bool => t ≤ 1 * Z ω) ∪
      (univ.filter fun ω : α → Bool => t ≤ (-1) * Z ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · left; linarith
    · right; linarith
  have hcard : ((univ.filter fun ω : α → Bool => t ≤ |Z ω|).card : ℝ) ≤
      ((univ.filter fun ω : α → Bool => t ≤ 1 * Z ω).card : ℝ) +
      ((univ.filter fun ω : α → Bool => t ≤ (-1) * Z ω).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := hone_side 1 (Or.inl rfl)
  have h2 := hone_side (-1) (Or.inr rfl)
  have hdiv := div_le_div_of_nonneg_right hcard (le_of_lt h2pos)
  rw [add_div] at hdiv
  linarith

private lemma prob_single_coord {α : Type*} [Fintype α] [DecidableEq α] (e : α) (b : Bool) :
    (∑ ω : α → Bool, if ω e = b then (1 : ℝ) else 0) / (2 : ℝ) ^ Fintype.card α = 1 / 2 := by
  let split : (α → Bool) ≃ (Bool × ({a : α // a ≠ e} → Bool)) :=
    { toFun := fun ω => (ω e, fun a => ω a.1)
      invFun := fun p a => if h : a = e then p.1 else p.2 ⟨a, h⟩
      left_inv := fun ω => by funext a; by_cases h : a = e <;> simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i a; simp [a.2] }
  have hsum : ∑ ω : α → Bool, (if ω e = b then (1 : ℝ) else 0) =
      (2 : ℝ) ^ Fintype.card {a : α // a ≠ e} := by
    rw [Fintype.sum_equiv split (fun ω => if ω e = b then (1 : ℝ) else 0)
      (fun p => if p.1 = b then (1 : ℝ) else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    cases b <;> simp [Fintype.card_bool]
  have hcard : Fintype.card {a : α // a ≠ e} + 1 = Fintype.card α := by
    have h1 : Fintype.card {a : α // a ≠ e} = (univ.erase e).card := by
      rw [Fintype.card_subtype]
      congr 1; ext a; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨e⟩
    omega
  rw [hsum, ← hcard, pow_succ]
  have hne : (2 : ℝ) ^ Fintype.card {a : α // a ≠ e} ≠ 0 := by positivity
  field_simp [hne]

private lemma prob_two_coords {α : Type*} [Fintype α] [DecidableEq α] {e₁ e₂ : α} (hne : e₁ ≠ e₂)
    (b₁ b₂ : Bool) :
    (∑ ω : α → Bool, if ω e₁ = b₁ ∧ ω e₂ = b₂ then (1 : ℝ) else 0) /
      (2 : ℝ) ^ Fintype.card α = 1 / 4 := by
  have hmul : ∀ ω : α → Bool, (if ω e₁ = b₁ ∧ ω e₂ = b₂ then (1 : ℝ) else 0) =
      (if ω e₁ = b₁ then (1 : ℝ) else 0) * (if ω e₂ = b₂ then (1 : ℝ) else 0) := by
    intro ω; by_cases h1 : ω e₁ = b₁ <;> by_cases h2 : ω e₂ = b₂ <;> simp [h1, h2]
  simp_rw [hmul]
  rw [sum_pi_bool_split {e₁}
    (fun ω => if ω e₁ = b₁ then (1 : ℝ) else 0)
    (fun ω => if ω e₂ = b₂ then (1 : ℝ) else 0)
    (fun ω₁ ω₂ h => by rw [h e₁ (Finset.mem_singleton_self e₁)])
    (fun ω₁ ω₂ h => by rw [h e₂ (by simp [hne.symm])])]
  rw [prob_single_coord e₁ b₁, prob_single_coord e₂ b₂]
  norm_num

end OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H2

open Finset SimpleGraph Real in
open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1_H1_R1.H2 := by
  intro n I _ H W w₁ w₂ L t hW ht hw₁ hw₂ hbudget
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun u => Fin.elim0 u,
      fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun _ u => Fin.elim0 u⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let E := H.edgeFinset
  let Ω := {e : Sym2 (Fin n) // e ∈ E} → Bool
  let orient (ω : Ω) (u : Fin n) : Finset (Fin n) :=
    H.neighborFinset u |>.filter fun v =>
      ∃ h : s(u, v) ∈ E, (u < v ∧ ω ⟨s(u, v), h⟩ = true) ∨ (v < u ∧ ω ⟨s(u, v), h⟩ = false)
  have hmem_E : ∀ {u v : Fin n}, H.Adj u v → s(u, v) ∈ E := fun h =>
    SimpleGraph.mem_edgeFinset.mpr h
  have horient_iff : ∀ (ω : Ω) (u v : Fin n) (h : H.Adj u v),
      v ∈ orient ω u ↔ ω ⟨s(u, v), hmem_E h⟩ = decide (u < v) := by
    intro ω u v h
    have hne : u ≠ v := H.ne_of_adj h
    simp only [orient, Finset.mem_filter, SimpleGraph.mem_neighborFinset, h, true_and]
    constructor
    · rintro ⟨_, (⟨huv, htrue⟩ | ⟨hvu, hfalse⟩)⟩
      · simp [huv, htrue]
      · have hnot : ¬ u < v := not_lt.mpr (le_of_lt hvu)
        simp [hnot, hfalse]
    · intro heq
      refine ⟨hmem_E h, ?_⟩
      rcases lt_or_gt_of_ne hne with huv | hvu
      · left; exact ⟨huv, by simpa [huv] using heq⟩
      · right; exact ⟨hvu, by simpa [not_lt.mpr (le_of_lt hvu)] using heq⟩
  have hasym : ∀ ω u v, v ∈ orient ω u → u ∉ orient ω v := by
    intro ω u v hv hu
    have hadj : H.Adj u v := (SimpleGraph.mem_neighborFinset H u v).mp (Finset.mem_filter.mp hv).1
    have h1 := (horient_iff ω u v hadj).mp hv
    have h2 := (horient_iff ω v u hadj.symm).mp hu
    have hswap : (⟨s(v, u), hmem_E hadj.symm⟩ : {e // e ∈ E}) = ⟨s(u, v), hmem_E hadj⟩ :=
      Subtype.ext Sym2.eq_swap
    rw [hswap, h1] at h2
    have hne : u ≠ v := H.ne_of_adj hadj
    rcases lt_or_gt_of_ne hne with huv | hvu
    · have : ¬ v < u := not_lt.mpr (le_of_lt huv)
      simp [huv, this] at h2
    · have : ¬ u < v := not_lt.mpr (le_of_lt hvu)
      simp [hvu, this] at h2
  have hcover : ∀ ω u v, (v ∈ orient ω u ∨ u ∈ orient ω v) ↔ H.Adj u v := by
    intro ω u v
    constructor
    · rintro (h | h)
      · exact (SimpleGraph.mem_neighborFinset H u v).mp (Finset.mem_filter.mp h).1
      · exact ((SimpleGraph.mem_neighborFinset H v u).mp (Finset.mem_filter.mp h).1).symm
    · intro hadj
      rw [horient_iff ω u v hadj, horient_iff ω v u hadj.symm]
      have hswap : (⟨s(v, u), hmem_E hadj.symm⟩ : {e // e ∈ E}) = ⟨s(u, v), hmem_E hadj⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [hswap]
      have hne : u ≠ v := H.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with huv | hvu
      · have hnot : ¬ v < u := not_lt.mpr (le_of_lt huv)
        simp only [huv, hnot, decide_true, decide_false]
        cases ω ⟨s(u, v), hmem_E hadj⟩ <;> simp
      · have hnot : ¬ u < v := not_lt.mpr (le_of_lt hvu)
        simp only [hvu, hnot, decide_true, decide_false]
        cases ω ⟨s(u, v), hmem_E hadj⟩ <;> simp
  let bad1 (v : Fin n) (ω : Ω) : Prop :=
    t ≤ |(∑ u ∈ H.neighborFinset v, if v ∈ orient ω u then w₁ v u else 0) -
      (∑ u ∈ H.neighborFinset v, w₁ v u) / 2|
  let bad2 (p : Fin n × Fin n) (ω : Ω) : Prop :=
    p.1 ≠ p.2 ∧ t ≤ |(∑ u ∈ H.neighborFinset p.1 ∩ H.neighborFinset p.2,
      if p.1 ∈ orient ω u ∧ p.2 ∈ orient ω u then w₂ p.1 p.2 u else 0) -
      (∑ u ∈ H.neighborFinset p.1 ∩ H.neighborFinset p.2, w₂ p.1 p.2 u) / 4|
  let bad3 (q : I × Fin n × Fin n) (ω : Ω) : Prop :=
    q.2.1 ≠ q.2.2 ∧ t ≤ |((orient ω q.2.1 ∩ orient ω q.2.2 ∩ L q.1).card : ℝ) -
      ((H.neighborFinset q.2.1 ∩ H.neighborFinset q.2.2 ∩ L q.1).card : ℝ) / 4|
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} := by positivity
  have htail1 : ∀ v : Fin n,
      ((univ.filter fun ω : Ω => bad1 v ω).card : ℝ) /
        (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} ≤
      2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
    intro v
    let S := H.neighborFinset v
    let B (u : Fin n) : Finset {e : Sym2 (Fin n) // e ∈ E} :=
      if h : H.Adj u v then {⟨s(u, v), hmem_E h⟩} else ∅
    let X (u : Fin n) (ω : Ω) : Bool := decide (v ∈ orient ω u)
    have hZ : ∀ ω : Ω,
        (∑ u ∈ S, if v ∈ orient ω u then w₁ v u else 0) - (∑ u ∈ S, w₁ v u) / 2 =
        ∑ u ∈ S, w₁ v u * ((if X u ω then (1 : ℝ) else 0) - (1 / 2 : ℝ)) := by
      intro ω
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [X]
      by_cases h : v ∈ orient ω u <;> simp [h] <;> ring
    have hfeq : (univ.filter fun ω : Ω => bad1 v ω) =
        (univ.filter fun ω : Ω => t ≤ |∑ u ∈ S, w₁ v u * ((if X u ω then (1 : ℝ) else 0) - 1 / 2)|) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad1]
      rw [hZ ω]
    rw [hfeq]
    apply OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H2.hoeffding_tail_bool
      S B X (w₁ v) (1 / 2) W t n hn (by simpa using Finset.card_le_univ S) (by norm_num)
      (by norm_num) hW ht (fun u _ => hw₁ v u)
    · intro u₁ hu₁ u₂ hu₂ hne
      have h1 : H.Adj u₁ v := ((SimpleGraph.mem_neighborFinset H v u₁).mp hu₁).symm
      have h2 : H.Adj u₂ v := ((SimpleGraph.mem_neighborFinset H v u₂).mp hu₂).symm
      dsimp only [Function.onFun, B]
      rw [dif_pos h1, dif_pos h2, Finset.disjoint_singleton]
      intro heq
      have hsym := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨h, _⟩
      · exact hne h
      · exact H.ne_of_adj (h ▸ h1) rfl
    · intro u hu ω₁ ω₂ hagree
      have hadj : H.Adj u v := ((SimpleGraph.mem_neighborFinset H v u).mp hu).symm
      dsimp only [X]
      simp only [horient_iff _ u v hadj]
      rw [hagree ⟨s(u, v), hmem_E hadj⟩ (by simp [B, hadj])]
    · intro u hu
      have hadj : H.Adj u v := ((SimpleGraph.mem_neighborFinset H v u).mp hu).symm
      have hrew : ∀ ω : Ω, (if X u ω then (1 : ℝ) else 0) =
          if ω ⟨s(u, v), hmem_E hadj⟩ = decide (u < v) then 1 else 0 := by
        intro ω; simp [X, horient_iff ω u v hadj]
      simp_rw [hrew]
      exact OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H2.prob_single_coord
        (⟨s(u, v), hmem_E hadj⟩ : {e : Sym2 (Fin n) // e ∈ E}) (decide (u < v))
  have htail2 : ∀ p : Fin n × Fin n,
      ((univ.filter fun ω : Ω => bad2 p ω).card : ℝ) /
        (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} ≤
      2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
    intro ⟨x, y⟩
    by_cases hxy : x = y
    · subst hxy
      have hempty : (univ.filter fun ω : Ω => bad2 (x, x) ω) = ∅ := by
        ext ω; simp [bad2]
      rw [hempty]; simp; positivity
    let S := H.neighborFinset x ∩ H.neighborFinset y
    let B (u : Fin n) : Finset {e : Sym2 (Fin n) // e ∈ E} :=
      if h : H.Adj u x ∧ H.Adj u y then
        {⟨s(u, x), hmem_E h.1⟩, ⟨s(u, y), hmem_E h.2⟩}
      else ∅
    let X (u : Fin n) (ω : Ω) : Bool := decide (x ∈ orient ω u ∧ y ∈ orient ω u)
    have hZ : ∀ ω : Ω,
        (∑ u ∈ S, if x ∈ orient ω u ∧ y ∈ orient ω u then w₂ x y u else 0) -
          (∑ u ∈ S, w₂ x y u) / 4 =
        ∑ u ∈ S, w₂ x y u * ((if X u ω then (1 : ℝ) else 0) - (1 / 4 : ℝ)) := by
      intro ω
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [X]
      by_cases h : x ∈ orient ω u ∧ y ∈ orient ω u <;> simp [h] <;> ring
    have hfeq : (univ.filter fun ω : Ω => bad2 (x, y) ω) =
        (univ.filter fun ω : Ω => t ≤ |∑ u ∈ S, w₂ x y u * ((if X u ω then (1 : ℝ) else 0) - 1 / 4)|) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad2, hxy, ne_eq,
        not_false_eq_true, true_and]
      rw [hZ ω]
    rw [hfeq]
    apply OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H2.hoeffding_tail_bool
      S B X (w₂ x y) (1 / 4) W t n hn (by simpa using Finset.card_le_univ S) (by norm_num)
      (by norm_num) hW ht (fun u _ => hw₂ x y u)
    · intro u₁ hu₁ u₂ hu₂ hne
      have h1 : H.Adj u₁ x ∧ H.Adj u₁ y := by
        have hm := Finset.mem_inter.mp hu₁
        exact ⟨((SimpleGraph.mem_neighborFinset H x u₁).mp hm.1).symm,
          ((SimpleGraph.mem_neighborFinset H y u₁).mp hm.2).symm⟩
      have h2 : H.Adj u₂ x ∧ H.Adj u₂ y := by
        have hm := Finset.mem_inter.mp hu₂
        exact ⟨((SimpleGraph.mem_neighborFinset H x u₂).mp hm.1).symm,
          ((SimpleGraph.mem_neighborFinset H y u₂).mp hm.2).symm⟩
      dsimp only [Function.onFun, B]
      rw [dif_pos h1, dif_pos h2]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with heq | heq
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.1) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.1) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
    · intro u hu ω₁ ω₂ hagree
      have h1 : H.Adj u x ∧ H.Adj u y := by
        have hm := Finset.mem_inter.mp hu
        exact ⟨((SimpleGraph.mem_neighborFinset H x u).mp hm.1).symm,
          ((SimpleGraph.mem_neighborFinset H y u).mp hm.2).symm⟩
      dsimp only [X]
      simp only [horient_iff _ u x h1.1, horient_iff _ u y h1.2]
      rw [hagree ⟨s(u, x), hmem_E h1.1⟩ (by simp [B, h1]),
        hagree ⟨s(u, y), hmem_E h1.2⟩ (by simp [B, h1])]
    · intro u hu
      have h1 : H.Adj u x ∧ H.Adj u y := by
        have hm := Finset.mem_inter.mp hu
        exact ⟨((SimpleGraph.mem_neighborFinset H x u).mp hm.1).symm,
          ((SimpleGraph.mem_neighborFinset H y u).mp hm.2).symm⟩
      have hne_e : (⟨s(u, x), hmem_E h1.1⟩ : {e // e ∈ E}) ≠ ⟨s(u, y), hmem_E h1.2⟩ := by
        intro heq
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨h, _⟩
        · exact hxy h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
      have hrew : ∀ ω : Ω, (if X u ω then (1 : ℝ) else 0) =
          if ω ⟨s(u, x), hmem_E h1.1⟩ = decide (u < x) ∧
             ω ⟨s(u, y), hmem_E h1.2⟩ = decide (u < y) then 1 else 0 := by
        intro ω; simp [X, horient_iff ω u x h1.1, horient_iff ω u y h1.2]
      simp_rw [hrew]
      exact OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H2.prob_two_coords
        hne_e (decide (u < x)) (decide (u < y))
  have htail3 : ∀ q : I × Fin n × Fin n,
      ((univ.filter fun ω : Ω => bad3 q ω).card : ℝ) /
        (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} ≤
      2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
    intro ⟨i, x, y⟩
    by_cases hxy : x = y
    · subst hxy
      have hempty : (univ.filter fun ω : Ω => bad3 (i, x, x) ω) = ∅ := by
        ext ω; simp [bad3]
      rw [hempty]; simp; positivity
    let S := H.neighborFinset x ∩ H.neighborFinset y ∩ L i
    let B (z : Fin n) : Finset {e : Sym2 (Fin n) // e ∈ E} :=
      if h : H.Adj x z ∧ H.Adj y z then
        {⟨s(x, z), hmem_E h.1⟩, ⟨s(y, z), hmem_E h.2⟩}
      else ∅
    let X (z : Fin n) (ω : Ω) : Bool := decide (z ∈ orient ω x ∧ z ∈ orient ω y)
    have hZ : ∀ ω : Ω,
        ((orient ω x ∩ orient ω y ∩ L i).card : ℝ) - (S.card : ℝ) / 4 =
        ∑ z ∈ S, (1 : ℝ) * ((if X z ω then (1 : ℝ) else 0) - (1 / 4 : ℝ)) := by
      intro ω
      have hcard_eq : (orient ω x ∩ orient ω y ∩ L i).card =
          ∑ z ∈ S, if z ∈ orient ω x ∧ z ∈ orient ω y then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1
        ext z
        simp only [S, Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hzx, hzy⟩, hzL⟩
          exact ⟨⟨⟨(Finset.mem_filter.mp hzx).1, (Finset.mem_filter.mp hzy).1⟩, hzL⟩, hzx, hzy⟩
        · rintro ⟨⟨_, hzL⟩, hzx, hzy⟩
          exact ⟨⟨hzx, hzy⟩, hzL⟩
      rw [hcard_eq]
      push_cast
      have hSdiv : (S.card : ℝ) / 4 = ∑ _z ∈ S, (1 / 4 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hSdiv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [X]
      by_cases h : z ∈ orient ω x ∧ z ∈ orient ω y <;> simp [h]
    have hfeq : (univ.filter fun ω : Ω => bad3 (i, x, y) ω) =
        (univ.filter fun ω : Ω => t ≤ |∑ z ∈ S, (1 : ℝ) * ((if X z ω then (1 : ℝ) else 0) - 1 / 4)|) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad3, hxy, ne_eq,
        not_false_eq_true, true_and]
      rw [hZ ω]
    rw [hfeq]
    apply OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H2.hoeffding_tail_bool
      S B X (fun _ => (1 : ℝ)) (1 / 4) W t n hn (by simpa using Finset.card_le_univ S) (by norm_num)
      (by norm_num) hW ht (fun _ _ => ⟨by norm_num, hW⟩)
    · intro z₁ hz₁ z₂ hz₂ hne
      have h1 : H.Adj x z₁ ∧ H.Adj y z₁ := by
        have hm := Finset.mem_inter.mp (Finset.mem_inter.mp hz₁).1
        exact ⟨(SimpleGraph.mem_neighborFinset H x z₁).mp hm.1,
          (SimpleGraph.mem_neighborFinset H y z₁).mp hm.2⟩
      have h2 : H.Adj x z₂ ∧ H.Adj y z₂ := by
        have hm := Finset.mem_inter.mp (Finset.mem_inter.mp hz₂).1
        exact ⟨(SimpleGraph.mem_neighborFinset H x z₂).mp hm.1,
          (SimpleGraph.mem_neighborFinset H y z₂).mp hm.2⟩
      dsimp only [Function.onFun, B]
      rw [dif_pos h1, dif_pos h2]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with heq | heq
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.1) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.1) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
    · intro z hz ω₁ ω₂ hagree
      have h1 : H.Adj x z ∧ H.Adj y z := by
        have hm := Finset.mem_inter.mp (Finset.mem_inter.mp hz).1
        exact ⟨(SimpleGraph.mem_neighborFinset H x z).mp hm.1,
          (SimpleGraph.mem_neighborFinset H y z).mp hm.2⟩
      dsimp only [X]
      simp only [horient_iff _ x z h1.1, horient_iff _ y z h1.2]
      rw [hagree ⟨s(x, z), hmem_E h1.1⟩ (by simp [B, h1]),
        hagree ⟨s(y, z), hmem_E h1.2⟩ (by simp [B, h1])]
    · intro z hz
      have h1 : H.Adj x z ∧ H.Adj y z := by
        have hm := Finset.mem_inter.mp (Finset.mem_inter.mp hz).1
        exact ⟨(SimpleGraph.mem_neighborFinset H x z).mp hm.1,
          (SimpleGraph.mem_neighborFinset H y z).mp hm.2⟩
      have hne_e : (⟨s(x, z), hmem_E h1.1⟩ : {e // e ∈ E}) ≠ ⟨s(y, z), hmem_E h1.2⟩ := by
        intro heq
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨_, h⟩
        · exact hxy h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
      have hrew : ∀ ω : Ω, (if X z ω then (1 : ℝ) else 0) =
          if ω ⟨s(x, z), hmem_E h1.1⟩ = decide (x < z) ∧
             ω ⟨s(y, z), hmem_E h1.2⟩ = decide (y < z) then 1 else 0 := by
        intro ω; simp [X, horient_iff ω x z h1.1, horient_iff ω y z h1.2]
      simp_rw [hrew]
      exact OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H2.prob_two_coords
        hne_e (decide (x < z)) (decide (y < z))
  let badCount (ω : Ω) : ℕ :=
    (univ.filter fun v : Fin n => bad1 v ω).card +
    (univ.filter fun p : Fin n × Fin n => bad2 p ω).card +
    (univ.filter fun q : I × Fin n × Fin n => bad3 q ω).card
  have hsum_bad : (∑ ω : Ω, (badCount ω : ℝ)) < (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} := by
    have hswap1 : ∑ ω : Ω, ((univ.filter fun v : Fin n => bad1 v ω).card : ℝ) =
        ∑ v : Fin n, ((univ.filter fun ω : Ω => bad1 v ω).card : ℝ) := by
      simp_rw [Finset.card_filter]; push_cast; rw [Finset.sum_comm]
    have hswap2 : ∑ ω : Ω, ((univ.filter fun p : Fin n × Fin n => bad2 p ω).card : ℝ) =
        ∑ p : Fin n × Fin n, ((univ.filter fun ω : Ω => bad2 p ω).card : ℝ) := by
      simp_rw [Finset.card_filter]; push_cast; rw [Finset.sum_comm]
    have hswap3 : ∑ ω : Ω, ((univ.filter fun q : I × Fin n × Fin n => bad3 q ω).card : ℝ) =
        ∑ q : I × Fin n × Fin n, ((univ.filter fun ω : Ω => bad3 q ω).card : ℝ) := by
      simp_rw [Finset.card_filter]; push_cast; rw [Finset.sum_comm]
    have htot : (∑ ω : Ω, (badCount ω : ℝ)) /
        (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} < 1 := by
      dsimp only [badCount]
      push_cast
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap1, hswap2, hswap3,
        add_div, add_div, Finset.sum_div, Finset.sum_div, Finset.sum_div]
      calc (∑ v : Fin n, ((univ.filter fun ω : Ω => bad1 v ω).card : ℝ) /
              (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E}) +
            (∑ p : Fin n × Fin n, ((univ.filter fun ω : Ω => bad2 p ω).card : ℝ) /
              (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E}) +
            (∑ q : I × Fin n × Fin n, ((univ.filter fun ω : Ω => bad3 q ω).card : ℝ) /
              (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E})
          ≤ (∑ _v : Fin n, 2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ)))) +
            (∑ _p : Fin n × Fin n, 2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ)))) +
            (∑ _q : I × Fin n × Fin n, 2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ)))) :=
            add_le_add (add_le_add (Finset.sum_le_sum fun v _ => htail1 v)
              (Finset.sum_le_sum fun p _ => htail2 p))
              (Finset.sum_le_sum fun q _ => htail3 q)
        _ = ((n + n ^ 2 + Fintype.card I * n ^ 2 : ℕ) : ℝ) * 2 *
            exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
        _ < 1 := hbudget
    exact (div_lt_one h2pos).mp htot
  have hsum_lt : (∑ ω : Ω, badCount ω) < ∑ _ω : Ω, 1 := by
    have hrhs : (∑ _ω : Ω, (1 : ℝ)) = (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} := by
      dsimp only [Ω]
      simp [Fintype.card_bool]
    have hreal : ((∑ ω : Ω, badCount ω : ℕ) : ℝ) < ((∑ _ω : Ω, 1 : ℕ) : ℝ) := by
      push_cast; rw [hrhs]; exact hsum_bad
    exact_mod_cast hreal
  obtain ⟨ω, _, hlt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hzero : badCount ω = 0 := by omega
  have hb1 : ∀ v : Fin n, ¬ bad1 v ω := by
    intro v hv
    have hpos : 0 < (univ.filter fun v : Fin n => bad1 v ω).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    dsimp only [badCount] at hzero; omega
  have hb2 : ∀ x y : Fin n, x ≠ y → ¬ bad2 (x, y) ω := by
    intro x y hxy hv
    have hpos : 0 < (univ.filter fun p : Fin n × Fin n => bad2 p ω).card :=
      Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    dsimp only [badCount] at hzero; omega
  have hb3 : ∀ i x y, x ≠ y → ¬ bad3 (i, x, y) ω := by
    intro i x y hxy hv
    have hpos : 0 < (univ.filter fun q : I × Fin n × Fin n => bad3 q ω).card :=
      Finset.card_pos.mpr ⟨(i, x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    dsimp only [badCount] at hzero; omega
  refine ⟨orient ω, hasym ω, hcover ω, ?_, ?_, ?_⟩
  · intro v; exact lt_of_not_ge (hb1 v)
  · intro x y hxy; exact lt_of_not_ge fun h => hb2 x y hxy ⟨hxy, h⟩
  · intro i x y hxy; exact lt_of_not_ge fun h => hb3 i x y hxy ⟨hxy, h⟩
