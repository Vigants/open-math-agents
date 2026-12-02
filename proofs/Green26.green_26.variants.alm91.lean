import FormalConjectures.GreensOpenProblems.«26»

/-! Group-algebra proof over the prime field, reused from the incumbent proof: finite differences
δ(v) = [v]-1 are nilpotent of order p; a nonzero product of d differences can be re-witnessed in
any chosen basis (incumbent lemmas basis_detects, coord_witness, op_inc, exp_lt, deg via
Nat.findGreatest); keeping one copy of each coordinate of a maximal witness (coord_peel) shrinks the
degree by a factor (p-1)/p while the support grows by one cube (support_step, subset_sum_in_cube);
degree 0 forces full support (full_of_zero); the IsBigO bound and the choice
k(n) = ceil(p(log n + log p + 1)) are the incumbent's.
New here: the degree bound is carried multiplicatively as p^k deg f ≤ (p-1)^k n p (no rate
helper), coord_peel states p deg g + deg f ≤ p deg f, basis_detects decomposes x with
pi_eq_sum_univ', counting uses sum_le_card_nsmul, and the final estimate is inlined. -/

open Finset Filter Real
open scoped Pointwise
noncomputable section
namespace CubeGrowth
variable {p n : ℕ} [Fact p.Prime]
abbrev V (p n : ℕ) := Fin n → ZMod p
abbrev R (p n : ℕ) := AddMonoidAlgebra (ZMod p) (V p n)
abbrev Aut (p n : ℕ) := V p n ≃ₗ[ZMod p] V p n

def atom (v : V p n) : R p n := AddMonoidAlgebra.single v 1
def diff (v : V p n) : R p n := atom v - 1
def basisVec (φ : Aut p n) (i : Fin n) := φ (Pi.single i 1)

lemma atom_add (u v : V p n) : atom (u+v) = atom u * atom v := by simp [atom]
lemma nilpotent (v : V p n) : diff v ^ p = 0 := by
  have h : p • v = 0 := by ext i; simp [Pi.smul_apply,nsmul_eq_mul]
  let : CharP (R p n) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  simp only [diff,sub_pow_char,atom,AddMonoidAlgebra.single_pow,one_pow,h]
  exact sub_self _

lemma basis_detects (φ : Aut p n) (f : R p n) (x : V p n) (hx : diff x*f ≠ 0) :
    ∃ i, diff (basisVec φ i)*f ≠ 0 := by
  by_contra! h
  let H : AddSubmonoid (V p n) := ⟨⟨{v | atom v * f = f}, fun {u v} (hu : atom u * f = f)
    (hv : atom v * f = f) => show atom (u+v) * f = f by rw [atom_add,mul_assoc,hv,hu]⟩, one_mul f⟩
  have hall : x ∈ H := by
    rw [← φ.apply_symm_apply x, pi_eq_sum_univ' (φ.symm x), map_sum]
    exact H.sum_mem fun i _ => by
      rw [map_smul, ← ZMod.natCast_zmod_val (φ.symm x i), Nat.cast_smul_eq_nsmul]
      exact H.nsmul_mem (by simpa [diff,sub_mul,sub_eq_zero] using h i : atom (basisVec φ i) * f = f) _
  exact hx (by simpa [diff,sub_mul,sub_eq_zero] using show atom x * f = f from hall)

def op (φ : Aut p n) (e : Fin n → ℕ) : R p n := ∏ i, diff (basisVec φ i) ^ e i
def chain (l : List (V p n)) : R p n := (l.map diff).prod

lemma op_inc (φ : Aut p n) (e : Fin n → ℕ) (j : Fin n) :
    op φ (fun i => e i + if i=j then 1 else 0) = diff (basisVec φ j) * op φ e := by
  classical
  simp only [op,pow_add,Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  simp [apply_ite]

/-- Replace the directions of a surviving difference by directions from an arbitrary basis. -/
lemma coord_witness (φ : Aut p n) (l : List (V p n)) (f : R p n)
    (hl : chain l * f ≠ 0) :
    ∃ e : Fin n → ℕ, ∑ i, e i = l.length ∧ op φ e * f ≠ 0 := by
  induction l generalizing f with
  | nil => exact ⟨0,by simp,by simpa [op,chain] using hl⟩
  | cons v l ih =>
    have hh : chain l * (diff v * f) ≠ 0 := by simpa [chain,mul_left_comm,mul_assoc] using hl
    obtain ⟨e,he,ho⟩ := ih (diff v * f) hh
    obtain ⟨j,hj⟩ := basis_detects φ (op φ e * f) v (by simpa [mul_left_comm] using ho)
    refine ⟨fun i => e i + if i=j then 1 else 0,by simp [sum_add_distrib,he],?_⟩
    simpa [op_inc,mul_assoc] using hj

lemma exp_lt (φ : Aut p n) (e : Fin n → ℕ) (f : R p n) (h : op φ e * f ≠ 0)
    (i : Fin n) : e i < p := by
  by_contra! hi
  exact h (by rw [op, prod_eq_zero (mem_univ i) (show diff (basisVec φ i)^e i = 0 by
    rw [← Nat.add_sub_of_le hi,pow_add,nilpotent,zero_mul]), zero_mul])

def witness (f : R p n) (d : ℕ) := ∃ l : List (V p n), l.length = d ∧ chain l * f ≠ 0

lemma length_bound {f : R p n} {d : ℕ} (h : witness f d) : d ≤ n*p := by
  obtain ⟨l,rfl,hl⟩ := h
  obtain ⟨e,he,ho⟩ := coord_witness (LinearEquiv.refl (ZMod p) _) l f hl
  simpa [← he] using sum_le_card_nsmul univ e p fun i _ => (exp_lt _ _ _ ho i).le

def deg (f : R p n) : ℕ := open Classical in Nat.findGreatest (witness f) (n*p)

lemma deg_ge {f : R p n} {d : ℕ} (h : witness f d) : d ≤ deg f := by
  classical
  exact Nat.le_findGreatest (length_bound h) h

lemma deg_witness {f : R p n} (hf : f ≠ 0) : witness f (deg f) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (show witness f 0 from ⟨[],rfl,by simpa [chain]⟩)

/-- Retain one occurrence of each coordinate in a maximal witness. -/
lemma coord_peel (φ : Aut p n) {f : R p n} (hf : f ≠ 0) :
    ∃ s : Finset (Fin n), let g := (∏ i ∈ s, diff (basisVec φ i))*f
      g ≠ 0 ∧ p * deg g + deg f ≤ p * deg f := by
  classical
  obtain ⟨l,hl,hw⟩ := deg_witness hf
  obtain ⟨e,he,ho⟩ := coord_witness φ l f hw
  let s := univ.filter (e · ≠ 0)
  let g := (∏ i ∈ s, diff (basisVec φ i))*f
  have hg : g ≠ 0 := fun h => ho (by
    rw [show op φ e = (∏ i, diff (basisVec φ i)^(e i-1)) * ∏ i ∈ s, diff (basisVec φ i) by
      rw [op,prod_filter,← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by by_cases hi : e i = 0 <;> simp [hi,pow_sub_one_mul],
      mul_assoc]
    exact mul_eq_zero_of_right _ h)
  have hcount : deg f ≤ s.card * p := by
    rw [← hl,← he,← sum_filter_ne_zero,← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => (exp_lt _ _ _ ho i).le
  obtain ⟨ls,hls,hs⟩ := deg_witness hg
  have hstep : deg g + s.card ≤ deg f := by
    apply deg_ge
    refine ⟨ls ++ s.toList.map (basisVec φ), by simp [hls], ?_⟩
    simpa [chain,List.map_append,List.prod_append,List.map_map,Finset.prod_toList,mul_assoc,g] using hs
  exact ⟨s,hg,by nlinarith [Nat.mul_le_mul_left p hstep]⟩

/-- Applying a difference once per selected coordinate shifts support only
by subset sums of those coordinates. -/
lemma support_step (φ : Aut p n) (f : R p n) (s : Finset (Fin n)) (x : V p n)
    (hx : (((∏ i ∈ s, diff (basisVec φ i))*f).coeff x) ≠ 0) :
    ∃ t ⊆ s, f.coeff (x - ∑ i ∈ t, basisVec φ i) ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨∅,Finset.Subset.rfl,by simpa using hx⟩
  | @insert i s hi ih =>
    let b := basisVec φ i
    let z := (∏ j ∈ s, diff (basisVec φ j))*f
    rw [Finset.prod_insert hi,mul_assoc] at hx
    change ((diff b*z).coeff x) ≠ 0 at hx
    by_cases h : z.coeff x ≠ 0
    · obtain ⟨t,ht,ht'⟩ := ih x h
      exact ⟨t,ht.trans (subset_insert ..),ht'⟩
    have h' : z.coeff (-b+x) ≠ 0 := by
      intro hh
      exact hx (by simp [diff,sub_mul,atom,not_ne_iff.mp h,hh])
    obtain ⟨t,ht,ht'⟩ := ih _ h'
    refine ⟨insert i t,insert_subset_insert _ ht,?_⟩
    rw [sum_insert (fun hm => hi (ht hm))]
    convert ht' using 2; dsimp [b]; abel

lemma subset_sum_in_cube (φ : Aut p n) (t : Finset (Fin n)) :
    (∑ i ∈ t, basisVec φ i) ∈ φ '' Green26.StandardCube n := by
  classical
  refine ⟨∑ i ∈ t, Pi.single i (1 : ZMod p),?_,by simp only [map_sum,basisVec]⟩
  intro j
  by_cases h : j ∈ t <;> simp [Finset.sum_apply,Pi.single_apply,h]

lemma build {k : ℕ} (A : Fin k → Set (V p n)) (hA : ∀ i, Green26.IsCube (A i)) :
    ∃ f : R p n, f ≠ 0 ∧ (∀ x, f.coeff x ≠ 0 → x ∈ ∑ i, A i) ∧
      (p:ℝ)^k * deg f ≤ (p-1)^k * (n*p) := by
  classical
  induction k with
  | zero =>
    refine ⟨1,one_ne_zero,fun x hx => ?_,?_⟩
    · by_contra hn
      exact hx (by simp [AddMonoidAlgebra.one_def, show x ≠ 0 by simpa using hn])
    · norm_num
      exact_mod_cast length_bound (deg_witness (one_ne_zero : (1:R p n) ≠ 0))
  | succ k ih =>
    obtain ⟨f,hf,hfs,hfd⟩ := ih (fun i => A i.succ) (fun i => hA i.succ)
    obtain ⟨φ,hφ⟩ := hA 0
    obtain ⟨s,hg,hd⟩ := coord_peel φ hf
    refine ⟨_,hg,fun x hx => ?_,?_⟩
    · obtain ⟨t,ht,hh⟩ := support_step φ f s x hx
      rw [Fin.sum_univ_succ,hφ]
      exact Set.mem_add.mpr ⟨_,subset_sum_in_cube φ t,_,hfs _ hh,by abel⟩
    · have := (Nat.cast_le (α := ℝ)).2 hd
      have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      push_cast at this
      rw [pow_succ,pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left this (pow_nonneg (Nat.cast_nonneg p) k),
        mul_le_mul_of_nonneg_left hfd (sub_nonneg.2 hp)]

lemma full_of_zero {f : R p n} (hf : f ≠ 0) (hdeg : deg f = 0) :
    ∀ x, f.coeff x ≠ 0 := by
  have hfix (v : V p n) : atom v * f = f := by
    by_contra hn
    have hw : witness f 1 := ⟨[v],rfl,by simpa [chain,diff,sub_mul,sub_eq_zero] using hn⟩
    have := deg_ge hw
    omega
  intro x hx
  apply hf
  ext y
  have hh := congrArg (fun z : R p n => z.coeff y) (hfix (y-x))
  simpa [atom,neg_sub,sub_add_cancel,hx] using hh.symm

end CubeGrowth
open CubeGrowth in
theorem OMA.solution : type_of% @Green26.green_26.variants.alm91 := by
  intro p hp
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  let k (n : ℕ) := ⌈(p:ℝ)*(log n + log p + 1)⌉₊
  refine ⟨k,?_,?_⟩
  · have hlog : 0 ≤ log p := log_nonneg hp1
    refine .of_bound ((p:ℝ)*(2+log p)+1) ?_
    have hl : ∀ᶠ n : ℕ in atTop, 1 ≤ log (n : ℝ) :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [hl] with n hn
    rw [Real.norm_natCast,Real.norm_of_nonneg (by linarith)]
    have hc := Nat.ceil_lt_add_one (show 0 ≤ (p:ℝ)*(log n + log p + 1) by positivity)
    dsimp [k]
    nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)*(log p + 1) by positivity) (sub_nonneg.mpr hn)]
  · filter_upwards [eventually_ge_atTop 1] with n hn A hA
    obtain ⟨f,hf,hfs,hd⟩ := build A hA
    have hk : (p:ℝ)*(log n + log p + 1) ≤ k n := Nat.le_ceil _
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h1 := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ p-1) (show (p:ℝ)-1 ≤ p*exp (-(1/p)) by
      nlinarith [one_sub_le_exp_neg (1/(p:ℝ)), mul_one_div_cancel hp'.ne']) (k n)
    rw [mul_pow,← exp_nat_mul] at h1
    have he : (k n:ℝ)*(-(1/(p:ℝ))) ≤ -(log n + log p + 1) := by
      field_simp; nlinarith
    have h3 : (p:ℝ)^k n * deg f < p^k n * 1 := by
      calc
        _ ≤ _ := hd
        _ ≤ p^k n * (exp (-(log n + log p + 1)) * (n*p)) := by
          rw [← mul_assoc ((p:ℝ)^k n)]
          exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left
            (exp_le_exp.2 he) (pow_nonneg hp'.le _))) (by positivity : (0:ℝ) ≤ n*p)
        _ < _ := by
          rw [exp_neg,exp_add,exp_add,exp_log hn',exp_log hp',
            show ((n:ℝ)*p*exp 1)⁻¹*(n*p) = (exp 1)⁻¹ by field_simp]
          exact mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr one_pos)) (by positivity)
    have : deg f < 1 := by exact_mod_cast lt_of_mul_lt_mul_left h3 (by positivity)
    exact Set.eq_univ_of_forall fun x => hfs x (full_of_zero hf (by omega) x)
