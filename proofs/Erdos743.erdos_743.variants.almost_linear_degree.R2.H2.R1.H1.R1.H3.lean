import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1_H1_R1.H3 states the same proposition as OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1.H3,
-- solved in proofs/Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1.H2.R1.H3.lean (LTS a9d43f3). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1.H2.R1.H3.lean (via LTS Wiki)

/-! Proof of R1.H3: deterministic parity correction via Hall matching and greedy pairing. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H3

open Finset Function
open scoped Classical

private lemma hall_matching_step1 {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Fin n → Finset (Fin n)) (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n))
    (O : Finset (Fin n)) (α : ℝ)
    (hK : 4 * n ≤ 3 * (2 * Fintype.card ι)) (hα : 0 < α)
    (hα10 : 10 ≤ α * (2 * Fintype.card ι : ℝ))
    (hdeg : ∀ v : Fin n, α * (2 * Fintype.card ι : ℝ) ≤
      ((univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card : ℝ))
    (hcodeg : ∀ x y : Fin n, x ≠ y →
      ((univ.filter fun s : ι × Fin 2 =>
        x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) ≤
      (11 / 10 : ℝ) * α ^ 2 * (2 * Fintype.card ι : ℝ)) :
    ∃ φ : O → ι × Fin 2, Injective φ ∧ ∀ v : O, v.1 ∈ D (par (φ v)) ∧ v.1 ∈ A (φ v).1 := by
  let t (v : O) : Finset (ι × Fin 2) := univ.filter fun s => v.1 ∈ D (par s) ∧ v.1 ∈ A s.1
  have hhall : ∀ X : Finset O, X.card ≤ (X.biUnion t).card := by
    intro X
    by_cases hX0 : X.card = 0
    · omega
    have hXpos : 1 ≤ X.card := Nat.one_le_iff_ne_zero.mpr hX0
    let U := X.biUnion t
    let d (s : ι × Fin 2) : ℝ := ((X.filter fun v => s ∈ t v).card : ℝ)
    let S : ℝ := (2 * Fintype.card ι : ℝ)
    have hSpos : 0 < S := by
      have : 0 < α * S := by linarith
      nlinarith
    have hX_le_n : (X.card : ℝ) ≤ (n : ℝ) := by
      have h1 : X.card ≤ Fintype.card O := Finset.card_le_univ X
      have h2 : Fintype.card O = O.card := Fintype.card_coe O
      have h3 : O.card ≤ n := by simpa using Finset.card_le_univ O
      exact_mod_cast (h1.trans (h2.le.trans h3))
    have hX_le_S : (X.card : ℝ) ≤ (3 / 4 : ℝ) * S := by
      have hK' : (4 * n : ℝ) ≤ 3 * S := by dsimp only [S]; exact_mod_cast hK
      linarith
    have hE_eq : ∑ s ∈ U, d s = ∑ v ∈ X, ((t v).card : ℝ) := by
      have hnat : ∑ s ∈ U, (X.filter fun v => s ∈ t v).card = ∑ v ∈ X, (t v).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hsub : t v ⊆ U := Finset.subset_biUnion_of_mem t hv
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          Finset.sum_const, smul_eq_mul, mul_one]
      dsimp only [d]
      exact_mod_cast hnat
    have hE_lo : (X.card : ℝ) * (α * S) ≤ ∑ s ∈ U, d s := by
      rw [hE_eq]
      calc (X.card : ℝ) * (α * S) = ∑ _v ∈ X, (α * S) := by simp
        _ ≤ ∑ v ∈ X, ((t v).card : ℝ) := Finset.sum_le_sum fun v _ => hdeg v.1
    have hE_pos : 0 < ∑ s ∈ U, d s := by
      have hX1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXpos
      nlinarith
    have hE2_eq : ∑ s ∈ U, d s ^ 2 =
        (∑ v ∈ X, ((t v).card : ℝ)) +
        ∑ v₁ ∈ X, ∑ v₂ ∈ X.erase v₁, ((t v₁ ∩ t v₂).card : ℝ) := by
      have hnat : ∑ s ∈ U, (X.filter fun v => s ∈ t v).card ^ 2 =
          (∑ v ∈ X, (t v).card) +
          ∑ v₁ ∈ X, ∑ v₂ ∈ X.erase v₁, (t v₁ ∩ t v₂).card := by
        have hsq : ∀ s ∈ U, (X.filter fun v => s ∈ t v).card ^ 2 =
            (X.filter fun v => s ∈ t v).card +
            ∑ v₁ ∈ X, ∑ v₂ ∈ X.erase v₁, if s ∈ t v₁ ∩ t v₂ then 1 else 0 := by
          intro s _
          let Fs := X.filter fun v => s ∈ t v
          have h1 : Fs.card ^ 2 = Fs.card + Fs.card * (Fs.card - 1) := by
            cases h : Fs.card with
            | zero => simp
            | succ m => simp; ring
          rw [h1]
          congr 1
          have h2 : ∑ v₁ ∈ X, ∑ v₂ ∈ X.erase v₁, (if s ∈ t v₁ ∩ t v₂ then 1 else 0) =
              ∑ v₁ ∈ Fs, (Fs.erase v₁).card := by
            trans ∑ v₁ ∈ X, if s ∈ t v₁ then (Fs.erase v₁).card else 0
            · refine Finset.sum_congr rfl fun v₁ _ => ?_
              by_cases hv₁ : s ∈ t v₁
              · simp only [hv₁, if_true]
                trans ∑ v₂ ∈ X.erase v₁, if s ∈ t v₂ then 1 else 0
                · refine Finset.sum_congr rfl fun v₂ _ => by simp [mem_inter, hv₁]
                · rw [← Finset.card_filter]
                  congr 1
                  ext v₂
                  simp only [Fs, mem_filter, mem_erase]
                  tauto
              · simp only [hv₁, if_false]
                refine Finset.sum_eq_zero fun v₂ _ => by simp [mem_inter, hv₁]
            · rw [← Finset.sum_filter]
          rw [h2]
          have h3 : ∀ v₁ ∈ Fs, (Fs.erase v₁).card = Fs.card - 1 := fun v₁ hv₁ =>
            Finset.card_erase_of_mem hv₁
          rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul]
        rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hsub : t v ⊆ U := Finset.subset_biUnion_of_mem t hv
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
            Finset.sum_const, smul_eq_mul, mul_one]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          have hsub : t v₁ ∩ t v₂ ⊆ U :=
            Finset.inter_subset_left.trans (Finset.subset_biUnion_of_mem t hv₁)
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
            Finset.sum_const, smul_eq_mul, mul_one]
      dsimp only [d]
      exact_mod_cast hnat
    have hE2_hi : ∑ s ∈ U, d s ^ 2 ≤
        (∑ s ∈ U, d s) + (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S) := by
      rw [hE2_eq, ← hE_eq]
      gcongr
      calc ∑ v₁ ∈ X, ∑ v₂ ∈ X.erase v₁, ((t v₁ ∩ t v₂).card : ℝ)
          ≤ ∑ v₁ ∈ X, ∑ _v₂ ∈ X.erase v₁, ((11 / 10 : ℝ) * α ^ 2 * S) := by
            refine Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ hv₂ => ?_
            have hne : v₁.1 ≠ v₂.1 := fun h => (Finset.mem_erase.mp hv₂).1 (Subtype.ext h.symm)
            have hfeq : t v₁ ∩ t v₂ = univ.filter fun s : ι × Fin 2 =>
                v₁.1 ∈ D (par s) ∧ v₂.1 ∈ D (par s) ∧ v₁.1 ∈ A s.1 ∧ v₂.1 ∈ A s.1 := by
              ext s; simp only [t, mem_inter, mem_filter, mem_univ, true_and]; tauto
            rw [hfeq]
            exact hcodeg v₁.1 v₂.1 hne
        _ ≤ ∑ _v₁ ∈ X, ((X.card : ℝ) * ((11 / 10 : ℝ) * α ^ 2 * S)) := by
            refine Finset.sum_le_sum fun v₁ _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle : ((X.erase v₁).card : ℝ) ≤ (X.card : ℝ) := by
              exact_mod_cast Finset.card_erase_le
            have hnn : 0 ≤ (11 / 10 : ℝ) * α ^ 2 * S := by positivity
            exact mul_le_mul_of_nonneg_right hle hnn
        _ = (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcs : (∑ s ∈ U, d s) ^ 2 ≤ (U.card : ℝ) * ∑ s ∈ U, d s ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) d
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact h
    have hden_pos : 0 < (∑ s ∈ U, d s) + (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S) :=
      add_pos_of_pos_of_nonneg hE_pos (by positivity)
    have hmain : (X.card : ℝ) * ((∑ s ∈ U, d s) + (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S)) ≤
        (∑ s ∈ U, d s) ^ 2 := by
      have hterm1 : (X.card : ℝ) * (∑ s ∈ U, d s) ≤ (1 / 10 : ℝ) * (∑ s ∈ U, d s) ^ 2 := by
        have h1 : 10 * (X.card : ℝ) ≤ (X.card : ℝ) * (α * S) := by nlinarith
        have h2 : 10 * (X.card : ℝ) ≤ ∑ s ∈ U, d s := by linarith
        nlinarith
      have hterm2 : (X.card : ℝ) * ((X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S)) ≤
          (33 / 40 : ℝ) * (∑ s ∈ U, d s) ^ 2 := by
        have hsq : ((X.card : ℝ) * (α * S)) ^ 2 ≤ (∑ s ∈ U, d s) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hE_lo 2
        have hnn : 0 ≤ (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S) := by positivity
        calc (X.card : ℝ) * ((X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S))
            ≤ ((3 / 4 : ℝ) * S) * ((X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S)) :=
              mul_le_mul_of_nonneg_right hX_le_S hnn
          _ = (33 / 40 : ℝ) * ((X.card : ℝ) * (α * S)) ^ 2 := by ring
          _ ≤ (33 / 40 : ℝ) * (∑ s ∈ U, d s) ^ 2 := by linarith
      rw [mul_add]
      linarith [sq_nonneg (∑ s ∈ U, d s)]
    have hU_ge : (X.card : ℝ) ≤ (U.card : ℝ) := by
      have h1 : (X.card : ℝ) * ((∑ s ∈ U, d s) + (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S)) ≤
          (U.card : ℝ) * ((∑ s ∈ U, d s) + (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S)) :=
        hmain.trans (hcs.trans (mul_le_mul_of_nonneg_left hE2_hi (Nat.cast_nonneg _)))
      exact le_of_mul_le_mul_right h1 hden_pos
    exact_mod_cast hU_ge
  obtain ⟨φ, hφinj, hφmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  exact ⟨φ, hφinj, fun v => (Finset.mem_filter.mp (hφmem v)).2⟩

private lemma flatMap_pair_length {β : Type*} (Q : List (β × β)) :
    (Q.flatMap fun p => [p.1, p.2]).length = 2 * Q.length := by
  induction Q with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    ring

private lemma flatMap_pair_even {β : Type*} (Q : List (β × β)) (i : Fin Q.length) :
    (Q.flatMap fun p => [p.1, p.2])[2 * i.1]'(by rw [flatMap_pair_length]; omega) = Q[i].1 := by
  induction Q with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa [Nat.mul_succ, Nat.add_assoc] using ih j

private lemma flatMap_pair_odd {β : Type*} (Q : List (β × β)) (i : Fin Q.length) :
    (Q.flatMap fun p => [p.1, p.2])[2 * i.1 + 1]'(by rw [flatMap_pair_length]; omega) = Q[i].2 := by
  induction Q with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa [Nat.mul_succ, Nat.add_assoc] using ih j

private lemma perm_flatMap_pair {β : Type*} {l₁ l₂ : List (β × β)} (h : l₁.Perm l₂) :
    (l₁.flatMap fun p => [p.1, p.2]).Perm (l₂.flatMap fun p => [p.1, p.2]) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma exists_perm_cons {β : Type*} {l : List β} {x : β} (hx : x ∈ l) :
    ∃ l₀ : List β, l.Perm (x :: l₀) := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨as, List.Perm.refl _⟩
    · obtain ⟨l₀, hperm⟩ := ih h
      exact ⟨a :: l₀, (hperm.cons a).trans (List.Perm.swap x a l₀)⟩

private lemma bad_index_card_le {β : Type*} [DecidableEq β]
    (compat : β → β → Prop) (R : Finset β) (Δ : ℕ)
    (hbad : ∀ s ∈ R, (R.filter fun s' => s' ≠ s ∧ ¬ compat s s').card ≤ Δ)
    (P : List (β × β)) (a : β) (haR : a ∈ R)
    (f : β × β → β)
    (hfR : ∀ p ∈ P, f p ∈ R)
    (hfne : ∀ p ∈ P, f p ≠ a)
    (hfinj : Function.Injective fun i : Fin P.length => f P[i]) :
    ((univ : Finset (Fin P.length)).filter fun i => ¬ compat a (f P[i])).card ≤ Δ := by
  let bad := (univ : Finset (Fin P.length)).filter fun i => ¬ compat a (f P[i])
  have hmap : bad.image (fun i : Fin P.length => f P[i]) ⊆
      R.filter fun s' => s' ≠ a ∧ ¬ compat a s' := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    have hi' := (Finset.mem_filter.mp hi).2
    have hp : P[i] ∈ P := List.getElem_mem i.2
    exact Finset.mem_filter.mpr ⟨hfR P[i] hp, hfne P[i] hp, hi'⟩
  calc bad.card = (bad.image fun i : Fin P.length => f P[i]).card :=
        (Finset.card_image_of_injective bad hfinj).symm
    _ ≤ (R.filter fun s' => s' ≠ a ∧ ¬ compat a s').card := Finset.card_le_card hmap
    _ ≤ Δ := hbad a haR

private lemma exists_compat_pairing {β : Type*} [DecidableEq β]
    (compat : β → β → Prop)
    (hsym : ∀ a b, compat a b → compat b a)
    (R : Finset β) (Δ : ℕ)
    (heven : Even R.card)
    (hbad : ∀ s ∈ R, (R.filter fun s' => s' ≠ s ∧ ¬ compat s s').card ≤ Δ)
    (hroom : 5 * Δ + 2 ≤ R.card) :
    ∃ P : List (β × β),
      (∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ compat p.1 p.2) ∧
      (P.flatMap fun p => [p.1, p.2]).Nodup ∧
      (P.flatMap fun p => [p.1, p.2]).toFinset = R := by
  have haux : ∀ k : ℕ, ∀ P : List (β × β),
      (∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ compat p.1 p.2) →
      (P.flatMap fun p => [p.1, p.2]).Nodup →
      (R \ (P.flatMap fun p => [p.1, p.2]).toFinset).card = 2 * k →
      ∃ Q : List (β × β),
        (∀ p ∈ Q, p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ compat p.1 p.2) ∧
        (Q.flatMap fun p => [p.1, p.2]).Nodup ∧
        (Q.flatMap fun p => [p.1, p.2]).toFinset = R := by
    intro k
    induction k with
    | zero =>
      intro P hP hnodup hrem
      refine ⟨P, hP, hnodup, ?_⟩
      have hsub : (P.flatMap fun p => [p.1, p.2]).toFinset ⊆ R := by
        intro x hx
        rw [List.mem_toFinset, List.mem_flatMap] at hx
        obtain ⟨p, hp, hxp⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
        rcases hxp with rfl | rfl
        · exact (hP p hp).1
        · exact (hP p hp).2.1
      have hempty : R \ (P.flatMap fun p => [p.1, p.2]).toFinset = ∅ :=
        Finset.card_eq_zero.mp (by simpa using hrem)
      exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    | succ k ih =>
      intro P hP hnodup hrem
      let M := (P.flatMap fun p => [p.1, p.2]).toFinset
      let U := R \ M
      have hMsub : M ⊆ R := by
        intro x hx
        rw [List.mem_toFinset, List.mem_flatMap] at hx
        obtain ⟨p, hp, hxp⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
        rcases hxp with rfl | rfl
        · exact (hP p hp).1
        · exact (hP p hp).2.1
      have hMcard : M.card = 2 * P.length := by
        rw [List.toFinset_card_of_nodup hnodup, flatMap_pair_length P]
      have hUcard : U.card = 2 * (k + 1) := hrem
      have hUpos : 2 ≤ U.card := by omega
      obtain ⟨a, haU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      have haR : a ∈ R := (Finset.mem_sdiff.mp haU).1
      have haM : a ∉ M := (Finset.mem_sdiff.mp haU).2
      have hUa_pos : 0 < (U.erase a).card := by
        rw [Finset.card_erase_of_mem haU]; omega
      by_cases hgood : ∃ b ∈ U.erase a, compat a b
      · obtain ⟨b, hbUa, hab_c⟩ := hgood
        have hba : b ≠ a := (Finset.mem_erase.mp hbUa).1
        have hbU : b ∈ U := (Finset.mem_erase.mp hbUa).2
        have hbR : b ∈ R := (Finset.mem_sdiff.mp hbU).1
        have hbM : b ∉ M := (Finset.mem_sdiff.mp hbU).2
        let P' := (a, b) :: P
        have hP' : ∀ p ∈ P', p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ compat p.1 p.2 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨haR, hbR, hba.symm, hab_c⟩
          · exact hP p hp
        have hnodup' : (P'.flatMap fun p => [p.1, p.2]).Nodup := by
          simp only [P', List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
            List.mem_cons]
          refine ⟨fun h => ?_, fun h => hbM (List.mem_toFinset.mpr h), hnodup⟩
          rcases h with rfl | h
          · exact hba rfl
          · exact haM (List.mem_toFinset.mpr h)
        have hM' : (P'.flatMap fun p => [p.1, p.2]).toFinset = insert a (insert b M) := by
          ext x; simp [P', M]
        have hrem' : (R \ (P'.flatMap fun p => [p.1, p.2]).toFinset).card = 2 * k := by
          rw [hM']
          have h1 : R \ insert a (insert b M) = (U.erase a).erase b := by
            ext x; simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [h1, Finset.card_erase_of_mem hbUa, Finset.card_erase_of_mem haU]
          omega
        exact ih P' hP' hnodup' hrem'
      · push Not at hgood
        obtain ⟨b, hbUa⟩ := Finset.card_pos.mp hUa_pos
        have hba : b ≠ a := (Finset.mem_erase.mp hbUa).1
        have hbU : b ∈ U := (Finset.mem_erase.mp hbUa).2
        have hbR : b ∈ R := (Finset.mem_sdiff.mp hbU).1
        have hbM : b ∉ M := (Finset.mem_sdiff.mp hbU).2
        have hUa_sub : U.erase a ⊆ R.filter fun s' => s' ≠ a ∧ ¬ compat a s' := by
          intro c hc
          have hca : c ≠ a := (Finset.mem_erase.mp hc).1
          have hcR : c ∈ R := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hc).2).1
          exact Finset.mem_filter.mpr ⟨hcR, hca, hgood c hc⟩
        have hUle : U.card - 1 ≤ Δ := by
          have := (Finset.card_le_card hUa_sub).trans (hbad a haR)
          rw [Finset.card_erase_of_mem haU] at this
          exact this
        have hRsplit : U.card + M.card = R.card := Finset.card_sdiff_add_card_eq_card hMsub
        have hPlen : 2 * Δ < P.length := by omega
        -- Find an index i < P.length with compat a (P[i].1) ∧ compat b (P[i].2)
        have hP_inj1 : Function.Injective (fun i : Fin P.length => P[i].1) := by
          intro i j heq
          by_contra hne
          have h1 := List.nodup_iff_injective_getElem.mp hnodup
          have hlen := flatMap_pair_length P
          have h2 : (⟨2 * i.1, by omega⟩ : Fin (P.flatMap fun p => [p.1, p.2]).length) =
              ⟨2 * j.1, by omega⟩ := by
            apply h1
            simpa only [flatMap_pair_even P i, flatMap_pair_even P j] using heq
          have : 2 * i.1 = 2 * j.1 := congrArg Fin.val h2
          exact hne (Fin.ext (by omega))
        have hP_inj2 : Function.Injective (fun i : Fin P.length => P[i].2) := by
          intro i j heq
          by_contra hne
          have h1 := List.nodup_iff_injective_getElem.mp hnodup
          have hlen := flatMap_pair_length P
          have h2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (P.flatMap fun p => [p.1, p.2]).length) =
              ⟨2 * j.1 + 1, by omega⟩ := by
            apply h1
            simpa only [flatMap_pair_odd P i, flatMap_pair_odd P j] using heq
          have : 2 * i.1 + 1 = 2 * j.1 + 1 := congrArg Fin.val h2
          exact hne (Fin.ext (by omega))
        let bad1 := (univ : Finset (Fin P.length)).filter fun i => ¬ compat a P[i].1
        let bad2 := (univ : Finset (Fin P.length)).filter fun i => ¬ compat b P[i].2
        have hbad1 : bad1.card ≤ Δ :=
          bad_index_card_le compat R Δ hbad P a haR Prod.fst (fun p hp => (hP p hp).1)
            (fun p hp h => haM (h ▸ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)))
            hP_inj1
        have hbad2 : bad2.card ≤ Δ :=
          bad_index_card_le compat R Δ hbad P b hbR Prod.snd (fun p hp => (hP p hp).2.1)
            (fun p hp h => hbM (h ▸ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)))
            hP_inj2
        have hex_i : ∃ i : Fin P.length, compat a P[i].1 ∧ compat b P[i].2 := by
          have hcard : (bad1 ∪ bad2).card < (univ : Finset (Fin P.length)).card := by
            have := Finset.card_union_le bad1 bad2
            simp only [Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          simp only [Finset.mem_union, bad1, bad2, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or, not_not] at hi
          exact ⟨i, hi.1, hi.2⟩
        obtain ⟨i, hax, hby⟩ := hex_i
        let x := P[i].1
        let y := P[i].2
        have hxy_mem : (x, y) ∈ P := by
          change (P[i].1, P[i].2) ∈ P
          exact List.getElem_mem i.2
        obtain ⟨P₀, hperm⟩ := exists_perm_cons hxy_mem
        let P' := (a, x) :: (b, y) :: P₀
        have hP₀_mem : ∀ p ∈ P₀, p ∈ P := fun p hp => hperm.symm.subset (List.mem_cons_of_mem _ hp)
        have hP' : ∀ p ∈ P', p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ compat p.1 p.2 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · have hxM : x ∈ M := by
              rw [List.mem_toFinset, List.mem_flatMap]; exact ⟨(x, y), hxy_mem, by simp⟩
            refine ⟨haR, (hP _ hxy_mem).1, ?_, hax⟩
            intro h; dsimp only at h; exact haM (h ▸ hxM)
          · rcases List.mem_cons.mp hp with rfl | hp
            · have hyM : y ∈ M := by
                rw [List.mem_toFinset, List.mem_flatMap]; exact ⟨(x, y), hxy_mem, by simp⟩
              refine ⟨hbR, (hP _ hxy_mem).2.1, ?_, hby⟩
              intro h; dsimp only at h; exact hbM (h ▸ hyM)
            · exact hP p (hP₀_mem p hp)
        have hflat_perm : (P.flatMap fun p => [p.1, p.2]).Perm
            (x :: y :: P₀.flatMap fun p => [p.1, p.2]) := by
          simpa only [List.flatMap_cons, List.cons_append, List.nil_append] using
            perm_flatMap_pair hperm
        have hnodup_xy : (x :: y :: P₀.flatMap fun p => [p.1, p.2]).Nodup :=
          (List.Perm.nodup_iff hflat_perm).mp hnodup
        have hnodup' : (P'.flatMap fun p => [p.1, p.2]).Nodup := by
          have hperm' : (P'.flatMap fun p => [p.1, p.2]).Perm
              (a :: b :: x :: y :: P₀.flatMap fun p => [p.1, p.2]) := by
            simp only [P', List.flatMap_cons, List.cons_append, List.nil_append]
            exact List.Perm.cons a (List.Perm.swap b x _)
          rw [List.Perm.nodup_iff hperm', List.nodup_cons, List.nodup_cons]
          refine ⟨fun h => ?_, fun h => ?_, hnodup_xy⟩
          · rcases List.mem_cons.mp h with rfl | h
            · exact hba rfl
            · exact haM (List.mem_toFinset.mpr ((List.Perm.mem_iff hflat_perm).mpr h))
          · exact hbM (List.mem_toFinset.mpr ((List.Perm.mem_iff hflat_perm).mpr h))
        have hM' : (P'.flatMap fun p => [p.1, p.2]).toFinset = insert a (insert b M) := by
          ext z
          simp only [M, P', List.mem_toFinset, List.flatMap_cons, List.cons_append,
            List.nil_append, List.mem_cons, Finset.mem_insert]
          rw [List.Perm.mem_iff hflat_perm]
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | rfl | rfl | rfl | hz)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hz)))
          · rintro (rfl | rfl | rfl | rfl | hz)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hz)))
        have hrem' : (R \ (P'.flatMap fun p => [p.1, p.2]).toFinset).card = 2 * k := by
          rw [hM']
          have h1 : R \ insert a (insert b M) = (U.erase a).erase b := by
            ext z
            simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            exact ⟨fun ⟨hzR, hza, hzb, hzM⟩ => ⟨hzb, hza, hzR, hzM⟩,
              fun ⟨hzb, hza, hzR, hzM⟩ => ⟨hzR, hza, hzb, hzM⟩⟩
          rw [h1, Finset.card_erase_of_mem hbUa, Finset.card_erase_of_mem haU]
          omega
        exact ih P' hP' hnodup' hrem'
  obtain ⟨k, hk⟩ := heven
  exact haux k [] (by simp) (by simp) (by simp; omega)

private lemma greedy_pair_assign {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Fin n → Finset (Fin n)) (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n))
    (O : Finset (Fin n)) (Δ M : ℕ)
    (hasym : ∀ u v, v ∈ D u → u ∉ D v) (hM1 : 1 ≤ M)
    (hparLoad : ∀ u : Fin n, (univ.filter fun s : ι × Fin 2 => par s = u).card ≤ Δ)
    (hpair : ∀ s₁ s₂ : ι × Fin 2, s₁.1 ≠ s₂.1 → par s₁ ≠ par s₂ →
      Fintype.card ι / M + 2 * Δ + 2 < (D (par s₁) ∩ D (par s₂) ∩ (A s₁.1 ∩ A s₂.1)).card)
    (w₀ : ι × Fin 2 → Option (Fin n))
    (dom₀ : Finset (ι × Fin 2))
    (hdom₀ : ∀ s, (w₀ s).isSome ↔ s ∈ dom₀)
    (hmem₀ : ∀ s v, w₀ s = some v → v ∈ D (par s) ∧ v ∈ A s.1)
    (htree₀ : ∀ k v₀ v₁, w₀ (k, 0) = some v₀ → w₀ (k, 1) = some v₁ → v₀ ≠ v₁)
    (huniq₀ : ∀ s₁ s₂ v₁ v₂, s₁ ≠ s₂ → w₀ s₁ = some v₁ → w₀ s₂ = some v₂ →
      s(par s₁, v₁) ≠ s(par s₂, v₂))
    (hcnt₀ : ∀ v : Fin n, (univ.filter fun s => w₀ s = some v).card = if v ∈ O then 1 else 0)
    (P : List ((ι × Fin 2) × (ι × Fin 2)))
    (hP_len : P.length ≤ Fintype.card ι)
    (hP_compat : ∀ p ∈ P, p.1.1 ≠ p.2.1 ∧ par p.1 ≠ par p.2)
    (hP_nodup : (P.flatMap fun p => [p.1, p.2]).Nodup)
    (hP_disj : ∀ s ∈ P.flatMap (fun p => [p.1, p.2]), s ∉ dom₀) :
    ∃ (w : ι × Fin 2 → Option (Fin n)) (load : Fin n → ℕ),
      (∀ s, (w s).isSome ↔ s ∈ dom₀ ∨ s ∈ P.flatMap fun p => [p.1, p.2]) ∧
      (∀ s v, w s = some v → v ∈ D (par s) ∧ v ∈ A s.1) ∧
      (∀ k v₀ v₁, w (k, 0) = some v₀ → w (k, 1) = some v₁ → v₀ ≠ v₁) ∧
      (∀ s₁ s₂ v₁ v₂, s₁ ≠ s₂ → w s₁ = some v₁ → w s₂ = some v₂ →
        s(par s₁, v₁) ≠ s(par s₂, v₂)) ∧
      (∀ v : Fin n, (univ.filter fun s => w s = some v).card =
        (if v ∈ O then 1 else 0) + 2 * load v) ∧
      (∀ v : Fin n, load v ≤ M) ∧
      (∑ v : Fin n, load v = P.length) := by
  induction P with
  | nil =>
    refine ⟨w₀, fun _ => 0, ?_, hmem₀, htree₀, huniq₀, ?_, fun _ => Nat.zero_le M, by simp⟩
    · intro s; simp [hdom₀]
    · intro v; simp [hcnt₀]
  | cons p Ps ih =>
    have hPs_len : Ps.length ≤ Fintype.card ι := by simp at hP_len; omega
    have hPs_compat : ∀ q ∈ Ps, q.1.1 ≠ q.2.1 ∧ par q.1 ≠ par q.2 :=
      fun q hq => hP_compat q (List.mem_cons_of_mem _ hq)
    have hflat_eq : ((p :: Ps).flatMap fun q => [q.1, q.2]) =
        p.1 :: p.2 :: Ps.flatMap fun q => [q.1, q.2] := by simp
    rw [hflat_eq] at hP_nodup hP_disj
    have hPs_nodup : (Ps.flatMap fun q => [q.1, q.2]).Nodup :=
      (List.nodup_cons.mp (List.nodup_cons.mp hP_nodup).2).2
    have hPs_disj : ∀ s ∈ Ps.flatMap (fun q => [q.1, q.2]), s ∉ dom₀ :=
      fun s hs => hP_disj s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
    obtain ⟨w, load, hdom, hmem, htree, huniq, hcnt, hload_le, hload_sum⟩ :=
      ih hPs_len hPs_compat hPs_nodup hPs_disj
    have hp1_not : p.1 ∉ dom₀ ∧ p.1 ∉ Ps.flatMap (fun q => [q.1, q.2]) :=
      ⟨hP_disj p.1 (List.mem_cons_self ..), fun h =>
        (List.nodup_cons.mp hP_nodup).1 (List.mem_cons_of_mem _ h)⟩
    have hp2_not : p.2 ∉ dom₀ ∧ p.2 ∉ Ps.flatMap (fun q => [q.1, q.2]) :=
      ⟨hP_disj p.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        (List.nodup_cons.mp (List.nodup_cons.mp hP_nodup).2).1⟩
    have hp12_ne : p.1 ≠ p.2 := fun h =>
      (List.nodup_cons.mp hP_nodup).1 (h ▸ List.mem_cons_self ..)
    have hw_p1 : w p.1 = none := Option.not_isSome_iff_eq_none.mp (by rw [hdom]; tauto)
    have hw_p2 : w p.2 = none := Option.not_isSome_iff_eq_none.mp (by rw [hdom]; tauto)
    let Full := (univ : Finset (Fin n)).filter fun v => M ≤ load v
    have hFull : Full.card ≤ Fintype.card ι / M := by
      have hmul : M * Full.card ≤ Fintype.card ι := by
        calc M * Full.card = ∑ _v ∈ Full, M := by simp [mul_comm]
          _ ≤ ∑ v ∈ Full, load v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
          _ ≤ ∑ v : Fin n, load v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = Ps.length := hload_sum
          _ ≤ Fintype.card ι := hPs_len
      exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by rw [mul_comm]; exact hmul)
    let Used1 := (univ : Finset (Fin n)).filter fun v => ∃ s, par s = par p.1 ∧ w s = some v
    let Used2 := (univ : Finset (Fin n)).filter fun v => ∃ s, par s = par p.2 ∧ w s = some v
    have hUsed_le : ∀ u : Fin n,
        ((univ : Finset (Fin n)).filter fun v => ∃ s, par s = u ∧ w s = some v).card ≤ Δ := by
      intro u
      let S_u := (univ.filter fun s : ι × Fin 2 => par s = u)
      have hsub : ((univ : Finset (Fin n)).filter fun v => ∃ s, par s = u ∧ w s = some v) ⊆
          S_u.biUnion (fun s => (w s).toFinset) := by
        intro v hv
        obtain ⟨s, hs1, hs2⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩,
          by simp [hs2]⟩
      calc ((univ : Finset (Fin n)).filter fun v => ∃ s, par s = u ∧ w s = some v).card
          ≤ (S_u.biUnion fun s => (w s).toFinset).card := Finset.card_le_card hsub
        _ ≤ ∑ s ∈ S_u, (w s).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ S_u, 1 := Finset.sum_le_sum fun s _ => by cases w s <;> simp
        _ = S_u.card := by simp
        _ ≤ Δ := hparLoad u
    let other (s : ι × Fin 2) : ι × Fin 2 := (s.1, if s.2 = 0 then 1 else 0)
    let Part1 := (w (other p.1)).toFinset
    let Part2 := (w (other p.2)).toFinset
    have hPart1 : Part1.card ≤ 1 := by dsimp only [Part1]; cases w (other p.1) <;> simp
    have hPart2 : Part2.card ≤ 1 := by dsimp only [Part2]; cases w (other p.2) <;> simp
    let Bad := Full ∪ Used1 ∪ Used2 ∪ Part1 ∪ Part2
    have hBad : Bad.card ≤ Fintype.card ι / M + 2 * Δ + 2 := by
      have h1 := Finset.card_union_le (Full ∪ Used1 ∪ Used2 ∪ Part1) Part2
      have h2 := Finset.card_union_le (Full ∪ Used1 ∪ Used2) Part1
      have h3 := Finset.card_union_le (Full ∪ Used1) Used2
      have h4 := Finset.card_union_le Full Used1
      have hu1 : Used1.card ≤ Δ := hUsed_le (par p.1)
      have hu2 : Used2.card ≤ Δ := hUsed_le (par p.2)
      dsimp only [Bad]
      omega
    let Cand := D (par p.1) ∩ D (par p.2) ∩ (A p.1.1 ∩ A p.2.1)
    have hp_c := hP_compat p (List.mem_cons_self ..)
    have hCand : Bad.card < Cand.card := hBad.trans_lt (hpair p.1 p.2 hp_c.1 hp_c.2)
    obtain ⟨v, hvCand, hvNotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hCand
    have hvFull : load v < M := by
      by_contra h
      exact hvNotBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)))))
    have hvUsed1 : ∀ s, par s = par p.1 → w s ≠ some v := by
      intro s hs hws
      exact hvNotBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hws⟩)))))
    have hvUsed2 : ∀ s, par s = par p.2 → w s ≠ some v := by
      intro s hs hws
      exact hvNotBad (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hws⟩))))
    have hvPart1 : w (other p.1) ≠ some v := by
      intro hws
      exact hvNotBad (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [Part1, hws])))
    have hvPart2 : w (other p.2) ≠ some v := by
      intro hws
      exact hvNotBad (Finset.mem_union_right _ (by simp [Part2, hws]))
    have hvD1 : v ∈ D (par p.1) := (Finset.mem_inter.mp (Finset.mem_inter.mp hvCand).1).1
    have hvD2 : v ∈ D (par p.2) := (Finset.mem_inter.mp (Finset.mem_inter.mp hvCand).1).2
    have hvA1 : v ∈ A p.1.1 := (Finset.mem_inter.mp (Finset.mem_inter.mp hvCand).2).1
    have hvA2 : v ∈ A p.2.1 := (Finset.mem_inter.mp (Finset.mem_inter.mp hvCand).2).2
    let w' (s : ι × Fin 2) : Option (Fin n) := if s = p.1 ∨ s = p.2 then some v else w s
    let load' (x : Fin n) : ℕ := if x = v then load x + 1 else load x
    refine ⟨w', load', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s
      dsimp only [w']
      by_cases hs : s = p.1 ∨ s = p.2
      · simp only [hs, if_true, Option.isSome_some, true_iff, hflat_eq, List.mem_cons]
        tauto
      · simp only [hs, if_false, hdom, hflat_eq, List.mem_cons]
        tauto
    · intro s x hx
      dsimp only [w'] at hx
      by_cases hs : s = p.1 ∨ s = p.2
      · rw [if_pos hs] at hx
        cases hx
        rcases hs with rfl | rfl
        · exact ⟨hvD1, hvA1⟩
        · exact ⟨hvD2, hvA2⟩
      · rw [if_neg hs] at hx
        exact hmem s x hx
    · intro k v₀ v₁ h0 h1
      dsimp only [w'] at h0 h1
      by_cases hs0 : (k, (0 : Fin 2)) = p.1 ∨ (k, (0 : Fin 2)) = p.2
      · by_cases hs1 : (k, (1 : Fin 2)) = p.1 ∨ (k, (1 : Fin 2)) = p.2
        · exfalso
          rcases hs0 with h0a | h0b <;> rcases hs1 with h1a | h1b
          · have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd (h0a.trans h1a.symm)
            exact absurd h01 (by decide)
          · have hp1 : p.1.1 = k := (congrArg Prod.fst h0a).symm
            have hp2 : p.2.1 = k := (congrArg Prod.fst h1b).symm
            exact hp_c.1 (hp1.trans hp2.symm)
          · have hp1 : p.1.1 = k := (congrArg Prod.fst h1a).symm
            have hp2 : p.2.1 = k := (congrArg Prod.fst h0b).symm
            exact hp_c.1 (hp1.trans hp2.symm)
          · have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd (h0b.trans h1b.symm)
            exact absurd h01 (by decide)
        · rw [if_pos hs0] at h0
          rw [if_neg hs1] at h1
          cases h0
          rcases hs0 with h0a | h0b
          · have hoth : other p.1 = (k, 1) := by rw [← h0a]; simp [other]
            exact fun heq => hvPart1 (hoth.symm ▸ heq ▸ h1)
          · have hoth : other p.2 = (k, 1) := by rw [← h0b]; simp [other]
            exact fun heq => hvPart2 (hoth.symm ▸ heq ▸ h1)
      · by_cases hs1 : (k, (1 : Fin 2)) = p.1 ∨ (k, (1 : Fin 2)) = p.2
        · rw [if_neg hs0] at h0
          rw [if_pos hs1] at h1
          cases h1
          rcases hs1 with h1a | h1b
          · have hoth : other p.1 = (k, 0) := by rw [← h1a]; simp [other]
            exact fun heq => hvPart1 (hoth.symm ▸ heq.symm ▸ h0)
          · have hoth : other p.2 = (k, 0) := by rw [← h1b]; simp [other]
            exact fun heq => hvPart2 (hoth.symm ▸ heq.symm ▸ h0)
        · rw [if_neg hs0] at h0
          rw [if_neg hs1] at h1
          exact htree k v₀ v₁ h0 h1
    · intro s₁ s₂ v₁ v₂ hne h1 h2 heq
      have hD_one : ∀ s x, w' s = some x → x ∈ D (par s) := by
        intro s x hx
        dsimp only [w'] at hx
        by_cases hs : s = p.1 ∨ s = p.2
        · rw [if_pos hs] at hx; cases hx; rcases hs with rfl | rfl <;> assumption
        · rw [if_neg hs] at hx; exact (hmem s x hx).1
      rcases Sym2.eq_iff.mp heq with ⟨hp_eq, hv_eq⟩ | ⟨h12, h21⟩
      · dsimp only [w'] at h1 h2
        by_cases hs1 : s₁ = p.1 ∨ s₁ = p.2
        · by_cases hs2 : s₂ = p.1 ∨ s₂ = p.2
          · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
            · exact hne rfl
            · exact hp_c.2 hp_eq
            · exact hp_c.2 hp_eq.symm
            · exact hne rfl
          · rw [if_pos hs1] at h1; rw [if_neg hs2] at h2
            cases h1; subst hv_eq
            rcases hs1 with rfl | rfl
            · exact hvUsed1 s₂ hp_eq.symm h2
            · exact hvUsed2 s₂ hp_eq.symm h2
        · by_cases hs2 : s₂ = p.1 ∨ s₂ = p.2
          · rw [if_neg hs1] at h1; rw [if_pos hs2] at h2
            cases h2; subst hv_eq
            rcases hs2 with rfl | rfl
            · exact hvUsed1 s₁ hp_eq h1
            · exact hvUsed2 s₁ hp_eq h1
          · rw [if_neg hs1] at h1; rw [if_neg hs2] at h2
            exact huniq s₁ s₂ v₁ v₂ hne h1 h2 (by rw [hp_eq, hv_eq])
      · have hd1 := hD_one s₁ v₁ h1
        have hd2 := hD_one s₂ v₂ h2
        rw [h12, h21] at hd1
        exact hasym (par s₂) v₂ hd2 hd1
    · intro x
      by_cases hxv : x = v
      · subst x
        have hfeq : (univ.filter fun s => w' s = some v) =
            insert p.1 (insert p.2 (univ.filter fun s => w s = some v)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, w']
          by_cases hs : s = p.1 ∨ s = p.2
          · rw [if_pos hs]
            exact ⟨fun _ => hs.imp id Or.inl, fun _ => rfl⟩
          · rw [if_neg hs]
            refine ⟨fun h => Or.inr (Or.inr h), fun h => ?_⟩
            rcases h with rfl | rfl | h
            · exact absurd (Or.inl rfl) hs
            · exact absurd (Or.inr rfl) hs
            · exact h
        have hp1_nf : p.1 ∉ univ.filter fun s => w s = some v := by simp [hw_p1]
        have hp2_nf : p.2 ∉ univ.filter fun s => w s = some v := by simp [hw_p2]
        rw [hfeq, Finset.card_insert_of_notMem (by simp [hp12_ne, hp1_nf]),
          Finset.card_insert_of_notMem hp2_nf, hcnt v]
        simp [load']
        omega
      · have hfeq : (univ.filter fun s => w' s = some x) = (univ.filter fun s => w s = some x) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, w']
          by_cases hs : s = p.1 ∨ s = p.2
          · rw [if_pos hs]
            have hwn : w s = none := by rcases hs with rfl | rfl <;> assumption
            rw [hwn]
            simp [Ne.symm hxv]
          · rw [if_neg hs]
        rw [hfeq, hcnt x]
        simp [load', hxv]
    · intro x
      dsimp only [load']
      split_ifs with hxv
      · subst hxv; omega
      · exact hload_le x
    · have hsum : ∑ x : Fin n, load' x = (∑ x : Fin n, load x) + 1 := by
        have hstep : ∀ x : Fin n, load' x = load x + if x = v then 1 else 0 := by
          intro x; dsimp only [load']; split_ifs <;> omega
        simp_rw [hstep, Finset.sum_add_distrib]
        simp
      rw [hsum, hload_sum]
      simp

end OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H3

open Finset Function in
open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1_H1_R1.H3 := by
  intro n ι _ _ D par A O α Δ M hasym hK hOeven hα hM1 hα10 hparLoad hΔroom hdeg hcodeg hpair
  obtain ⟨φ, hφinj, hφmem⟩ :=
    OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H3.hall_matching_step1
      D par A O α hK hα hα10 hdeg hcodeg
  let dom₀ : Finset (ι × Fin 2) := univ.image φ
  have hdom₀_card : dom₀.card = O.card := by
    rw [Finset.card_image_of_injective _ hφinj, Finset.card_univ, Fintype.card_coe]
  let R : Finset (ι × Fin 2) := univ \ dom₀
  have hO_le_n : O.card ≤ n := by simpa using Finset.card_le_univ O
  have hR_card : R.card = 2 * Fintype.card ι - O.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, hdom₀_card, mul_comm]
  have hR_even : Even R.card := by
    rw [hR_card]
    obtain ⟨k, hk⟩ := hOeven
    refine ⟨Fintype.card ι - k, ?_⟩
    omega
  let compat (s₁ s₂ : ι × Fin 2) : Prop := s₁.1 ≠ s₂.1 ∧ par s₁ ≠ par s₂
  have hcompat_sym : ∀ a b, compat a b → compat b a := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  have hbad : ∀ s ∈ R, (R.filter fun s' => s' ≠ s ∧ ¬ compat s s').card ≤ Δ := by
    intro s _
    let B1 := (univ : Finset (ι × Fin 2)).filter fun s' => s' ≠ s ∧ s'.1 = s.1
    let B2 := (univ : Finset (ι × Fin 2)).filter fun s' => s' ≠ s ∧ par s' = par s
    have hsub : (R.filter fun s' => s' ≠ s ∧ ¬ compat s s') ⊆ B1 ∪ B2 := by
      intro s' hs'
      have ⟨_, hne, hnc⟩ := Finset.mem_filter.mp hs'
      simp only [compat, not_and_or, not_not] at hnc
      simp only [Finset.mem_union, B1, B2, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hnc with h1 | h2
      · exact Or.inl ⟨hne, h1.symm⟩
      · exact Or.inr ⟨hne, h2.symm⟩
    have hB1 : B1.card ≤ 1 := by
      have hsub1 : B1 ⊆ {(s.1, if s.2 = 0 then 1 else 0)} := by
        intro s' hs'
        have ⟨hne, h1⟩ := (Finset.mem_filter.mp hs').2
        rw [Finset.mem_singleton]
        ext
        · exact h1
        · have h2 : s'.2 ≠ s.2 := fun h => hne (Prod.ext h1 h)
          rcases s with ⟨s1, s2⟩
          rcases s' with ⟨s'1, s'2⟩
          dsimp only at h2 ⊢
          fin_cases s2 <;> fin_cases s'2 <;> simp_all
      exact (Finset.card_le_card hsub1).trans (by simp)
    have hB2 : B2.card + 1 ≤ Δ := by
      have hsub2 : insert s B2 ⊆ univ.filter fun s' => par s' = par s := by
        intro s' hs'
        rcases Finset.mem_insert.mp hs' with rfl | hs'
        · simp
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs').2.2⟩
      have hs_not : s ∉ B2 := by simp [B2]
      have hc := (Finset.card_le_card hsub2).trans (hparLoad (par s))
      rw [Finset.card_insert_of_notMem hs_not] at hc
      exact hc
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le B1 B2).trans (by omega))
  obtain ⟨P, hP_mem, hP_nodup, hP_finset⟩ :=
    OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H3.exists_compat_pairing
      compat hcompat_sym R Δ hR_even (fun s hs => by convert hbad s hs) (by omega)
  let w₀ (s : ι × Fin 2) : Option (Fin n) :=
    if hs : ∃ v : O, φ v = s then some (Classical.choose hs).1 else none
  have hw₀_phi : ∀ v : O, w₀ (φ v) = some v.1 := by
    intro v
    have hex : ∃ u : O, φ u = φ v := ⟨v, rfl⟩
    simp only [w₀, dif_pos hex]
    congr 1
    exact congrArg Subtype.val (hφinj (Classical.choose_spec hex))
  have hdom₀ : ∀ s, (w₀ s).isSome ↔ s ∈ dom₀ := by
    intro s
    simp only [w₀, dom₀, Finset.mem_image, Finset.mem_univ, true_and]
    split_ifs with hs
    · simp [hs]
    · simp [hs]
  have hmem₀ : ∀ s v, w₀ s = some v → v ∈ D (par s) ∧ v ∈ A s.1 := by
    intro s v hws
    dsimp only [w₀] at hws
    by_cases hex : ∃ u : O, φ u = s
    · rw [dif_pos hex] at hws
      have hv : (Classical.choose hex).1 = v := Option.some.inj hws
      rw [← hv]
      have hspec : φ (Classical.choose hex) = s := Classical.choose_spec hex
      have h := hφmem (Classical.choose hex)
      rw [hspec] at h
      exact h
    · rw [dif_neg hex] at hws
      cases hws
  have hw₀_inj : ∀ s₁ s₂ v, w₀ s₁ = some v → w₀ s₂ = some v → s₁ = s₂ := by
    intro s₁ s₂ v h1 h2
    dsimp only [w₀] at h1 h2
    by_cases hex1 : ∃ u : O, φ u = s₁
    · by_cases hex2 : ∃ u : O, φ u = s₂
      · rw [dif_pos hex1] at h1
        rw [dif_pos hex2] at h2
        have h1' : (Classical.choose hex1).1 = v := Option.some.inj h1
        have h2' : (Classical.choose hex2).1 = v := Option.some.inj h2
        have hv_eq : Classical.choose hex1 = Classical.choose hex2 :=
          Subtype.ext (h1'.trans h2'.symm)
        rw [← Classical.choose_spec hex1, ← Classical.choose_spec hex2, hv_eq]
      · rw [dif_neg hex2] at h2; cases h2
    · rw [dif_neg hex1] at h1; cases h1
  have htree₀ : ∀ k v₀ v₁, w₀ (k, 0) = some v₀ → w₀ (k, 1) = some v₁ → v₀ ≠ v₁ := by
    intro k v₀ v₁ h0 h1 heq
    subst heq
    have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd (hw₀_inj (k, 0) (k, 1) v₀ h0 h1)
    exact absurd h01 (by decide)
  have huniq₀ : ∀ s₁ s₂ v₁ v₂, s₁ ≠ s₂ → w₀ s₁ = some v₁ → w₀ s₂ = some v₂ →
      s(par s₁, v₁) ≠ s(par s₂, v₂) := by
    intro s₁ s₂ v₁ v₂ hne h1 h2 heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨h12, h21⟩
    · subst hv
      exact hne (hw₀_inj s₁ s₂ v₁ h1 h2)
    · have hd1 := (hmem₀ s₁ v₁ h1).1
      have hd2 := (hmem₀ s₂ v₂ h2).1
      rw [h12, h21] at hd1
      exact hasym (par s₂) v₂ hd2 hd1
  have hcnt₀ : ∀ v : Fin n, (univ.filter fun s => w₀ s = some v).card = if v ∈ O then 1 else 0 := by
    intro v
    by_cases hv : v ∈ O
    · simp only [hv, if_true]
      have hfeq : (univ.filter fun s => w₀ s = some v) = {φ ⟨v, hv⟩} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hs; exact hw₀_inj s (φ ⟨v, hv⟩) v hs (hw₀_phi ⟨v, hv⟩)
        · rintro rfl; exact hw₀_phi ⟨v, hv⟩
      rw [hfeq, Finset.card_singleton]
    · simp only [hv, if_false]
      apply Finset.card_eq_zero.mpr
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hs
      dsimp only [w₀] at hs
      by_cases hex : ∃ u : O, φ u = s
      · rw [dif_pos hex] at hs
        have h1 : (Classical.choose hex).1 = v := Option.some.inj hs
        exact hv (h1 ▸ (Classical.choose hex).2)
      · rw [dif_neg hex] at hs
        cases hs
  have hP_len : P.length ≤ Fintype.card ι := by
    have hlen :=
      OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H3.flatMap_pair_length P
    have hc : 2 * P.length = R.card := by
      rw [← hlen, ← List.toFinset_card_of_nodup hP_nodup, hP_finset]
    omega
  have hP_disj : ∀ s ∈ P.flatMap (fun p => [p.1, p.2]), s ∉ dom₀ := by
    intro s hs
    have : s ∈ R := hP_finset ▸ List.mem_toFinset.mpr hs
    exact (Finset.mem_sdiff.mp this).2
  obtain ⟨w, load, hdom, hmem, htree, huniq, hcnt, hload_le, _⟩ :=
    OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1_H3.greedy_pair_assign
      D par A O Δ M hasym hM1 hparLoad hpair w₀ dom₀ hdom₀ hmem₀ htree₀ huniq₀ hcnt₀ P
      hP_len (fun p hp => (hP_mem p hp).2.2.2) hP_nodup hP_disj
  have hall_some : ∀ s : ι × Fin 2, (w s).isSome := by
    intro s
    rw [hdom]
    by_cases hs : s ∈ dom₀
    · exact Or.inl hs
    · right
      have hsR : s ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩
      rw [← hP_finset, List.mem_toFinset] at hsR
      exact hsR
  let wval (s : ι × Fin 2) : Fin n := (w s).get (hall_some s)
  have hwval_eq : ∀ s, w s = some (wval s) := fun s => (Option.some_get (hall_some s)).symm
  refine ⟨wval, fun s => hmem s (wval s) (hwval_eq s),
    fun k => htree k (wval (k, 0)) (wval (k, 1)) (hwval_eq (k, 0)) (hwval_eq (k, 1)),
    fun s₁ s₂ hne => huniq s₁ s₂ (wval s₁) (wval s₂) hne (hwval_eq s₁) (hwval_eq s₂), ?_, ?_⟩
  · intro v
    have hfeq : (univ.filter fun s => wval s = v) = (univ.filter fun s => w s = some v) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hwval_eq s, Option.some.injEq]
    rw [hfeq, hcnt v]
    by_cases hv : v ∈ O
    · simp only [hv, if_true, iff_true]; exact ⟨load v, by ring⟩
    · simp only [hv, if_false, iff_false, Nat.not_odd_iff_even]; exact ⟨load v, by ring⟩
  · intro v
    have hfeq : (univ.filter fun s => wval s = v) = (univ.filter fun s => w s = some v) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hwval_eq s, Option.some.injEq]
    rw [hfeq, hcnt v]
    have hlv := hload_le v
    split_ifs <;> omega
