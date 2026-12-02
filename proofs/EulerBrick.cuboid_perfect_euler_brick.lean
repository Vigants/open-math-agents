import FormalConjectures.Wikipedia.EulerBrick

/-!
Sharipov's reduction of the perfect Euler brick problem to the three Cuboid conjectures
(arXiv:1108.5348). Reused from the incumbent proof: the factored form of Sharipov's polynomial `P`,
its `(a, b)`-symmetry, the rational parametrisation `F/(S+Z)`, `E/(S+Y)`, `X/(S+D)` cleared to the
integer triple `F(S+D)(S+Y)`, `E(S+D)(S+Z)`, `X(S+Y)(S+Z)` with `T = (S+D)(S+Y)(S+Z)`, the gcd
extraction lemma, `root_contra` (rational root of a monic irreducible integer polynomial), the
case split of `main_cases` and the gcd argument of `sq_contra`.
New here: the parametrisation is passed as three homogeneous quadratic relations
`T^2 - A^2 = (Z/S)(T^2 + A^2)` etc., rescaled by the gcd and substituted directly into `P`
(no homogeneity lemma, no field_simp), they give `a^2 < t^2`, `b^2 < t^2` directly, and the
square case uses `exists_eq_pow_of_mul_eq_pow` on natural absolute values.
-/

open Polynomial

namespace EBP

private def P (a b u t : ℚ) : ℚ :=
  (2 * u * t) ^ 2 * (t ^ 2 + a ^ 2) ^ 2 * (t ^ 2 + b ^ 2) ^ 2
  + (t ^ 2 - b ^ 2) ^ 2 * (t ^ 2 + u ^ 2) ^ 2 * (t ^ 2 + a ^ 2) ^ 2
  + (t ^ 2 - a ^ 2) ^ 2 * (t ^ 2 + u ^ 2) ^ 2 * (t ^ 2 + b ^ 2) ^ 2
  - (t ^ 2 + u ^ 2) ^ 2 * (t ^ 2 + a ^ 2) ^ 2 * (t ^ 2 + b ^ 2) ^ 2

private lemma P_symm (a b u t : ℚ) : P a b u t = P b a u t := by unfold P; ring

private lemma root_contra {f : ℤ[X]} (k : ℕ) (hm : f.Monic) (hd : f.natDegree = k) (hk : 2 ≤ k)
    (hi : Irreducible f) {r : ℚ} (hr : aeval r f = 0) : False :=
  hi.aeval_ne_zero_of_natDegree_ne_one (by omega) (isInteger_of_is_root_of_monic hm hr) hr

private lemma gcd_nonneg' (a b : ℤ) : 0 ≤ gcd a b := by rw [← Int.coe_gcd]; positivity

private lemma extract (A B C : ℤ) (hA : 0 < A) : ∃ g a b c : ℤ, 0 < g ∧ A = g * a ∧ B = g * b ∧
    C = g * c ∧ gcd a (gcd b c) = 1 := by
  set g := gcd A (gcd B C) with hg
  obtain ⟨a, ha⟩ : g ∣ A := gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ B := (gcd_dvd_right _ _).trans (gcd_dvd_left _ _)
  obtain ⟨c, hc⟩ : g ∣ C := (gcd_dvd_right _ _).trans (gcd_dvd_right _ _)
  have hg0 : 0 ≤ g := gcd_nonneg' _ _
  have hgne : g ≠ 0 := fun h0 => by rw [h0, zero_mul] at ha; omega
  refine ⟨g, a, b, c, lt_of_le_of_ne hg0 hgne.symm, ha, hb, hc, ?_⟩
  have key : g = g * gcd a (gcd b c) := by
    conv_lhs => rw [hg, ha, hb, hc]
    rw [gcd_mul_left g b c, Int.normalize_of_nonneg hg0, gcd_mul_left, Int.normalize_of_nonneg hg0]
  exact mul_left_cancel₀ hgne (key.symm.trans (mul_one g).symm)

private lemma eq_case {a b t : ℚ} (ha : 0 < a) (htb : b ^ 2 < t ^ 2) (hP : P a b a t = 0) : False := by
  have := sub_pos.2 htb
  have : 0 < (t ^ 2 + a ^ 2) ^ 4 * (t ^ 2 - b ^ 2) ^ 2 := by positivity
  unfold P at hP; linarith

private lemma sq_contra (h₂ : EulerBrick.CuboidTwo) {a b u : ℤ} (hb : 0 < b)
    (hu : 0 < u) (hg : gcd a (gcd b u) = 1) (hbu : b ≠ u) (hsq : b * u = a ^ 2)
    {t : ℚ} (hta : (a : ℚ) ^ 2 < t ^ 2) (hP : P a b u t = 0) : False := by
  have hd : gcd b u = 1 := Int.eq_one_of_dvd_one (gcd_nonneg' _ _) <| hg ▸ dvd_gcd
    ((Int.pow_dvd_pow_iff two_ne_zero).1 (by rw [← hsq, sq]; exact mul_dvd_mul (gcd_dvd_left _ _) (gcd_dvd_right _ _)))
    dvd_rfl
  have hd' : Int.gcd b u = 1 := by exact_mod_cast (Int.coe_gcd b u).trans hd
  have hN : b.natAbs * u.natAbs = a.natAbs ^ 2 := by rw [← Int.natAbs_mul, hsq, Int.natAbs_pow]
  obtain ⟨p, hp⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hd') hN
  obtain ⟨q, hq⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 ((Nat.gcd_comm _ _).trans hd')) ((mul_comm _ _).trans hN)
  have hpq : p.Coprime q := (Nat.coprime_pow_right_iff two_pos _ _).1
    ((Nat.coprime_pow_left_iff two_pos _ _).1 (by rw [← hp, ← hq]; exact hd'))
  obtain rfl : b = p ^ 2 := by rw [← Int.natAbs_of_nonneg hb.le, hp, Nat.cast_pow]
  obtain rfl : u = q ^ 2 := by rw [← Int.natAbs_of_nonneg hu.le, hq, Nat.cast_pow]
  have hf := h₂ hpq (Nat.pos_of_ne_zero fun h => by simp [h] at hb) (Nat.pos_of_ne_zero fun h => by simp [h] at hu)
    fun h => hbu (by rw [h])
  unfold EulerBrick.CuboidTwoFor at hf
  refine root_contra 10 (by monicity!) (by compute_degree!) (by norm_num) hf (r := t) ?_
  have e : (a : ℚ) ^ 2 = p ^ 2 * q ^ 2 := by exact_mod_cast hsq.symm
  simp [map_ofNat]
  apply mul_left_cancel₀ (sub_pos.2 (e ▸ hta)).ne'
  unfold P at hP; push_cast at hP; rw [e] at hP; linear_combination hP

private lemma main_cases (h₁ : EulerBrick.CuboidOne) (h₂ : EulerBrick.CuboidTwo)
    (h₃ : EulerBrick.CuboidThree) (a b u : ℤ) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hg : gcd a (gcd b u) = 1) (X Y Z G T : ℚ) (h : X ^ 2 + Y ^ 2 + Z ^ 2 = 1)
    (hY : 0 < Y) (hZ : 0 < Z) (hG : G ≠ 0) (hA : T ^ 2 - (G * a) ^ 2 = Z * (T ^ 2 + (G * a) ^ 2))
    (hB : T ^ 2 - (G * b) ^ 2 = Y * (T ^ 2 + (G * b) ^ 2))
    (hU : 2 * (G * u) * T = X * (T ^ 2 + (G * u) ^ 2)) : False := by
  obtain ⟨t, rfl⟩ : ∃ t, T = G * t := ⟨T / G, (mul_div_cancel₀ T hG).symm⟩
  replace hA : t ^ 2 - a ^ 2 = Z * (t ^ 2 + a ^ 2) :=
    mul_left_cancel₀ (pow_ne_zero 2 hG) (by linear_combination hA)
  replace hB : t ^ 2 - b ^ 2 = Y * (t ^ 2 + b ^ 2) :=
    mul_left_cancel₀ (pow_ne_zero 2 hG) (by linear_combination hB)
  replace hU : 2 * u * t = X * (t ^ 2 + u ^ 2) :=
    mul_left_cancel₀ (pow_ne_zero 2 hG) (by linear_combination hU)
  have hta : (a : ℚ) ^ 2 < t ^ 2 := by linarith [mul_pos hZ (by positivity : (0 : ℚ) < t ^ 2 + a ^ 2)]
  have htb : (b : ℚ) ^ 2 < t ^ 2 := by linarith [mul_pos hY (by positivity : (0 : ℚ) < t ^ 2 + b ^ 2)]
  have hP : P a b u t = 0 := by
    unfold P; rw [hA, hB, hU]; linear_combination ((t ^ 2 + u ^ 2) * (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) ^ 2 * h
  by_cases hau : a = u
  · subst hau; exact eq_case (by exact_mod_cast ha) htb hP
  by_cases hbu : b = u
  · subst hbu; exact eq_case (by exact_mod_cast hb) hta (P_symm _ _ _ _ ▸ hP)
  by_cases hab : a = b
  · subst hab
    have hgua : gcd u a = 1 := Int.eq_one_of_dvd_one (gcd_nonneg' _ _) <|
      hg ▸ dvd_gcd (gcd_dvd_right _ _) (dvd_gcd (gcd_dvd_right _ _) (gcd_dvd_left _ _))
    have hf := h₁ hgua hu ha (Ne.symm hau)
    unfold EulerBrick.CuboidOneFor at hf
    refine root_contra 8 (by monicity!) (by compute_degree!) (by norm_num) hf (r := t) ?_
    have hpos : (0 : ℚ) < (t ^ 2 + (a : ℚ) ^ 2) ^ 2 := by positivity
    simp [map_ofNat]
    apply mul_left_cancel₀ hpos.ne'
    unfold P at hP; linear_combination hP
  by_cases hs1 : b * u = a ^ 2
  · exact sq_contra h₂ hb hu hg hbu hs1 hta hP
  by_cases hs2 : a * u = b ^ 2
  · have hg' : gcd b (gcd a u) = 1 := Int.eq_one_of_dvd_one (gcd_nonneg' _ _) <|
      hg ▸ dvd_gcd ((gcd_dvd_right _ _).trans (gcd_dvd_left _ _))
        (dvd_gcd (gcd_dvd_left _ _) ((gcd_dvd_right _ _).trans (gcd_dvd_right _ _)))
    exact sq_contra h₂ ha hu hg' hau hs2 htb (P_symm _ _ _ _ ▸ hP)
  have hf := h₃ hg ha hb hu hab hbu (Ne.symm hau) hs1 hs2
  unfold EulerBrick.CuboidThreeFor at hf
  refine root_contra 12 (by monicity!) (by compute_degree!) (by norm_num) hf (r := t) ?_
  simp [map_ofNat]
  unfold P at hP; linear_combination hP

end EBP

theorem OMA.solution : type_of% @EulerBrick.cuboid_perfect_euler_brick := by
  rintro h₁ h₂ h₃ ⟨x, y, z, ⟨⟨⟨f, hf⟩, ⟨e, he⟩, ⟨d, hd⟩⟩, ⟨s, hs⟩⟩⟩
  obtain ⟨g, a, b, u, hg, hA, hB, hU, hgcd⟩ :=
    EBP.extract (f * (s + d) * (s + y)) (e * (s + d) * (s + z)) (x * (s + y) * (s + z)) (by positivity)
  refine EBP.main_cases h₁ h₂ h₃ a b u (pos_of_mul_pos_right (hA ▸ by positivity : 0 < g * a) hg.le)
    (pos_of_mul_pos_right (hB ▸ by positivity : 0 < g * b) hg.le)
    (pos_of_mul_pos_right (hU ▸ by positivity : 0 < g * u) hg.le) hgcd (x / s) (y / s) (z / s) g
    ((s + d) * (s + y) * (s + z)) ?_ (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ <;>
    qify [← PNat.coe_inj] at hf he hd hs hA hB hU
  · field_simp; linear_combination hs
  · rw [← hA, div_mul_eq_mul_div, eq_div_iff (by positivity)]; linear_combination (s + d) ^ 2 * (s + y) ^ 2 * (s + z) * (hf - hs)
  · rw [← hB, div_mul_eq_mul_div, eq_div_iff (by positivity)]; linear_combination (s + d) ^ 2 * (s + z) ^ 2 * (s + y) * (he - hs)
  · rw [← hU, div_mul_eq_mul_div, eq_div_iff (by positivity)]; linear_combination x * (s + y) ^ 2 * (s + z) ^ 2 * (hd - hs)
