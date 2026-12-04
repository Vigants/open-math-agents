import FormalConjectures.GreensOpenProblems.«40»
import Mathlib

/-!
Covering codes of radius two with density tending to one (Struik).
Same construction and argument as the incumbent proof (credit: mucoucah), with all of its steps
reused: the radius two ball bound, the sphere covering bound, the linear statistics, the
Preparata style syndrome map Phi over GaloisField 2 (2k+1), the two flip lemma core (same
witnesses and linear combinations), cube injectivity, the dichotomy that z^2+z or z^2+z+1 hits
every element, the graph code, the density estimate and the final arithmetic (incumbent credits
the solver as mucoucah; the ball bound follows the accepted upper_bound_f_two proof). Shortened
here by: inlining the two flip lemma and its wrapper into the code construction (stated for an
arbitrary field) after substituting the targets, one simp call per case, a ball bound via
card_le_card_of_injOn, a compact dichotomy proof (one shared lemma that z^2+z never equals
w^2+w+1), a surjOn bound for the weight in the graph code, and simp for the card identities.
-/

open Green40 Finset
open scoped ENNReal Pointwise

namespace OMA.G40

theorem card_bound (n : ℕ) : (hammingBallFinset n 2).card ≤ 1 + n + n.choose 2 := by
  refine (card_le_card_of_injOn (fun x : 𝔽₂ n => univ.filter (x · ≠ 0))
    (t := univ.powersetCard 0 ∪ univ.powersetCard 1 ∪ univ.powersetCard 2) (fun x hx => ?_)
    fun x _ y _ h => funext fun i => ?_).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _) |>.trans_eq (by simp [card_powersetCard]))
  · have h : (univ.filter (x · ≠ 0)).card ≤ 2 := (mem_filter.1 hx).2
    simp only [mem_coe, mem_union, mem_powersetCard, subset_univ, true_and]
    omega
  · simp only [Finset.ext_iff, mem_filter, mem_univ, true_and] at h
    exact (by decide : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b) _ _ (h i)

theorem ball_eq (n : ℕ) : Nat.card (hammingBall n 2) = (hammingBallFinset n 2).card := by
  have h : hammingBall n 2 = ↑(hammingBallFinset n 2) := by
    ext x
    simp [hammingBall, hammingBallFinset]
  rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]

theorem lower (n : ℕ) (V : Finset (𝔽₂ n)) (hV : IsCoveringFinset n 2 V) :
    (1 : ℝ≥0∞) ≤ (V.card : ℝ≥0∞) * (Nat.card (hammingBall n 2) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
  have h1 : (V + hammingBallFinset n 2).card ≤ V.card * (hammingBallFinset n 2).card :=
    card_add_le
  unfold IsCoveringFinset at hV
  rw [hV, card_univ, ← ball_eq, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
  exact_mod_cast h1

theorem dens (A D t : ℕ) (ht : 0 < t) (h : A * t ≤ D * (t + 1)) :
    (A : ℝ≥0∞) / (D : ℝ≥0∞) ≤ 1 + (t : ℝ≥0∞)⁻¹ := by
  have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.ne'
  have ht' : (t : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top t
  have h1 : (A : ℝ≥0∞) * t ≤ D * (t + 1) := by exact_mod_cast h
  apply ENNReal.div_le_of_le_mul
  calc (A : ℝ≥0∞) = A * t * (t : ℝ≥0∞)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel ht0 ht', mul_one]
    _ ≤ D * (t + 1) * (t : ℝ≥0∞)⁻¹ := by gcongr
    _ = (1 + (t : ℝ≥0∞)⁻¹) * D := by
        rw [mul_assoc, add_mul, ENNReal.mul_inv_cancel ht0 ht', one_mul, mul_comm]

section Statistics
variable {M H : Type*} [Fintype M] [AddCommMonoid H] [Module (ZMod 2) H]

def stat (l : M → H) (w : M → ZMod 2) : H :=
  ∑ i, w i • l i

theorem stat_add (l : M → H) (w w' : M → ZMod 2) :
    stat l (w + w') = stat l w + stat l w' := by
  simp only [stat, Pi.add_apply, add_smul, sum_add_distrib]

theorem stat_single [DecidableEq M] (l : M → H) (i : M) :
    stat l (Pi.single i (1 : ZMod 2) : M → ZMod 2) = l i := by
  simp [stat, Pi.single_apply]

theorem stat_flip2 [DecidableEq M] (l : M → H) (x : M → ZMod 2) (i j : M) :
    stat l (x + ((Pi.single i (1 : ZMod 2) : M → ZMod 2) + (Pi.single j (1 : ZMod 2) : M → ZMod 2)))
      = stat l x + l i + l j := by
  rw [stat_add, stat_add, stat_single, stat_single, add_assoc]

end Statistics

theorem norm_two {M : Type*} [Fintype M] [DecidableEq M] (i j : M) :
    hammingNorm ((Pi.single i (1 : ZMod 2) : M → ZMod 2) + (Pi.single j (1 : ZMod 2) : M → ZMod 2)) ≤ 2 := by
  unfold hammingNorm
  refine (card_le_card fun l hl => ?_).trans (card_le_two (a := i) (b := j))
  by_contra hne
  simp only [mem_insert, mem_singleton, not_or] at hne
  exact (mem_filter.1 hl).2 (by rw [Pi.add_apply, Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2, add_zero])

section Projections
variable {F K1 K2 : Type*} [Field F] [AddCommGroup K1] [AddCommGroup K2]

def lA1 : F ⊕ F ⊕ K1 ⊕ K2 → F :=
  Sum.elim id (fun _ => 0)

def lA3 : F ⊕ F ⊕ K1 ⊕ K2 → F :=
  Sum.elim (fun u => u ^ 3) (fun _ => 0)

def lB1 : F ⊕ F ⊕ K1 ⊕ K2 → F :=
  Sum.elim (fun _ => 0) (Sum.elim id (fun _ => 0))

def lB3 : F ⊕ F ⊕ K1 ⊕ K2 → F :=
  Sum.elim (fun _ => 0) (Sum.elim (fun v => v ^ 3) (fun _ => 0))

def lT1 : F ⊕ F ⊕ K1 ⊕ K2 → K1 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim id (fun _ => 0)))

def lT2 : F ⊕ F ⊕ K1 ⊕ K2 → K2 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) id))

def lP : F ⊕ F ⊕ K1 ⊕ K2 → ZMod 2 :=
  Sum.elim (fun _ => 1) (fun _ => 0)

end Projections

def Phi (F K1 K2 : Type*) [Field F] [Fintype F] [Module (ZMod 2) F]
    [AddCommGroup K1] [AddCommGroup K2] [Fintype K1] [Fintype K2]
    [Module (ZMod 2) K1] [Module (ZMod 2) K2]
    (pair : K1 × K2 → F) (w : F ⊕ F ⊕ K1 ⊕ K2 → ZMod 2) : F × F × ZMod 2 :=
  (stat lA1 w + stat lB1 w,
   stat lA3 w + stat lA1 w ^ 3 + stat lB3 w
     + pair (stat lT1 w, stat lT2 w),
   stat lP w)

theorem cube_inj (F : Type*) [Field F] [Fintype F] (k : ℕ)
    (hcard : Fintype.card F = 2 ^ (2 * k + 1)) (x y : F) (h : x ^ 3 = y ^ 3) : x = y := by
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card F - 1 = 3 * r + 1 := by
    have : (2 ^ 2) ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [hcard, pow_succ, pow_mul]
    exact ⟨(2 * (2 ^ 2) ^ k - 2) / 3, by omega⟩
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using h
  have h3 : (x / y) ^ 3 = 1 := by rw [div_pow, h, div_self (pow_ne_zero 3 hy)]
  have h1 := FiniteField.pow_card_sub_one_eq_one (x / y) (by rintro h0; simp [h0] at h3)
  rwa [hr, pow_succ, pow_mul, h3, one_pow, one_mul, div_eq_one_iff_eq hy] at h1

theorem dich (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0)
    (hinj : ∀ z : F, z ^ 3 = 1 → z = 1) (γ : F) :
    ∃ z : F, z ^ 2 + z = γ ∨ z ^ 2 + z + 1 = γ := by
  have hB (a b : F) (h : a ^ 2 + a = b ^ 2 + b + 1) : False := by
    have h1 := hinj (a + b) (by
      linear_combination (a + b + 1) * h + ((a + b + 1) * (b ^ 2 + b + a * b) - (a + b) ^ 2) * h2)
    exact one_ne_zero (by linear_combination h - (a - b + 2) * h1 + 2 * b * h2 : (1 : F) = 0)
  have hc := card_le_mul_card_image (f := fun z : F => z ^ 2 + z) univ 2 fun y hy => by
    obtain ⟨z0, -, rfl⟩ := mem_image.1 hy
    refine (card_le_card fun z hz => ?_).trans (card_le_two (a := z0) (b := z0 + 1))
    have h : z ^ 2 + z = z0 ^ 2 + z0 := (mem_filter.1 hz).2
    rcases mul_eq_zero.1 (by linear_combination h : (z - z0) * (z + z0 + 1) = 0) with h | h
    · simp [sub_eq_zero.1 h]
    · simp [show z = z0 + 1 by linear_combination h - (z0 + 1) * h2]
  set S := univ.image fun z : F => z ^ 2 + z
  have hd : Disjoint S (S.image (· + 1)) := by
    simp only [disjoint_left, S, mem_image, mem_univ, true_and]
    rintro _ ⟨a, rfl⟩ ⟨_, ⟨b, rfl⟩, h⟩
    exact hB a b h.symm
  have hu := eq_univ_of_card (S ∪ S.image (· + 1)) (le_antisymm (card_le_univ _) (by
    rw [card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective 1)]
    rw [card_univ] at hc
    omega))
  have hγ : γ ∈ S ∪ S.image (· + 1) := hu ▸ mem_univ γ
  simp only [S, mem_union, mem_image, mem_univ, true_and] at hγ
  rcases hγ with ⟨z, hz⟩ | ⟨_, ⟨z, rfl⟩, hz⟩
  exacts [⟨z, .inl hz⟩, ⟨z, .inr hz⟩]

theorem graph_cover {M : Type*} [Fintype M] [DecidableEq M] (m s : ℕ)
    (hm : Fintype.card M = m) (Ψ : (M → ZMod 2) → (Fin s → ZMod 2))
    (hΨ : ∀ (x : M → ZMod 2) (t : Fin s → ZMod 2),
      ∃ b : M → ZMod 2, hammingNorm b ≤ 2 ∧ Ψ (x + b) = t) :
    ∃ V : Finset (𝔽₂ (m + s)), V.card ≤ 2 ^ m ∧ IsCoveringFinset (m + s) 2 V := by
  subst hm
  let e : M ⊕ Fin s ≃ Fin (Fintype.card M + s) :=
    (Equiv.sumCongr (Fintype.equivFin M) (Equiv.refl (Fin s))).trans finSumFinEquiv
  let enc : (M → ZMod 2) → 𝔽₂ (Fintype.card M + s) :=
    fun x i => Sum.elim x (Ψ x) (e.symm i)
  refine ⟨univ.image enc, card_image_le.trans (by rw [card_univ, Fintype.card_fun, ZMod.card]),
    eq_univ_iff_forall.2 fun z => ?_⟩
  obtain ⟨b, hb, hbΨ⟩ := hΨ (fun j => z (e (.inl j))) (fun j => z (e (.inr j)))
  refine mem_add.2 ⟨enc ((fun j => z (e (.inl j))) + b), mem_image_of_mem _ (mem_univ _),
    fun i => Sum.elim b (fun _ => (0 : ZMod 2)) (e.symm i), ?_, ?_⟩
  · refine mem_filter.2 ⟨mem_univ _, le_trans (card_le_card_of_surjOn (fun j => e (.inl j))
      fun i hi => ?_) hb⟩
    obtain ⟨y | y, rfl⟩ := e.surjective i
    · exact ⟨y, by simpa using hi, rfl⟩
    · simp at hi
  · funext i
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · simp only [enc, Pi.add_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp only [enc, Pi.add_apply, Equiv.symm_apply_apply, Sum.elim_inr, add_zero]
      exact congrFun hbΨ j

def mlen (k : ℕ) : ℕ := 2 ^ (2 * k + 1) + (2 ^ (2 * k + 1) + (2 ^ k + 2 ^ (k + 1)))

theorem exists_code (k : ℕ) (F : Type*) [Field F] [Fintype F] [Module (ZMod 2) F]
    (hF : Fintype.card F = 2 ^ (2 * k + 1)) (h2 : (2 : F) = 0) :
    ∃ V : Finset (𝔽₂ (mlen k + (4 * k + 3))),
      V.card ≤ 2 ^ mlen k ∧ IsCoveringFinset (mlen k + (4 * k + 3)) 2 V := by
  classical
  have hinj := cube_inj F k hF
  have hpc : Fintype.card ((Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2)) = Fintype.card F := by
    simp [hF]; ring
  have hsc : Fintype.card (F × F × ZMod 2) = Fintype.card (Fin (4 * k + 3) → ZMod 2) := by
    simp [hF]; ring
  let pair := Fintype.equivOfCardEq hpc
  let encS := Fintype.equivOfCardEq hsc
  refine graph_cover (M := F ⊕ F ⊕ (Fin k → ZMod 2) ⊕ (Fin (k + 1) → ZMod 2)) (mlen k) (4 * k + 3)
    ?_ (fun w => encS (Phi F (Fin k → ZMod 2) (Fin (k + 1) → ZMod 2) pair w)) fun x t => ?_
  · simp [hF, mlen]
  · obtain ⟨⟨a, bt, π⟩, rfl⟩ := encS.surjective t
    have hcube : ∀ y : F, ∃ r : F, r ^ 3 = y :=
      fun y => Finite.injective_iff_surjective.mp (fun x y h => hinj x y h) y
    suffices ∃ i j, Phi F (Fin k → ZMod 2) (Fin (k + 1) → ZMod 2) pair
        (x + (Pi.single i (1 : ZMod 2) + Pi.single j 1)) = (a, bt, π) by
      obtain ⟨i, j, h⟩ := this
      exact ⟨_, norm_two i j, congrArg encS h⟩
    simp only [Phi, stat_flip2, Prod.mk.injEq]
    generalize stat lA1 x = A1, stat lA3 x = A3, stat lB1 x = B1, stat lB3 x = B3,
      stat lT1 x = T1, stat lT2 x = T2, stat lP x = P
    obtain ⟨d, rfl⟩ : ∃ d, a = d + A1 + B1 := ⟨a - A1 - B1, by ring⟩
    obtain ⟨e, rfl⟩ : ∃ e, bt = e + A3 + B3 + pair (T1, T2) + A1 ^ 3 :=
      ⟨bt - A3 - B3 - pair (T1, T2) - A1 ^ 3, by ring⟩
    by_cases hp : P = π
    · by_cases hA : d = 0
      · subst hA
        obtain ⟨⟨j1, j2⟩, hj⟩ := pair.surjective (e + pair (T1, T2))
        refine ⟨.inr (.inr (.inl (j1 - T1))), .inr (.inr (.inr (j2 - T2))), ?_, ?_, ?_⟩ <;>
          simp only [lA1, lA3, lB1, lB3, lT1, lT2, lP, Sum.elim_inl, Sum.elim_inr, add_zero, id_eq,
            add_sub_cancel]
        · ring
        · rw [hj]; ring
        · exact hp
      · have hd3 : d ^ 3 * (e / d ^ 3) = e := by field_simp
        obtain ⟨z, hz | hz⟩ := dich F h2 (fun z hz => hinj z 1 (by rw [hz, one_pow])) (e / d ^ 3)
        · refine ⟨.inl (d * z - A1), .inl (d - d * z + A1), ?_, ?_, ?_⟩ <;>
            simp only [lA1, lA3, lB1, lB3, lT1, lT2, lP, Sum.elim_inl, add_zero, id_eq]
          · ring
          · linear_combination d ^ 3 * hz + hd3 + (d ^ 3 - 2 * d ^ 3 * z + d ^ 3 * z ^ 2
              + 3 * A1 * d * (d - d * z + A1)) * h2
          · exact (by decide : ∀ P π : ZMod 2, P = π → P + 1 + 1 = π) P π hp
        · refine ⟨.inr (.inl (d * z)), .inr (.inl (d - d * z)), ?_, ?_, ?_⟩ <;>
            simp only [lA1, lA3, lB1, lB3, lT1, lT2, lP, Sum.elim_inl, Sum.elim_inr, add_zero, id_eq]
          · ring
          · linear_combination d ^ 3 * hz + hd3 + (d ^ 3 * (z ^ 2 - 2 * z)) * h2
          · exact hp
    · obtain ⟨r, hr⟩ := hcube (e + (d + A1) ^ 3 - d ^ 3)
      refine ⟨.inl (r - (d + A1)), .inr (.inl (d - (r - (d + A1)))), ?_, ?_, ?_⟩ <;>
        simp only [lA1, lA3, lB1, lB3, lT1, lT2, lP, Sum.elim_inl, Sum.elim_inr, add_zero, id_eq]
      · ring
      · linear_combination hr - 3 * (r - (d + A1)) * d * (d + A1) * h2
      · exact (by decide : ∀ P π : ZMod 2, P ≠ π → P + 1 = π) P π hp
  
theorem arith (t N0 : ℕ) : ∃ k : ℕ, N0 ≤ k ∧
    (1 + (mlen k + (4 * k + 3)) + (mlen k + (4 * k + 3)).choose 2) * t ≤
      2 ^ (4 * k + 3) * (t + 1) := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k, N0 ≤ k ∧ 8 * t + 8 ≤ k := ⟨N0 + 8 * t + 8, by omega, by omega⟩
  refine ⟨k, hk1, ?_⟩
  have hks : k < 2 ^ k := Nat.lt_two_pow_self
  have e1 : 2 ^ (2 * k + 1) = 2 * (2 ^ k) ^ 2 := by ring
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have e3 : 2 ^ (4 * k + 3) = 8 * (2 ^ k) ^ 4 := by ring
  unfold mlen
  rw [e1, e2, e3]
  clear e1 e2 e3
  generalize 2 ^ k = s at *
  generalize hn : 2 * s ^ 2 + (2 * s ^ 2 + (s + 2 * s)) + (4 * k + 3) = n
  have hs : 8 * t + 9 ≤ s := by omega
  have hc : 2 * n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    omega
  have hb : 2 * (1 + n + n.choose 2) ≤ (n + 1) ^ 2 + 1 := by nlinarith [hc]
  have hn1 : n + 1 ≤ 4 * s ^ 2 + 8 * s := by
    rw [← hn]
    nlinarith [hks]
  have h1 : (n + 1) ^ 2 ≤ (4 * s ^ 2 + 8 * s) ^ 2 := Nat.pow_le_pow_left hn1 2
  have hbt : 2 * (1 + n + n.choose 2) * t ≤ ((4 * s ^ 2 + 8 * s) ^ 2 + 1) * t :=
    Nat.mul_le_mul_right t (hb.trans (Nat.add_le_add_right h1 1))
  have h2 : 16 * s ^ 3 * (8 * t + 8) ≤ 16 * s ^ 3 * s := Nat.mul_le_mul_left _ (by omega)
  have h3 : s ^ 2 * t ≤ s ^ 3 * t :=
    Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h4 : t ≤ s ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) s)
  nlinarith [hbt, h2, h3, h4]

theorem freq_bound (t : ℕ) (ht : 0 < t) :
    ∃ᶠ n in Filter.atTop, minDensityFinset n 2 ≤ 1 + (t : ℝ≥0∞)⁻¹ := by
  refine Filter.frequently_atTop.2 fun N0 => ?_
  obtain ⟨k, hk, hk2⟩ := arith t N0
  have := Fintype.ofFinite (GaloisField 2 (2 * k + 1))
  obtain ⟨V, hVc, hVcov⟩ := exists_code k (GaloisField 2 (2 * k + 1))
    (by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (2 * k + 1) (by omega))
    CharTwo.two_eq_zero
  refine ⟨mlen k + (4 * k + 3), by omega, (iInf₂_le V hVcov).trans ?_⟩
  have hfinal := dens (V.card * Nat.card (hammingBall (mlen k + (4 * k + 3)) 2))
    (2 ^ (mlen k + (4 * k + 3))) t ht
    ((Nat.mul_le_mul_right t (Nat.mul_le_mul hVc ((ball_eq _).trans_le (card_bound _)))).trans (by
      rw [mul_assoc, pow_add, mul_assoc]; exact Nat.mul_le_mul_left _ hk2))
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hfinal

end OMA.G40

theorem OMA.solution : type_of% @Green40.green_40.variants.arbitrary_subsets_sanity_f_tilde_two := by
  unfold Green40.f_tilde
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨t, ht⟩ := ENNReal.exists_inv_nat_lt (show (ε : ℝ≥0∞) ≠ 0 by exact_mod_cast hε.ne')
    refine (Filter.liminf_le_of_frequently_le' (OMA.G40.freq_bound (t + 1) t.succ_pos)).trans ?_
    gcongr
    refine le_trans ?_ ht.le
    rw [ENNReal.inv_le_inv]
    exact_mod_cast Nat.le_succ t
  · exact Filter.le_liminf_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall fun n => le_iInf₂ fun V hV => OMA.G40.lower n V hV)
