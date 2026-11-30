import FormalConjectures.ErdosProblems.«507»

/-!
Points `(x / 2p, (x ^ 2 mod p) / 2p)` of a parabola modulo a prime `n < p ≤ 2n`, indexed by `ZMod p`,
of which any `n` are kept; every triangle has area `D / (8p²)` with `D` a nonzero integer.

Reused from the incumbent proof: the parabola modulo a prime and its scaling into the unit disk,
Bertrand's postulate, the constant 32, the coordinate formula for the area, the Vandermonde argument
modulo `p` for `D ≠ 0` and hence `|D| ≥ 1`, vanishing area for collinear points through
`collinear_iff_exists_forall_eq_smul_vadd`, choosing three points through
`Function.Embedding.exists_of_card_le_finset`, the `le_csInf` / `csInf_le` / `le_csSup` steps and the
closing comparison. New here: indexing by `ZMod p` and taking an `n`-element subset
(so distinct indices are distinct residues), one Vandermonde lemma step stated in `ZMod p`, and
boundedness of the areas by compactness instead of an explicit coordinate estimate.
-/

open Filter EuclideanGeometry

theorem OMA.solution : type_of% @Erdos507.erdos_507.variants.lower_erdos := by
  classical
  have A (a b c : ℝ²) : triangle_area a b c =
      (a 0 * (b 1 - c 1) - b 0 * (a 1 - c 1) + c 0 * (a 1 - b 1)) / 2 := by
    rw [triangle_area_eq_det, Matrix.det_fin_three]
    simp
    ring
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin 3 ↦
    isCompact_closedBall (0 : ℝ²) 1).bddAbove_image
    (f := fun q ↦ |triangle_area (q 0) (q 1) (q 2)|) (by simp only [A]; fun_prop)
  refine .of_bound 32 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have h0 := hp.pos
  let P (x : ZMod p) : ℝ² := !₂[x.val / p / 2, (x ^ 2).val / p / 2]
  have hP : P.Injective := fun x y h ↦ ZMod.val_injective p <| by
    simpa [P, h0.ne', -ZMod.natCast_val, div_left_inj'] using congr($h 0)
  obtain ⟨S, hS, c⟩ := Finset.exists_subset_card_eq (s := Finset.univ.image P) (n := n)
    (by simp [Finset.card_image_of_injective _ hP, hnp.le])
  have N (T : Finset ℝ²) (h : T.card = n) :=
    Function.Embedding.exists_of_card_le_finset (α := Fin 3) (s := T) (by simpa [h])
  obtain ⟨q, hq⟩ := N S c
  have H (r : Fin 3 → ℝ²) (i : r.Injective) (m : ∀ i, r i ∈ S) :
      1 / (8 * p ^ 2) ≤ |triangle_area (r 0) (r 1) (r 2)| := by
    choose z hz using fun i ↦ Finset.mem_image.1 (hS (m i))
    obtain rfl : P ∘ z = r := funext fun i ↦ (hz i).2
    let u i : ℤ := (z i).val
    let v i : ℤ := (z i ^ 2).val
    let D := u 0 * (v 1 - v 2) - u 1 * (v 0 - v 2) + u 2 * (v 0 - v 1)
    have e : D ≠ 0 := fun h ↦ by
      have h := congr(($h : ZMod p))
      simp [D, u, v] at h
      have e : (z 1 - z 0) * (z 2 - z 0) * (z 2 - z 1) = 0 := by linear_combination h
      simp [sub_eq_zero, i.of_comp.eq_iff] at e
    convert (by
      rw [abs_div, abs_of_pos (a := 8 * (p : ℝ) ^ 2) (by positivity)]
      gcongr
      exact_mod_cast Int.one_le_abs e : 1 / (8 * (p : ℝ) ^ 2) ≤ |(D : ℝ) / (8 * p ^ 2)|) using 2
    simp [A, P, D, u, v]
    ring
  have L : 1 / (8 * p ^ 2) ≤ Erdos507.α n := by
    refine le_trans (b := Erdos507.minTriangleArea S)
      (le_csInf ⟨_, q, q.2, fun i ↦ hq ⟨i, rfl⟩, rfl⟩ ?_)
      (le_csSup ⟨M, ?_⟩ ⟨S, ⟨c, fun x h ↦ ?_, fun h ↦ ?_⟩, rfl⟩)
    · rintro _ ⟨r, i, m, rfl⟩
      exact H r i m
    · rintro _ ⟨T, ⟨h, d, _⟩, rfl⟩
      obtain ⟨r, m⟩ := N T h
      refine le_trans (csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; positivity⟩
        ⟨r, r.2, fun i ↦ m ⟨i, rfl⟩, rfl⟩) (hM ⟨r, fun i _ ↦ d (m ⟨i, rfl⟩), rfl⟩)
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (hS h)
      have b (y : ZMod p) : ((y.val : ℝ) / p) ^ 2 ≤ 1 :=
        pow_le_one₀ (by positivity) (div_le_one_of_le₀ (mod_cast y.val_lt.le) (by simp))
      simp [EuclideanSpace.norm_eq, Real.sqrt_le_iff, P, -ZMod.natCast_val]
      linarith [b x, b (x ^ 2)]
    · obtain ⟨b, v, h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 h
      choose f hf using fun i ↦ h (q i) (hq ⟨i, rfl⟩)
      refine (H q q.2 fun i ↦ hq ⟨i, rfl⟩).not_gt ?_
      rw [A, hf, hf, hf]
      simp
      ring_nf
      simp [h0]
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (1 / n ^ 2 : ℝ) = 32 * (1 / (8 * (2 * n) ^ 2)) := by ring
    _ ≤ 32 * (1 / (8 * p ^ 2)) := by gcongr; exact_mod_cast hpn
    _ ≤ _ := by gcongr; exact L.trans (le_abs_self _)
