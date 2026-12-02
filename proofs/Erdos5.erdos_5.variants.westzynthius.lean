import FormalConjectures.ErdosProblems.«5»

/-!
Westzynthius: for each k, infinitely many n have primeGap n ≥ k log n.

Argument (all steps follow the incumbent proof, whose lemmas OMA.one_by_one, OMA.greedy, OMA.count_S1,
OMA.exists_z, OMA.log_sqrt_small, OMA.analytic, OMA.cover, OMA.crt and the body of OMA.W.cramer were
written by @mucoucah; the final extraction step is from the incumbent credited to @ldy985):
cover [1, D m] by residue classes: 0 mod primes in [z, m], a greedy choice mod primes below z
(saving the factor exp(-sum 1/p)), and one class per remaining survivor mod the primes in (m, 16 m];
Chebyshev bounds make the primes in (m, 16 m] outnumber the survivors; CRT gives A with A + j composite
for 1 ≤ j ≤ D m, and A < 2 * 4^(16 m), so the gap beats k log n.
Changes: the upper Chebyshev bound is one helper used twice, CRT uses chineseRemainderOfFinset_lt_prod,
the counting is merged into the cover lemma, and the main proof targets log n directly.
-/

open Nat hiding log log_pow
open Finset Real Filter

lemma OMA.one_by_one (S : Finset ℕ) : ∀ T : Finset ℕ, #S ≤ #T →
    ∃ a : ℕ → ℕ, ∀ j ∈ S, ∃ p ∈ T, j % p = a p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    intro T hT
    rw [card_insert_of_notMem hj] at hT
    obtain ⟨p, hp⟩ : T.Nonempty := card_pos.1 (by omega)
    obtain ⟨a, ha⟩ := ih (T.erase p) (by rw [card_erase_of_mem hp]; omega)
    refine ⟨Function.update a p (j % p), (forall_mem_insert ..).2 ⟨⟨p, hp, by simp⟩, fun i hi => ?_⟩⟩
    obtain ⟨q, hq, h⟩ := ha i hi
    exact ⟨q, mem_of_mem_erase hq, by rwa [Function.update_of_ne (ne_of_mem_erase hq)]⟩

lemma OMA.greedy (S T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) : ∃ a : ℕ → ℕ,
    (#(S.filter fun j => ∀ p ∈ T, j % p ≠ a p) : ℝ) ≤ exp (-∑ p ∈ T, (1:ℝ) / p) * #S := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert q T hq ih =>
    obtain ⟨a, ha⟩ := ih fun p hp => hT p (mem_insert_of_mem hp)
    have hq0 := hT q (mem_insert_self q T)
    obtain ⟨r, -, hr⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := S.filter fun j => ∀ p ∈ T, j % p ≠ a p) (f := (· % q))
      (fun j _ => mem_range.2 (mod_lt j hq0)) ⟨0, mem_range.2 hq0⟩
      (b := 1 / (q:ℝ) * #(S.filter fun j => ∀ p ∈ T, j % p ≠ a p))
      (le_of_eq (by rw [card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel
        (cast_ne_zero.2 hq0.ne'), one_mul]))
    refine ⟨Function.update a q r, ?_⟩
    have hu : ∀ p ∈ T, Function.update a q r p = a p :=
      fun p hp => Function.update_of_ne (ne_of_mem_of_not_mem hp hq) _ _
    have e := card_filter_add_card_filter_not (s := S.filter fun j => ∀ p ∈ T, j % p ≠ a p)
      (fun j => j % q = r)
    rw [← Nat.cast_inj (R := ℝ), Nat.cast_add] at e
    rw [show S.filter (fun j => ∀ p ∈ insert q T, j % p ≠ Function.update a q r p) =
      (S.filter fun j => ∀ p ∈ T, j % p ≠ a p).filter (fun j => ¬ j % q = r) by
        rw [filter_filter]; exact filter_congr fun j _ => by simp +contextual [hu, and_comm],
      sum_insert hq, neg_add, exp_add]
    linarith [mul_le_mul (one_sub_le_exp_neg ((1:ℝ) / q)) ha (by positivity) (exp_pos _).le]

lemma OMA.exists_z (B : ℝ) : ∃ z : ℕ, B * exp (-∑ p ∈ primesBelow z, (1:ℝ) / p) ≤ 1 := by
  obtain ⟨z, hz⟩ := (((not_summable_iff_tendsto_nat_atTop_of_nonneg fun n =>
    Set.indicator_nonneg (fun _ _ => by positivity) _).1
      not_summable_one_div_on_primes).eventually_ge_atTop B).exists
  refine ⟨z, ?_⟩
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _), primesBelow_eq_filter_range, sum_filter]
  refine hz.trans ((sum_congr rfl fun i _ => ?_).trans_le
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  simp [Set.indicator_apply]

lemma OMA.pi_up (m n : ℕ) (h : 2 ≤ m) (hn : m ≤ n) :
    log m * primeCounting n ≤ 2 * log 4 * n + log m * √n := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast h
  have hn' : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_pos (by linarith : (1:ℝ) < m)
  have h := Chebyshev.pi_le_log4_mul_div (x := n) (by linarith)
  rw [floor_natCast, log_sqrt (cast_nonneg _)] at h
  have hd := div_le_div_of_nonneg_left (by positivity : 0 ≤ log 4 * n) (half_pos hl)
    (by linarith [log_le_log (by linarith) hn'] : log m / 2 ≤ log n / 2)
  nlinarith [(le_div_iff₀ (half_pos hl)).1
    (by linarith : (primeCounting n : ℝ) - √n ≤ log 4 * n / (log m / 2))]

lemma OMA.analytic (D : ℕ) (C ε : ℝ) (hD : 1 ≤ D) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h8 : 8 * (D:ℝ) ^ 2 * ε ≤ 1) : ∀ᶠ m : ℕ in atTop,
      ε * (C * √((D * m : ℕ) : ℝ) + primeCounting (D * m) * (D:ℝ)) + primeCounting m ≤
        (primeCounting (16 * m) : ℝ) := by
  have hB : 0 < 2 * ε * (C + D) * √D + 4 := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 1 / 2)).bound (one_div_pos.2 hB)), eventually_ge_atTop 17] with m h5 hm
  have hm' : (17:ℝ) ≤ m := by exact_mod_cast hm
  rw [← sqrt_eq_rpow, norm_of_nonneg (sqrt_nonneg _)] at h5
  have hL := log_pos (by linarith : (1:ℝ) < m)
  have h5' := mul_le_mul_of_nonneg_right ((le_norm_self _).trans h5) (sqrt_nonneg (m:ℝ))
  rw [mul_assoc, mul_self_sqrt (cast_nonneg _), one_div_mul_eq_div, le_div_iff₀' hB] at h5'
  have h1 := OMA.pi_up m m (by omega) le_rfl
  have h3 := OMA.pi_up m (D * m) (by omega) (by nlinarith)
  have hl : log (16 * m + 1) ≤ 2 * log m := by
    rw [two_mul, ← log_mul (by linarith : (0:ℝ) < m).ne' (by linarith : (0:ℝ) < m).ne']
    exact log_le_log (by positivity) (by nlinarith)
  have h2 := Chebyshev.pi_ge (16 * m)
  push_cast at h2 h3
  rw [div_le_iff₀ (log_pos (by linarith))] at h2
  have h6 := (log_le_log (by positivity) (by linarith : (16 * m : ℝ) ≤ 16 * m + 1)).trans hl
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num, log_mul two_ne_zero two_ne_zero]; ring
  rw [hlog4, sqrt_mul (cast_nonneg D)] at h3
  rw [hlog4] at h1
  simp only [cast_mul, sqrt_mul (cast_nonneg D)]
  refine le_of_mul_le_mul_left ?_ hL
  nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hε (cast_nonneg (α := ℝ) D)),
    mul_le_mul_of_nonneg_left h8 (mul_nonneg (log_nonneg one_le_two) (cast_nonneg (α := ℝ) m)),
    mul_nonneg (cast_nonneg (α := ℝ) m) (sub_nonneg.2 (by linarith [log_two_gt_d9] : (1:ℝ) / 2 ≤ log 2)),
    mul_le_mul_of_nonneg_left h6 (cast_nonneg (α := ℝ) (primeCounting (16 * m))),
    mul_le_mul_of_nonneg_left (one_le_sqrt.2 (by linarith) : (1:ℝ) ≤ √m) hL.le]

lemma OMA.cover (D z m : ℕ) (hD : 1 ≤ D) (hz : z ≤ m)
    (hcount : exp (-∑ p ∈ primesBelow z, (1:ℝ) / p) * (2 ^ #(primesBelow z) * √((D * m : ℕ) : ℝ) +
      primeCounting (D * m) * (D:ℝ)) + primeCounting m ≤ (primeCounting (16 * m) : ℝ)) :
    ∃ a : ℕ → ℕ, ∀ j ∈ Icc 1 (D * m), ∃ p, p.Prime ∧ p ≤ 16 * m ∧ j % p = a p := by
  classical
  set S1 := (Icc 1 (D * m)).filter fun j => ∀ p, p.Prime → z ≤ p → p ≤ m → ¬ p ∣ j
  obtain ⟨aG, hG⟩ := OMA.greedy S1 (primesBelow z) fun p hp => (prime_of_mem_primesBelow hp).pos
  set S2 := S1.filter fun j => ∀ p ∈ primesBelow z, j % p ≠ aG p
  have hS1 : #S1 ≤ 2 ^ #(primesBelow z) * (D * m).sqrt + primeCounting (D * m) * D := by
    refine (card_le_card (t := smoothNumbersUpTo (D * m) z ∪
      image₂ (· * ·) (primesLE (D * m)) (range D)) ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add (smoothNumbersUpTo_card_le _ _) ((card_image₂_le _ _ _).trans_eq
        (by rw [card_range, primesLE_card_eq_primeCounting]))))
    intro j hj
    simp only [S1, mem_filter, mem_Icc] at hj
    obtain ⟨⟨hj1, hj2⟩, hjP⟩ := hj
    rw [mem_union, mem_smoothNumbersUpTo, mem_smoothNumbers']
    by_cases hs : ∀ p, p.Prime → p ∣ j → p < z
    · exact Or.inl ⟨hj2, hs⟩
    push Not at hs
    obtain ⟨q, hq, ⟨t, rfl⟩, hzq⟩ := hs
    have hqm : m + 1 ≤ q := by
      by_contra h
      exact hjP q hq hzq (by omega) (dvd_mul_right q t)
    have ht : t < D := by
      by_contra h
      nlinarith [Nat.mul_le_mul hqm (not_lt.1 h)]
    exact Or.inr (mem_image₂_of_mem (mem_primesLE.2
      ⟨(Nat.le_of_dvd (by omega) (dvd_mul_right q t)).trans hj2, hq⟩) (mem_range.2 ht))
  have hR : (#S1 : ℝ) ≤ 2 ^ #(primesBelow z) * √((D * m : ℕ) : ℝ) + primeCounting (D * m) * (D:ℝ) := by
    have h : (#S1 : ℝ) ≤ 2 ^ #(primesBelow z) * ((D * m).sqrt : ℝ) + primeCounting (D * m) * (D:ℝ) := by
      exact_mod_cast hS1
    nlinarith [mul_le_mul_of_nonneg_left (nat_sqrt_le_real_sqrt (a := D * m))
      (by positivity : (0:ℝ) ≤ 2 ^ #(primesBelow z))]
  have hT : #S2 + primeCounting m ≤ primeCounting (16 * m) := by
    have : (#S2 : ℝ) + primeCounting m ≤ primeCounting (16 * m) := by
      nlinarith [mul_le_mul_of_nonneg_left hR (exp_pos (-∑ p ∈ primesBelow z, (1:ℝ) / p)).le]
    exact_mod_cast this
  have h := le_card_sdiff (primesLE m) (primesLE (16 * m))
  rw [primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting] at h
  obtain ⟨aO, hO⟩ := OMA.one_by_one S2 _ (by omega : #S2 ≤ #(primesLE (16 * m) \ primesLE m))
  refine ⟨fun p => if p < z then aG p else if p ≤ m then 0 else aO p, fun j hj => ?_⟩
  by_cases h1 : ∃ p, p.Prime ∧ z ≤ p ∧ p ≤ m ∧ p ∣ j
  · obtain ⟨p, hp, hzp, hpm, t, rfl⟩ := h1
    exact ⟨p, hp, by omega, by simp [hpm, not_lt.2 hzp]⟩
  by_cases h2 : ∃ p ∈ primesBelow z, j % p = aG p
  · obtain ⟨p, hp, hpe⟩ := h2
    obtain ⟨hpz, hp⟩ := mem_primesBelow.1 hp
    exact ⟨p, hp, by omega, by simp [hpz, hpe]⟩
  obtain ⟨p, hpT, hpe⟩ := hO j (mem_filter.2 ⟨mem_filter.2 ⟨hj, fun p hp hzp hpm hpj =>
    h1 ⟨p, hp, hzp, hpm, hpj⟩⟩, fun p hp hpe => h2 ⟨p, hp, hpe⟩⟩)
  simp only [Finset.mem_sdiff, mem_primesLE] at hpT
  have : m < p := by
    by_contra h
    exact hpT.2 ⟨by omega, hpT.1.2⟩
  exact ⟨p, hpT.1.2, hpT.1.1, by simp [show ¬ p < z by omega, show ¬ p ≤ m by omega, hpe]⟩

theorem OMA.solution : type_of% @Erdos5.erdos_5.variants.westzynthius := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := infinite_setOfPred_prime
  have key : ∀ k : ℕ, ∃ᶠ n : ℕ in atTop, (k:ℝ) ≤ Erdos5.normalizedGap n := by
    intro k
    rw [frequently_atTop]
    intro N
    obtain ⟨z, hz⟩ := OMA.exists_z (8 * ((51 * k + 1 : ℕ) : ℝ) ^ 2)
    obtain ⟨m, hcount, hm⟩ := ((OMA.analytic (51 * k + 1) (2 ^ #(primesBelow z)) _ (by omega) (by positivity)
      (exp_pos _).le hz).and (eventually_ge_atTop (z + nth Nat.Prime (N + 3) + 1))).exists
    obtain ⟨a, ha⟩ := OMA.cover _ z m (by omega) (by omega) hcount
    have hs : ∀ p ∈ primesLE (16 * m), id p ≠ 0 := fun p hp => (prime_of_mem_primesLE hp).ne_zero
    have pp : Set.Pairwise (primesLE (16 * m) : Set ℕ) Coprime := fun p hp q hq =>
      (coprime_primes (prime_of_mem_primesLE hp) (prime_of_mem_primesLE hq)).2
    have hA := (chineseRemainderOfFinset (fun p => p - a p) id _ hs pp).2
    have hlt : _ < primorial (16 * m) := chineseRemainderOfFinset_lt_prod (fun p => p - a p) id hs pp
    generalize (chineseRemainderOfFinset (fun p => p - a p) id _ hs pp : ℕ) = A at hA hlt
    have hP4 := primorial_le_four_pow (16 * m)
    have hPm : 16 * m ≤ primorial (16 * m) := le_primorial_self
    have hfree : ∀ q, A + primorial (16 * m) < q → q ≤ A + primorial (16 * m) + (51 * k + 1) * m →
        ¬ q.Prime := by
      intro q h1 h2 hq
      obtain ⟨p, hp, hpn, hpa⟩ := ha (q - (A + primorial (16 * m))) (mem_Icc.2 ⟨by omega, by omega⟩)
      have hle : a p ≤ p := hpa ▸ (mod_lt _ hp.pos).le
      have : p ∣ q := by
        rw [show q = primorial (16 * m) + (A + (q - (A + primorial (16 * m)))) by omega]
        refine dvd_add (hp.dvd_primorial_iff.2 hpn) ?_
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, show A % p = (p - a p) % p from
          hA p (mem_primesLE.2 ⟨hpn, hp⟩), hpa, Nat.mod_add_mod, Nat.sub_add_cancel hle, Nat.mod_self]
      have := (prime_dvd_prime_iff_eq hp hq).1 this
      omega
    have h1 := count_monotone Nat.Prime (show nth Nat.Prime (N + 3) ≤ A + primorial (16 * m) + 1 by omega)
    rw [count_nth_of_infinite hinf] at h1
    have h3 := le_nth_count hinf (A + primorial (16 * m) + 1)
    set c := count Nat.Prime (A + primorial (16 * m) + 1)
    have h2 : nth Nat.Prime (c - 1) < A + primorial (16 * m) + 1 := nth_lt_of_lt_count (by omega)
    have h4 : A + primorial (16 * m) + (51 * k + 1) * m < nth Nat.Prime c := by
      by_contra h
      exact hfree _ (by omega) (by omega) (nth_mem_of_infinite hinf c)
    have h5 := add_two_le_nth_prime (c - 1)
    refine ⟨c - 1, by omega, ?_⟩
    rw [Erdos5.normalizedGap, primeGap, show c - 1 + 1 = c by omega,
      le_div_iff₀ (log_pos (by norm_cast; omega))]
    have h6 : c - 1 < 4 ^ (16 * m + 1) := by rw [pow_succ]; omega
    have hl : log (c - 1 : ℕ) ≤ log ((4:ℝ) ^ (16 * m + 1)) :=
      log_le_log (by norm_cast; omega) (by exact_mod_cast h6.le)
    rw [log_pow] at hl
    push_cast at hl
    have hg : ((51 * k + 1) * m : ℝ) ≤ (nth Nat.Prime c - nth Nat.Prime (c - 1) : ℕ) := by
      exact_mod_cast (by omega : (51 * k + 1) * m ≤ nth Nat.Prime c - nth Nat.Prime (c - 1))
    have hk : (0:ℝ) ≤ k := cast_nonneg k
    have hm1 : (1:ℝ) ≤ m := by norm_cast; omega
    nlinarith [mul_le_mul_of_nonneg_left hl hk, mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) (by positivity : (0:ℝ) ≤ k * (16 * m + 1)),
      mul_nonneg hk (by linarith : (0:ℝ) ≤ m - 1)]
  obtain ⟨ψ, hψ, hψk⟩ := extraction_forall_of_frequently key
  exact ⟨ψ, hψ, tendsto_atTop_mono hψk tendsto_natCast_atTop_atTop⟩
