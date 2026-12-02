import FormalConjectures.ErdosProblems.«573»

/-! Erdős–Simonovits upper bound ex(n; C4, C5) ≤ (n/2)^(3/2) + 6n.

Upper count (reused from the incumbent proof, re-encoded with `Finset.sigma` instead of the custom
pair fibers): for an edge uv, the 2-paths v-w-x split into good ones (w ≠ u, x ≠ v, u not adjacent
to w), whose endpoints are injective (C4-free) and disjoint from the u-side endpoints (C5-free),
plus backtracking, repeated-end and through-common-neighbour paths; summing over darts gives
W = Σ_{uv dart} d(u)d(v) ≤ m·n + 6n² using Σ d² ≤ 2n² and the common-neighbour sum ≤ Σ d²
(all from the incumbent; the 4- and 5-cycle walk constructions too, now term-mode; the double-sum
swaps now via `Finset.sum_comm'`).

Lower bound (new): two Cauchy–Schwarz steps over the dart sigma-type with the harmonic mean
z = ab/(a+b) of the endpoint degrees: (2m)² ≤ (Σ 1/a + 1/b)(Σ z) and (Σ z)² ≤ 2m·W/4, with
Σ 1/a ≤ n, giving (2m)⁴ ≤ n²·2m·W; this replaces the incumbent's three-factor AM-GM / rpow lemma.
The final real-arithmetic step (by contradiction, using ((n/2)^(3/2))² = n³/8 proved as in the
incumbent) is a short nlinarith; the sup over admissible graphs is bounded via `Nat.le_floor`. -/

open Finset SimpleGraph

namespace Q

theorem c4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : cycleGraph 4 ⊑ G :=
  (cycleGraph_isContained_iff (by decide)).2 ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))),
    Walk.isCycle_iff_isPath_tail_and_le_length.2
      ⟨by simp [Walk.isPath_def, hab.ne, hbc.ne, hcd.ne, hda.ne, hac, hbd, ne_comm], by simp⟩, rfl⟩

theorem c5 {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hea : G.Adj e a) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hbe : b ≠ e) (hce : c ≠ e) : cycleGraph 5 ⊑ G :=
  (cycleGraph_isContained_iff (by decide)).2
    ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil)))),
    Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨by simp [Walk.isPath_def, hab.ne, hbc.ne, hcd.ne,
      hde.ne, hea.ne, hac, had, hbd, hbe, hce, ne_comm], by simp⟩, rfl⟩

theorem key {a b : ℝ} (h : 0 < a) (h' : 0 < b) :
    1 ^ 2 ≤ (a⁻¹ + b⁻¹) * (a * b / (a + b)) ∧ (a * b / (a + b)) ^ 2 ≤ 1 * (a * b / 4) := by
  constructor <;> field_simp <;> nlinarith [mul_pos h h', sq_nonneg (a - b)]

theorem alg {N F Z W n : ℝ} (h1 : N ^ 2 ≤ F * Z) (h2 : Z ^ 2 ≤ N * (W / 4))
    (hF : F ≤ 2 * n) (hF0 : 0 ≤ F) (hN : 0 ≤ N) (hW : 0 ≤ W) : N ^ 4 ≤ n ^ 2 * N * W := by
  nlinarith [pow_le_pow_left₀ (sq_nonneg N) h1 2, mul_le_mul_of_nonneg_left h2 (sq_nonneg F),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF0 hF 2) (by positivity : 0 ≤ N * (W / 4))]

theorem fin {n m W M : ℝ} (hn : 0 < n) (hM : M ^ 2 = n ^ 3 / 8) (hM0 : 0 ≤ M)
    (hlo : (2 * m) ^ 4 ≤ n ^ 2 * (2 * m) * W) (hhi : W ≤ m * n + 6 * n ^ 2) : m ≤ M + 6 * n := by
  by_contra! h
  have hm : 0 < m := by linarith
  have h1 : 8 * m ^ 3 ≤ m * (8 * M ^ 2) + 6 * n * (8 * M ^ 2) := by
    rw [hM]; nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * m * n ^ 2)]
  nlinarith [mul_pos (mul_pos hm (sub_pos.2 h)) (by linarith : 0 < m + M),
    mul_nonneg (mul_nonneg hn.le (by linarith : 0 ≤ m - M)) (by linarith : 0 ≤ m + M),
    mul_nonneg (mul_nonneg hn.le hm.le) hM0]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cm (u v : V) : Finset V :=
  (G.neighborFinset u).filter (G.Adj v)

theorem mem_cm {u v w : V} : w ∈ cm G u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp [cm]

theorem cm_symm (u v : V) : cm G u v = cm G v u := by
  ext w
  simp only [mem_cm, and_comm]

theorem cm_le (h4 : (cycleGraph 4).Free G) {u v : V}
    (huv : u ≠ v) : #(cm G u v) ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨hua, hva⟩ := (mem_cm G).mp ha
  obtain ⟨hub, hvb⟩ := (mem_cm G).mp hb
  by_contra hab
  exact h4 (c4 hua hva.symm hvb hub.symm huv hab)

def ex (v : V) := (G.neighborFinset v).sigma fun w => G.neighborFinset w

def gd (u v : V) :=
  (ex G v).filter fun p => p.1 ≠ u ∧ p.2 ≠ v ∧ ¬ G.Adj u p.1

theorem mem_gd {u v : V} {p : Σ _ : V, V} :
    p ∈ gd G u v ↔
      G.Adj v p.1 ∧ G.Adj p.1 p.2 ∧ p.1 ≠ u ∧ p.2 ≠ v ∧ ¬ G.Adj u p.1 := by
  simp only [gd, ex, mem_filter, mem_sigma, mem_neighborFinset, and_assoc]

theorem gd_pair (h4 : (cycleGraph 4).Free G) (h5 : (cycleGraph 5).Free G)
    {u v : V} (huv : G.Adj u v) :
    #(gd G u v) + #(gd G v u) ≤ Fintype.card V := by
  have hi (a b : V) : (gd G a b : Set (Σ _ : V, V)).InjOn Sigma.snd := by
    intro p hp q hq he
    obtain ⟨hvp, hpp, -, hpv, -⟩ := (mem_gd G).mp hp
    obtain ⟨hvq, hqq, -⟩ := (mem_gd G).mp hq
    refine Sigma.ext ?_ (heq_of_eq he)
    by_contra hne
    exact h4 (c4 hvp hpp (he.symm ▸ hqq.symm) hvq.symm hpv.symm hne)
  rw [← card_image_of_injOn (hi u v), ← card_image_of_injOn (hi v u), ← card_union_of_disjoint]
  · exact card_le_univ _
  refine disjoint_left.mpr fun x h₁ h₂ => ?_
  obtain ⟨⟨a, y⟩, hya, rfl⟩ := mem_image.mp h₁
  obtain ⟨⟨b, z⟩, hzb, hz⟩ := mem_image.mp h₂
  change z = y at hz
  subst z
  obtain ⟨hva, hay, hau, hyv, hno⟩ := (mem_gd G).mp hya
  obtain ⟨hub, hby, hbv, hyu, -⟩ := (mem_gd G).mp hzb
  exact h5 (c5 huv hva hay hby.symm hub.symm hau.symm hyu.symm hyv.symm hbv.symm
    fun h => hno (h ▸ hub))

theorem ex_le (u v : V) :
    #(ex G v) ≤ #(gd G u v) + G.degree u + G.degree v +
      ∑ w ∈ cm G u v, G.degree w := by
  let B := ({u} : Finset V).sigma fun w => G.neighborFinset w
  let R := (G.neighborFinset v).sigma fun _ => ({v} : Finset V)
  let T := (cm G u v).sigma fun w => G.neighborFinset w
  have h₁ : #(ex G v) ≤ #(gd G u v ∪ (B ∪ (R ∪ T))) := by
    refine card_le_card fun p hp => ?_
    simp only [ex, mem_sigma, mem_neighborFinset] at hp
    simp only [mem_union, mem_gd, B, R, T, mem_sigma, mem_neighborFinset, mem_cm,
      mem_singleton]
    tauto
  have h₂ := card_union_le (gd G u v) (B ∪ (R ∪ T))
  have h₃ := card_union_le B (R ∪ T)
  have h₄ := card_union_le R T
  have h₅ : #B = G.degree u := by simp [B, card_sigma]
  have h₆ : #R = G.degree v := by simp [R, card_sigma]
  have h₇ : #T = ∑ w ∈ cm G u v, G.degree w := by simp [T, card_sigma]
  omega

theorem ex_pair (h4 : (cycleGraph 4).Free G) (h5 : (cycleGraph 5).Free G)
    {u v : V} (huv : G.Adj u v) :
    #(ex G v) + #(ex G u) ≤ Fintype.card V +
      2 * (G.degree u + G.degree v) + 2 * (∑ w ∈ cm G u v, G.degree w) := by
  have h₁ := ex_le G u v
  have h₂ := ex_le G v u
  rw [cm_symm G v u] at h₂
  have h₃ := gd_pair G h4 h5 huv
  omega

theorem nb_comm {R : Type*} [AddCommMonoid R] (f : V → V → R) :
    (∑ u, ∑ v ∈ G.neighborFinset u, f u v) = ∑ v, ∑ u ∈ G.neighborFinset v, f u v :=
  sum_comm' fun _ _ => by simp [adj_comm]

theorem ex_eq (u : V) :
    #(ex G u) = ∑ v, #(cm G u v) := by
  simp only [ex, sum_sigma, card_eq_sum_ones]
  exact sum_comm' fun _ _ => by simp [mem_cm, adj_comm]

theorem deg_sq (h4 : (cycleGraph 4).Free G) :
    ∑ u, G.degree u ^ 2 ≤ 2 * Fintype.card V ^ 2 := by
  calc ∑ u, G.degree u ^ 2 = ∑ u, ∑ _ ∈ G.neighborFinset u, G.degree u := by simp [sq]
    _ = ∑ v, #(ex G v) :=
      (nb_comm G fun u _ => G.degree u).trans (by simp [ex, card_sigma])
    _ ≤ ∑ _ : V, 2 * Fintype.card V := sum_le_sum fun u _ => by
      rw [ex_eq]
      calc _ ≤ ∑ v, (1 + if v = u then Fintype.card V else 0) := sum_le_sum fun v _ => by
            by_cases h : v = u
            · subst h; exact (card_le_univ _).trans (by simp)
            · simpa [h] using cm_le G h4 (Ne.symm h)
        _ = _ := by simp [sum_add_distrib, two_mul]
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; ring

theorem cm_deg (h4 : (cycleGraph 4).Free G) :
    (∑ u, ∑ v ∈ G.neighborFinset u, ∑ w ∈ cm G u v, G.degree w) ≤
      ∑ w, G.degree w ^ 2 := by
  calc
    _ = ∑ u, ∑ w ∈ G.neighborFinset u, ∑ v ∈ cm G u w, G.degree w :=
      sum_congr rfl fun u _ => sum_comm' fun _ _ => by
        simp [mem_cm, adj_comm, and_left_comm, and_comm]
    _ = ∑ w, ∑ u ∈ G.neighborFinset w, ∑ v ∈ cm G u w, G.degree w :=
      nb_comm G (fun u w => ∑ v ∈ cm G u w, G.degree w)
    _ ≤ ∑ w, ∑ _ ∈ G.neighborFinset w, G.degree w :=
      sum_le_sum fun w _ => sum_le_sum fun u hu => by
        simpa using Nat.mul_le_mul_right (G.degree w)
          (cm_le G h4 ((G.mem_neighborFinset _ _).mp hu).ne.symm)
    _ = _ := by simp [sq]

theorem upper (h4 : (cycleGraph 4).Free G)
    (h5 : (cycleGraph 5).Free G) :
    (∑ u, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v) ≤
      #G.edgeFinset * Fintype.card V + 6 * Fintype.card V ^ 2 := by
  have e1 : ∑ u, ∑ _ ∈ G.neighborFinset u, #(ex G u) =
      ∑ u, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v := by
    simp [ex, card_sigma, mul_sum]
  have e2 := nb_comm G fun _ v => #(ex G v)
  have e3 : ∑ u, ∑ _ ∈ G.neighborFinset u, G.degree u = ∑ u, G.degree u ^ 2 := by simp [sq]
  have e4 := nb_comm G fun _ v => G.degree v
  have e5 : ∑ u, ∑ _ ∈ G.neighborFinset u, Fintype.card V =
      2 * #G.edgeFinset * Fintype.card V := by
    simp only [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, ← sum_mul,
      sum_degrees_eq_twice_card_edges]
  have := sum_le_sum (s := univ) fun u _ => sum_le_sum fun v hv =>
    ex_pair G h4 h5 ((G.mem_neighborFinset u v).1 hv)
  simp only [sum_add_distrib, ← mul_sum] at this
  have := cm_deg G h4
  have := deg_sq G h4
  linarith

theorem lower :
    (2 * (#G.edgeFinset : ℝ)) ^ 4 ≤ (Fintype.card V : ℝ) ^ 2 * (2 * #G.edgeFinset) *
      ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ) * G.degree v := by
  have hp (x : Σ _ : V, V) (hx : x ∈ univ.sigma fun u => G.neighborFinset u) :=
    have h : G.Adj x.1 x.2 := by simpa using hx
    key (Nat.cast_pos.2 h.degree_pos_left) (Nat.cast_pos.2 h.degree_pos_right)
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
    (fun _ _ => by positivity) fun x hx => (hp x hx).1
  have h2 := sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
    (fun _ _ => by positivity) fun x hx => (hp x hx).2
  simp only [sum_sigma, sum_add_distrib, ← sum_div] at h1 h2
  have hS : ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ)⁻¹ ≤ Fintype.card V :=
    (sum_le_sum (g := fun _ => (1 : ℝ)) fun u _ => by simp [mul_inv_le_one]).trans_eq (by simp)
  have hc := nb_comm G fun _ v => (G.degree v : ℝ)⁻¹
  have hN : ∑ u, ∑ v ∈ G.neighborFinset u, (1 : ℝ) = 2 * #G.edgeFinset := by
    simp; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hN] at h1 h2
  exact alg h1 h2 (by linarith) (by positivity) (by positivity) (by positivity)

end Q

theorem OMA.solution : type_of% @Erdos573.erdos_573.variants.c4_c5 := by
  classical
  refine ⟨6, Filter.eventually_atTop.mpr ⟨1, fun n hn =>
    (Nat.le_floor_iff (by positivity)).1 (Finset.sup_le fun G hG => Nat.le_floor ?_)⟩⟩
  have hfree := (mem_filter.1 hG).2
  have hhi := (Nat.cast_le (α := ℝ)).2
    (Q.upper G (hfree 4 (by simp)) (hfree 5 (by simp)))
  have hlo := Q.lower G
  push_cast [Fintype.card_fin] at hhi hlo
  refine Q.fin (by positivity) ?_ (by positivity) hlo hhi
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  ring
