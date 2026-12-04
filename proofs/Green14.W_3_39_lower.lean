import FormalConjectures.GreensOpenProblems.«14»
import Mathlib.Combinatorics.HalesJewett

/-! Lower bound `W(3,39) > 1418` from the certificate colouring of Ahmed, Kullmann and Snevily,
https://arxiv.org/abs/1102.5433, Appendix A.
Reused from the incumbent (adapted from Dominic Dabish's Apache-2.0 Green14 proofs,
revision 013a0f04de0057d2bd1034c7cc4caf10ac8dc2cf of https://github.com/DomTheDeveloper/formal-conjectures,
credit: @Deldor14): the certificate `red`, the Hales-Jewett existence argument (words map to
1 + digit sum, a monochromatic line gives an arithmetic progression, sub-progressions via castLE),
the bit-parallel AP check `starts`/`start_bit` and the soundness argument of `noAP`.
Changes: existence is specialised to (3,39) with the bound written as a sum so no arithmetic
is needed, the line is linearised coordinatewise from its values at 0 and 1, the checked
differences run over all d < N (the second AP term bounds d), and helper defs are inlined. -/

open Set

theorem nonempty : (Green14.mixedMonoAPGuaranteeSet 3 39).Nonempty := by
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin 39) (Fin 2)
  let N := 1 + ∑ _i : ι, 38
  let w (v : ι → Fin 39) : Icc 1 N :=
    ⟨1 + ∑ i, (v i : ℕ), Nat.le_add_right .., Nat.add_le_add_left (Finset.sum_le_sum fun i _ => (v i).is_le) 1⟩
  refine ⟨N, fun C => ?_⟩
  obtain ⟨l, c, hl⟩ := hι fun v => C (w v)
  let b := ∑ i, (l 0 i : ℕ)
  let d := ∑ i, ((l 1 i : ℕ) - l 0 i)
  have hd : 0 < d := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.sum_pos' (by simp) ⟨i, by simp, by simp [hi]⟩
  have lin (x : Fin 39) : (w (l x) : ℕ) = 1 + b + x * d := by
    have (i : ι) : (l x i : ℕ) = l 0 i + x * (l 1 i - l 0 i) := by cases h : l.idxFun i <;> simp [h]
    simp only [w, b, d, this, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
  have build (q : ℕ) (hq : q ≤ 39) : ∃ s : Finset (Icc 1 N),
      {(z : ℕ) | z ∈ s}.IsAPOfLength q ∧ ∀ z ∈ s, C z = c := by
    let s := Finset.univ.image fun i : Fin q => w (l (Fin.castLE hq i))
    have e : {(z : ℕ) | z ∈ s} =
        range fun i : Fin q => 1 + b + i * d := by
      ext
      simp [s, lin]
    have inj : Function.Injective fun i : Fin q => 1 + b + i * d := fun i j h =>
      Fin.ext <| by simpa [hd.ne'] using h
    refine ⟨s, ⟨1 + b, d, ?_, ?_⟩, fun z hz => ?_⟩
    · rw [e, ENat.card_coe_set_eq, ← image_univ, inj.encard_image]
      simp
    · rw [e]
      ext
      simp [Fin.exists_iff]
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact hl _
  fin_cases c
  exacts [.inl (build 3 (by omega)), .inr (build 39 le_rfl)]

/-- Bit i of starts m d j records that i through i+j*d all belong to m. -/
def starts (m d : ℕ) : ℕ → ℕ
  | 0 => m
  | j+1 => starts m d j &&& m >>> ((j+1)*d)

theorem start_bit {m d a j : ℕ} (h : ∀ i ≤ j, m.testBit (i*d + a)) :
    (starts m d j).testBit a := by
  induction j with
  | zero => simpa [starts] using h 0
  | succ j ih => simpa [starts, ih fun i hi => h i (by omega)] using h (j+1)

theorem noAP {M N k m : ℕ} {f : ℕ → Fin 2} {c : Fin 2} (hMN : M ≤ N) (hk : 2 ≤ k)
    (hc : (List.range N).all fun d => starts m (d+1) (k-1) == 0)
    (hm : ∀ i < N, f i = c → m.testBit i) :
    ¬ ∃ s : Finset (Icc 1 M), {(x : ℕ) | x ∈ s}.IsAPOfLength k ∧ ∀ x ∈ s, f (x - 1) = c := by
  rintro ⟨s, ⟨a, d, h1, h2⟩, hs⟩
  have mem (i) (hi : i < k) : ∃ x ∈ s, (x : ℕ) = a + i * d := by
    simpa using h2.ge ⟨i, by exact_mod_cast hi, rfl⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_encard_iff.1
    (by rw [← ENat.card_coe_set_eq, h1]; exact_mod_cast hk)
  rw [h2] at hx hy
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨j, -, rfl⟩ := hy
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => hxy (by simp [h])
  obtain ⟨x, -, e0⟩ := mem 0 (by omega)
  obtain ⟨y, -, e1⟩ := mem 1 (by omega)
  have := x.2.1
  have := y.2.2
  have := start_bit (m := m) (a := a-1) (j := k-1) (d := d) fun i hi => by
    obtain ⟨x, hx, e⟩ := mem i (by omega)
    have := x.2.2
    exact hm _ (by omega) (by convert hs x hx using 2; omega)
  have hz := List.all_eq_true.1 hc (d-1) (List.mem_range.2 (by omega))
  simp [Nat.sub_add_cancel hd] at hz
  simp [hz] at this

def red : ℕ := 0x800400000002100000201000000042021000120c80000000460c0000001020000001000000800c00000800000000680002008940000004000400000240040401100010000824080000000040000008000000014001020001008000004000000002102200000482002000101100004000000800010242400000030800000108000410000000204040040000800000082001000000806400002000000001202000020000080000500000000200084
def f (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1

theorem OMA.solution : type_of% @Green14.W_3_39_lower :=
  Nat.lt_of_succ_le <| le_csInf nonempty fun M hM => not_lt.1 fun _ => by
    rcases hM fun x => f (x - 1) with h | h
    · exact noAP (N := 1418) (m := red) (by omega) (by decide) (by decide +kernel)
        (fun i _ h => by simpa [f] using h) h
    · exact noAP (N := 1418) (m := (2^1418-1) ^^^ red) (by omega) (by decide) (by decide +kernel)
        (fun i hi h => by simpa [f, Nat.testBit_xor, hi] using h) h
