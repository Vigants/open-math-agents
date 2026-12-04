import FormalConjectures.ErdosProblems.«603»

/-! Erdos 603 via an Erdos-Rado style tree argument. The closure `cl`, its unfolding lemma
(`rw [cl, WellFounded.fix_eq]; rfl`), its transitivity and chain properties, the coding of
points by colour sequences along their branch, the pigeonhole via `exists_infinite_fiber`,
the family of all pairs inside an infinite homogeneous set and the passage to the union
subtype are reused from the incumbent proof, itself adapted from plby/lean-proofs
(informal proof prompted by Przemek Chojecki). New here: set-valued codes indexed by order
types, ordered pairs instead of two-element finsets, and a shorter count. -/

open Cardinal Set Ordinal

namespace Q

variable {W κ : Type} [LinearOrder W] [WellFoundedLT W] (c : W → W → κ)

noncomputable def cl (c : W → W → κ) : W → Set W :=
  wellFounded_lt.fix fun x ih => {y | ∃ h : y < x, ∀ z ∈ ih y h, c z y = c z x}

theorem bf {x y : W} : y ∈ cl c x ↔ ∃ _ : y < x, ∀ z ∈ cl c y, c z y = c z x := by
  rw [cl, WellFounded.fix_eq]; rfl

theorem cd {x y : W} (h : y ∈ cl c x) : y < x := ((bf c).1 h).1

theorem bj {x y z : W} (h : y ∈ cl c x) : z ∈ cl c y → c z y = c z x := ((bf c).1 h).2 z

theorem bp : ∀ x y z : W, z ∈ cl c y → y ∈ cl c x → z ∈ cl c x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro y z h1 h2
    exact (bf c).2 ⟨(cd c h1).trans (cd c h2),
      fun w hw => (bj c h1 hw).trans (bj c h2 (ih y (cd c h2) z w hw h1))⟩

theorem bo : ∀ a x b : W, a ∈ cl c x → b ∈ cl c x → a < b → a ∈ cl c b := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro x b ha hb hab
    exact (bf c).2 ⟨hab, fun z hz => (bj c ha hz).trans (bj c hb
      (ih z (cd c hz) x b (bp c _ _ _ hz ha) hb ((cd c hz).trans hab))).symm⟩

noncomputable def rk (c : W → W → κ) (x : W) : Ordinal := typeLT (cl c x)

theorem rl {x y : W} (h : y ∈ cl c x) : rk c y < rk c x := by
  refine lt_of_le_of_lt ?_ (Ordinal.typein_lt_type (· < ·) (⟨y, h⟩ : cl c x))
  rw [rk, ← Ordinal.type_subrel, Ordinal.type_le_iff']
  exact ⟨RelEmbedding.ofMonotone (fun z => ⟨⟨z.1, bp c _ _ _ z.2 h⟩, cd c z.2⟩) fun _ _ => id⟩

def co (c : W → W → κ) (T : Cardinal) (x : W) : Set (Iio T.ord × κ) :=
  {p | ∃ z ∈ cl c x, rk c z = p.1 ∧ c z x = p.2}

theorem rs {T : Cardinal} {x z : W} (hz : z ∈ cl c x) (p : Iio T.ord × κ) :
    p ∈ co c T z ↔ p ∈ co c T x ∧ ↑p.1 < rk c z := by
  constructor
  · rintro ⟨w, hw, e, f⟩
    exact ⟨⟨w, bp c _ _ _ hw hz, e, (bj c hz hw).symm.trans f⟩, e.symm.trans_lt (rl c hw)⟩
  · rintro ⟨⟨w, hw, e, f⟩, h⟩
    have l := e.trans_lt h
    have : w ∈ cl c z := by
      rcases lt_trichotomy w z with l' | rfl | l'
      · exact bo c _ _ _ hw hz l'
      · exact (lt_irrefl _ l).elim
      · exact ((rl c (bo c _ _ _ hz hw l')).asymm l).elim
    exact ⟨w, this, e, (bj c hz this).trans f⟩

theorem K {T : Cardinal} (H : ∀ x, rk c x < T.ord) {a b : W} (e : co c T a = co c T b)
    (ih : ∀ z ∈ cl c b, ∀ v, co c T v = co c T z → v = z) (h : b < a) : False := by
  have hb : b ∈ cl c a := (bf c).2 ⟨h, fun z hz => by
    have h1 : (⟨⟨rk c z, (rl c hz).trans (H b)⟩, c z b⟩ : Iio T.ord × κ) ∈ co c T a :=
      e ▸ ⟨z, hz, rfl, rfl⟩
    obtain ⟨w, hw, e1 : rk c w = rk c z, e2 : c w a = c z b⟩ := h1
    obtain rfl := ih z hz w (Set.ext fun p => by rw [rs c hw, rs c hz, e, e1])
    exact e2.symm⟩
  have h2 : (⟨⟨rk c b, H b⟩, c b a⟩ : Iio T.ord × κ) ∈ co c T b := e ▸ ⟨b, hb, rfl, rfl⟩
  obtain ⟨w, hw, e1 : rk c w = rk c b, -⟩ := h2
  exact (rl c hw).ne e1

theorem inj {T : Cardinal} (H : ∀ x, rk c x < T.ord) : Function.Injective (co c T) := by
  intro x y e
  induction y using WellFoundedLT.induction generalizing x with
  | ind y ih =>
    rcases lt_trichotomy x y with h | h | h
    · exact (K c H e.symm (fun z hz => ih z ((cd c hz).trans h)) h).elim
    · exact h
    · exact (K c H e (fun z hz => ih z (cd c hz)) h).elim

noncomputable abbrev TT (κ : Type) : Cardinal := Order.succ (max #κ ℵ₀)

abbrev WW (κ : Type) := (Order.succ ((2 : Cardinal) ^ (TT κ * #κ))).ord.ToType

theorem ram (c : WW κ → WW κ → κ) : ∃ g : ℕ ↪o WW κ, ∃ k, ∀ m n, m < n → c (g m) (g n) = k := by
  obtain ⟨x, hx⟩ : ∃ x, ¬ rk c x < (TT κ).ord := by
    by_contra! H
    have := Cardinal.lift_mk_le'.2 ⟨⟨_, inj c H⟩⟩
    simp [Cardinal.mk_Iio_ordinal] at this
  rw [rk, Cardinal.lt_ord, Ordinal.card_type, not_lt] at hx
  have : Infinite (cl c x) :=
    Cardinal.infinite_iff.2 ((le_max_right _ _).trans ((Order.le_succ _).trans hx))
  obtain ⟨k, hk⟩ := Cardinal.exists_infinite_fiber (fun y : cl c x => c y x)
    ((le_max_left _ _).trans_lt ((Order.lt_succ _).trans_le hx))
  obtain ⟨f, hf | hf⟩ := @Infinite.exists_strictMono_or_strictAnti _ _ hk
  · exact ⟨OrderEmbedding.ofStrictMono (fun n => (f n).1.1) fun _ _ h => hf h, k, fun m n h =>
      (bj c (f n).1.2 (bo c _ _ _ (f m).1.2 (f n).1.2 (hf h))).trans (f m).2⟩
  · exact (not_strictAnti_of_wellFoundedLT f hf).elim

def P (S : Set W) : Set (W × W) := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2}

theorem one (g : ℕ ↪o W) : #(P (range g)) = ℵ₀ :=
  le_antisymm (((countable_range g).prod (countable_range g)).mono (fun _ hp => ⟨hp.1, hp.2.1⟩ : P (range g) ⊆ range g ×ˢ range g)).le_aleph0
    (Cardinal.infinite_iff.1 (Set.infinite_of_injective_forall_mem (s := P (range g)) (f := fun n : ℕ => (g 0, g (n + 1)))
      (fun m n h => by simpa using h) fun n => ⟨⟨0, rfl⟩, ⟨n + 1, rfl⟩, g.lt_iff_lt.2 n.succ_pos⟩).to_subtype)

theorem two (S T : Set W) : #↥(P S ∩ P T) ≠ 2 := by
  intro h
  obtain ⟨x, y, hne, hu⟩ := Cardinal.mk_eq_two_iff.1 h
  revert hne hu
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, ha', hb', -⟩ := x
  obtain ⟨⟨c, d⟩, ⟨hc, hd, hcd⟩, hc', hd', -⟩ := y
  intro hne hu
  have H : ∀ u v, u ∈ S → u ∈ T → v ∈ S → v ∈ T → u < v → u = a ∧ v = b ∨ u = c ∧ v = d :=
    fun u v h1 h2 h3 h4 h5 => by
      simpa [Subtype.ext_iff] using hu.ge (mem_univ (⟨(u, v), ⟨h1, h3, h5⟩, h2, h4, h5⟩ : ↥(P S ∩ P T)))
  rcases lt_trichotomy a c with h | rfl | h
  · obtain ⟨-, rfl⟩ | ⟨rfl, -⟩ := H a c ha ha' hc hc' h
    · obtain ⟨-, rfl⟩ | ⟨rfl, -⟩ := H a d ha ha' hd hd' (h.trans hcd) <;> exact lt_irrefl _ ‹_›
    · exact lt_irrefl _ h
  · rcases lt_trichotomy b d with h | rfl | h
    · obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := H b d hb hb' hd hd' h <;> exact lt_irrefl _ hab
    · exact hne rfl
    · obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := H d b hd hd' hb hb' h <;> exact lt_irrefl _ hcd
  · obtain ⟨rfl, -⟩ | ⟨-, rfl⟩ := H c a hc hc' ha ha' h
    · exact lt_irrefl _ h
    · obtain ⟨rfl, -⟩ | ⟨-, rfl⟩ := H c b hc hc' hb hb' (h.trans hab) <;> exact lt_irrefl _ ‹_›

end Q

theorem OMA.solution : type_of% @Erdos603.erdos_603 := by
  intro C
  classical
  let W := Q.WW (Option C.out)
  let V := {p : W × W // ∃ g : ℕ ↪o W, p ∈ Q.P (range g)}
  refine ⟨V, range fun g : ℕ ↪o W => (Subtype.val : V → W × W) ⁻¹' Q.P (range g), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    exact (mk_preimage_of_injective_of_subset_range _ _ Subtype.val_injective
      fun p hp => ⟨⟨p, g, hp⟩, rfl⟩).trans (Q.one g)
  · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ -
    exact (mk_preimage_of_injective_of_subset_range Subtype.val (Q.P (range g) ∩ Q.P (range h))
      Subtype.val_injective fun p hp => ⟨⟨p, g, hp.1⟩, rfl⟩).trans_ne (Q.two _ _)
  · exact eq_univ_of_forall fun ⟨p, g, hp⟩ => mem_sUnion.2 ⟨_, ⟨g, rfl⟩, hp⟩
  · intro χ
    obtain ⟨g, k, hk⟩ := Q.ram fun a b =>
      if h : ∃ g : ℕ ↪o W, (a, b) ∈ Q.P (range g) then some (χ ⟨(a, b), h⟩) else none
    have key : ∀ x ∈ (Subtype.val : V → W × W) ⁻¹' Q.P (range g), some (χ x) = k := by
      rintro ⟨⟨a, b⟩, hx⟩ ⟨⟨i, rfl : g i = a⟩, ⟨j, rfl : g j = b⟩, hl⟩
      exact (dif_pos hx).symm.trans (hk i j (g.lt_iff_lt.1 hl))
    exact ⟨_, ⟨g, rfl⟩, fun x hx y hy => Option.some_inj.1 ((key x hx).trans (key y hy).symm)⟩
