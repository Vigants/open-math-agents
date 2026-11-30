import FormalConjectures.Wikipedia.InverseGalois

/-!
Every finite abelian group `G` is a Galois group over `ℚ`.

The overall argument is that of the incumbent proof (credit: @niclorusso), and the following is reused from it:
distinct primes `p g ≡ 1 [MOD #G]`, one for each `g : G`, taken from Mathlib's infinitude theorem through
`natEmbedding`; the cyclotomic field of conductor `m = ∏ g, p g`, with `Gal ≃* (ZMod m)ˣ ≃* Π g, (ZMod (p g))ˣ`
by the Chinese remainder theorem; the divisibility `orderOf g ∣ #G ∣ p g - 1`; the combination by
`noncommPiCoprod` of maps out of the factors into one surjection onto `G`, checked on `Pi.mulSingle`; and the
fixed field of its kernel, with the isomorphism built from `quotientKerEquivOfSurjective` and
`normalAutEquivQuotient`.

What is new: a generator `u g` of `(ZMod (p g))ˣ` is sent directly to `g` by `monoidHomOfForallMemZpowers`,
so no surjection between cyclic groups, no subgroup `zpowers g` and no explicit model of cyclic groups is
needed; the Galois group and the product are related by one equivalence `e`, so surjectivity is the single
preimage `e.symm (Pi.mulSingle y (u y))`; and the three helper lemmas disappear.
-/

open MonoidHom IsCyclotomicExtension in
theorem OMA.solution : type_of% @InverseGalois.inverse_galois_problem.variants.abelian := by
  intro G _ _
  classical
  obtain ⟨a, ha⟩ := Countable.exists_injective_nat G
  let b := (Nat.infinite_setOfPred_prime_modEq_one (Fintype.card_ne_zero (α := G))).natEmbedding
  let p g := (b (a g)).1
  have q g : (p g).Prime ∧ _ := (b (a g)).2
  have i g := Fact.mk (q g).1
  let m := ∏ g, p g
  have : NeZero m := ⟨Finset.prod_ne_zero_iff.2 fun g _ => (q g).1.ne_zero⟩
  choose u v using fun g => IsCyclic.exists_generator (α := (ZMod (p g))ˣ)
  let L := CyclotomicField m ℚ
  have : IsCyclotomicExtension {m} ℚ L := CyclotomicField.isCyclotomicExtension _ _
  have := isGalois {m} ℚ L
  let e := (Rat.galEquivZMod m L).trans
    ((Units.mapEquiv (ZMod.prodEquivPi p fun j k x => (Nat.coprime_primes (q j).1 (q k).1).2
      ((Subtype.val_injective.comp (b.2.comp ha)).ne x)).toMulEquiv).trans .piUnits)
  let f := (noncommPiCoprod (fun g => monoidHomOfForallMemZpowers (v g) (g' := g) (by
    simpa [orderOf_eq_card_of_forall_mem_zpowers (v g), Nat.totient_prime (q g).1] using
      orderOf_dvd_card.trans ((Nat.modEq_iff_dvd' (q g).1.one_le).1 (q g).2.symm)))
    fun _ _ _ _ _ => .all _ _).comp e.toMonoidHom
  exact ⟨⟨_, _, _, IsGalois.of_fixedField_normal_subgroup f.ker,
    (QuotientGroup.quotientKerEquivOfSurjective f fun y => ⟨e.symm (Pi.mulSingle y (u y)), by
      simp [f]
      exact (noncommPiCoprod_mulSingle ..).trans (by simp)⟩).symm.trans
        (IsGalois.normalAutEquivQuotient _)⟩⟩
