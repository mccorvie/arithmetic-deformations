module

public import Masullo.PartIII.Chapter3.MaximalAbelian.SignedTower
import Masullo.PartIII.Chapter3.MaximalAbelian.PrimePowerIndex_Imports

/-! Complete, Part III, Chapter 3.

ADIII v1, §§10.2–10.3, pp. 35–36 (TeX lines 3428–3547). The compositum P_∅ at prime-power
moduli (Definition 10.5, (10.2.1)), the sign idèles (Lemma 10.6, (10.2.2)–(10.2.3)), the
infinite index [M_∅ : P_∅] (Proposition 10.7), and the two square roots for a real quadratic
field (Lemma 10.8, (10.3.1)). §10.1 (M_S, F^ab, c_τ, C_T, Theorem 10.4) is in Sec10a, whose
encoding conventions apply here.

Encoding.
* The idèle group is Mathlib's `NumberField.IdeleGroup (𝓞 F) F`, as in §6.
* The Artin automorphism of an idèle is encoded through the ray Artin maps of §7
  (`IsRayArtinMap`) and the ideal 𝔡(x, a) of an idèle of §6 (`idelicIdealPrimeTo`):
  σ ∈ Aut(Ω/F) is an Artin lift of x on a tower if on each F_{J,S} it acts as Art(𝔡(x, a)) for
  every admissible a (`IsTowerArtinLift`).
* The infinite index of Proposition 10.7 uses the cardinal-valued
  `IntermediateField.relrank`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

universe uF uH uΩ

section Sec10GroupHelpers

/-- In a finite commutative group the squaring map has kernel and cokernel of the same order. -/
private theorem sec10_card_ker_pow_two {G : Type*} [CommGroup G] [Finite G] :
    Nat.card (powMonoidHom 2 : G →* G).ker =
      Nat.card (G ⧸ (powMonoidHom 2 : G →* G).range) := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (powMonoidHom 2 : G →* G).range
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (powMonoidHom 2 : G →* G).ker
  have h3 : Nat.card (G ⧸ (powMonoidHom 2 : G →* G).ker) =
      Nat.card (powMonoidHom 2 : G →* G).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
  have hpos : 0 < Nat.card (powMonoidHom 2 : G →* G).range := Nat.card_pos
  rw [h3] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [← h1, h2, mul_comm])

/-- A finitely generated commutative group is finite modulo squares. -/
private theorem sec10_finite_quotient_squares {G : Type*} [CommGroup G]
    [Module.Finite ℤ (Additive G)] :
    Finite (G ⧸ (powMonoidHom 2 : G →* G).range) := by
  have hfin : Module.Finite ℤ (Additive (G ⧸ (powMonoidHom 2 : G →* G).range)) :=
    Module.Finite.of_surjective
      (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range).toAdditive.toIntLinearMap
      (QuotientGroup.mk_surjective (s := (powMonoidHom 2 : G →* G).range))
  have htor : Module.IsTorsion ℤ (Additive (G ⧸ (powMonoidHom 2 : G →* G).range)) := by
    intro x
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
    apply Additive.toMul.injective
    rw [Submonoid.mk_smul, toMul_zsmul, ← hg, toMul_zero, zpow_ofNat, ← QuotientGroup.mk_pow,
      QuotientGroup.eq_one_iff]
    exact ⟨g, rfl⟩
  have hF : Finite (Additive (G ⧸ (powMonoidHom 2 : G →* G).range)) :=
    Module.finite_of_fg_torsion _ htor
  exact Finite.of_equiv _ Additive.toMul

/-- A surjection of commutative groups induces a surjection modulo squares. -/
private theorem sec10_card_quotient_squares_le {G G' : Type*} [CommGroup G] [CommGroup G']
    [Finite (G ⧸ (powMonoidHom 2 : G →* G).range)] (f : G →* G')
    (hf : Function.Surjective f) :
    Nat.card (G' ⧸ (powMonoidHom 2 : G' →* G').range) ≤
      Nat.card (G ⧸ (powMonoidHom 2 : G →* G).range) := by
  have hle : (powMonoidHom 2 : G →* G).range ≤
      ((powMonoidHom 2 : G' →* G').range).comap f := by
    rintro _ ⟨g, rfl⟩
    exact ⟨f g, by simp only [powMonoidHom_apply, map_pow]⟩
  refine Nat.card_le_card_of_surjective (QuotientGroup.map _ _ f hle) fun y ↦ ?_
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨g, rfl⟩ := hf g'
  exact ⟨QuotientGroup.mk g, rfl⟩

/-- The order of G modulo squares, read off a surjection with kernel the squares. -/
private theorem sec10_card_quotient_of_ker {G K : Type*} [CommGroup G] [Group K] (f : G →* K)
    (hf : Function.Surjective f) (hker : f.ker = (powMonoidHom 2 : G →* G).range) :
    Nat.card (G ⧸ (powMonoidHom 2 : G →* G).range) = Nat.card K := by
  rw [← hker]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv

/-- For G ≃ T × ℤ^r, the order of G modulo squares is |T/T²| · 2^r. -/
private theorem sec10_card_quotient_squares_prod {G T : Type*} [CommGroup G] [CommGroup T]
    (r : ℕ) (Φ : T × (Fin r → Multiplicative ℤ) ≃* G) :
    Nat.card (G ⧸ (powMonoidHom 2 : G →* G).range) =
      Nat.card (T ⧸ (powMonoidHom 2 : T →* T).range) * 2 ^ r := by
  let red : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
    (Int.castAddHom (ZMod 2)).toMultiplicative
  let θ : T × (Fin r → Multiplicative ℤ) →*
      (T ⧸ (powMonoidHom 2 : T →* T).range) × (Fin r → Multiplicative (ZMod 2)) :=
    MonoidHom.prodMap (QuotientGroup.mk' _) (MonoidHom.compLeft red (Fin r))
  have hθ : Function.Surjective θ := by
    rintro ⟨a, b⟩
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective a
    refine ⟨(t, fun i ↦ Multiplicative.ofAdd ((Multiplicative.toAdd (b i)).val : ℤ)),
      Prod.ext rfl (funext fun i ↦ ?_)⟩
    apply Multiplicative.toAdd.injective
    exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
  have hsq : ∀ w : (T ⧸ (powMonoidHom 2 : T →* T).range) × (Fin r → Multiplicative (ZMod 2)),
      w ^ 2 = 1 := by
    rintro ⟨a, b⟩
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective a
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · exact (QuotientGroup.eq_one_iff (t ^ 2)).mpr ⟨t, rfl⟩
    · apply Multiplicative.toAdd.injective
      exact (two_nsmul _).trans (CharTwo.add_self_eq_zero _)
  have hker : (θ.comp Φ.symm.toMonoidHom).ker = (powMonoidHom 2 : G →* G).range := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    constructor
    · intro hx
      obtain ⟨⟨t, e⟩, rfl⟩ := Φ.surjective x
      have hx' : θ (t, e) = 1 := by
        rw [← hx]
        exact congrArg θ (Φ.symm_apply_apply _).symm
      have h1 : (QuotientGroup.mk t : T ⧸ (powMonoidHom 2 : T →* T).range) = 1 :=
        congrArg Prod.fst hx'
      have h2 : ∀ i, red (e i) = 1 := fun i ↦ congrFun (congrArg Prod.snd hx') i
      obtain ⟨t', ht'⟩ := (QuotientGroup.eq_one_iff t).mp h1
      have h3 : ∀ i, ∃ k : ℤ, Multiplicative.toAdd (e i) = 2 * k := fun i ↦ by
        have h4 : ((Multiplicative.toAdd (e i) : ℤ) : ZMod 2) = 0 :=
          congrArg Multiplicative.toAdd (h2 i)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h4
      choose k hk using h3
      refine ⟨Φ (t', fun i ↦ Multiplicative.ofAdd (k i)), ?_⟩
      rw [powMonoidHom_apply, ← map_pow]
      refine congrArg Φ (Prod.ext ht' (funext fun i ↦ ?_))
      apply Multiplicative.toAdd.injective
      exact (two_nsmul _).trans ((two_mul _).symm.trans (hk i).symm)
    · rintro ⟨y, rfl⟩
      rw [powMonoidHom_apply, map_pow]
      exact hsq _
  have hsurj : Function.Surjective (θ.comp Φ.symm.toMonoidHom) := hθ.comp Φ.symm.surjective
  rw [sec10_card_quotient_of_ker _ hsurj hker, Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin,
    Nat.card_congr (Multiplicative.toAdd (α := ZMod 2)), Nat.card_zmod]

end Sec10GroupHelpers

section PrimaryTower

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {Ω : Type uΩ} [Field Ω] [Algebra H Ω]
variable {S : Set {τ : InfinitePlace F // τ.IsReal}}

/-- Paper: Complete Definition III.3.1.2.1, (III.3.1.2.1), p. 286. The compositum at prime-power moduli
P_∅ = F(F_{𝔭^m,∅} : 𝔭 finite, m ≥ 1), with F_{𝔭^m,∅} the point field of the member
ρ_{𝔭^m,∅} of a family of realizations with empty infinite part.
Deviation: formed over H rather than F; this is the same compositum, since every F_{𝔭^m,∅}
contains H. -/
@[expose] def primaryTower
    (ρ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})) :
    IntermediateField H Ω :=
  ⨆ (p : HeightOneSpectrum (𝓞 F)) (m : ℕ+), realizationField (ρ (primeIdeal p ^ (m : ℕ)))

/-- Paper: Complete Definition III.3.1.2.1, (III.3.1.2.1), p. 286. P_∅ is the compositum of the F_{𝔭^m,∅}. -/
theorem primaryTower_def
    (ρ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})) :
    primaryTower ρ =
      ⨆ (p : HeightOneSpectrum (𝓞 F)) (m : ℕ+), realizationField (ρ (primeIdeal p ^ (m : ℕ))) :=
  rfl

/-- Paper: Complete Definition III.3.1.2.1, (III.3.1.2.1), p. 286. P_∅ ⊆ M_∅. -/
theorem primaryTower_le_signedTower [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ : ∀ I, IsSignedRealization I ∅ g (ρ I)) :
    primaryTower ρ ≤ signedTower ρ := by
  rw [signedTower_eq_iSup hρ, primaryTower_def]
  exact iSup₂_le fun p m ↦ le_iSup (fun I ↦ realizationField (ρ I)) _

/-- Paper: Complete Lemma III.3.1.2.2, p. 286. For a finite set P of finite primes and signs δ ∈ {±1}^P, the
sign idèle with component δ_𝔭 at 𝔭 ∈ P and 1 at every other place (finite or infinite). -/
@[expose] def signIdele (P : Finset (HeightOneSpectrum (𝓞 F))) (δ : P → ℤˣ) :
    IdeleGroup (𝓞 F) F :=
  ∏ p : P, IdeleGroup.ofAdicCompletion (𝓞 F) F p.val
    (Units.map (Int.castRingHom (p.val.adicCompletion F)).toMonoidHom (δ p))

/-- Paper: Complete Lemma III.3.1.2.2, p. 286. The sign idèle is the product of its local components. -/
theorem signIdele_def (P : Finset (HeightOneSpectrum (𝓞 F))) (δ : P → ℤˣ) :
    signIdele P δ = ∏ p : P, IdeleGroup.ofAdicCompletion (𝓞 F) F p.val
      (Units.map (Int.castRingHom (p.val.adicCompletion F)).toMonoidHom (δ p)) :=
  rfl

/-- Paper: Complete Lemma III.3.1.2.2, proof, p. 286 (the Artin automorphism of an idèle). σ ∈ Aut(Ω/F) is an
Artin lift of the idèle x on the tower of the family ρ: at every level J, for every ray Artin map
`art` of F_{J,S}/F and every a ∈ F^× admissible for x at (J, S) (x_v/a ∈ 1 + 𝔭_v^{m_v} at v ∣ J,
x_τ/a > 0 at τ ∈ S), σ acts on F_{J,S} as Art(𝔡(x, a)). -/
@[expose] def IsTowerArtinLift [Algebra F Ω] [IsScalarTower F H Ω]
    (ρ : ∀ J : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass J S) (x : IdeleGroup (𝓞 F) F)
    (σ : Ω ≃ₐ[F] Ω) : Prop :=
  ∀ (J : (Ideal (𝓞 F))⁰)
    (art : idealsPrimeToLevel J →* ((realizationField (ρ J)).restrictScalars F ≃ₐ[F]
      (realizationField (ρ J)).restrictScalars F)),
    IsRayArtinMap J ((realizationField (ρ J)).restrictScalars F) art →
    ∀ a : Fˣ, IsIdelicAdmissible J S x a →
    ∀ y : (realizationField (ρ J)).restrictScalars F,
      σ (y : Ω) = ((art (idelicIdealPrimeTo J x a) y : (realizationField (ρ J)).restrictScalars F) : Ω)

section Sec10IdeleHelpers

variable {F : Type*} [Field F] [NumberField F]

/-- The underlying adèle of j_v(z) at a finite place. -/
private theorem sec10_ofAdic_val (v : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val =
      (1, FiniteAdeleRing.ofAdicCompletion F v z) := by
  rw [← AdeleRing.ofAdicCompletion_apply]
  rfl

private theorem sec10_ofAdic_ne (v w : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ)
    (h : w ≠ v) : (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val.2 w = 1 := by
  rw [sec10_ofAdic_val]
  classical
  exact Pi.mulSingle_eq_of_ne h _

private theorem sec10_ofAdic_same (v : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val.2 v = z := by
  rw [sec10_ofAdic_val]
  classical
  exact Pi.mulSingle_eq_same _ _

private theorem sec10_fin_mul (x y : IdeleGroup (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    (x * y).val.2 v = x.val.2 v * y.val.2 v := by
  rw [Units.val_mul, Prod.snd_mul]
  rfl

open Classical in
/-- The finite components of ∏_{v ∈ T} j_v(z_v). -/
private theorem sec10_prod_ofAdic_fin (z : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F)ˣ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (u : HeightOneSpectrum (𝓞 F)) :
    (∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 F) F v (z v)).val.2 u =
      if u ∈ T then ((z u : (u.adicCompletion F)ˣ) : u.adicCompletion F) else 1 := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]; rfl
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, sec10_fin_mul, ih]
    by_cases huv : u = v
    · subst huv
      rw [sec10_ofAdic_same, ite_eq_right hv, ite_eq_left (Finset.mem_insert_self _ _), mul_one]
    · rw [sec10_ofAdic_ne v u _ huv, one_mul]
      exact if_congr (by rw [Finset.mem_insert]; exact (or_iff_right huv).symm) rfl rfl

/-- The finite components of a sign idèle: δ_u at u ∈ P and 1 elsewhere. -/
private theorem sec10_signIdele_fin (P : Finset (HeightOneSpectrum (𝓞 F))) (δ : P → ℤˣ)
    (u : HeightOneSpectrum (𝓞 F)) :
    ∃ ε : ℤˣ, (signIdele P δ).val.2 u = (((ε : ℤˣ) : ℤ) : u.adicCompletion F) ∧
      ∀ h : u ∈ P, ε = δ ⟨u, h⟩ := by
  classical
  let z : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F)ˣ := fun v ↦
    if h : v ∈ P then Units.map (Int.castRingHom (v.adicCompletion F)).toMonoidHom (δ ⟨v, h⟩)
    else 1
  have hprod : signIdele P δ = ∏ v ∈ P, IdeleGroup.ofAdicCompletion (𝓞 F) F v (z v) := by
    rw [signIdele_def, ← Finset.prod_coe_sort P
      (fun v ↦ IdeleGroup.ofAdicCompletion (𝓞 F) F v (z v))]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [show z q.val = Units.map (Int.castRingHom (q.val.adicCompletion F)).toMonoidHom (δ q)
      from dite_eq_left q.property]
  by_cases hu : u ∈ P
  · refine ⟨δ ⟨u, hu⟩, ?_, fun _ ↦ rfl⟩
    rw [hprod, sec10_prod_ofAdic_fin, ite_eq_left hu,
      show z u = Units.map (Int.castRingHom (u.adicCompletion F)).toMonoidHom (δ ⟨u, hu⟩)
        from dite_eq_left hu]
    rfl
  · refine ⟨1, ?_, fun h ↦ absurd h hu⟩
    rw [hprod, sec10_prod_ofAdic_fin, ite_eq_right hu, Units.val_one, Int.cast_one]

/-- A sign has valuation zero. -/
private theorem sec10_adicOrd_sign (v : HeightOneSpectrum (𝓞 F)) (ε : ℤˣ) :
    adicOrd v (((ε : ℤˣ) : ℤ) : v.adicCompletion F) = 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, Int.cast_one, adicOrd, map_one, WithZero.log_one, neg_zero]
  · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, adicOrd, Valuation.map_neg,
      map_one, WithZero.log_one, neg_zero]

/-- If the sign idèle has component ε at every divisor of J, then ε ∈ F^× is admissible for it
at (J, ∅) and 𝔡(x, ε) is the unit ideal. -/
private theorem sec10_signIdele_admissible (P : Finset (HeightOneSpectrum (𝓞 F))) (δ : P → ℤˣ)
    (J : (Ideal (𝓞 F))⁰) (ε : ℤˣ)
    (hε : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ J.val →
      (signIdele P δ).val.2 v = (((ε : ℤˣ) : ℤ) : v.adicCompletion F)) :
    IsIdelicAdmissible J ∅ (signIdele P δ) (Units.map (Int.castRingHom F).toMonoidHom ε) ∧
      idelicIdealPrimeTo J (signIdele P δ) (Units.map (Int.castRingHom F).toMonoidHom ε) = 1 := by
  have hcoe : ∀ v : HeightOneSpectrum (𝓞 F), algebraMap F (v.adicCompletion F)
      ((Units.map (Int.castRingHom F).toMonoidHom ε : Fˣ) : F) =
        (((ε : ℤˣ) : ℤ) : v.adicCompletion F) := fun v ↦ map_intCast _ _
  have hne : ∀ v : HeightOneSpectrum (𝓞 F), (((ε : ℤˣ) : ℤ) : v.adicCompletion F) ≠ 0 := by
    intro v
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [Units.val_one, Int.cast_one]
      exact one_ne_zero
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact neg_ne_zero.mpr one_ne_zero
  refine ⟨⟨fun v hv ↦ ?_, fun τ hτ ↦ absurd hτ (Set.notMem_empty τ)⟩, Subtype.ext
    (show idelicIdeal J (signIdele P δ) (Units.map (Int.castRingHom F).toMonoidHom ε) = 1
      from ?_)⟩
  · rw [hε v hv, map_inv₀, hcoe v, mul_inv_cancel₀ (hne v)]
    exact ⟨1, rfl, by rw [sub_self]; exact zero_mem _⟩
  · refine (idelicIdeal_existsUnique J (signIdele P δ) _).unique (idelicIdeal_count J _ _)
      ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩
    · rw [Units.val_one]
      exact FractionalIdeal.count_one F v
    · obtain ⟨ε', hε', -⟩ := sec10_signIdele_fin P δ v
      rw [Units.val_one, FractionalIdeal.count_one, hε', hcoe v, sec10_adicOrd_sign,
        sec10_adicOrd_sign, sub_zero]

end Sec10IdeleHelpers

/-- Paper: Complete Lemma III.3.1.2.2, proof, p. 286. Project compatibility lemma.
Lift the idelic Artin action to the closure and identify each restriction
using (6.3.2), arithmetic Frobenius and Lemma 7.5. -/
theorem exists_idelicArtinLift [Algebra F Ω] [IsAlgClosure F Ω] (x : IdeleGroup (𝓞 F) F) :
    ∃ σ : Ω ≃ₐ[F] Ω, ∀ (J : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
      (K : IntermediateField F Ω), IsSignedRayField J S K →
      ∀ (art : idealsPrimeToLevel J →* (K ≃ₐ[F] K)), IsRayArtinMap J K art →
      ∀ a : Fˣ, IsIdelicAdmissible J S x a →
      ∀ y : K, σ (y : Ω) = (art (idelicIdealPrimeTo J x a) y : Ω) := by
  sorry

/-- Paper: Complete Lemma III.3.1.2.2, proof, p. 286. Every idèle admits an Artin lift on the tower of a family of
realizations, by global idelic reciprocity (`exists_idelicArtinLift`) and the ray-field
identification of Lemma 7.5 (`IsSignedRealization.isSignedRayField`). -/
theorem exists_isTowerArtinLift [Algebra F Ω] [IsScalarTower F H Ω] [IsAlgClosure H Ω]
    [IsAlgClosure F Ω] {g : Ground F H}
    {ρ : ∀ J : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass J S}
    (hρ : ∀ J, IsSignedRealization J S g (ρ J)) (x : IdeleGroup (𝓞 F) F) :
    ∃ σ : Ω ≃ₐ[F] Ω, IsTowerArtinLift ρ x σ := by
  obtain ⟨σ, hσ⟩ := exists_idelicArtinLift (Ω := Ω) x
  exact ⟨σ, fun J art hart a ha y ↦ hσ J S _ (hρ J).isSignedRayField art hart a ha y⟩

/-- Paper: Complete Lemma III.3.1.2.2, p. 286. For finitely many distinct finite primes of odd residue
characteristic, the Artin automorphisms of the sign idèles fix P_∅. -/
theorem IsTowerArtinLift.signIdele_fixes_primaryTower [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] [IsAlgClosure F Ω] {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ : ∀ I, IsSignedRealization I ∅ g (ρ I)) (P : Finset (HeightOneSpectrum (𝓞 F)))
    (hP : ∀ p ∈ P, (2 : 𝓞 F) ∉ p.asIdeal) (δ : P → ℤˣ) {σ : Ω ≃ₐ[F] Ω}
    (hσ : IsTowerArtinLift ρ (signIdele P δ) σ) (y : Ω) (hy : y ∈ primaryTower ρ) :
    σ y = y := by
  have key : ∀ (J : (Ideal (𝓞 F))⁰) (ε : ℤˣ),
      (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ J.val →
        (signIdele P δ).val.2 v = (((ε : ℤˣ) : ℤ) : v.adicCompletion F)) →
      ∀ z ∈ realizationField (ρ J), σ z = z := by
    intro J ε hε z hz
    obtain ⟨ha, hd⟩ := sec10_signIdele_admissible P δ J ε hε
    obtain ⟨art, hart, -, -⟩ := exists_isRayArtinMap
      ((realizationField (ρ J)).restrictScalars F) (hρ J).isSignedRayField
    have h := hσ J art hart _ ha ⟨z, hz⟩
    rw [hd, map_one] at h
    exact h
  have hH : ∀ c : H, σ (algebraMap H Ω c) = algebraMap H Ω c := fun c ↦
    key 1 1 (fun v hv ↦ by
      have h1 : (1 : Ideal (𝓞 F)) ≤ v.asIdeal := Ideal.dvd_iff_le.mp hv
      rw [Ideal.one_eq_top, top_le_iff] at h1
      exact absurd h1 v.isPrime.ne_top) _ ((realizationField (ρ 1)).algebraMap_mem c)
  let Fix : IntermediateField H Ω :=
    (RingHom.eqLocusField σ.toAlgHom.toRingHom (RingHom.id Ω)).toIntermediateField hH
  have hle : primaryTower ρ ≤ Fix := by
    rw [primaryTower_def]
    refine iSup₂_le fun p m z hz ↦ ?_
    obtain ⟨ε, hε, -⟩ := sec10_signIdele_fin P δ p
    refine key _ ε (fun v hv ↦ ?_) z hz
    have hv' : v.asIdeal ∣ p.asIdeal ^ (m : ℕ) := hv
    have hvp : v = p := HeightOneSpectrum.ext
      (p.isMaximal.eq_of_le v.isPrime.ne_top
        (Ideal.dvd_iff_le.mp (v.prime.dvd_of_dvd_pow hv'))).symm
    rw [hvp]
    exact hε
  exact hle hy

/-- Paper: Complete Lemma III.3.1.2.2, p. 286, and (III.3.1.2.3), p. 36. For n distinct finite primes 𝔭_1, …, 𝔭_n of
odd residue characteristic and I = 𝔭_1 ⋯ 𝔭_n, the automorphisms of F_{I,∅} induced by the
Artin automorphisms of the sign idèles form a subgroup G of Gal(F_{I,∅}/F) of order at least
2^{n − r_1 − r_2}.
Deviation: the order bound is stated multiplicatively, 2^n ≤ |G| · 2^{r_1 + r_2}, which is the
printed bound without a truncated subtraction in ℕ. -/
theorem signIdele_artin_card [Algebra F Ω] [IsScalarTower F H Ω] [IsAlgClosure H Ω]
    [IsAlgClosure F Ω] {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ : ∀ I, IsSignedRealization I ∅ g (ρ I)) (P : Finset (HeightOneSpectrum (𝓞 F)))
    (hP : ∀ p ∈ P, (2 : 𝓞 F) ∉ p.asIdeal) (I : (Ideal (𝓞 F))⁰)
    (hI : I.val = ∏ p ∈ P, p.asIdeal) :
    ∃ G : Subgroup ((realizationField (ρ I)).restrictScalars F ≃ₐ[F]
        (realizationField (ρ I)).restrictScalars F),
      (G : Set ((realizationField (ρ I)).restrictScalars F ≃ₐ[F]
          (realizationField (ρ I)).restrictScalars F)) =
        {φ | ∃ (δ : P → ℤˣ) (σ : Ω ≃ₐ[F] Ω), IsTowerArtinLift ρ (signIdele P δ) σ ∧
          ∀ y : (realizationField (ρ I)).restrictScalars F, (φ y : Ω) = σ y} ∧
      2 ^ P.card ≤
        Nat.card G * 2 ^ (InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F) := by
  sorry

/-- Paper: Complete Lemma III.3.1.2.2, proof, p. 286. The image E_I of A^× in (A/I)^×. -/
@[expose] def unsignedUnitResidueImage (I : (Ideal (𝓞 F))⁰) : Subgroup (𝓞 F ⧸ I.val)ˣ :=
  (Units.map (Ideal.Quotient.mk I.val).toMonoidHom).range

/-- Paper: Complete Lemma III.3.1.2.2, proof, p. 286. b ∈ E_I iff b is the residue of a global unit. -/
theorem mem_unsignedUnitResidueImage_iff (I : (Ideal (𝓞 F))⁰) (b : (𝓞 F ⧸ I.val)ˣ) :
    b ∈ unsignedUnitResidueImage I ↔ ∃ e : (𝓞 F)ˣ, Units.map (Ideal.Quotient.mk I.val).toMonoidHom e = b :=
  MonoidHom.mem_range

/-- Paper: Complete Lemma III.3.1.2.2, proof, (III.3.1.2.3), p. 286. For the finite abelian group E_I the squaring
homomorphism gives |E_I[2]| = |E_I| / |E_I^2| = |E_I / E_I^2|. -/
theorem card_unsignedUnitResidueImage_twoTorsion (I : (Ideal (𝓞 F))⁰) :
    Nat.card (powMonoidHom 2 : unsignedUnitResidueImage I →* unsignedUnitResidueImage I).ker =
      Nat.card (unsignedUnitResidueImage I ⧸ (powMonoidHom 2 : unsignedUnitResidueImage I →* unsignedUnitResidueImage I).range) := by
  have : Finite (𝓞 F ⧸ I.val) := Ideal.finiteQuotientOfFreeOfNeBot I.val
    (by simpa only [Ideal.zero_eq_bot] using nonZeroDivisors.coe_ne_zero I)
  exact sec10_card_ker_pow_two

/-- Paper: Complete Lemma III.3.1.2.2, proof, (III.3.1.2.3), p. 286. Reduction induces a surjection
A^×/(A^×)^2 ↠ E_I/E_I^2, so |E_I/E_I^2| ≤ |A^×/(A^×)^2|. -/
theorem card_unsignedUnitResidueImage_quotient_squares_le (I : (Ideal (𝓞 F))⁰) :
    Nat.card (unsignedUnitResidueImage I ⧸ (powMonoidHom 2 : unsignedUnitResidueImage I →* unsignedUnitResidueImage I).range) ≤
      Nat.card ((𝓞 F)ˣ ⧸ (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) := by
  have : Finite ((𝓞 F)ˣ ⧸ (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) :=
    sec10_finite_quotient_squares
  exact sec10_card_quotient_squares_le
    (Units.map (Ideal.Quotient.mk I.val).toMonoidHom).rangeRestrict
    (MonoidHom.rangeRestrict_surjective _)

variable (F) in
/-- Paper: Complete Lemma III.3.1.2.2, proof, (III.3.1.2.3), p. 286. By the unit theorem (free rank r_1 + r_2 − 1 and a
cyclic group of roots of unity of even order), |A^×/(A^×)^2| = 2^{r_1 + r_2}. -/
theorem card_units_quotient_squares :
    Nat.card ((𝓞 F)ˣ ⧸ (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) =
      2 ^ (InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F) := by
  classical
  let Φ₀ : Units.torsion F × (Fin (Units.rank F) → Multiplicative ℤ) →* (𝓞 F)ˣ :=
    { toFun := fun p ↦ (p.1 : (𝓞 F)ˣ) * ∏ i, Units.fundSystem F i ^ Multiplicative.toAdd (p.2 i)
      map_one' := by simp
      map_mul' := fun p p' ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, toAdd_mul, zpow_add,
          Finset.prod_mul_distrib, Subgroup.coe_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  have hbij : Function.Bijective Φ₀ := by
    constructor
    · intro p p' h
      have hu := (Units.exist_unique_eq_mul_prod F (Φ₀ p)).unique
        (y₁ := (p.1, fun i ↦ Multiplicative.toAdd (p.2 i)))
        (y₂ := (p'.1, fun i ↦ Multiplicative.toAdd (p'.2 i))) rfl h
      exact Prod.ext (congrArg Prod.fst hu) (funext fun i ↦ congrFun (congrArg Prod.snd hu) i)
    · intro x
      obtain ⟨⟨ζ, e⟩, h, -⟩ := Units.exist_unique_eq_mul_prod F x
      exact ⟨(ζ, fun i ↦ Multiplicative.ofAdd (e i)), h.symm⟩
  have h := sec10_card_quotient_squares_prod (Units.rank F) (MulEquiv.ofBijective Φ₀ hbij)
  have hT : Nat.card (Units.torsion F ⧸
      (powMonoidHom 2 : Units.torsion F →* Units.torsion F).range) = 2 := by
    rw [← sec10_card_ker_pow_two, Nat.card_eq_two_iff]
    have hne : (1 : (𝓞 F)ˣ) ≠ -1 := fun h1 ↦ by
      have h2 : (1 : 𝓞 F) = -1 := congrArg Units.val h1
      have h3 : (2 : 𝓞 F) = 0 := by linear_combination h2
      exact two_ne_zero h3
    refine ⟨⟨1, one_mem _⟩, ⟨⟨-1, neg_one_mem_torsion⟩, Subtype.ext (Units.ext ?_)⟩,
      fun h1 ↦ hne (congrArg (fun z : (powMonoidHom 2 : Units.torsion F →* Units.torsion F).ker ↦
        ((z : Units.torsion F) : (𝓞 F)ˣ)) h1), ?_⟩
    · simp
    · ext z
      simp only [Set.mem_univ, iff_true]
      obtain ⟨⟨z, hz⟩, hz2⟩ := z
      have hz3 : ((z : 𝓞 F)) * (z : 𝓞 F) = 1 := by
        have h1 : z ^ 2 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hz2)
        rw [← Units.val_mul, ← pow_two, h1, Units.val_one]
      rcases mul_self_eq_one_iff.mp hz3 with h1 | h1
      · exact Or.inl (Subtype.ext (Subtype.ext (Units.ext h1)))
      · exact Or.inr (Subtype.ext (Subtype.ext (Units.ext h1)))
  rw [h, hT, ← pow_succ']
  congr 1
  have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
  have h2 : 0 < Fintype.card (InfinitePlace F) := Fintype.card_pos
  rw [Units.rank, ← h1]
  omega

/-- Paper: Complete Proposition III.3.1.2.3, p. 286. [M_∅ : P_∅] = ∞: the degree of M_∅ over P_∅ is infinite. -/
theorem aleph0_le_relrank_primaryTower [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ : ∀ I, IsSignedRealization I ∅ g (ρ I)) :
    Cardinal.aleph0 ≤ IntermediateField.relrank (primaryTower ρ) (signedTower ρ) := by
  sorry

end PrimaryTower

section Sec10SqrtHelpers

/-- A degree 2 extension M₁/M₀ is generated by any element of M₁ outside M₀. -/
private theorem sec10_eq_sup_adjoin_of_relfinrank {H Ω : Type*} [Field H] [Field Ω] [Algebra H Ω]
    {M₀ M₁ : IntermediateField H Ω} (hle : M₀ ≤ M₁)
    (h2 : IntermediateField.relfinrank M₀ M₁ = 2) {r : Ω} (hr : r ∈ M₁) (hr0 : r ∉ M₀) :
    M₁ = M₀ ⊔ IntermediateField.adjoin H {r} := by
  have h1 : M₀ ≤ M₀ ⊔ IntermediateField.adjoin H {r} := le_sup_left
  have h3 : M₀ ⊔ IntermediateField.adjoin H {r} ≤ M₁ :=
    sup_le hle (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hr))
  have hmul := IntermediateField.relfinrank_mul_relfinrank h1 h3
  rw [h2] at hmul
  have hne : IntermediateField.relfinrank M₀ (M₀ ⊔ IntermediateField.adjoin H {r}) ≠ 1 :=
    fun h ↦ hr0 (IntermediateField.relfinrank_eq_one_iff.mp h
      ((le_sup_right : IntermediateField.adjoin H {r} ≤ M₀ ⊔ IntermediateField.adjoin H {r})
        (IntermediateField.subset_adjoin H {r} rfl)))
  have hone : IntermediateField.relfinrank (M₀ ⊔ IntermediateField.adjoin H {r}) M₁ = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (Dvd.intro _ hmul) with h | h
    · exact absurd h hne
    · rw [h] at hmul
      omega
  exact le_antisymm (IntermediateField.relfinrank_eq_one_iff.mp hone) h3

/-- A square root of a ∈ F negative at a real place outside S does not lie in M_S: the complex
conjugation at that place fixes M_S and negates the root. -/
private theorem sec10_sqrt_notMem_signedTower {F H Ω : Type*} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [Field Ω] [Algebra H Ω] [Algebra F Ω]
    [IsScalarTower F H Ω] [IsAlgClosure H Ω] [IsAlgClosure F Ω]
    {S : Set {τ : InfinitePlace F // τ.IsReal}} {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) {a : F} {r : Ω}
    (hr : r ^ 2 = algebraMap F Ω a) (hrab : r ∈ maxAbelian F Ω)
    (τ : {τ : InfinitePlace F // τ.IsReal}) (hτ : τ ∉ S)
    (hneg : InfinitePlace.embedding_of_isReal τ.property a < 0) : r ∉ signedTower ρ := by
  intro hmem
  obtain ⟨c, hc, -⟩ := existsUnique_isRealConjugation (Ω := Ω) τ
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hneg
    exact lt_irrefl _ hneg
  have hcC : c ∈ conjugationSubgroup Ω Sᶜ := Subgroup.subset_closure ⟨τ, hτ, hc⟩
  have hfix := (mem_conjugationSubgroup_compl_iff hρ c).mp hcC ⟨r, hrab⟩ hmem
  have hneg' := (hc.apply_sqrt_eq_neg_iff ha ⟨r, hrab⟩ hr).mpr hneg
  rw [hfix] at hneg'
  have h1 : r = -r := congrArg Subtype.val hneg'
  have hchar : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have h2 : (2 : Ω) * r = 0 := by linear_combination h1
  have hr0 : r = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hr0, zero_pow two_ne_zero] at hr
  exact ha ((map_eq_zero _).mp hr.symm)

/-- A square root of a ∈ F positive at every real place outside S lies in M_S: it is fixed by
C_T = Gal(F^ab/M_S), T = R_F ∖ S. -/
private theorem sec10_sqrt_mem_signedTower {F H Ω : Type*} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [Field Ω] [Algebra H Ω] [Algebra F Ω]
    [IsScalarTower F H Ω] [IsAlgClosure H Ω] [IsAlgClosure F Ω]
    {S : Set {τ : InfinitePlace F // τ.IsReal}} {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) {a : F} (ha : a ≠ 0) {r : Ω}
    (hr : r ^ 2 = algebraMap F Ω a) (hrab : r ∈ maxAbelian F Ω)
    (hpos : ∀ τ : {τ : InfinitePlace F // τ.IsReal}, τ ∉ S →
      0 < InfinitePlace.embedding_of_isReal τ.property a) : r ∈ signedTower ρ := by
  have hgal : IsGalois F (maxAbelian F Ω) := maxAbelian_isGalois
  let K : IntermediateField F (maxAbelian F Ω) :=
    ((signedTower ρ).restrictScalars F).comap (maxAbelian F Ω).val
  have hK : IntermediateField.fixedField K.fixingSubgroup = K :=
    InfiniteGalois.fixedField_fixingSubgroup K
  have hmem : (⟨r, hrab⟩ : maxAbelian F Ω) ∈ IntermediateField.fixedField K.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hσC : σ ∈ conjugationSubgroup Ω Sᶜ :=
      (mem_conjugationSubgroup_compl_iff hρ σ).mpr fun y hy ↦
        (IntermediateField.mem_fixingSubgroup_iff K σ).mp hσ y hy
    clear hσ
    rw [conjugationSubgroup_def] at hσC
    induction hσC using Subgroup.closure_induction with
    | mem c hc =>
      obtain ⟨τ, hτ, hc⟩ := hc
      exact (hc.apply_sqrt_eq_self_iff ha ⟨r, hrab⟩ hr).mpr (hpos τ hτ)
    | one => rfl
    | mul x y _ _ hx hy => rw [AlgEquiv.mul_apply, hy, hx]
    | inv x _ hx => exact (AlgEquiv.symm_apply_eq x).mpr hx.symm
  rw [hK] at hmem
  exact hmem

/-- With two real places, M_∅ ⊆ M_{τ} and [M_{τ} : M_∅] = 2, from Theorem 10.4. -/
private theorem sec10_relfinrank_singleton {F H Ω : Type*} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [Field Ω] [Algebra H Ω] [Algebra F Ω]
    [IsScalarTower F H Ω] [IsAlgClosure H Ω] [IsAlgClosure F Ω]
    (hnr : InfinitePlace.nrRealPlaces F = 2) {g : Ground F H}
    {ρ₀ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₀ : ∀ I, IsSignedRealization I ∅ g (ρ₀ I)) (τ : {τ : InfinitePlace F // τ.IsReal})
    {ρ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I ({τ} : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ : ∀ I, IsSignedRealization I {τ} g (ρ I)) :
    signedTower ρ₀ ≤ signedTower ρ ∧
      IntermediateField.relfinrank (signedTower ρ₀) (signedTower ρ) = 2 := by
  have hle : (signedTower ρ₀).restrictScalars F ≤ (signedTower ρ).restrictScalars F := by
    rw [signedTower_eq_iSup_splitting hρ₀, signedTower_eq_iSup_splitting hρ]
    exact iSup_le fun L ↦ le_iSup_of_le
      ⟨L.val, L.2.1, L.2.2.1, fun τ' _ ↦ L.2.2.2 τ' (Set.notMem_empty τ')⟩ le_rfl
  have h4 := relfinrank_signedTower_maxAbelian (Ω := Ω) hρ₀
  have h2 := relfinrank_signedTower_maxAbelian (Ω := Ω) hρ
  rw [Set.ncard_empty, hnr] at h4
  rw [Set.ncard_singleton, hnr] at h2
  have hmul := IntermediateField.relfinrank_mul_relfinrank hle (signedTower_le_maxAbelian hρ)
  rw [h4, h2] at hmul
  refine ⟨fun x hx ↦ hle hx, ?_⟩
  have hrfl : IntermediateField.relfinrank (signedTower ρ₀) (signedTower ρ) =
      IntermediateField.relfinrank ((signedTower ρ₀).restrictScalars F)
        ((signedTower ρ).restrictScalars F) := rfl
  rw [hrfl]
  norm_num at hmul
  omega

end Sec10SqrtHelpers

section RealQuadratic

/-- Paper: Complete Lemma III.3.1.3.1, p. 287. The standing data of Lemma 10.8: F = ℚ(√d) with d > 1 squarefree
(a quadratic number field containing a square root of d), with its two real places ordered by
τ_1(√d) > 0 > τ_2(√d). -/
structure RealQuadraticSituation (F : Type uF) [Field F] [NumberField F] where
  /-- The squarefree integer d > 1. -/
  d : ℤ
  one_lt_d : 1 < d
  squarefree_d : Squarefree d
  finrank_eq_two : Module.finrank ℚ F = 2
  /-- The element √d of F. -/
  sqrtd : F
  sqrtd_sq : sqrtd ^ 2 = d
  /-- The real place with τ_1(√d) > 0. -/
  τ₁ : {τ : InfinitePlace F // τ.IsReal}
  /-- The real place with τ_2(√d) < 0. -/
  τ₂ : {τ : InfinitePlace F // τ.IsReal}
  pos_τ₁ : 0 < InfinitePlace.embedding_of_isReal τ₁.property sqrtd
  neg_τ₂ : InfinitePlace.embedding_of_isReal τ₂.property sqrtd < 0

section Sec10RealQuadraticHelpers

/-- Restricting scalars commutes with adjoining a set to an intermediate field. -/
private theorem sec10_restrictScalars_sup_adjoin {F H Ω : Type*} [Field F] [Field H] [Field Ω]
    [Algebra F H] [Algebra H Ω] [Algebra F Ω] [IsScalarTower F H Ω] (M : IntermediateField H Ω)
    (s : Set Ω) :
    (M ⊔ IntermediateField.adjoin H s).restrictScalars F =
      M.restrictScalars F ⊔ IntermediateField.adjoin F s := by
  apply le_antisymm
  · let K : IntermediateField F Ω := M.restrictScalars F ⊔ IntermediateField.adjoin F s
    let K' : IntermediateField H Ω := K.toSubfield.toIntermediateField fun x ↦
      (le_sup_left : M.restrictScalars F ≤ K) (M.algebraMap_mem x)
    have h1 : M ≤ K' := fun x hx ↦ (le_sup_left : M.restrictScalars F ≤ K) hx
    have h2 : IntermediateField.adjoin H s ≤ K' :=
      IntermediateField.adjoin_le_iff.mpr fun x hx ↦
        (le_sup_right : IntermediateField.adjoin F s ≤ K) (IntermediateField.subset_adjoin F s hx)
    exact fun x hx ↦ (sup_le h1 h2) hx
  · refine sup_le (fun x hx ↦ (le_sup_left : M ≤ M ⊔ IntermediateField.adjoin H s) hx) ?_
    refine IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_
    exact (le_sup_right : IntermediateField.adjoin H s ≤ M ⊔ IntermediateField.adjoin H s)
      (IntermediateField.subset_adjoin H s hx)

/-- Adjoining i·q and q is the same as adjoining i and q, for q ≠ 0. -/
private theorem sec10_adjoin_mul_pair {H Ω : Type*} [Field H] [Field Ω] [Algebra H Ω] {i q : Ω}
    (hq : q ≠ 0) :
    IntermediateField.adjoin H {i * q, q} = IntermediateField.adjoin H {i, q} := by
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_
    rcases hx with h | h
    · rw [h]
      exact mul_mem (IntermediateField.subset_adjoin H _ (Set.mem_insert _ _))
        (IntermediateField.subset_adjoin H _ (Set.mem_insert_of_mem _ rfl))
    · rw [Set.mem_singleton_iff.mp h]
      exact IntermediateField.subset_adjoin H _ (Set.mem_insert_of_mem _ rfl)
  · refine IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_
    rcases hx with h | h
    · have hi : i * q / q ∈ IntermediateField.adjoin H {i * q, q} :=
        div_mem (IntermediateField.subset_adjoin H _ (Set.mem_insert _ _))
          (IntermediateField.subset_adjoin H _ (Set.mem_insert_of_mem _ rfl))
      rw [mul_div_cancel_right₀ i hq] at hi
      rw [h]
      exact hi
    · rw [Set.mem_singleton_iff.mp h]
      exact IntermediateField.subset_adjoin H _ (Set.mem_insert_of_mem _ rfl)

/-- The real embedding depends only on the place. -/
private theorem sec10_embedding_congr {F : Type*} [Field F] [NumberField F]
    {τ τ' : {τ : InfinitePlace F // τ.IsReal}} (h : τ = τ') (x : F) :
    InfinitePlace.embedding_of_isReal τ.property x =
      InfinitePlace.embedding_of_isReal τ'.property x := by
  subst h; rfl

/-- In the situation of Lemma 10.8 the real places of F are exactly τ_1 ≠ τ_2. -/
private theorem sec10_realPlaces {F : Type*} [Field F] [NumberField F]
    (Q : RealQuadraticSituation F) :
    Q.τ₁ ≠ Q.τ₂ ∧ (∀ τ : {τ : InfinitePlace F // τ.IsReal}, τ = Q.τ₁ ∨ τ = Q.τ₂) ∧
      InfinitePlace.nrRealPlaces F = 2 := by
  classical
  have hne : Q.τ₁ ≠ Q.τ₂ := by
    intro h
    have h1 := Q.pos_τ₁
    rw [sec10_embedding_congr h] at h1
    exact lt_asymm h1 Q.neg_τ₂
  have hle : InfinitePlace.nrRealPlaces F ≤ 2 := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank F
    rw [Q.finrank_eq_two] at this
    omega
  have hcard : Nat.card {τ : InfinitePlace F // τ.IsReal} = InfinitePlace.nrRealPlaces F :=
    Nat.card_eq_fintype_card
  have hfin : ∀ s : Finset {τ : InfinitePlace F // τ.IsReal},
      s.card ≤ InfinitePlace.nrRealPlaces F := fun s ↦ by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ s
  refine ⟨hne, fun τ ↦ ?_, le_antisymm hle ?_⟩
  · by_contra hτ
    rw [not_or] at hτ
    have h3 := hfin {τ, Q.τ₁, Q.τ₂}
    rw [Finset.card_eq_three.mpr ⟨τ, Q.τ₁, Q.τ₂, hτ.1, hτ.2, hne, rfl⟩] at h3
    omega
  · have h2 := hfin {Q.τ₁, Q.τ₂}
    rwa [Finset.card_pair hne] at h2

/-- Lemma 10.8, (10.3.1): F^ab = M_∅(√(−√d), √(√d)), from Theorem 10.4, (10.1.4)–(10.1.5). -/
private theorem sec10_maxAbelian_eq_sqrt {F H Ω : Type*} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [Field Ω] [Algebra H Ω] [Algebra F Ω]
    [IsScalarTower F H Ω] [IsAlgClosure H Ω] [IsAlgClosure F Ω]
    (Q : RealQuadraticSituation F) {g : Ground F H}
    {ρ₀ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₀ : ∀ I, IsSignedRealization I ∅ g (ρ₀ I))
    (r₁ r₂ : Ω) (hr₁ : r₁ ^ 2 = -algebraMap F Ω Q.sqrtd) (hr₂ : r₂ ^ 2 = algebraMap F Ω Q.sqrtd) :
    maxAbelian F Ω =
      (signedTower ρ₀ ⊔ IntermediateField.adjoin H {r₁, r₂}).restrictScalars F := by
  classical
  obtain ⟨hne, hall, -⟩ := sec10_realPlaces Q
  let a : ((∅ : Set {τ : InfinitePlace F // τ.IsReal})ᶜ : Set {τ : InfinitePlace F // τ.IsReal}) →
      F := fun τ ↦ if τ.val = Q.τ₁ then -Q.sqrtd else Q.sqrtd
  let r : ((∅ : Set {τ : InfinitePlace F // τ.IsReal})ᶜ : Set {τ : InfinitePlace F // τ.IsReal}) →
      Ω := fun τ ↦ if τ.val = Q.τ₁ then r₁ else r₂
  have ha : ∀ τ, InfinitePlace.embedding_of_isReal τ.val.property (a τ) < 0 ∧
      ∀ τ' : {τ : InfinitePlace F // τ.IsReal}, τ' ≠ τ.val →
        0 < InfinitePlace.embedding_of_isReal τ'.property (a τ) := by
    intro τ
    by_cases hτ : τ.val = Q.τ₁
    · have ea : a τ = -Q.sqrtd := ite_eq_left hτ
      refine ⟨?_, fun τ' hτ' ↦ ?_⟩
      · rw [ea, sec10_embedding_congr hτ, map_neg]
        exact neg_neg_of_pos Q.pos_τ₁
      · have h2 : τ' = Q.τ₂ := (hall τ').resolve_left (hτ ▸ hτ')
        rw [ea, sec10_embedding_congr h2, map_neg]
        exact neg_pos.mpr Q.neg_τ₂
    · have ea : a τ = Q.sqrtd := ite_eq_right hτ
      have hτ2 : τ.val = Q.τ₂ := (hall τ.val).resolve_left hτ
      refine ⟨?_, fun τ' hτ' ↦ ?_⟩
      · rw [ea, sec10_embedding_congr hτ2]
        exact Q.neg_τ₂
      · have h1 : τ' = Q.τ₁ := (hall τ').resolve_right (hτ2 ▸ hτ')
        rw [ea, sec10_embedding_congr h1]
        exact Q.pos_τ₁
  have hr : ∀ τ, r τ ^ 2 = algebraMap F Ω (a τ) := by
    intro τ
    by_cases hτ : τ.val = Q.τ₁
    · rw [show r τ = r₁ from ite_eq_left hτ, show a τ = -Q.sqrtd from ite_eq_left hτ, map_neg, hr₁]
    · rw [show r τ = r₂ from ite_eq_right hτ, show a τ = Q.sqrtd from ite_eq_right hτ, hr₂]
  have hrange : Set.range r = {r₁, r₂} := by
    ext x
    constructor
    · rintro ⟨τ, rfl⟩
      by_cases hτ : τ.val = Q.τ₁
      · exact Or.inl (ite_eq_left hτ)
      · exact Or.inr (ite_eq_right hτ)
    · rintro (h | h)
      · exact ⟨⟨Q.τ₁, Set.notMem_empty _⟩, (ite_eq_left rfl).trans h.symm⟩
      · exact ⟨⟨Q.τ₂, Set.notMem_empty _⟩,
          (ite_eq_right hne.symm).trans (Set.mem_singleton_iff.mp h).symm⟩
  rw [sec10_restrictScalars_sup_adjoin, ← hrange]
  exact maxAbelian_eq_sup_adjoin_sqrt hρ₀ a ha r hr

end Sec10RealQuadraticHelpers

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {Ω : Type uΩ} [Field Ω] [Algebra H Ω] [Algebra F Ω] [IsScalarTower F H Ω]
  [IsAlgClosure H Ω] [IsAlgClosure F Ω]

/-- Paper: Complete Lemma III.3.1.3.1, (III.3.1.3.1), p. 287. ⋃_I F_{I,{τ_1}} = M_∅(√(−√d)). -/
theorem RealQuadraticSituation.iSup_tau₁_eq (Q : RealQuadraticSituation F) {g : Ground F H}
    {ρ₀ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₀ : ∀ I, IsSignedRealization I ∅ g (ρ₀ I))
    {ρ₁ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I ({Q.τ₁} : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₁ : ∀ I, IsSignedRealization I {Q.τ₁} g (ρ₁ I))
    (r : Ω) (hr : r ^ 2 = -algebraMap F Ω Q.sqrtd) :
    ⨆ I, realizationField (ρ₁ I) = signedTower ρ₀ ⊔ IntermediateField.adjoin H {r} := by
  obtain ⟨hne, hall, hnr⟩ := sec10_realPlaces Q
  have hclosed : IsAlgClosed Ω := IsAlgClosure.isAlgClosed H
  obtain ⟨r', hr'⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω Q.sqrtd) (by decide : 0 < 2)
  have hrab : r ∈ maxAbelian F Ω := by
    rw [sec10_maxAbelian_eq_sqrt Q hρ₀ r r' hr hr']
    exact (le_sup_right : IntermediateField.adjoin H {r, r'} ≤
      signedTower ρ₀ ⊔ IntermediateField.adjoin H {r, r'})
        (IntermediateField.subset_adjoin H _ (Set.mem_insert _ _))
  have hr2 : r ^ 2 = algebraMap F Ω (-Q.sqrtd) := by rw [map_neg, hr]
  have hd0 : Q.sqrtd ≠ 0 := fun h ↦ by
    have h1 := Q.pos_τ₁
    rw [h, map_zero] at h1
    exact lt_irrefl _ h1
  obtain ⟨hle, hdeg⟩ := sec10_relfinrank_singleton hnr hρ₀ Q.τ₁ hρ₁
  rw [← signedTower_eq_iSup hρ₁]
  refine sec10_eq_sup_adjoin_of_relfinrank hle hdeg
    (sec10_sqrt_mem_signedTower hρ₁ (neg_ne_zero.mpr hd0) hr2 hrab fun τ hτ ↦ ?_)
    (sec10_sqrt_notMem_signedTower hρ₀ hr2 hrab Q.τ₁ (Set.notMem_empty _) ?_)
  · have h2 : τ = Q.τ₂ := (hall τ).resolve_left hτ
    rw [sec10_embedding_congr h2, map_neg]
    exact neg_pos.mpr Q.neg_τ₂
  · rw [map_neg]
    exact neg_neg_of_pos Q.pos_τ₁

/-- Paper: Complete Lemma III.3.1.3.1, (III.3.1.3.1), p. 287. ⋃_I F_{I,{τ_2}} = M_∅(√(√d)). -/
theorem RealQuadraticSituation.iSup_tau₂_eq (Q : RealQuadraticSituation F) {g : Ground F H}
    {ρ₀ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₀ : ∀ I, IsSignedRealization I ∅ g (ρ₀ I))
    {ρ₂ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I ({Q.τ₂} : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₂ : ∀ I, IsSignedRealization I {Q.τ₂} g (ρ₂ I))
    (r : Ω) (hr : r ^ 2 = algebraMap F Ω Q.sqrtd) :
    ⨆ I, realizationField (ρ₂ I) = signedTower ρ₀ ⊔ IntermediateField.adjoin H {r} := by
  obtain ⟨hne, hall, hnr⟩ := sec10_realPlaces Q
  have hclosed : IsAlgClosed Ω := IsAlgClosure.isAlgClosed H
  obtain ⟨r', hr'⟩ := IsAlgClosed.exists_pow_nat_eq (-algebraMap F Ω Q.sqrtd)
    (by decide : 0 < 2)
  have hrab : r ∈ maxAbelian F Ω := by
    rw [sec10_maxAbelian_eq_sqrt Q hρ₀ r' r hr' hr]
    exact (le_sup_right : IntermediateField.adjoin H {r', r} ≤
      signedTower ρ₀ ⊔ IntermediateField.adjoin H {r', r})
        (IntermediateField.subset_adjoin H _ (Set.mem_insert_of_mem _ rfl))
  have hd0 : Q.sqrtd ≠ 0 := fun h ↦ by
    have h1 := Q.pos_τ₁
    rw [h, map_zero] at h1
    exact lt_irrefl _ h1
  obtain ⟨hle, hdeg⟩ := sec10_relfinrank_singleton hnr hρ₀ Q.τ₂ hρ₂
  rw [← signedTower_eq_iSup hρ₂]
  refine sec10_eq_sup_adjoin_of_relfinrank hle hdeg
    (sec10_sqrt_mem_signedTower hρ₂ hd0 hr hrab fun τ hτ ↦ ?_)
    (sec10_sqrt_notMem_signedTower hρ₀ hr hrab Q.τ₂ (Set.notMem_empty _) Q.neg_τ₂)
  have h1 : τ = Q.τ₁ := (hall τ).resolve_right hτ
  rw [sec10_embedding_congr h1]
  exact Q.pos_τ₁

/-- Paper: Complete Lemma III.3.1.3.1, (III.3.1.3.1), p. 287. F^ab = M_∅(√(−√d), √(√d)). -/
theorem RealQuadraticSituation.maxAbelian_eq_sqrt (Q : RealQuadraticSituation F)
    {g : Ground F H}
    {ρ₀ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₀ : ∀ I, IsSignedRealization I ∅ g (ρ₀ I))
    (r₁ r₂ : Ω) (hr₁ : r₁ ^ 2 = -algebraMap F Ω Q.sqrtd) (hr₂ : r₂ ^ 2 = algebraMap F Ω Q.sqrtd) :
    maxAbelian F Ω = (signedTower ρ₀ ⊔ IntermediateField.adjoin H {r₁, r₂}).restrictScalars F := by
  exact sec10_maxAbelian_eq_sqrt Q hρ₀ r₁ r₂ hr₁ hr₂

/-- Paper: Complete Lemma III.3.1.3.1, (III.3.1.3.1), p. 287. F^ab = M_∅(i, ⁴√d) for any i with i² = −1 and any
fourth root ⁴√d of d in Ω. -/
theorem RealQuadraticSituation.maxAbelian_eq_fourthRoot (Q : RealQuadraticSituation F)
    {g : Ground F H}
    {ρ₀ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₀ : ∀ I, IsSignedRealization I ∅ g (ρ₀ I))
    (i q : Ω) (hi : i ^ 2 = -1) (hq : q ^ 4 = (Q.d : Ω)) :
    maxAbelian F Ω = (signedTower ρ₀ ⊔ IntermediateField.adjoin H {i, q}).restrictScalars F := by
  have hchar : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have hd0 : (Q.d : Ω) ≠ 0 := Int.cast_ne_zero.mpr (by have := Q.one_lt_d; omega)
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hd0 (by rw [← hq, zero_pow (by decide : 4 ≠ 0)])
  have hs : algebraMap F Ω Q.sqrtd ^ 2 = (Q.d : Ω) := by
    rw [← map_pow, Q.sqrtd_sq, map_intCast]
  have hcases : q ^ 2 = algebraMap F Ω Q.sqrtd ∨ q ^ 2 = -algebraMap F Ω Q.sqrtd := by
    have h0 : (q ^ 2 - algebraMap F Ω Q.sqrtd) * (q ^ 2 + algebraMap F Ω Q.sqrtd) = 0 := by
      linear_combination hq - hs
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hcases with h | h
  · rw [← sec10_adjoin_mul_pair hq0]
    exact Q.maxAbelian_eq_sqrt hρ₀ (i * q) q (by rw [mul_pow, hi, h]; ring) h
  · rw [← sec10_adjoin_mul_pair hq0, Set.pair_comm]
    exact Q.maxAbelian_eq_sqrt hρ₀ q (i * q) h (by rw [mul_pow, hi, h]; ring)

/-- Paper: Complete Lemma III.3.1.3.1, proof, p. 287. ⋃_I F_{I,{τ_1}} has degree 2 over M_∅. -/
theorem RealQuadraticSituation.relfinrank_tau₁ (Q : RealQuadraticSituation F) {g : Ground F H}
    {ρ₀ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₀ : ∀ I, IsSignedRealization I ∅ g (ρ₀ I))
    {ρ₁ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I ({Q.τ₁} : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₁ : ∀ I, IsSignedRealization I {Q.τ₁} g (ρ₁ I)) :
    IntermediateField.relfinrank (signedTower ρ₀) (⨆ I, realizationField (ρ₁ I)) = 2 := by
  rw [← signedTower_eq_iSup hρ₁]
  exact (sec10_relfinrank_singleton (sec10_realPlaces Q).2.2 hρ₀ Q.τ₁ hρ₁).2

/-- Paper: Complete Lemma III.3.1.3.1, proof, p. 287. ⋃_I F_{I,{τ_2}} has degree 2 over M_∅. -/
theorem RealQuadraticSituation.relfinrank_tau₂ (Q : RealQuadraticSituation F) {g : Ground F H}
    {ρ₀ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₀ : ∀ I, IsSignedRealization I ∅ g (ρ₀ I))
    {ρ₂ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I ({Q.τ₂} : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₂ : ∀ I, IsSignedRealization I {Q.τ₂} g (ρ₂ I)) :
    IntermediateField.relfinrank (signedTower ρ₀) (⨆ I, realizationField (ρ₂ I)) = 2 := by
  rw [← signedTower_eq_iSup hρ₂]
  exact (sec10_relfinrank_singleton (sec10_realPlaces Q).2.2 hρ₀ Q.τ₂ hρ₂).2

/-- Paper: Complete Lemma III.3.1.3.1, proof, p. 287. F^ab has degree 4 over M_∅. -/
theorem RealQuadraticSituation.relfinrank_maxAbelian (Q : RealQuadraticSituation F)
    {g : Ground F H}
    {ρ₀ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (∅ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ₀ : ∀ I, IsSignedRealization I ∅ g (ρ₀ I)) :
    IntermediateField.relfinrank ((signedTower ρ₀).restrictScalars F) (maxAbelian F Ω) = 4 := by
  have h := relfinrank_signedTower_maxAbelian (Ω := Ω) hρ₀
  rw [Set.ncard_empty, (sec10_realPlaces Q).2.2] at h
  exact h

end RealQuadratic

section Witnesses

local notation "Qbar" => AlgebraicClosure ℚ
local notation "RealPlacesQ" => {τ : InfinitePlace ℚ // τ.IsReal}

/-- Paper: ADIII Definitions 10.1 and 10.5, Lemma 10.2 and Theorem 10.4, pp. 34–35, with the example
at level 5, p. 35. Joint non-vacuity and non-triviality of `signedTower` and `primaryTower` over
the rational ground, together with the data of `le_signedTower_iff` and
`maxAbelian_eq_sup_adjoin_sqrt`: there are families of realizations ρ_∅ (empty infinite part)
and ρ_∞ (the real place), the level I = (5), a primitive fifth root of unity ζ, x = √5 ∈ P_∅ ⊆ M_∅
(from F_{(5),∅} = ℚ(√5)), and i ∈ M_{R_ℚ} with i² = −1 but i ∉ M_∅ (the infinite part matters).
For T = {∞}, a_∞ = −1 satisfies the sign-basis condition of (10.1.4) with r_∞ = i, and
L = ℚ(x) is a nontrivial finite abelian extension in which the real place splits completely. -/
theorem rationalSignedTowerWitness :
    ∃ (g : Ground ℚ ℚ)
      (ρ₀ : ∀ I : (Ideal (𝓞 ℚ))⁰, Gal(Qbar/ℚ) →* SignedResidueClass I (∅ : Set RealPlacesQ))
      (ρ₁ : ∀ I : (Ideal (𝓞 ℚ))⁰, Gal(Qbar/ℚ) →* SignedResidueClass I (Set.univ : Set RealPlacesQ)),
      (∀ I, IsSignedRealization I ∅ g (ρ₀ I)) ∧ (∀ I, IsSignedRealization I Set.univ g (ρ₁ I)) ∧
      ∃ (I : (Ideal (𝓞 ℚ))⁰) (ζ x i : Qbar),
        I.val = Ideal.span {(5 : 𝓞 ℚ)} ∧ IsPrimitiveRoot ζ 5 ∧
        x ∈ primaryTower ρ₀ ∧ x ^ 2 = 5 ∧ i ∈ signedTower ρ₁ ∧
        i ^ 2 = -1 ∧ i ∉ signedTower ρ₀ ∧
        (∀ τ : RealPlacesQ, InfinitePlace.embedding_of_isReal τ.property (-1) < 0 ∧
          ∀ τ' : RealPlacesQ, τ' ≠ τ → 0 < InfinitePlace.embedding_of_isReal τ'.property (-1)) ∧
        let L := IntermediateField.adjoin ℚ {x}
        L ≠ ⊥ ∧ FiniteDimensional ℚ L ∧ IsAbelianGalois ℚ L ∧
          ∀ τ : RealPlacesQ, τ.val.IsUnramifiedIn L := by
  obtain ⟨g, -⟩ := rationalExample
  choose ρ₀ hρ₀ using fun I : (Ideal (𝓞 ℚ))⁰ ↦
    exists_isSignedRealization (Ω := Qbar) I (∅ : Set RealPlacesQ) g
  choose ρ₁ hρ₁ using fun I : (Ideal (𝓞 ℚ))⁰ ↦
    exists_isSignedRealization (Ω := Qbar) I (Set.univ : Set RealPlacesQ) g
  have h5ne : (5 : 𝓞 ℚ) ≠ 0 := OfNat.ofNat_ne_zero 5
  have h5prime : Prime (5 : 𝓞 ℚ) := by
    rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_ofNat]
    exact Int.prime_iff_natAbs_prime.mpr Nat.prime_five
  let p : HeightOneSpectrum (𝓞 ℚ) :=
    { asIdeal := Ideal.span {(5 : 𝓞 ℚ)}
      isPrime := (Ideal.span_singleton_prime h5ne).mpr h5prime
      ne_bot := fun h ↦ h5ne (Ideal.span_singleton_eq_bot.mp h) }
  have hJ : (primeIdeal p ^ ((1 : ℕ+) : ℕ) : (Ideal (𝓞 ℚ))⁰).val = Ideal.span {(5 : 𝓞 ℚ)} :=
    pow_one _
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 5
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (5 : Qbar) (by decide : 0 < 2)
  obtain ⟨i, him, hi⟩ := rationalMaxAbelianWitness.1
  have hi' : i ^ 2 = algebraMap ℚ Qbar (-1) := by rw [hi, map_neg, map_one]
  have hlevel := (rationalLevelFiveExample g _ hJ (hρ₀ _) (hρ₁ _)).2 x hx
  have hxlevel : x ∈ realizationField (ρ₀ (primeIdeal p ^ ((1 : ℕ+) : ℕ))) := by
    rw [hlevel]
    exact IntermediateField.subset_adjoin ℚ _ rfl
  have hxP : x ∈ primaryTower ρ₀ :=
    (le_iSup₂ (f := fun (q : HeightOneSpectrum (𝓞 ℚ)) (m : ℕ+) ↦
      realizationField (ρ₀ (primeIdeal q ^ (m : ℕ)))) p 1) hxlevel
  have hiS : i ∈ (signedTower ρ₁).restrictScalars ℚ := by
    rw [signedTower_univ_eq_maxAbelian hρ₁]
    exact him
  let τ₀ : RealPlacesQ := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  have hneg : ∀ τ : RealPlacesQ, InfinitePlace.embedding_of_isReal τ.property (-1) < 0 :=
    fun τ ↦ by rw [map_neg, map_one]; norm_num
  refine ⟨g, ρ₀, ρ₁, hρ₀, hρ₁, primeIdeal p ^ ((1 : ℕ+) : ℕ), ζ, x, i, hJ, hζ, hxP, hx, hiS, hi,
    sec10_sqrt_notMem_signedTower hρ₀ hi' him τ₀ (Set.notMem_empty _) (hneg τ₀),
    fun τ ↦ ⟨hneg τ, fun τ' h ↦ absurd (Subsingleton.elim τ' τ) h⟩, ?_⟩
  intro L
  have hres : (realizationField (ρ₀ (primeIdeal p ^ ((1 : ℕ+) : ℕ)))).restrictScalars ℚ = L :=
    hlevel ▸ rfl
  obtain ⟨hfd, hab, -⟩ := (hρ₀ (primeIdeal p ^ ((1 : ℕ+) : ℕ))).isSignedRayField
  rw [hres] at hfd hab
  have hLle : L ≤ (signedTower ρ₀).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (primaryTower_le_signedTower hρ₀ hxP))
  refine ⟨fun hbot ↦ ?_, hfd, hab, fun τ ↦
    (le_signedTower_iff hρ₀ L).mp hLle τ (Set.notMem_empty τ)⟩
  have hxbot : x ∈ (⊥ : IntermediateField ℚ Qbar) := hbot ▸ IntermediateField.subset_adjoin ℚ _ rfl
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hxbot
  have hq2 : q ^ 2 = 5 := by
    apply (algebraMap ℚ Qbar).injective
    rw [map_pow, hq, hx, map_ofNat]
  refine (Nat.Prime.irrational_sqrt Nat.prime_five) ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, hq2]
  norm_num

/-- Paper: Complete Lemma III.3.1.2.2, p. 286. Joint non-vacuity and non-triviality of `signIdele` and
`IsTowerArtinLift`: over ℚ, for two primes not containing 2 with δ = −1 exactly at (5) (so the
primes are 5 and 13 and the signs are (−1, +1)), the sign idèle is nontrivial, and at the product
level I = (5)(13) = (65) it has an Artin lift that moves an element of F_{(65),∅} (its image
14 mod 65 is outside {1, 64}, so nontrivial in (ℤ/65)^×/{±1}), as tested by (10.2.2). -/
theorem rationalSignIdeleWitness :
    ∃ (g : Ground ℚ ℚ)
      (ρ : ∀ I : (Ideal (𝓞 ℚ))⁰, Gal(Qbar/ℚ) →* SignedResidueClass I (∅ : Set RealPlacesQ))
      (P : Finset (HeightOneSpectrum (𝓞 ℚ))) (δ : P → ℤˣ),
      (∀ I, IsSignedRealization I ∅ g (ρ I)) ∧ P.card = 2 ∧
      (∀ p ∈ P, (2 : 𝓞 ℚ) ∉ p.asIdeal) ∧ signIdele P δ ≠ 1 ∧
      (∀ p : P, δ p = -1 ↔ p.val.asIdeal = Ideal.span {(5 : 𝓞 ℚ)}) ∧
      ∃ (I : (Ideal (𝓞 ℚ))⁰) (σ : Qbar ≃ₐ[ℚ] Qbar),
        I.val = ∏ p ∈ P, p.asIdeal ∧ I.val = Ideal.span {(65 : 𝓞 ℚ)} ∧
        IsTowerArtinLift ρ (signIdele P δ) σ ∧
        ∃ y ∈ realizationField (ρ I), σ y ≠ y := by
  sorry

/-- Paper: Complete Lemma III.3.1.2.2, proof, p. 286. Non-triviality of `unsignedUnitResidueImage`: over ℚ at I = (5),
E_I = {±1} has two elements. -/
theorem rationalUnsignedUnitResidueImageWitness :
    ∃ I : (Ideal (𝓞 ℚ))⁰, I.val = Ideal.span {(5 : 𝓞 ℚ)} ∧ Nat.card (unsignedUnitResidueImage I) = 2 := by
  have h5 : Ideal.span {(5 : 𝓞 ℚ)} ∈ (Ideal (𝓞 ℚ))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact OfNat.ofNat_ne_zero 5)
  refine ⟨⟨_, h5⟩, rfl, ?_⟩
  have hunits : ∀ e : (𝓞 ℚ)ˣ, e = 1 ∨ e = -1 := by
    intro e
    have hinj := (Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv).injective
    rcases Int.units_eq_one_or (Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv e) with h | h
    · exact Or.inl (hinj (h.trans (map_one _).symm))
    · refine Or.inr (hinj (h.trans ?_))
      exact Units.ext (by simp)
  rw [Nat.card_eq_two_iff]
  refine ⟨1, ⟨Units.map (Ideal.Quotient.mk (Ideal.span {(5 : 𝓞 ℚ)})).toMonoidHom (-1),
    ⟨-1, rfl⟩⟩, fun h ↦ ?_, ?_⟩
  · have h' : (1 : 𝓞 ℚ ⧸ Ideal.span {(5 : 𝓞 ℚ)}) =
        Ideal.Quotient.mk (Ideal.span {(5 : 𝓞 ℚ)}) (-1) :=
      congrArg (fun x : unsignedUnitResidueImage ⟨_, h5⟩ ↦
        ((x : (𝓞 ℚ ⧸ Ideal.span {(5 : 𝓞 ℚ)})ˣ) : 𝓞 ℚ ⧸ Ideal.span {(5 : 𝓞 ℚ)})) h
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {(5 : 𝓞 ℚ)})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton] at h'
    obtain ⟨c, hc⟩ := h'
    have hc' := congrArg Rat.ringOfIntegersEquiv hc
    simp only [map_sub, map_neg, map_one, map_mul, map_ofNat] at hc'
    omega
  · ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨x, e, rfl⟩ := x
    rcases hunits e with rfl | rfl
    · exact Or.inl (Subtype.ext (map_one _))
    · exact Or.inr rfl

/-- Paper: Complete Lemma III.3.1.3.1, p. 287. Non-vacuity of `RealQuadraticSituation`: some number field
(e.g. ℚ(√2)) carries the data of Lemma 10.8. -/
theorem realQuadraticSituation_witness :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), Nonempty (RealQuadraticSituation F) := by
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) := by
    refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
    refine irrational_sqrt_two ⟨|b|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, hb]
    norm_num
  have hfact : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ))) := ⟨hirr⟩
  have hroot : ∀ x : ℝ, x ^ 2 = 2 →
      Polynomial.eval₂ (algebraMap ℚ ℝ) x (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0 := by
    intro x hx
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hx]
    simp
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  let ψ₁ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) →+* ℝ :=
    AdjoinRoot.lift (algebraMap ℚ ℝ) (√2) (hroot _ hsq)
  let ψ₂ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) →+* ℝ :=
    AdjoinRoot.lift (algebraMap ℚ ℝ) (-√2) (hroot _ (by rw [neg_sq, hsq]))
  have hfin : FiniteDimensional ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ))) :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hnf : NumberField (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ))) :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
      to_finiteDimensional := hfin }
  have hreal : ∀ ψ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) →+* ℝ,
      ComplexEmbedding.IsReal (Complex.ofRealHom.comp ψ) := fun ψ ↦
    ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x ↦ Complex.conj_ofReal _)
  have hemb : ∀ (ψ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) →+* ℝ)
      (h : (InfinitePlace.mk (Complex.ofRealHom.comp ψ)).IsReal)
      (x : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ))),
      InfinitePlace.embedding_of_isReal h x = ψ x := by
    intro ψ h x
    apply Complex.ofReal_injective
    rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal (hreal ψ)]
    rfl
  refine ⟨AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)), inferInstance, hnf, ⟨?_⟩⟩
  exact
    { d := 2
      one_lt_d := by norm_num
      squarefree_d := Int.prime_two.squarefree
      finrank_eq_two := by
        rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
        exact Polynomial.natDegree_X_pow_sub_C _
      sqrtd := AdjoinRoot.root _
      sqrtd_sq := by
        have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ))
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
          sub_eq_zero] at h
        rw [h]
        simp
      τ₁ := ⟨InfinitePlace.mk (Complex.ofRealHom.comp ψ₁), ⟨_, hreal ψ₁, rfl⟩⟩
      τ₂ := ⟨InfinitePlace.mk (Complex.ofRealHom.comp ψ₂), ⟨_, hreal ψ₂, rfl⟩⟩
      pos_τ₁ := by
        rw [hemb ψ₁, AdjoinRoot.lift_root]
        exact hpos
      neg_τ₂ := by
        rw [hemb ψ₂, AdjoinRoot.lift_root]
        exact neg_neg_of_pos hpos }

/-- Paper: Complete Lemma III.3.1.3.1, p. 287. Joint data for the three towers and the required roots. -/
theorem realQuadraticTower_witness :
    ∃ (F H Ω : Type) (_ : Field F) (_ : NumberField F) (_ : Field H)
      (_ : NumberField H) (_ : Field Ω) (_ : Algebra F H) (_ : Algebra H Ω)
      (_ : Algebra F Ω) (_ : IsScalarTower F H Ω) (_ : IsAlgClosure H Ω)
      (_ : IsAlgClosure F Ω) (Q : RealQuadraticSituation F) (g : Ground F H)
      (ρ : ∀ (S : Set {τ : InfinitePlace F // τ.IsReal}) (I : (Ideal (𝓞 F))⁰),
        Gal(Ω/H) →* SignedResidueClass I S) (r₁ r₂ i : Ω),
      (∀ S I, IsSignedRealization I S g (ρ S I)) ∧
      r₁ ^ 2 = -algebraMap F Ω Q.sqrtd ∧ r₂ ^ 2 = algebraMap F Ω Q.sqrtd ∧
      i ^ 2 = -1 ∧ r₂ ^ 4 = (Q.d : Ω) := by
  obtain ⟨F, f, nf, ⟨Q⟩⟩ := realQuadraticSituation_witness
  obtain ⟨H, h, nh, alg, g, _⟩ := exists_ground_coherent F
  let Ω := AlgebraicClosure H
  let _ : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F H Ω
  choose ρ hρ using fun S I ↦ exists_isSignedRealization (Ω := Ω) I S g
  obtain ⟨r₁, h₁⟩ := IsAlgClosed.exists_pow_nat_eq (-algebraMap F Ω Q.sqrtd) (by decide : 0 < 2)
  obtain ⟨r₂, h₂⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω Q.sqrtd) (by decide : 0 < 2)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (by decide : 0 < 2)
  refine ⟨F, H, Ω, f, nf, h, nh, inferInstance, alg, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Q, g, ρ, r₁, r₂, i, hρ, h₁, h₂, hi, ?_⟩
  rw [show 4 = 2 * 2 from rfl, pow_mul, h₂, ← map_pow, Q.sqrtd_sq, map_intCast]

end Witnesses

end Masullo.ADIII
