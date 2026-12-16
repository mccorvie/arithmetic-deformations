module

public import Masullo.AppendixB.RayClassAlgebras
public import Mathlib.RingTheory.Ideal.Cotangent
import Masullo.PartIII.Chapter2.GaloisRealization.GlobalCharacter
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction

/-! Complete, Appendix B, §B.1.2, pp. 601–602, and §B.3.1, p. 605.
Base change of periodic rings, transitions of ray class algebras, and the augmentations
and conormal fibres of the ray class system. -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open Masullo.ADIII
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

section FlatSections

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

/-- The sections of a qcqs scheme over an affine base commute with flat base change. -/
private theorem flatBaseChange_sections_iso [Module.Flat A K] {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] (p : X ⟶ Spec (CommRingCat.of A)) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap A K))
    let : Algebra A Γ(X, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop).hom.toAlgebra
    let : Algebra K Γ(pullback p f, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (pullback.snd p f).appTop).hom.toAlgebra
    Nonempty ((K ⊗[A] Γ(X, ⊤)) ≃ₐ[K] Γ(pullback p f, ⊤)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let g := pullback.fst p f
  let q := pullback.snd p f
  have : Flat f := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have htop {Y Z : Scheme.{u}} (k : Y ⟶ Z) : k.appLE ⊤ ⊤ le_top = k.appTop := k.appLE_eq_app
  have hpb : IsPullback g q p f := IsPullback.of_hasPullback p f
  have hpush : IsPushout p.appTop f.appTop g.appTop q.appTop := by
    have h := (isIso_pushoutSection_iff ..).mp
      (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right hpb
        (US := ⊤) (UT := ⊤) (UX := ⊤) le_top le_top (UY := ⊤)
        (by simp only [Scheme.Hom.preimage_top, inf_top_eq])
        (isAffineOpen_top _) (isAffineOpen_top _) isCompact_univ isQuasiSeparated_univ)
    simpa only [htop] using h
  let B := Γ(X, ⊤)
  let C := Γ(pullback p f, ⊤)
  let : Algebra A B := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop).hom.toAlgebra
  let : Algebra K C := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop).hom.toAlgebra
  let : Algebra B C := g.appTop.hom.toAlgebra
  let : Algebra A C := ((algebraMap K C).comp (algebraMap A K)).toAlgebra
  have h' : IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (algebraMap A K))
      (CommRingCat.ofHom (algebraMap B C)) (CommRingCat.ofHom (algebraMap K C)) :=
    hpush.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _)
      ((Category.comp_id p.appTop).trans (Iso.hom_inv_id_assoc _ p.appTop).symm)
      (Scheme.ΓSpecIso_naturality _)
      ((Category.comp_id g.appTop).trans (Category.id_comp g.appTop).symm)
      ((Category.comp_id q.appTop).trans (Iso.hom_inv_id_assoc _ q.appTop).symm)
  have : IsScalarTower A K C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun r ↦ congr($(h'.w.symm) r)
  have : Algebra.IsPushout A K B C := CommRingCat.isPushout_iff_isPushout.mp h'.flip
  exact ⟨Algebra.IsPushout.equiv A K B C⟩

end FlatSections

section PeriodicRingBaseChange

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.2.2, (B.2.2.2), p. 604. For a flat separated finite-type full `Λ_A`-scheme
`𝒳`, base change to `F` identifies `F ⊗_A B_𝔣` with `Γ(𝒳(𝔣)_F, 𝒪)`. -/
theorem periodicRing_baseChange_iso (𝒳 : FullLambdaScheme F)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Nonempty ((F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda I S) ≃ₐ[F]
      GenericPeriodicRing F 𝒳.lambda I S) := by
  let X := periodicLocus F 𝒳.lambda I S
  let p : X ⟶ Spec (CommRingCat.of (𝓞 F)) := X ↘ specA F
  have : Module.Flat (𝓞 F) F := IsLocalization.flat F (𝓞 F)⁰
  have : IsClosedImmersion (periodicLocusι F 𝒳.lambda I S) :=
    inferInstanceAs (IsClosedImmersion (periodicIdealSheaf F 𝒳.lambda I S).subschemeι)
  have : QuasiCompact (𝒳.scheme ↘ specA F) := 𝒳.quasiCompact
  have : IsSeparated (𝒳.scheme ↘ specA F) := 𝒳.separated
  have : QuasiCompact p :=
    inferInstanceAs (QuasiCompact (periodicLocusι F 𝒳.lambda I S ≫ (𝒳.scheme ↘ specA F)))
  have : IsSeparated p :=
    inferInstanceAs (IsSeparated (periodicLocusι F 𝒳.lambda I S ≫ (𝒳.scheme ↘ specA F)))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  exact flatBaseChange_sections_iso (K := F) p

/-- Paper: Complete B.1.2, (Q3), p. 601. Base change of an `A`-algebra homomorphism
`B →ₐ[A] B'` to an `F`-algebra homomorphism `F ⊗_A B →ₐ[F] F ⊗_A B'`. -/
@[expose] def baseChangeAlgHom {B B' : Type u} [CommRing B] [CommRing B']
    [Algebra (𝓞 F) B] [Algebra (𝓞 F) B'] (φ : B →ₐ[𝓞 F] B') :
    (F ⊗[𝓞 F] B) →ₐ[F] (F ⊗[𝓞 F] B') where
  toRingHom := (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) F) φ).toRingHom
  commutes' c := by
    change Algebra.TensorProduct.map (AlgHom.id (𝓞 F) F) φ (c ⊗ₜ[𝓞 F] (1 : B)) =
      c ⊗ₜ[𝓞 F] (1 : B')
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- Paper: Complete B.1.2, (Q3), p. 601. The commuting `F`-algebra endomorphisms `id ⊗ ψ_𝔞` on
`F ⊗_A B_𝔣`. -/
@[expose] def periodicRingBaseChangePsi {X : Scheme.{u}} [X.Over (specA F)]
    [IsSeparated (X ↘ specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    (Ideal (𝓞 F))⁰ →*
      ((F ⊗[𝓞 F] PeriodicRing F L I S) →ₐ[F] (F ⊗[𝓞 F] PeriodicRing F L I S)) where
  toFun a := baseChangeAlgHom F (periodicRingPsi F L I S a)
  map_one' := by
    ext x
    change Algebra.TensorProduct.map (AlgHom.id (𝓞 F) F) (periodicRingPsi F L I S 1)
      ((1 : F) ⊗ₜ[𝓞 F] x) = (1 : F) ⊗ₜ[𝓞 F] x
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, AlgHom.one_apply]
  map_mul' a b := by
    ext x
    change Algebra.TensorProduct.map (AlgHom.id (𝓞 F) F) (periodicRingPsi F L I S (a * b))
        ((1 : F) ⊗ₜ[𝓞 F] x) =
      Algebra.TensorProduct.map (AlgHom.id (𝓞 F) F) (periodicRingPsi F L I S a)
        (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) F) (periodicRingPsi F L I S b)
          ((1 : F) ⊗ₜ[𝓞 F] x))
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply,
      map_mul, AlgHom.mul_apply]

/-- Paper: Complete B.1.2, (B.1.2.4), p. 601. For `I ∣ I'`, the transition homomorphism
`F ⊗_A B_{𝔯I'} →ₐ[F] F ⊗_A B_{𝔯I}` on generic fibres. -/
@[expose] def periodicRingBaseChangeTransition {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X) (I I' : (Ideal (𝓞 F))⁰) (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    (F ⊗[𝓞 F] PeriodicRing F L I' S) →ₐ[F] (F ⊗[𝓞 F] PeriodicRing F L I S) :=
  baseChangeAlgHom F (periodicRingTransition F L I I' h S)

end PeriodicRingBaseChange

section RayClassTransitions

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.1.2, (Q6)–(Q7), p. 601, and B.3.1, p. 605. For `I ∣ I'` with cofactor
`𝔟 = I'/I`, multiplication by `𝔟` preserves the Deligne–Ribet relation: `c₁ ~_{I, S} c₂` implies
`𝔟 c₁ ~_{I', S} 𝔟 c₂`. -/
theorem deligneRibetRel_mul_cofactor {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) {c₁ c₂ : (Ideal (𝓞 F))⁰}
    (hc : DeligneRibetRel I S c₁ c₂) :
    DeligneRibetRel I' S (idealDiv I' I h * c₁) (idealDiv I' I h * c₂) := by
  obtain ⟨D, J, d₁, d₂, hD₁, hD₂, hI, hc₁, hc₂, hprincipal⟩ := hc
  let b := idealDiv I' I h
  have hb : b * I = I' := (mul_comm b I).trans (mul_idealDiv I' I h)
  have hb' : b.val * I.val = I'.val := congrArg Subtype.val hb
  refine ⟨b * D, J, d₁, d₂, ?_, ?_, ?_, ?_, ?_, hprincipal⟩
  · rw [Submonoid.coe_mul, hD₁, Ideal.mul_sup, hb', Submonoid.coe_mul]
  · rw [Submonoid.coe_mul, hD₂, Ideal.mul_sup, hb', Submonoid.coe_mul]
  · rw [mul_assoc, ← hI, hb]
  · rw [hc₁, mul_assoc]
  · rw [hc₂, mul_assoc]

/-- Paper: Complete B.1.2, (Q6)–(Q7), p. 601, and B.3.1, p. 605. On geometric points, the map
`DR(𝔯I) → DR(𝔯I')` sending `[c] ↦ [𝔟 c]` (for `I' = 𝔟 I`). -/
@[expose] def deligneRibetMulMap {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (x : DeligneRibet I S) :
    DeligneRibet I' S :=
  DeligneRibet.mk I' S (idealDiv I' I h * (DeligneRibet.mk_surjective I S x).choose)

/-- Paper: Complete B.1.2, (Q6)–(Q7), p. 601, and B.3.1, p. 605. Characterizing lemma:
`deligneRibetMulMap` sends `[c]` to `[(I'/I) c]`. -/
theorem deligneRibetMulMap_mk {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (c : (Ideal (𝓞 F))⁰) :
    deligneRibetMulMap F h S (DeligneRibet.mk I S c) =
      DeligneRibet.mk I' S (idealDiv I' I h * c) := by
  let hc := DeligneRibet.mk_surjective I S (DeligneRibet.mk I S c)
  exact (DeligneRibet.mk_eq_mk_iff I' S _ _).mpr
    (deligneRibetRel_mul_cofactor F h S ((DeligneRibet.mk_eq_mk_iff I S _ _).mp hc.choose_spec))

section CofactorMultiplication

/-- Multiplying by the cofactor commutes with multiplication by an ideal class. -/
private theorem deligneRibetMulMap_mul_mk {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (a : (Ideal (𝓞 F))⁰) (x : DeligneRibet I S) :
    deligneRibetMulMap F h S (DeligneRibet.mk I S a * x) =
      DeligneRibet.mk I' S a * deligneRibetMulMap F h S x := by
  obtain ⟨c, rfl⟩ := DeligneRibet.mk_surjective I S x
  rw [← map_mul, deligneRibetMulMap_mk, deligneRibetMulMap_mk, ← map_mul, mul_left_comm]

end CofactorMultiplication

section GaloisCompatibility

variable {K E : Type u} [Field K] [NumberField K] [Field E] [Algebra K E] [IsAlgClosure K E]

/-- An arithmetic Frobenius in the integral closure over the base is also a Frobenius
on the absolute ring of integers. -/
private theorem frobeniusOnIntegers {v : HeightOneSpectrum (𝓞 K)} {τ : Gal(E/K)}
    (hτ : IsFrobeniusAbove τ v) :
    ∃ Q : Ideal (𝓞 E), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      (RingOfIntegers.mapAlgEquiv τ).toAlgHom.IsArithFrobAt Q := by
  obtain ⟨P, hP, hPv, hτP⟩ := hτ
  let j : 𝓞 E →+* integralClosure (𝓞 K) E :=
    (algebraMap (𝓞 E) E).codRestrict (integralClosure (𝓞 K) E) fun x ↦
      x.isIntegral_coe.tower_top
  have hunder : (P.comap j).under (𝓞 K) = P.under (𝓞 K) := by
    ext a
    exact Iff.rfl
  refine ⟨P.comap j, hP.comap j, ⟨hPv.over.trans hunder.symm⟩, fun x ↦ ?_⟩
  rw [hunder, Ideal.mem_comap, map_sub, map_pow]
  exact hτP (j x)

/-- The actions at two levels can simultaneously be computed using an unramified
Frobenius in the compositum of the two ray fields. -/
private theorem galoisActions_eq_prime (I I' : (Ideal (𝓞 K))⁰)
    (h : I.val ∣ I'.val) (S : Set {τ : InfinitePlace K // τ.IsReal}) (σ : Gal(E/K)) :
    ∃ v : HeightOneSpectrum (𝓞 K),
      (deligneRibetGaloisHom K E I S σ : DeligneRibet I S) = DeligneRibet.mk I S (primeIdeal v) ∧
      (deligneRibetGaloisHom K E I' S σ : DeligneRibet I' S) =
        DeligneRibet.mk I' S (primeIdeal v) := by
  classical
  let L := rayClassField K E I S
  let L' := rayClassField K E I' S
  have : FiniteDimensional K L := (rayClassField_spec K E I S).1
  have : FiniteDimensional K L' := (rayClassField_spec K E I' S).1
  have : IsAbelianGalois K L := (rayClassField_spec K E I S).2.1
  have : IsAbelianGalois K L' := (rayClassField_spec K E I' S).2.1
  let M : IntermediateField K E := L ⊔ L'
  have : FiniteDimensional K M := inferInstanceAs (FiniteDimensional K (↥(L ⊔ L') : Type u))
  have : IsAbelianGalois K M := inferInstanceAs (IsAbelianGalois K (↥(L ⊔ L') : Type u))
  have : NumberField M := NumberField.of_module_finite K M
  let T := {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ I'.val}
  have hT : T.Finite := Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I')
  obtain ⟨v, hv, hvT⟩ := ((NumberField.Chebotarev.infinite_frobeniusPrimeSet K M
    (ConjClasses.mk (AlgEquiv.restrictNormalHom M σ))).sdiff hT).nonempty
  obtain ⟨τ, hτ⟩ := exists_isFrobeniusAbove (Ω := E) v
  obtain ⟨Q, hQ, hQv, hτQ⟩ := frobeniusOnIntegers hτ
  have hQ'M : (Q.under (𝓞 M)).LiesOver v.asIdeal :=
    ⟨hQv.over.trans (Ideal.under_under (A := 𝓞 K) (B := 𝓞 M) Q).symm⟩
  have hur : ∀ (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) P := fun P _ _ ↦
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv P
  have hτM : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom M τ) (Q.under (𝓞 M)) :=
    IsArithFrobAt.restrictNormal (M := M) hτQ
  have hmem := NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur _ hτM
  have hclass : ConjClasses.mk (AlgEquiv.restrictNormalHom M τ) =
      ConjClasses.mk (AlgEquiv.restrictNormalHom M σ) := by
    by_contra hne
    exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) hmem hv
  have heq : AlgEquiv.restrictNormalHom M τ = AlgEquiv.restrictNormalHom M σ := by
    obtain ⟨γ, hγ⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
    rw [← hγ, mul_comm' γ, mul_inv_cancel_right]
  have hker : σ⁻¹ * τ ∈ M.fixingSubgroup :=
    M.restrictNormalHom_ker ▸ (MonoidHom.eq_iff _).mp heq
  have action (J : (Ideal (𝓞 K))⁰) (hJ : rayClassField K E J S ≤ M)
      (hvJ : ¬ v.asIdeal ∣ J.val) :
      (deligneRibetGaloisHom K E J S σ : DeligneRibet J S) =
        DeligneRibet.mk J S (primeIdeal v) := by
    have hs := (existsUnique_deligneRibetGaloisHom K E J S).exists.choose_spec
    have hfix : σ⁻¹ * τ ∈ (rayClassField K E J S).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone hJ hker
    have he : deligneRibetGaloisHom K E J S τ = deligneRibetGaloisHom K E J S σ :=
      (MonoidHom.eq_iff _).mpr (hs.1.symm ▸ hfix)
    rw [← he]
    exact hs.2 v hvJ Q hQ hQv τ hτQ
  exact ⟨v, action I le_sup_left (fun hvI ↦ hvT (hvI.trans h)), action I' le_sup_right hvT⟩

end GaloisCompatibility

/-- Paper: Complete B.1.2, (Q6)–(Q7), p. 601. Pulling back along `deligneRibetMulMap` preserves
`G_F`-equivariance. -/
theorem genericRayClassTransition_mem (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (f : GenericRayClassAlgebra F Ω I' S) (σ : Gal(Ω/F)) (x : DeligneRibet I S) :
    f.toFun (deligneRibetMulMap F h S ((deligneRibetGaloisHom F Ω I S σ : DeligneRibet I S) * x)) =
      σ (f.toFun (deligneRibetMulMap F h S x)) := by
  obtain ⟨v, hv, hv'⟩ := galoisActions_eq_prime I I' h S σ
  have hm : deligneRibetMulMap F h S
      ((deligneRibetGaloisHom F Ω I S σ : DeligneRibet I S) * x) =
      (deligneRibetGaloisHom F Ω I' S σ : DeligneRibet I' S) * deligneRibetMulMap F h S x := by
    rw [hv, hv', deligneRibetMulMap_mul_mk]
  exact (congrArg f.toFun hm).trans (f.property σ _)

/-- Paper: Complete B.1.2, (Q6)–(Q7), p. 601. The transition map `E(𝔯I') →ₐ[F] E(𝔯I)` for
`I ∣ I'`, induced by `ψ_{I'/I}` (pullback along `[c] ↦ [(I'/I) c]`). -/
@[expose] def genericRayClassTransition (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    GenericRayClassAlgebra F Ω I' S →ₐ[F] GenericRayClassAlgebra F Ω I S where
  toFun f := (⟨fun x ↦ f.toFun (deligneRibetMulMap F h S x),
    genericRayClassTransition_mem F Ω h S f⟩ : genericRayClassSubalgebra F Ω I S)
  map_one' := Subtype.ext (funext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_zero' := Subtype.ext (funext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  commutes' _ := Subtype.ext (funext fun _ ↦ rfl)

section TransitionCommutes

/-- The transition on generic algebras intertwines the Frobenius lifts. -/
private theorem genericRayClassTransition_psi (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (a : (Ideal (𝓞 F))⁰)
    (x : GenericRayClassAlgebra F Ω I' S) :
    genericRayClassTransition F Ω h S (genericRayClassPsi F Ω I' S a x) =
      genericRayClassPsi F Ω I S a (genericRayClassTransition F Ω h S x) :=
  Subtype.ext (funext fun y ↦ congrArg x.toFun (deligneRibetMulMap_mul_mk F h S a y).symm)

/-- The image of an integral lambda subring under a map commuting with the lifts
inherits the lambda structure. The Frobenius congruence maps down along the
surjection onto the image. -/
private theorem isIntegralLambdaSubring_range {A B : Type u} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [Algebra (𝓞 F) A] [Algebra (𝓞 F) B]
    [IsScalarTower (𝓞 F) F A] [IsScalarTower (𝓞 F) F B]
    (ψA : (Ideal (𝓞 F))⁰ →* (A →ₐ[F] A)) (ψB : (Ideal (𝓞 F))⁰ →* (B →ₐ[F] B))
    (O : Subalgebra (𝓞 F) A) (hO : IsIntegralLambdaSubring F ψA O) (φ : A →ₐ[F] B)
    (hφ : ∀ a x, φ (ψA a x) = ψB a (φ x)) :
    IsIntegralLambdaSubring F ψB ((φ.restrictScalars (𝓞 F)).comp O.val).range := by
  obtain ⟨hint, L, hL⟩ := hO
  let f := (φ.restrictScalars (𝓞 F)).comp O.val
  let g := f.rangeRestrict
  have hg (a : (Ideal (𝓞 F))⁰) (x : O) :
      (g (L.psi a x) : B) = ψB a (g x : B) := (congrArg φ (hL a x)).trans (hφ a x)
  let ψ (a : (Ideal (𝓞 F))⁰) : f.range →ₐ[𝓞 F] f.range :=
    ((ψB a).restrictScalars (𝓞 F) |>.comp f.range.val).codRestrict f.range fun y ↦ by
      obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective y
      exact ⟨L.psi a x, hg a x⟩
  refine ⟨?_, ⟨{ toFun := ψ, map_one' := ?_, map_mul' := ?_ }, ?_⟩, fun _ _ ↦ rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact (hint x x.property).map (φ.restrictScalars (𝓞 F))
  · exact AlgHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (map_one ψB) (y : B))
  · exact fun a b ↦ AlgHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (map_mul ψB a b) (y : B))
  · intro v y
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective y
    have he : g (L.psi (primeIdeal v) x) = ψ (primeIdeal v) (g x) :=
      Subtype.ext (hg _ x)
    have hm := Ideal.mem_map_of_mem g.toRingHom (L.frobenius v x)
    have hcomp : g.toRingHom.comp (algebraMap (𝓞 F) O) = algebraMap (𝓞 F) f.range :=
      RingHom.ext g.commutes
    rw [Ideal.map_map] at hm
    have hm' : g.toRingHom (L.psi (primeIdeal v) x - x ^ Ideal.absNorm v.asIdeal) ∈
        v.asIdeal.map (algebraMap (𝓞 F) f.range) := hcomp ▸ hm
    show ψ (primeIdeal v) (g x) - g x ^ Ideal.absNorm v.asIdeal ∈
      v.asIdeal.map (algebraMap (𝓞 F) f.range)
    rw [← he, ← map_pow, ← map_sub]
    exact hm'

end TransitionCommutes

/-- Paper: Complete B.1.2, (Q6)–(Q7), p. 601. The transition map `E(𝔯I') → E(𝔯I)` carries the
maximal integral `Λ_A`-order `R(𝔯I')` into `R(𝔯I)`. -/
theorem genericRayClassTransition_maps_order (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (x : IntegralRayClassAlgebra F Ω I' S) :
    genericRayClassTransition F Ω h S x.toGeneric ∈ integralRayClassOrder F Ω I S := by
  have hO := (integralRayClassOrder_spec F Ω I' S).1
  have himage := isIntegralLambdaSubring_range F (genericRayClassPsi F Ω I' S)
    (genericRayClassPsi F Ω I S) _ hO (genericRayClassTransition F Ω h S)
    (genericRayClassTransition_psi F Ω h S)
  exact (integralRayClassOrder_spec F Ω I S).2.2 _ himage ⟨x, rfl⟩

/-- Paper: Complete B.1.2, (Q6)–(Q7), p. 601. The transition homomorphism
`R(𝔯I') →ₐ[A] R(𝔯I)` for `I ∣ I'`. -/
@[expose] def integralRayClassTransition (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    IntegralRayClassAlgebra F Ω I' S →ₐ[𝓞 F] IntegralRayClassAlgebra F Ω I S where
  toFun x := (⟨genericRayClassTransition F Ω h S x.toGeneric,
    genericRayClassTransition_maps_order F Ω h S x⟩ : integralRayClassOrder F Ω I S)
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.toGeneric y.toGeneric)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.toGeneric y.toGeneric)
  commutes' c := Subtype.ext ((genericRayClassTransition F Ω h S).commutes (algebraMap (𝓞 F) F c))

/-- Paper: Complete B.1.2, (Q7), p. 601. The unit ideal `(1)` divides every nonzero ideal `𝔞`. -/
theorem unitIdeal_dvd {F : Type u} [Field F] [NumberField F] (a : (Ideal (𝓞 F))⁰) :
    (1 : (Ideal (𝓞 F))⁰).val ∣ a.val := by
  rw [Submonoid.coe_one]
  exact one_dvd a.val

/-- Paper: Complete B.1.2, (Q7), p. 601. The augmentation `α_𝔞 : R(𝔯𝔞) →ₐ[A] R(𝔯)` induced by
`ψ_𝔞`, specializing `integralRayClassTransition` to `(1) ∣ 𝔞`. -/
@[expose] def integralRayClassAugmentation (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (a : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    IntegralRayClassAlgebra F Ω a S →ₐ[𝓞 F] IntegralRayClassAlgebra F Ω 1 S :=
  integralRayClassTransition F Ω (unitIdeal_dvd a) S

section UnitLevelProjection

/-- Passing to the unit finite modulus retains the sign condition and cancels the
same common divisor from the two ideals. -/
private theorem deligneRibetRel_unit {a b c : (Ideal (𝓞 F))⁰}
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (h : DeligneRibetRel a S b c) :
    DeligneRibetRel 1 S b c := by
  obtain ⟨D, J, b', c', _, _, _, hb, hc, hp⟩ := h
  have htop : (1 : (Ideal (𝓞 F))⁰).val = ⊤ := Ideal.one_eq_top
  refine ⟨1, 1, b, c, by rw [htop, sup_top_eq], by rw [htop, sup_top_eq],
    (one_mul _).symm, (one_mul b).symm, (one_mul c).symm, ?_⟩
  rw [hb, hc, map_mul, map_mul, mul_div_mul_left_eq_div]
  obtain ⟨z, hz, hsign, n, d, hd, hu, hn, hnd⟩ := hp
  have hle : J.val ≤ (1 : (Ideal (𝓞 F))⁰).val := htop.symm ▸ le_top
  have hu' := hu.map (Ideal.Quotient.factor hle)
  rw [Ideal.Quotient.factor_mk] at hu'
  exact ⟨z, hz, hsign, n, d, hd, hu', hn, hle hnd⟩

private theorem unitLevel_class_isUnit (a : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) : IsUnit (DeligneRibet.mk 1 S a) := by
  obtain ⟨e, he⟩ := exists_rayClassGroupEquivDeligneRibetUnits F 1 S
  have ha : IsCoprime a.val (1 : (Ideal (𝓞 F))⁰).val := isCoprime_one_right
  exact ⟨e (RayClassGroup.mk 1 S ⟨FractionalIdeal.mk0 F a,
    Subgroup.subset_closure ⟨a, ha, rfl⟩⟩), he a ha⟩

/-- The canonical map to the trivial finite modulus, evaluated using an ideal representative. -/
private def unitLevelProjection (a : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (x : DeligneRibet a S) : DeligneRibet 1 S :=
  DeligneRibet.mk 1 S (DeligneRibet.mk_surjective a S x).choose

private theorem unitLevelProjection_mk (a : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (c : (Ideal (𝓞 F))⁰) :
    unitLevelProjection F a S (DeligneRibet.mk a S c) = DeligneRibet.mk 1 S c :=
  (DeligneRibet.mk_eq_mk_iff 1 S _ _).mpr (deligneRibetRel_unit F S
    ((DeligneRibet.mk_eq_mk_iff a S _ _).mp (DeligneRibet.mk_surjective a S _).choose_spec))

private theorem unitLevelProjection_mul_mk (a : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (c : (Ideal (𝓞 F))⁰) (x : DeligneRibet a S) :
    unitLevelProjection F a S (DeligneRibet.mk a S c * x) =
      DeligneRibet.mk 1 S c * unitLevelProjection F a S x := by
  obtain ⟨d, rfl⟩ := DeligneRibet.mk_surjective a S x
  rw [← map_mul, unitLevelProjection_mk, unitLevelProjection_mk, map_mul]

end UnitLevelProjection

/-- Paper: Complete B.3.1, p. 605. The augmentation to the trivial finite part
is surjective. On geometric points the canonical projection back to the unit level,
followed by multiplication by the inverse of `[a]` there, retracts the augmentation map. -/
theorem integralRayClassAugmentation_surjective (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (a : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Function.Surjective (integralRayClassAugmentation F Ω a S) := by
  obtain ⟨u, hu⟩ := unitLevel_class_isUnit F a S
  let r (x : DeligneRibet a S) := (↑(u⁻¹) : DeligneRibet 1 S) * unitLevelProjection F a S x
  have hr (c : (Ideal (𝓞 F))⁰) (x : DeligneRibet a S) :
      r (DeligneRibet.mk a S c * x) = DeligneRibet.mk 1 S c * r x := by
    show (↑(u⁻¹) : DeligneRibet 1 S) * unitLevelProjection F a S (DeligneRibet.mk a S c * x) =
      DeligneRibet.mk 1 S c * ((↑(u⁻¹) : DeligneRibet 1 S) * unitLevelProjection F a S x)
    rw [unitLevelProjection_mul_mk, mul_left_comm]
  have hrGalois (σ : Gal(Ω/F)) (x : DeligneRibet a S) :
      r ((deligneRibetGaloisHom F Ω a S σ : DeligneRibet a S) * x) =
        (deligneRibetGaloisHom F Ω 1 S σ : DeligneRibet 1 S) * r x := by
    obtain ⟨v, hv, hv'⟩ := galoisActions_eq_prime 1 a (unitIdeal_dvd a) S σ
    rw [hv, hv', hr]
  let φ : GenericRayClassAlgebra F Ω 1 S →ₐ[F] GenericRayClassAlgebra F Ω a S :=
    { toFun := fun f ↦ (⟨fun x ↦ f.toFun (r x), fun σ x ↦
        (congrArg f.toFun (hrGalois σ x)).trans (f.property σ (r x))⟩ :
          genericRayClassSubalgebra F Ω a S)
      map_one' := Subtype.ext (funext fun _ ↦ rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_zero' := Subtype.ext (funext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      commutes' := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  have himage := isIntegralLambdaSubring_range F (genericRayClassPsi F Ω 1 S)
    (genericRayClassPsi F Ω a S) _ (integralRayClassOrder_spec F Ω 1 S).1 φ
    (fun c f ↦ Subtype.ext (funext fun x ↦ congrArg f.toFun (hr c x).symm))
  intro y
  refine ⟨⟨φ y.toGeneric, (integralRayClassOrder_spec F Ω a S).2.2 _ himage ⟨y, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  refine Subtype.ext (funext fun x ↦ ?_)
  obtain ⟨c, rfl⟩ := DeligneRibet.mk_surjective 1 S x
  have hcof : idealDiv a 1 (unitIdeal_dvd a) = a := by
    simpa only [one_mul] using mul_idealDiv a 1 (unitIdeal_dvd a)
  apply congrArg y.toGeneric.toFun
  rw [deligneRibetMulMap_mk, hcof]
  show (↑(u⁻¹) : DeligneRibet 1 S) * unitLevelProjection F a S (DeligneRibet.mk a S (a * c)) =
    DeligneRibet.mk 1 S c
  rw [unitLevelProjection_mk, map_mul, ← hu, Units.inv_mul_cancel_left]

section IntegralOrderBaseChange

/-- The map to the tensor product stays injective since its composite with the map
to the generic ray class algebra is the order inclusion. -/
private theorem integralRayClassAlgebra_includeRight_injective (Ω : Type u) [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] (a : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Function.Injective (Algebra.TensorProduct.includeRight :
      IntegralRayClassAlgebra F Ω a S →ₐ[𝓞 F] F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω a S) := by
  let R := IntegralRayClassAlgebra F Ω a S
  let E := GenericRayClassAlgebra F Ω a S
  let j : R →ₐ[𝓞 F] E := (integralRayClassOrder F Ω a S).val
  let f := AlgHom.liftEquiv (𝓞 F) F R E j
  have hj (z : R) : f ((1 : F) ⊗ₜ[𝓞 F] z) = j z :=
    (AlgHom.liftEquiv_tmul j (1 : F) z).trans (one_smul F (j z))
  intro x y hxy
  exact Subtype.ext ((hj x).symm.trans ((congrArg f hxy).trans (hj y)))

end IntegralOrderBaseChange

section UnitLevelOrder

open scoped Pointwise

private theorem mem_radicalIdeal_of_integral_extension {B C : Type*} [CommRing B] [CommRing C]
    [Algebra B C] [Algebra.IsIntegral B C] [FaithfulSMul B C]
    {J : Ideal B} (hJ : J.IsRadical) {y : B} (hy : algebraMap B C y ∈ J.map (algebraMap B C)) :
    y ∈ J := by
  rw [← hJ.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  have : P.IsPrime := hP.2
  obtain ⟨⟨Q, _, hQP⟩⟩ : Nonempty (P.primesOver C) := inferInstance
  have hPQ : P ≤ Q.comap (algebraMap B C) := hQP.over.le
  have hmap : J.map (algebraMap B C) ≤ Q := Ideal.map_le_iff_le_comap.mpr (hP.1.trans hPQ)
  rw [hQP.over]
  exact hmap hy

/-- A nonzero ideal can be cancelled from a containment of submodules of the field. -/
private theorem mem_of_ideal_smul_span_le {A K : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [FaithfulSMul A K] {p : Ideal A} (hp : p ≠ ⊥)
    {M : Submodule A K} {z : K} (h : p • Submodule.span A ({z} : Set K) ≤ p • M) : z ∈ M := by
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  obtain ⟨P, hP⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem p).mpr ht)
  have hscale : (Ideal.span {t} : Ideal A) • Submodule.span A ({z} : Set K) ≤
      (Ideal.span {t} : Ideal A) • M := by
    rw [hP, mul_comm p P, Submodule.mul_smul, Submodule.mul_smul]
    exact smul_mono_right P h
  have htz := hscale (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t)
    (Submodule.subset_span (Set.mem_singleton z)))
  rw [Submodule.ideal_span_singleton_smul] at htz
  obtain ⟨w, hw, hwz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp htz
  exact smul_right_injective K ht0 hwz ▸ hw

/-- If every nonzero prime extends to a radical ideal, an order already contains
the elements integral over it in its generic fibre. -/
private theorem isIntegrallyClosedIn_of_radical_extensions {A B K : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [Field K] [Algebra A B]
    [Algebra A K] [Algebra B K] [IsScalarTower A B K] [FaithfulSMul A K] [FaithfulSMul B K]
    (hdenom : ∀ x : K, ∃ a : A, a ≠ 0 ∧ ∃ b : B, algebraMap B K b = a • x)
    (hrad : ∀ v : HeightOneSpectrum A, (v.asIdeal.map (algebraMap A B)).IsRadical) :
    IsIntegrallyClosedIn B K := by
  refine isIntegrallyClosedIn_iff.mpr ⟨FaithfulSMul.algebraMap_injective B K, fun {x} hx ↦ ?_⟩
  let j := IsScalarTower.toAlgHom A B K
  let M := LinearMap.range j.toLinearMap
  let D : Ideal A := M.comap (LinearMap.toSpanSingleton A K x)
  obtain ⟨d, hd, b, hb⟩ := hdenom x
  have hdD : d ∈ D := ⟨b, hb⟩
  have hD : D ≠ ⊥ := fun he ↦ hd ((Submodule.mem_bot A).mp (he ▸ hdD))
  suffices htop : D = ⊤ by
    obtain ⟨y, hy⟩ : (1 : A) ∈ D := htop.symm ▸ Submodule.mem_top
    exact ⟨y, hy.trans (one_smul A x)⟩
  by_contra hDtop
  obtain ⟨p, hp, hDp⟩ := Ideal.exists_le_maximal D hDtop
  have hp0 : p ≠ ⊥ := fun he ↦ hD (le_bot_iff.mp (he ▸ hDp))
  obtain ⟨E, hE⟩ := Ideal.dvd_iff_le.mpr hDp
  have hEp : E ≤ D := by
    intro a ha
    let z := a • x
    have hz : IsIntegral B z := by
      show IsIntegral B (a • x)
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A B K]
      exact isIntegral_algebraMap.mul hx
    let J := p.map (algebraMap A B)
    have hJ : J.IsRadical := hrad ⟨p, hp.isPrime, hp0⟩
    have hmul : p • Submodule.span A ({z} : Set K) ≤ p • M := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := Submodule.mem_smul_span_singleton.mp hw
      have hta : t * a ∈ D := hE.symm ▸ Ideal.mul_mem_mul ht ha
      obtain ⟨y, hy⟩ : t • z ∈ M := by
        rwa [← mul_smul]
      let C := integralClosure B K
      have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective B C).mpr fun _ _ h ↦
        FaithfulSMul.algebraMap_injective B K (congrArg Subtype.val h)
      have : Algebra.IsIntegral B C := inferInstanceAs (Algebra.IsIntegral B (integralClosure B K))
      have hyC : algebraMap B C y = algebraMap B C (algebraMap A B t) * ⟨z, hz⟩ :=
        Subtype.ext (hy.trans (Algebra.smul_def _ _ |>.trans
          (congrArg (· * z) (IsScalarTower.algebraMap_apply A B K t))))
      have hyJ : y ∈ J := mem_radicalIdeal_of_integral_extension hJ (by
        rw [hyC]
        exact (J.map (algebraMap B C)).mul_mem_right _
          (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht)))
      have hy' : y ∈ p • (⊤ : Submodule A B) := by
        rw [Ideal.smul_top_eq_map]
        exact hyJ
      have hm : (p • (⊤ : Submodule A B)).map j.toLinearMap = p • M := by
        rw [Submodule.map_smul'', Submodule.map_top]
      have hmem : t • z ∈ (p • (⊤ : Submodule A B)).map j.toLinearMap := ⟨y, hy', hy⟩
      rwa [hm] at hmem
    exact mem_of_ideal_smul_span_le hp0 hmul
  have hDE : D = E := le_antisymm (hE.symm ▸ Ideal.mul_le_right) hEp
  have hE0 : E ≠ 0 := by
    intro he
    exact hD (by rw [hE, he, mul_zero, Ideal.zero_eq_bot])
  have hpE : p * E = 1 * E := hE.symm.trans (hDE.trans (one_mul E).symm)
  have hp1 : p = 1 := mul_right_cancel₀ hE0 hpE
  exact hp.ne_top (hp1.trans Ideal.one_eq_top)

/-- At finite modulus one, the Frobenius lift is invertible, forcing the special fibre
at every finite prime to be reduced. -/
private theorem unitLevel_radical (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) :
    (v.asIdeal.map (algebraMap (𝓞 F) (IntegralRayClassAlgebra F Ω 1 S))).IsRadical := by
  let R := IntegralRayClassAlgebra F Ω 1 S
  let L := integralRayClassLambda F Ω 1 S
  let a := primeIdeal v
  obtain ⟨u, hu⟩ := unitLevel_class_isUnit F a S
  obtain ⟨b, hb⟩ := DeligneRibet.mk_surjective 1 S (↑(u⁻¹) : DeligneRibet 1 S)
  have hab : DeligneRibet.mk 1 S (b * a) = 1 := by rw [map_mul, hb, ← hu, Units.inv_mul]
  have hL (c) (y : R) :
      ((L.psi c) y).toGeneric = genericRayClassPsi F Ω 1 S c y.toGeneric :=
    (integralRayClassOrder_spec F Ω 1 S).1.2.choose_spec c y
  have hinv (y : R) : L.psi b (L.psi a y) = y := by
    apply Subtype.ext
    have he' : (L.psi (b * a) y).toGeneric = y.toGeneric := by
      rw [hL]
      exact Subtype.ext (funext fun x ↦
        congrArg y.toGeneric.toFun (show DeligneRibet.mk 1 S (b * a) * x = x by rw [hab, one_mul]))
    exact (congrArg (fun f : R →ₐ[𝓞 F] R ↦ (f y).toGeneric) (map_mul L.psi b a).symm).trans he'
  have hn : 1 < Ideal.absNorm v.asIdeal := by
    have hn0 : 0 < Ideal.absNorm v.asIdeal := Ideal.absNorm_pos_of_nonZeroDivisors a
    have hn1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  refine (Ideal.isRadical_iff_pow_one_lt _ hn).mpr fun y hy ↦ ?_
  have hf := (v.asIdeal.map (algebraMap (𝓞 F) R)).add_mem (L.frobenius v y) hy
  rw [sub_add_cancel] at hf
  have hmap := Ideal.mem_map_of_mem (L.psi b).toRingHom hf
  have hc : (L.psi b).toRingHom.comp (algebraMap (𝓞 F) R) = algebraMap (𝓞 F) R :=
    RingHom.ext (L.psi b).commutes
  rw [Ideal.map_map] at hmap
  have hm : L.psi b (L.psi a y) ∈ v.asIdeal.map (algebraMap (𝓞 F) R) := hc ▸ hmap
  rwa [hinv] at hm

/-- The decomposition indexed by divisors has just one factor at finite modulus one. -/
private theorem unitLevel_baseChange (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Nonempty ((F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω 1 S) ≃ₐ[F] rayClassField F Ω 1 S) := by
  let d : IdealDivisor (1 : (Ideal (𝓞 F))⁰) := ⟨1, dvd_rfl⟩
  let : Unique (IdealDivisor (1 : (Ideal (𝓞 F))⁰)) :=
    ⟨⟨d⟩, fun c ↦ by
      apply Subtype.ext
      apply Subtype.ext
      have hc : c.val.val = ⊤ := top_le_iff.mp (by
        simpa only [Submonoid.coe_one, Ideal.one_eq_top] using Ideal.dvd_iff_le.mp c.property)
      exact hc.trans Ideal.one_eq_top.symm⟩
  obtain ⟨e⟩ := integralRayClassAlgebra_generic_decomp F Ω 1 S
  let K (c : IdealDivisor (1 : (Ideal (𝓞 F))⁰)) := rayClassField F Ω (idealDiv 1 c.val c.property) S
  let ev : (∀ c, K c) ≃ₐ[F] K d := AlgEquiv.ofCommutes (RingEquiv.piUnique fun c ↦ K c)
    (fun _ ↦ rfl)
  have hd : idealDiv 1 d.val d.property = 1 := by
    simpa only [show d.val = 1 from rfl, one_mul] using mul_idealDiv 1 d.val d.property
  have h : K d = rayClassField F Ω 1 S := congrArg (fun I ↦ rayClassField F Ω I S) hd
  exact ⟨e.trans (ev.trans (IntermediateField.equivOfEq h))⟩

end UnitLevelOrder

/-- Paper: Complete B.3.1, (B.3.1.1), p. 605. At the unit ideal, the ray class algebra
is the ring of integers of the signed ray field `H = F(𝔯)`. -/
theorem integralRayClassAlgebra_unit_iso (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Nonempty (IntegralRayClassAlgebra F Ω 1 S ≃ₐ[𝓞 F] 𝓞 (rayClassField F Ω 1 S)) := by
  let R := IntegralRayClassAlgebra F Ω 1 S
  let E := GenericRayClassAlgebra F Ω 1 S
  let H := rayClassField F Ω 1 S
  let T := F ⊗[𝓞 F] R
  obtain ⟨e⟩ := unitLevel_baseChange F Ω S
  let : Algebra R T := Algebra.TensorProduct.rightAlgebra
  let j : R →ₐ[𝓞 F] E := (integralRayClassOrder F Ω 1 S).val
  let f : R →ₐ[𝓞 F] H := (e.toAlgHom.restrictScalars (𝓞 F)).comp
    Algebra.TensorProduct.includeRight
  let : Algebra R H := f.toRingHom.toAlgebra
  have : IsScalarTower (𝓞 F) R H := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have hf : Function.Injective f :=
    e.injective.comp (integralRayClassAlgebra_includeRight_injective F Ω 1 S)
  have : FaithfulSMul R H := (faithfulSMul_iff_algebraMap_injective R H).mpr hf
  let e' : T ≃ₐ[R] H := AlgEquiv.ofCommutes e.toRingEquiv fun _ ↦ rfl
  let D := Algebra.algebraMapSubmonoid R (𝓞 F)⁰
  have : IsLocalization D T := IsLocalization.tensorRight F (𝓞 F)⁰
  have : IsLocalization D H := IsLocalization.isLocalization_of_algEquiv D e'
  have hdenom (x : H) : ∃ a : 𝓞 F, a ≠ 0 ∧ ∃ b : R, algebraMap R H b = a • x := by
    obtain ⟨⟨b, d⟩, hbd⟩ := IsLocalization.surj D x
    obtain ⟨a, ha, hda⟩ := d.property
    refine ⟨a, nonZeroDivisors.ne_zero ha, b, ?_⟩
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 F) R H, hda, mul_comm]
    exact hbd.symm
  have : IsIntegrallyClosedIn R H := isIntegrallyClosedIn_of_radical_extensions hdenom
    (unitLevel_radical F Ω S)
  have : Algebra.IsIntegral (𝓞 F) R := ⟨fun y ↦
    (isIntegral_algHom_iff j Subtype.val_injective).mp
      ((integralRayClassOrder_spec F Ω 1 S).1.1 y.toGeneric y.property)⟩
  have : IsIntegralClosure R (𝓞 F) H := IsIntegralClosure.of_isIntegrallyClosedIn
  exact ⟨(RingOfIntegers.algEquiv F H R).symm⟩


/-- Paper: Complete B.1.2, (Q6), p. 601. The compatible-families subalgebra
`varprojlim_𝔞 R(𝔯𝔞)` inside `∏_𝔞 R(𝔯𝔞)`. -/
@[expose] def rayClassInverseLimitSubalgebra (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Subalgebra (𝓞 F) (∀ I : (Ideal (𝓞 F))⁰, IntegralRayClassAlgebra F Ω I S) where
  carrier := { x | ∀ (I I' : (Ideal (𝓞 F))⁰) (h : I.val ∣ I'.val),
    integralRayClassTransition F Ω h S (x I') = x I }
  mul_mem' hx hy I I' h := by rw [Pi.mul_apply, map_mul, hx I I' h, hy I I' h]; rfl
  one_mem' I I' h := by rw [Pi.one_apply, map_one]; rfl
  add_mem' hx hy I I' h := by rw [Pi.add_apply, map_add, hx I I' h, hy I I' h]; rfl
  zero_mem' I I' h := by rw [Pi.zero_apply, map_zero]; rfl
  algebraMap_mem' c I I' h := by
    change integralRayClassTransition F Ω h S (algebraMap (𝓞 F) _ c) = algebraMap (𝓞 F) _ c
    exact (integralRayClassTransition F Ω h S).commutes c

/-- Paper: Complete B.1.2, (Q6), p. 601. The inverse limit `varprojlim_𝔞 R(𝔯𝔞)` of integral ray
class algebras with fixed infinite part `𝔯`. -/
@[expose] def RayClassInverseLimit (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) : Type u :=
  rayClassInverseLimitSubalgebra F Ω S

instance instCommRingRayClassInverseLimitAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    CommRing (RayClassInverseLimit F Ω S) :=
  inferInstanceAs (CommRing (rayClassInverseLimitSubalgebra F Ω S))

instance instAlgebraRayClassInverseLimitAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Algebra (𝓞 F) (RayClassInverseLimit F Ω S) :=
  inferInstanceAs (Algebra (𝓞 F) (rayClassInverseLimitSubalgebra F Ω S))

/-- Underlying compatible family of an element of `varprojlim_𝔞 R(𝔯𝔞)`. -/
@[expose] def RayClassInverseLimit.toFamily {F Ω : Type u} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {S : Set {τ : InfinitePlace F // τ.IsReal}}
    (x : RayClassInverseLimit F Ω S) :
    ∀ I : (Ideal (𝓞 F))⁰, IntegralRayClassAlgebra F Ω I S :=
  Subtype.val x

/-- Paper: Complete B.1.2, (Q6), p. 601. The projection `varprojlim_𝔞 R(𝔯𝔞) →ₐ[A] R(𝔯I)` to
level `I`. -/
@[expose] def rayClassInverseLimitProj (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (I : (Ideal (𝓞 F))⁰) :
    RayClassInverseLimit F Ω S →ₐ[𝓞 F] IntegralRayClassAlgebra F Ω I S where
  toFun x := x.toFamily I
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Paper: Complete B.1.2, (Q6), p. 601. The lifts `ψ_𝔞` commute with the transition maps
`R(𝔯I') → R(𝔯I)`. -/
theorem integralRayClassTransition_psi (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (a : (Ideal (𝓞 F))⁰)
    (x : IntegralRayClassAlgebra F Ω I' S) :
    integralRayClassTransition F Ω h S ((integralRayClassLambda F Ω I' S).psi a x) =
      (integralRayClassLambda F Ω I S).psi a (integralRayClassTransition F Ω h S x) := by
  have hL (J : (Ideal (𝓞 F))⁰) (y : IntegralRayClassAlgebra F Ω J S) :
      ((integralRayClassLambda F Ω J S).psi a y).toGeneric =
        genericRayClassPsi F Ω J S a y.toGeneric :=
    (integralRayClassOrder_spec F Ω J S).1.2.choose_spec a y
  apply Subtype.ext
  calc
    _ = genericRayClassTransition F Ω h S
          (((integralRayClassLambda F Ω I' S).psi a x).toGeneric) := rfl
    _ = genericRayClassTransition F Ω h S (genericRayClassPsi F Ω I' S a x.toGeneric) :=
      congrArg (genericRayClassTransition F Ω h S) (hL I' x)
    _ = genericRayClassPsi F Ω I S a (genericRayClassTransition F Ω h S x.toGeneric) :=
      genericRayClassTransition_psi F Ω h S a x.toGeneric
    _ = _ := (hL I (integralRayClassTransition F Ω h S x)).symm

/-- Paper: Complete B.1.2, (Q6), p. 601. The induced lift `ψ_𝔞` on `varprojlim_𝔟 R(𝔯𝔟)`. -/
@[expose] def rayClassInverseLimitPsi (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (a : (Ideal (𝓞 F))⁰) :
    RayClassInverseLimit F Ω S →ₐ[𝓞 F] RayClassInverseLimit F Ω S where
  toFun x := (⟨fun I ↦ (integralRayClassLambda F Ω I S).psi a (x.toFamily I), fun I I' h ↦ by
    dsimp only
    rw [integralRayClassTransition_psi F Ω h S a (x.toFamily I')]
    exact congrArg ((integralRayClassLambda F Ω I S).psi a) (x.property I I' h)⟩ :
      rayClassInverseLimitSubalgebra F Ω S)
  map_one' := Subtype.ext (funext fun I ↦ map_one ((integralRayClassLambda F Ω I S).psi a))
  map_mul' x y := Subtype.ext (funext fun I ↦ map_mul _ (x.toFamily I) (y.toFamily I))
  map_zero' := Subtype.ext (funext fun I ↦ map_zero ((integralRayClassLambda F Ω I S).psi a))
  map_add' x y := Subtype.ext (funext fun I ↦ map_add _ (x.toFamily I) (y.toFamily I))
  commutes' c := Subtype.ext (funext fun I ↦ ((integralRayClassLambda F Ω I S).psi a).commutes c)

/-- Paper: Complete B.1.2, (Q7), (B.1.2.5), p. 601. The augmentation ideal
`I_𝔞 = ker(α_𝔞 : R(𝔯𝔞) → R(𝔯))`. -/
@[expose] def augmentationIdeal (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (a : (Ideal (𝓞 F))⁰) :
    Ideal (IntegralRayClassAlgebra F Ω a S) :=
  RingHom.ker (integralRayClassAugmentation F Ω a S).toRingHom

/-- Paper: Complete B.1.2, (Q7), (B.1.2.5), p. 601. The conormal fibre dimension
`d_𝔮(𝔞) = dim_k (k ⊗_{R(𝔯)} I_𝔞 / I_𝔞²)` at a maximal ideal `𝔮` of `R(𝔯)` with residue field
`k = R(𝔯)/𝔮`. Since `α_𝔞 : R(𝔯𝔞) → R(𝔯)` is surjective with kernel `I_𝔞`, the base change
`k ⊗_{R(𝔯)} (I_𝔞/I_𝔞²)` is canonically isomorphic to `k ⊗_{R(𝔯𝔞)} (I_𝔞/I_𝔞²)`, where `k` is an
`R(𝔯𝔞)`-algebra via `R(𝔯𝔞) →^{α_𝔞} R(𝔯) → k`. -/
@[expose] def conormalDim (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (a : (Ideal (𝓞 F))⁰) : ℕ :=
  letI : Field (IntegralRayClassAlgebra F Ω 1 S ⧸ q) := Ideal.Quotient.field q
  letI : Algebra (IntegralRayClassAlgebra F Ω a S) (IntegralRayClassAlgebra F Ω 1 S ⧸ q) :=
    ((Ideal.Quotient.mk q).comp (integralRayClassAugmentation F Ω a S).toRingHom).toAlgebra
  Module.finrank (IntegralRayClassAlgebra F Ω 1 S ⧸ q)
    ((IntegralRayClassAlgebra F Ω 1 S ⧸ q) ⊗[IntegralRayClassAlgebra F Ω a S]
      (augmentationIdeal F Ω S a).Cotangent)

section IntegralOrderFiniteness

/-- The order embeds into the product of rings of integers of the generic field factors,
so it is a Noetherian module over the base ring of integers. -/
private theorem integralRayClassAlgebra_isNoetherianRing (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal}) (a : (Ideal (𝓞 F))⁰) :
    IsNoetherianRing (IntegralRayClassAlgebra F Ω a S) := by
  let R := IntegralRayClassAlgebra F Ω a S
  let E := GenericRayClassAlgebra F Ω a S
  let O := integralRayClassOrder F Ω a S
  let j : R →ₐ[𝓞 F] E := O.val
  let i : R →ₐ[𝓞 F] F ⊗[𝓞 F] R := Algebra.TensorProduct.includeRight
  obtain ⟨e⟩ := integralRayClassAlgebra_generic_decomp F Ω a S
  let K (d : IdealDivisor a) := rayClassField F Ω (idealDiv a d.val d.property) S
  let f : R →ₐ[𝓞 F] ∀ d, K d := (e.toAlgHom.restrictScalars (𝓞 F)).comp i
  have hf : Function.Injective f :=
    e.injective.comp (integralRayClassAlgebra_includeRight_injective F Ω a S)
  let fd (d : IdealDivisor a) := (Pi.evalAlgHom (𝓞 F) (fun d ↦ ↥(K d)) d).comp f
  let g : R →ₐ[𝓞 F] ∀ d, integralClosure (𝓞 F) (K d) :=
    AlgHom.pi fun d ↦ (fd d).codRestrict _ fun x ↦ by
      have hx : IsIntegral (𝓞 F) x := (isIntegral_algHom_iff j Subtype.val_injective).mp
        ((integralRayClassOrder_spec F Ω a S).1.1 x.toGeneric x.property)
      exact IsIntegral.map_of_comp_eq (RingHom.id (𝓞 F)) (fd d).toRingHom
        ((RingHom.comp_id _).trans (fd d).comp_algebraMap.symm) hx
  have hg : Function.Injective g := by
    intro x y hxy
    apply hf
    exact funext fun d ↦ congrArg (fun z : ∀ d, integralClosure (𝓞 F) (K d) ↦ (z d : K d)) hxy
  have : Finite (IdealDivisor a) := idealDivisor_finite a
  have (d : IdealDivisor a) : FiniteDimensional F (K d) :=
    (rayClassField_spec F Ω (idealDiv a d.val d.property) S).1
  have (d : IdealDivisor a) : IsNoetherian (𝓞 F) (integralClosure (𝓞 F) (K d)) :=
    IsIntegralClosure.isNoetherian (𝓞 F) F (K d) _
  exact isNoetherian_of_tower (𝓞 F) (isNoetherian_of_injective g.toLinearMap hg)

end IntegralOrderFiniteness

/-- Paper: Complete B.1.2, (Q7), (B.1.2.5), p. 601. The conormal fibre `k ⊗_{R(𝔯)} I_𝔞 / I_𝔞²`
is finite-dimensional over `k` (so `Module.finrank` in `conormalDim` is never a totalized zero
from infinite dimension). -/
theorem conormalFiber_finiteDimensional (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (a : (Ideal (𝓞 F))⁰) :
    letI : Field (IntegralRayClassAlgebra F Ω 1 S ⧸ q) := Ideal.Quotient.field q
    letI : Algebra (IntegralRayClassAlgebra F Ω a S) (IntegralRayClassAlgebra F Ω 1 S ⧸ q) :=
      ((Ideal.Quotient.mk q).comp (integralRayClassAugmentation F Ω a S).toRingHom).toAlgebra
    FiniteDimensional (IntegralRayClassAlgebra F Ω 1 S ⧸ q)
      ((IntegralRayClassAlgebra F Ω 1 S ⧸ q) ⊗[IntegralRayClassAlgebra F Ω a S]
        (augmentationIdeal F Ω S a).Cotangent) := by
  let R := IntegralRayClassAlgebra F Ω a S
  let k := IntegralRayClassAlgebra F Ω 1 S ⧸ q
  let : Field k := Ideal.Quotient.field q
  let : Algebra R k :=
    ((Ideal.Quotient.mk q).comp (integralRayClassAugmentation F Ω a S).toRingHom).toAlgebra
  have : IsNoetherianRing R := integralRayClassAlgebra_isNoetherianRing F Ω S a
  show FiniteDimensional k (k ⊗[R] (augmentationIdeal F Ω S a).Cotangent)
  infer_instance

end RayClassTransitions

end Masullo.AppendixB
