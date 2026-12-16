module

public import Masullo.PartIV.Chapter1.GenericCoefficientChange
import Masullo.PartIV.Chapter1.GeometricGenericFibre_Imports

/-! Complete, Part IV, Chapter 1, Sections IV.1.2.3–IV.1.2.5 (pp. 381–383):
"Ramification in the parameter", "Change of coefficients", and "Restriction of integral covers".

This module and its public imports formalize:
1. Section IV.1.2.3 (`iv:geomgen`, pp. 381–382):
   - The `F = ℚ` cube-root counterexample `z = y^3` showing a `ℚˣ`-equivariant cover of `T_k`
     defined over `ℚ` cannot descend to any number field.
   - The topological group of lifts `\widetilde{D}` (eq. (IV.1.2.3.1) / `iv:genlifts`), the open
     profinite parameter inertia subgroup `I_z = \varprojlim_n \mu_n(k) = \widehat{ℤ}(1)`
     (eq. (IV.1.2.3.2) / `iv:geninertia`), and the Puiseux separable closure
     `L = ⋃_{n ≥ 1} k((z^{1/n}))`.
   - Theorem IV.1.2.3.1 (`iv:geompi`, pp. 381–382): equivalence of `FEt(𝒳_k)` with finite
     continuous `\widetilde{D}`-sets, the exact sequence of abelian profinite groups
     `1 → I_z → Π_{\overline H} →[ρ] \widehat{D} → 1` (eq. (IV.1.2.3.3) / `iv:geomseq`), and the
     noncanonical splitting `Π_{\overline H} ≃ \widehat{ℤ}(1) × \widehat{D / μ(F)}`
     (eq. (IV.1.2.3.4) / `iv:geomsplit`) identifying `I_z` with `m \widehat{ℤ}(1)` (`m = |μ(F)|`).
2. Section IV.1.2.4 (`iv:genchange`, p. 382):
   - Corollary IV.1.2.4.1 (`iv:genimage`, eq. (IV.1.2.4.1) / `iv:genmap`): the map
     `Π_{\overline H} → Π_{H'} = Gal(k / H') × \widehat{D}` sends `γ ↦ (1, ρ(γ))` with kernel
     `I_z` and image `ker(Π_{H'} → Gal(k / H'))`, the descent criterion (a cover of `𝒳_k` descends
     to some finite `H'/H` iff `I_z` acts trivially, in which case it descends to `H`), and the
     intersection `⋂_{H'} im(Π_{H'} → Π_H) = {1} × \widehat{D}`.
3. Section IV.1.2.5 (`iv:genintegral`, pp. 382–383):
   - Corollary IV.1.2.5.1 (`iv:genintimage`, eq. (IV.1.2.5.1) / `iv:genintmap`): the map
     `Π_{H'} → π₁^ét(𝒳)` sends `(σ, d) ↦ (σ|_{H^ur}, d)` with image
     `Gal(H^ur / (H^ur ∩ H')) × \widehat{D}` and kernel `Gal(k / H' H^ur) × {1}`, surjectivity of
     `Π_H → π₁^ét(𝒳)`, and image `{1} × \widehat{D}` with kernel `I_z` for `Π_{\overline H}`.
4. Sanity checks for inertia and scalar lifts, and a joint witness statement involving
   the cubic cover, the refined plus structure and the integral group. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite FintypeCatDiscrete
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.2.5: Restriction of integral covers and Corollary IV.1.2.5.1 (pp. 382–383) -/

section RestrictionOfIntegralCovers

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- The maximal unramified extension `H^ur` of `H` inside `AlgebraicClosure H` is normal over `H`. -/
theorem maximalUnramifiedExtension_normal : Normal H (maximalUnramifiedExtension H) := by
  refine IntermediateField.normal_iff_forall_map_le.mpr fun σ ↦ ?_
  rw [IntermediateField.map_le_iff_le_comap]
  conv_lhs => rw [maximalUnramifiedExtension_def]
  refine iSup₂_le fun L hL ↦ ?_
  rw [← IntermediateField.map_le_iff_le_comap, maximalUnramifiedExtension_def]
  refine le_iSup₂_of_le (L.map σ) ?_ le_rfl
  obtain ⟨hfin, hu⟩ := hL
  let e := L.equivMap σ
  let _ : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
  have h : Algebra.FormallyUnramified (𝓞 H) (𝓞 L) :=
    Algebra.formallyUnramified_iff_forall.mpr fun q ↦ by
      by_cases hq : q.asIdeal = ⊥
      · rw [show q = ⟨⊥, hq ▸ q.2⟩ from PrimeSpectrum.ext hq]
        exact Algebra.isUnramifiedAt_bot
      · exact hu ⟨q.asIdeal, q.2, hq⟩
  have h' := Algebra.FormallyUnramified.of_equiv (RingOfIntegers.mapAlgEquiv e)
  exact fun w ↦ Algebra.formallyUnramified_iff_forall.mp h' ⟨w.asIdeal, w.isPrime⟩

/-- Transporting the `H((z))`-algebra structure on `Ω` (coming from `k((z)) → Ω`) to an
`H((h))`-algebra structure along the inverse of the logarithm change of parameter
`horizontalLogEquiv c : H((z)) ≃ₐ[H] H((h))`. -/
@[expose] def horizontalRingHomFromGeneric {g : Ground F H} (c : CoherentGenerators g)
    (Ω : Type u) [Field Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    HorizontalField H →+* Ω :=
  ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
    (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).comp
    (horizontalLogEquiv c).symm.toRingHom

/-- Wrapper carrying the `H((z))`-algebra structure on a horizontal cover `E` via the change
of parameter `horizontalLogEquiv c : H((z)) ≃ₐ[H] H((h))` (as a dedicated 1-field structure so it
never collides with the original `H((h))`-algebra instance on `E.alg.obj`). -/
@[ext]
structure LogCoordAlg {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) : Type u where
  val : E.alg.obj

/-- Equivalence between `LogCoordAlg c E` and `E.alg.obj`. -/
@[expose] def LogCoordAlg.equiv {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) : LogCoordAlg c E ≃ E.alg.obj where
  toFun := LogCoordAlg.val
  invFun := LogCoordAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingLogCoordAlg {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) : CommRing (LogCoordAlg c E) :=
  (LogCoordAlg.equiv c E).commRing

/-- Ring isomorphism between `LogCoordAlg c E` and `E.alg.obj`. -/
@[expose] def LogCoordAlg.ringEquiv {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) : LogCoordAlg c E ≃+* E.alg.obj :=
  (LogCoordAlg.equiv c E).ringEquiv

instance instAlgebraLogCoordAlg {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) : Algebra (HorizontalField H) (LogCoordAlg c E) :=
  (((LogCoordAlg.ringEquiv c E).symm.toRingHom.comp
    (algebraMap (HorizontalField H) E.alg.obj)).comp (horizontalLogEquiv c).toRingHom).toAlgebra

section TransportFiniteEtale

private theorem finiteEtale_transport {A B S T : Type*}
    [CommRing A] [CommRing B] [CommRing S] [CommRing T] [Algebra A S]
    [Module.Finite A S] [Algebra.Etale A S] (e : B ≃+* A) (j : S ≃+* T) :
    letI : Algebra B T := (j.toRingHom.comp ((algebraMap A S).comp e.toRingHom)).toAlgebra
    Module.Finite B T ∧ Algebra.Etale B T := by
  let _ : Algebra B A := e.toRingHom.toAlgebra
  let _ : Algebra B S := ((algebraMap A S).comp e.toRingHom).toAlgebra
  let _ : Algebra B T := (j.toRingHom.comp ((algebraMap A S).comp e.toRingHom)).toAlgebra
  have : IsScalarTower B A S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e' : B ≃ₐ[B] A := AlgEquiv.ofCommutes e fun _ ↦ rfl
  have : Module.Finite B A := Module.Finite.equiv e'.toLinearEquiv
  have : Algebra.Etale B A := Algebra.Etale.of_equiv e'
  have : Module.Finite B S := Module.Finite.trans A S
  have : Algebra.Etale B S := Algebra.Etale.comp B A S
  let j' : S ≃ₐ[B] T := AlgEquiv.ofCommutes j fun _ ↦ rfl
  exact ⟨Module.Finite.equiv j'.toLinearEquiv, Algebra.Etale.of_equiv j'⟩

end TransportFiniteEtale

theorem horizontalToArithmeticGeneric_finiteEtale {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) :
    Module.Finite (HorizontalField H) (LogCoordAlg c E) ∧
    Algebra.Etale (HorizontalField H) (LogCoordAlg c E) :=
  finiteEtale_transport (horizontalLogEquiv c).toRingEquiv (LogCoordAlg.ringEquiv c E).symm

theorem horizontalLogEquiv_intertwines_zScale {g : Ground F H} (c : CoherentGenerators g)
    (a : Fˣ) (f : HorizontalField H) :
    horizontalLogEquiv c (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) f) =
      horizontalActionEquiv c a (horizontalLogEquiv c f) := by
  obtain ⟨M⟩ := globalRelativeFormalModule c
  exact (horizontalLogEquiv_spec M).2.1 a f

/-- Paper: Complete IV.1.2.1 & IV.1.2.5, pp. 379, 382. The functor `FEt([T / D]) ⥤ FEt(𝒳_H)`
induced by the change-of-parameter isomorphism `horizontalLogEquiv c : H((z)) ≃ₐ[H] H((h))`. -/
@[expose] def horizontalToArithmeticGeneric {g : Ground F H} (c : CoherentGenerators g) :
    EquivariantHorizontalCover c ⥤ EquivariantGenericCover F H where
  obj E :=
    haveI : Module.Finite (HorizontalField H) (LogCoordAlg c E) :=
      (horizontalToArithmeticGeneric_finiteEtale c E).1
    haveI : Algebra.Etale (HorizontalField H) (LogCoordAlg c E) :=
      (horizontalToArithmeticGeneric_finiteEtale c E).2
    { alg := CommAlgCat.FiniteEtale.of (HorizontalField H) (LogCoordAlg c E)
      act := fun a ↦ ((LogCoordAlg.ringEquiv c E).trans (E.act a)).trans
        (LogCoordAlg.ringEquiv c E).symm
      act_algebraMap := fun a f ↦ by
        apply LogCoordAlg.ext
        change E.act a (algebraMap (HorizontalField H) E.alg.obj (horizontalLogEquiv c f)) =
          algebraMap (HorizontalField H) E.alg.obj
            (horizontalLogEquiv c (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) f))
        rw [E.act_algebraMap, horizontalLogEquiv_intertwines_zScale c a f]
      act_one := fun e ↦ LogCoordAlg.ext (E.act_one e.val)
      act_mul := fun a b e ↦ LogCoordAlg.ext (E.act_mul a b e.val) }
  map {E₁ E₂} u :=
    { toAlgHom :=
        { toRingHom :=
            ((LogCoordAlg.ringEquiv c E₁).symm.toRingHom.comp u.toAlgHom.toRingHom).comp
              (LogCoordAlg.ringEquiv c E₂).toRingHom
          commutes' := fun f ↦ LogCoordAlg.ext (u.toAlgHom.commutes (horizontalLogEquiv c f)) }
      comm := fun a e ↦ LogCoordAlg.ext (u.comm a e.val) }
  map_id _ := EquivariantGenericCover.Hom.ext (AlgHom.ext fun _ ↦ LogCoordAlg.ext rfl)
  map_comp _ _ := EquivariantGenericCover.Hom.ext (AlgHom.ext fun _ ↦ LogCoordAlg.ext rfl)

section CompareLogCovers

private def horizontalToArithmeticGeneric_fullyFaithful {g : Ground F H}
    (c : CoherentGenerators g) : (horizontalToArithmeticGeneric c).FullyFaithful where
  preimage {E₁ E₂} u :=
    { toAlgHom :=
        { toRingHom := ((LogCoordAlg.ringEquiv c E₁).toRingHom.comp u.toAlgHom.toRingHom).comp
            (LogCoordAlg.ringEquiv c E₂).symm.toRingHom
          commutes' := fun f ↦ by
            let e := horizontalLogEquiv c
            have hf := congrArg LogCoordAlg.val (u.toAlgHom.commutes (e.symm f))
            change
              (u.toAlgHom (LogCoordAlg.mk (algebraMap (HorizontalField H) E₂.alg.obj
                (e (e.symm f))))).val = algebraMap (HorizontalField H) E₁.alg.obj (e (e.symm f)) at hf
            rw [e.apply_symm_apply] at hf
            exact hf }
      comm := fun a x ↦ congrArg LogCoordAlg.val (u.comm a (LogCoordAlg.mk x)) }
  map_preimage _ := EquivariantGenericCover.Hom.ext (AlgHom.ext fun _ ↦ LogCoordAlg.ext rfl)
  preimage_map _ := EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun _ ↦ rfl)

private theorem horizontalToArithmeticGeneric_essSurj {g : Ground F H}
    (c : CoherentGenerators g) : (horizontalToArithmeticGeneric c).EssSurj := by
  constructor
  intro E
  let e := horizontalLogEquiv c
  let S : CommAlgCat.FiniteEtale (HorizontalField H) :=
    have h := finiteEtale_transport (A := HorizontalField H) (B := HorizontalField H)
      (S := E.alg.obj) e.symm.toRingEquiv (RingEquiv.refl E.alg.obj)
    let _ : Algebra (HorizontalField H) E.alg.obj :=
      ((algebraMap (HorizontalField H) E.alg.obj).comp e.symm.toRingHom).toAlgebra
    have : Module.Finite (HorizontalField H) E.alg.obj := h.1
    have : Algebra.Etale (HorizontalField H) E.alg.obj := h.2
    CommAlgCat.FiniteEtale.of (HorizontalField H) E.alg.obj
  let D : EquivariantHorizontalCover c :=
    { alg := S
      act := E.act
      act_algebraMap := fun a f ↦ by
        change E.act a (algebraMap (HorizontalField H) E.alg.obj (e.symm f)) =
          algebraMap (HorizontalField H) E.alg.obj (e.symm (horizontalActionEquiv c a f))
        rw [E.act_algebraMap]
        apply congrArg (algebraMap (HorizontalField H) E.alg.obj)
        apply e.injective
        rw [horizontalLogEquiv_intertwines_zScale c, e.apply_symm_apply, e.apply_symm_apply]
      act_one := E.act_one
      act_mul := E.act_mul }
  let j : ((horizontalToArithmeticGeneric c).obj D).alg.obj ≃ₐ[HorizontalField H] E.alg.obj :=
    AlgEquiv.ofCommutes (LogCoordAlg.ringEquiv c D) fun f ↦
      congrArg (algebraMap (HorizontalField H) E.alg.obj) (e.symm_apply_apply f)
  refine ⟨D, ⟨⟨⟨j.symm.toAlgHom, fun _ _ ↦ rfl⟩, ⟨j.toAlgHom, fun _ _ ↦ rfl⟩, ?_, ?_⟩⟩⟩
  · exact EquivariantGenericCover.Hom.ext (AlgHom.ext j.symm_apply_apply)
  · exact EquivariantGenericCover.Hom.ext (AlgHom.ext j.apply_symm_apply)

end CompareLogCovers

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1), p. 379. The actual logarithmic
change-of-parameter functor identifies equivariant horizontal covers with
equivariant arithmetic generic covers. -/
theorem horizontalToArithmeticGeneric_isEquivalence {g : Ground F H} (c : CoherentGenerators g) :
    (horizontalToArithmeticGeneric c).IsEquivalence := by
  let h := horizontalToArithmeticGeneric_fullyFaithful c
  exact ⟨h.faithful, h.full, horizontalToArithmeticGeneric_essSurj c⟩

/-- Paper: Complete IV.1.2.5, p. 382. Restriction functor `FEt(𝒳) ⥤ FEt(𝒳_K)` along
`T_K → T_H ≃ T → X`. -/
@[expose] def restrictIntegralToGeneric {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (K : Type u) [Field K] [Algebra F K] [Algebra H K]
    [IsScalarTower F H K] :
    EquivariantFiniteEtaleCover M ⥤ EquivariantGenericCover F K :=
  restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c ⋙ genericCoverBaseChange F H K

/-- Canonical natural isomorphism identifying the horizontal geometric fibre functor on `FEt(𝒳)`
with the pullback of the generic fibre functor on `FEt(𝒳_H)` along `z = ℓ(h)`. -/
@[expose] def horizontalToGenericFiberIso {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    horizontalFiberFunctor M Ω ≅
      (restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c) ⋙
        genericFiberFunctor F H H Ω :=
  NatIso.ofComponents
    (fun Y ↦ FintypeCat.equivEquivIso
      { toFun := fun f ↦
          let f' : @AlgHom (HorizontalField H) (((restrictToHorizontal M).obj Y).alg.obj) Ω
              _ _ _ _ ((horizontalRingHomFromGeneric c Ω).toAlgebra) := f
          mkAlgHomWith
            (((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
              (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra)
            ((algHomWith_toRingHom _ f').comp
              (LogCoordAlg.ringEquiv c ((restrictToHorizontal M).obj Y)).toRingHom)
            (fun x ↦ by
              change algHomWith_toRingHom _ f'
                  (algebraMap (HorizontalField H) (((restrictToHorizontal M).obj Y).alg.obj)
                    (horizontalLogEquiv c x)) =
                algebraMap (HorizontalField (AlgebraicClosure H)) Ω
                  (HorizontalField.map (algebraMap H (AlgebraicClosure H)) x)
              rw [algHomWith_commutes _ f']
              change algebraMap (HorizontalField (AlgebraicClosure H)) Ω
                  (HorizontalField.map (algebraMap H (AlgebraicClosure H))
                    ((horizontalLogEquiv c).symm (horizontalLogEquiv c x))) = _
              rw [(horizontalLogEquiv c).symm_apply_apply])
        invFun := fun f ↦
          let f' : @AlgHom (HorizontalField H) (LogCoordAlg c ((restrictToHorizontal M).obj Y)) Ω
              _ _ _ _ (((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
                (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra) := f
          mkAlgHomWith
            ((horizontalRingHomFromGeneric c Ω).toAlgebra)
            ((algHomWith_toRingHom _ f').comp
              (LogCoordAlg.ringEquiv c ((restrictToHorizontal M).obj Y)).symm.toRingHom)
            (fun x ↦ by
              have hc := algHomWith_commutes _ f' ((horizontalLogEquiv c).symm x)
              change algHomWith_toRingHom _ f' (LogCoordAlg.mk
                  (algebraMap (HorizontalField H) (((restrictToHorizontal M).obj Y).alg.obj)
                    (horizontalLogEquiv c ((horizontalLogEquiv c).symm x)))) =
                algebraMap (HorizontalField (AlgebraicClosure H)) Ω
                  (HorizontalField.map (algebraMap H (AlgebraicClosure H))
                    ((horizontalLogEquiv c).symm x)) at hc
              rw [(horizontalLogEquiv c).apply_symm_apply] at hc
              exact hc)
        left_inv := fun _ ↦
          algHomWith_ext ((horizontalRingHomFromGeneric c Ω).toAlgebra) fun _ ↦ rfl
        right_inv := fun _ ↦
          algHomWith_ext
            (((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
              (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra)
            fun _ ↦ rfl })
    (fun _ ↦ by
      ext f
      exact algHomWith_ext
        (((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
          (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra)
        fun _ ↦ rfl)

section FiberAutTopology

open scoped PreGaloisCategory

private theorem continuous_aut_of_whisker {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {P : C ⥤ FintypeCat.{u}} {Q : D ⥤ FintypeCat.{u}} (α : P ≅ L ⋙ Q) :
    Continuous (fun γ : Aut Q ↦ Aut.of (α ≪≫ Functor.isoWhiskerLeft L γ.asIso ≪≫ α.symm)) := by
  rw [Topology.IsInducing.continuous_iff (PreGaloisCategory.autEmbedding_isClosedEmbedding P).isInducing,
    continuous_pi_iff]
  intro Y
  let k : Aut (Q.obj (L.obj Y)) → Aut (P.obj Y) :=
    fun σ ↦ Aut.of (α.app Y ≪≫ σ.asIso ≪≫ (α.app Y).symm)
  exact (continuous_of_discreteTopology (f := k)).comp
    ((continuous_apply (L.obj Y)).comp
      (continuous_induced_dom : Continuous (PreGaloisCategory.autEmbedding Q)))

end FiberAutTopology

theorem genericToIntegralPi_continuous {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (K Ω : Type u) [Field K] [Algebra F K] [Algebra H K]
    [IsScalarTower F H K] [Algebra K (AlgebraicClosure H)]
    [IsScalarTower H K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    let α := horizontalToGenericFiberIso M Ω
    Continuous (fun γ : Aut (genericFiberFunctor F H K Ω) ↦
      let γH : Aut (genericFiberFunctor F H H Ω) := genericPiMap F H H K Ω γ
      Aut.of (α ≪≫
        Functor.isoWhiskerLeft (restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c) γH.asIso ≪≫
        α.symm)) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  exact (continuous_aut_of_whisker _ (horizontalToGenericFiberIso M Ω)).comp
    (genericPiMap F H H K Ω).continuous_toFun

/-- Paper: Complete IV.1.2.5, eq. (IV.1.2.5.1), p. 382. The natural continuous homomorphism
`Π_K → π₁^ét(𝒳)` induced by restricting integral covers of `𝒳` to `𝒳_K` along `T_K → T_H ≃ T → X`. -/
@[expose] def genericToIntegralPi {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (K Ω : Type u) [Field K] [Algebra F K] [Algebra H K]
    [IsScalarTower F H K] [Algebra K (AlgebraicClosure H)]
    [IsScalarTower H K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    Aut (genericFiberFunctor F H K Ω) →ₜ* Aut (horizontalFiberFunctor M Ω) where
  toFun γ :=
    let α := horizontalToGenericFiberIso M Ω
    let γH : Aut (genericFiberFunctor F H H Ω) := genericPiMap F H H K Ω γ
    Aut.of (α ≪≫
      Functor.isoWhiskerLeft (restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c) γH.asIso ≪≫
      α.symm)
  map_one' := by
    let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    ext Y x
    change ((horizontalToGenericFiberIso M Ω).hom.app Y ≫
      ((genericPiMap F H H K Ω 1).asIso.hom.app _ ≫
        (horizontalToGenericFiberIso M Ω).inv.app Y)) x = x
    rw [map_one]
    simp
  map_mul' γ₁ γ₂ := by
    let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    ext Y x
    change ((horizontalToGenericFiberIso M Ω).hom.app Y ≫
      ((genericPiMap F H H K Ω (γ₁ * γ₂)).asIso.hom.app _ ≫
        (horizontalToGenericFiberIso M Ω).inv.app Y)) x = _
    rw [map_mul]
    simp
  continuous_toFun := genericToIntegralPi_continuous M K Ω

/-- Paper: Complete IV.1.2.5, Corollary IV.1.2.5.1, pp. 382–383. Existence and uniqueness of the
canonical continuous coordinate isomorphism `π₁^ét(𝒳) → Gal(H^ur / H) × \widehat{D}` (from
Theorem IV.1.1.1.1), uniquely determined by compatibility with the surjection `Π_H → π₁^ét(𝒳)`
sending `(σ, d) ↦ (σ|_{H^ur}, d)`.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
theorem existsUnique_integralPiCoords {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    haveI : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
    ∃! Φ : Aut (horizontalFiberFunctor M Ω) →ₜ*
        Gal((maximalUnramifiedExtension H) / H) ×
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ),
      Function.Bijective Φ ∧ IsHomeomorph Φ ∧
      ∀ γ : Aut (genericFiberFunctor F H H Ω),
        Φ (genericToIntegralPi M H Ω γ) =
          (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) (arithPiToGal F H H Ω γ),
            genericPiToScalar F H H Ω γ) := by sorry

/-- Paper: Complete IV.1.2.5, eq. (IV.1.2.5.1), pp. 382–383. The canonical continuous coordinate
isomorphism `π₁^ét(𝒳) → Gal(H^ur / H) × \widehat{D}` of Theorem IV.1.1.1.1.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
def integralPiToProd {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    Aut (horizontalFiberFunctor M Ω) →ₜ*
      Gal((maximalUnramifiedExtension H) / H) ×
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ) :=
  (existsUnique_integralPiCoords M Ω).exists.choose

/-- Characterization of `integralPiToProd`: it is a topological group isomorphism
`π₁^ét(𝒳) ≃ₜ* Gal(H^ur / H) × \widehat{D}` satisfying `(σ, d) ↦ (σ|_{H^ur}, d)` on `Π_H`. -/
theorem integralPiToProd_spec {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    haveI : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
    Function.Bijective (integralPiToProd M Ω) ∧
    IsHomeomorph (integralPiToProd M Ω) ∧
    ∀ γ : Aut (genericFiberFunctor F H H Ω),
      integralPiToProd M Ω (genericToIntegralPi M H Ω γ) =
        (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) (arithPiToGal F H H Ω γ),
          genericPiToScalar F H H Ω γ) :=
  (existsUnique_integralPiCoords M Ω).exists.choose_spec

/-- Paper: Complete Corollary IV.1.2.5.1 (`iv:genintimage`), eq. (IV.1.2.5.1) (`iv:genintmap`),
p. 382 ("Images in the integral fundamental group"). For every finite extension `H'/H` in `k`,
the natural homomorphism `Π_{H'} → π₁^ét(𝒳)` sends `(σ, d) ↦ (σ|_{H^ur}, d)` in the coordinates
of (IV.1.2.2.2) and Theorem IV.1.1.1.1.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
theorem arithToIntegralPi_formula {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (H' : IntermediateField H (AlgebraicClosure H))
    [FiniteDimensional H H'] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (γ : letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
      Aut (genericFiberFunctor F H H' Ω)) :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
    integralPiToProd M Ω (genericToIntegralPi M H' Ω γ) =
      (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H)
          ((IntermediateField.fixingSubgroupEquiv H').symm (arithPiToGal F H H' Ω γ) :
            Gal(AlgebraicClosure H / H)),
        genericPiToScalar F H H' Ω γ) := by sorry

/-- Paper: Complete Corollary IV.1.2.5.1 (`iv:genintimage`), pp. 382–383. The image of
`Π_{H'} → π₁^ét(𝒳)` in `Gal(H^ur / H) × \widehat{D}` is `Gal(H^ur / (H^ur ∩ H')) × \widehat{D}`,
and its kernel in `Gal(k / H') × \widehat{D}` is `Gal(k / H' H^ur) × {1}`.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
theorem arithToIntegralPi_range_and_ker {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (H' : IntermediateField H (AlgebraicClosure H))
    [FiniteDimensional H H'] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    (Set.range (fun γ ↦ integralPiToProd M Ω (genericToIntegralPi M H' Ω γ)) =
      { p | ∀ x : maximalUnramifiedExtension H, (x : AlgebraicClosure H) ∈ H' → p.1 x = x }) ∧
    (arithPiToProd F H H' Ω ''
      ((genericToIntegralPi M H' Ω).toMonoidHom.ker :
        Set (Aut (genericFiberFunctor F H H' Ω))) =
      { p | (∀ x : AlgebraicClosure H, x ∈ H' ⊔ maximalUnramifiedExtension H → p.1 x = x) ∧
            p.2 = 1 }) := by sorry

/-- Paper: Complete Corollary IV.1.2.5.1 (`iv:genintimage`), p. 383. In particular,
`Π_H → π₁^ét(𝒳)` is surjective.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
theorem arithToIntegralPi_H_surjective {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    Function.Surjective (genericToIntegralPi M H Ω) := by sorry

/-- Paper: Complete Corollary IV.1.2.5.1 (`iv:genintimage`), p. 383. The image of
`Π_{\overline H}` in `π₁^ét(𝒳)` is `{1} × \widehat{D}` and its kernel is `I_z`.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
theorem geomToIntegralPi_range_and_ker {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    (Set.range (fun γ ↦ integralPiToProd M Ω (genericToIntegralPi M (AlgebraicClosure H) Ω γ)) =
      { p | p.1 = 1 }) ∧
    (genericToIntegralPi M (AlgebraicClosure H) Ω).toMonoidHom.ker =
      (inertiaToGeomPi F H Ω r).toMonoidHom.range := by sorry

end RestrictionOfIntegralCovers

/-! ### Sanity checks and joint witness statements -/

section NonVacuityWitness

private def factorialRootSeq (base : (AlgebraicClosure ℚ)ˣ) : ℕ → (AlgebraicClosure ℚ)ˣ
  | 0 => base
  | k + 1 =>
    let prev := factorialRootSeq base k
    have hpow : ∃ y : AlgebraicClosure ℚ, y ^ (k + 2) = (prev : AlgebraicClosure ℚ) :=
      IsAlgClosed.exists_pow_nat_eq (prev : AlgebraicClosure ℚ) (Nat.succ_pos (k + 1))
    let y := hpow.choose
    have hy : y ^ (k + 2) = (prev : AlgebraicClosure ℚ) := hpow.choose_spec
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.succ_ne_zero (k + 1))] at hy
      exact prev.ne_zero hy.symm
    Units.mk0 y hy0

private lemma factorialRootSeq_pow_step (base : (AlgebraicClosure ℚ)ˣ) (k : ℕ) :
    factorialRootSeq base (k + 1) ^ (k + 2) = factorialRootSeq base k := by
  apply Units.ext
  change (factorialRootSeq base (k + 1) : AlgebraicClosure ℚ) ^ (k + 2) =
    (factorialRootSeq base k : AlgebraicClosure ℚ)
  dsimp only [factorialRootSeq]
  exact (IsAlgClosed.exists_pow_nat_eq (factorialRootSeq base k : AlgebraicClosure ℚ)
    (Nat.succ_pos (k + 1))).choose_spec

private lemma factorialRootSeq_pow_div (base : (AlgebraicClosure ℚ)ˣ) :
    ∀ a b : ℕ, a ≤ b →
      factorialRootSeq base b ^ ((b + 1).factorial / (a + 1).factorial) =
        factorialRootSeq base a := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Nat.div_self (Nat.factorial_pos _), pow_one]
  | succ k hak ih =>
    have hdvd : (a + 1).factorial ∣ (k + 1).factorial := Nat.factorial_dvd_factorial (Nat.add_le_add_right hak 1)
    have hfac : (k + 2).factorial / (a + 1).factorial =
        (k + 2) * ((k + 1).factorial / (a + 1).factorial) := by
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ hdvd]
    rw [hfac, pow_mul, factorialRootSeq_pow_step, ih]

private lemma factorialRootSeq_compat (base : (AlgebraicClosure ℚ)ˣ) (n r : ℕ+) :
    (factorialRootSeq base ((n * r : ℕ) - 1) ^ (((n * r : ℕ).factorial / (n * r : ℕ)))) ^ (r : ℕ) =
      factorialRootSeq base ((n : ℕ) - 1) ^ ((n : ℕ).factorial / (n : ℕ)) := by
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  have hnr1 : 1 ≤ (n * r : ℕ) := (n * r).pos
  have hle : (n : ℕ) - 1 ≤ (n * r : ℕ) - 1 := by
    exact Nat.sub_le_sub_right (Nat.le_mul_of_pos_right n r.pos) 1
  have hsub1 : (n : ℕ) - 1 + 1 = (n : ℕ) := Nat.sub_add_cancel hn1
  have hsub2 : (n * r : ℕ) - 1 + 1 = (n * r : ℕ) := Nat.sub_add_cancel hnr1
  have hdvd_nr : (n * r : ℕ) ∣ (n * r : ℕ).factorial := Nat.dvd_factorial (n * r).pos le_rfl
  have hdvd_n : (n : ℕ) ∣ (n : ℕ).factorial := Nat.dvd_factorial n.pos le_rfl
  have hdvd_fac : (n : ℕ).factorial ∣ (n * r : ℕ).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_right n r.pos)
  have hexp :
      ((n * r : ℕ).factorial / (n * r : ℕ)) * (r : ℕ) =
        ((n * r : ℕ).factorial / (n : ℕ).factorial) * ((n : ℕ).factorial / (n : ℕ)) := by
    have h1 : ((n * r : ℕ).factorial / (n * r : ℕ)) * (r : ℕ) * (n : ℕ) =
        (n * r : ℕ).factorial := by
      calc ((n * r : ℕ).factorial / (n * r : ℕ)) * (r : ℕ) * (n : ℕ)
          = ((n * r : ℕ).factorial / (n * r : ℕ)) * ((n : ℕ) * (r : ℕ)) := by ring
        _ = (n * r : ℕ).factorial := Nat.div_mul_cancel hdvd_nr
    have h2 : ((n * r : ℕ).factorial / (n : ℕ).factorial) * ((n : ℕ).factorial / (n : ℕ)) * (n : ℕ) =
        (n * r : ℕ).factorial := by
      rw [mul_assoc, Nat.div_mul_cancel hdvd_n, Nat.div_mul_cancel hdvd_fac]
    exact Nat.eq_of_mul_eq_mul_right n.pos (h1.trans h2.symm)
  rw [← pow_mul, hexp, pow_mul]
  have hdiv := factorialRootSeq_pow_div base ((n : ℕ) - 1) ((n * r : ℕ) - 1) hle
  rw [hsub1, hsub2] at hdiv
  rw [hdiv]

/-- Joint-hypothesis non-vacuity and sanity witness for §§IV.1.2.3–IV.1.2.5 over `F = H = ℚ`:
1. `ParameterInertia ℚ` (`I_z`) contains a nontrivial element `ζ ≠ 1` (with `ζ_2 = -1`);
2. `toScalarLift ℚ ℚ ζ ≠ 1` yet projects to `1 ∈ ℚˣ` under `ScalarLift.proj ℚ ℚ`;
3. `ScalarLift ℚ ℚ` (`\widetilde{D}`) contains a lift `γ` of the nontrivial scalar `-1 ∈ ℚˣ`;
4. `CommGroup.torsion ℚˣ` (`μ(ℚ)`) contains `-1 ≠ 1` (so `|μ(ℚ)| ≥ 2`). -/
theorem geometricGenericFibre_nonvacuous :
    (∃ ζ : ParameterInertia ℚ,
      ζ ≠ 1 ∧
      ParameterInertia.toScalarLift ℚ ℚ ζ ≠ 1 ∧
      ScalarLift.proj ℚ ℚ (ParameterInertia.toScalarLift ℚ ℚ ζ) = 1) ∧
    (∃ γ : ScalarLift ℚ ℚ, ScalarLift.proj ℚ ℚ γ = -1 ∧ γ ≠ 1) ∧
    ((-1 : ℚˣ) ∈ CommGroup.torsion ℚˣ ∧ (-1 : ℚˣ) ≠ 1) := by
  have hneg1_ne_one : (-1 : (AlgebraicClosure ℚ)ˣ) ≠ 1 := by
    intro h
    have hv : (-1 : AlgebraicClosure ℚ) = 1 := congrArg Units.val h
    have h2 : (2 : AlgebraicClosure ℚ) = 0 := by linear_combination -hv
    exact two_ne_zero h2
  -- Construct `γ` lifting `-1 ∈ ℚˣ` via `factorialRootSeq (-1)`
  let γ : ScalarLift ℚ ℚ :=
    { scalar := -1
      coord n := factorialRootSeq (-1) ((n : ℕ) - 1) ^ ((n : ℕ).factorial / (n : ℕ))
      coord_one := by
        change factorialRootSeq (-1) 0 ^ (Nat.factorial 1 / 1) =
          Units.map (groundToAlgClosure ℚ ℚ).toMonoidHom (-1)
        simp [factorialRootSeq]
      coord_pow n r := factorialRootSeq_compat (-1) n r }
  -- Construct `ζ ∈ I_z` with `ζ_n = γ.coord (2 * n) ^ 2`? Even cleaner: take `ζ_n = γ.coord n ^ 2`?
  -- No, `γ.coord 1 = -1` so `γ.coord 2 ^ 2 = -1`, hence `γ.coord n ^ 2` has `(γ.coord 1)^2 = 1`
  -- and `(γ.coord 2)^2 = -1 ≠ 1`!
  have hmap_neg1 : Units.map (groundToAlgClosure ℚ ℚ).toMonoidHom (-1 : ℚˣ) = -1 := by
    apply Units.ext
    change groundToAlgClosure ℚ ℚ (-1 : ℚ) = (-1 : AlgebraicClosure ℚ)
    rw [map_neg, map_one]
  let ζ : ParameterInertia ℚ :=
    { coord n :=
        ⟨γ.coord n ^ 2, by
          rw [mem_rootsOfUnity]
          have h1 := γ.coord_pow 1 n
          rw [one_mul] at h1
          calc (γ.coord n ^ 2) ^ (n : ℕ)
              = (γ.coord n ^ (n : ℕ)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
            _ = (γ.coord 1) ^ 2 := by rw [h1]
            _ = (-1 : (AlgebraicClosure ℚ)ˣ) ^ 2 := by
                rw [γ.coord_one]
                change (Units.map (groundToAlgClosure ℚ ℚ).toMonoidHom (-1 : ℚˣ)) ^ 2 = _
                rw [hmap_neg1]
            _ = 1 := by simp⟩
      compat n r := by
        change (γ.coord (n * r) ^ 2) ^ (r : ℕ) = γ.coord n ^ 2
        rw [← pow_mul, mul_comm 2 (r : ℕ), pow_mul, γ.coord_pow n r] }
  have hζ2 : (ζ.coord ⟨2, by omega⟩ : (AlgebraicClosure ℚ)ˣ) = -1 := by
    change γ.coord ⟨2, by omega⟩ ^ 2 = -1
    have h := γ.coord_pow 1 ⟨2, by omega⟩
    change γ.coord ⟨2, by omega⟩ ^ 2 = γ.coord 1 at h
    rw [h, γ.coord_one]
    exact hmap_neg1
  have hζ_ne : ζ ≠ 1 := by
    intro h
    have h2 : (ζ.coord ⟨2, by omega⟩ : (AlgebraicClosure ℚ)ˣ) = 1 := by rw [h]; rfl
    rw [hζ2] at h2
    exact hneg1_ne_one h2
  have hto_ne : ParameterInertia.toScalarLift ℚ ℚ ζ ≠ 1 := by
    intro h
    have h2 := congrArg (fun c : ScalarLift ℚ ℚ ↦ c.coord ⟨2, by omega⟩) h
    change (ζ.coord ⟨2, by omega⟩ : (AlgebraicClosure ℚ)ˣ) = 1 at h2
    rw [hζ2] at h2
    exact hneg1_ne_one h2
  have hγ_ne : γ ≠ 1 := by
    intro h
    have hs : (-1 : ℚˣ) = 1 := congrArg ScalarLift.scalar h
    have hv : (-1 : ℚ) = 1 := congrArg Units.val hs
    norm_num at hv
  refine ⟨⟨ζ, hζ_ne, hto_ne, rfl⟩, ⟨γ, rfl, hγ_ne⟩, ?_, ?_⟩
  · rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by omega, by simp⟩
  · intro h
    have hv : (-1 : ℚ) = 1 := congrArg Units.val h
    norm_num at hv

section JointArithmetic

private theorem rat_torsion_card : Nat.card (CommGroup.torsion ℚˣ) = 2 := by
  let a : CommGroup.torsion ℚˣ := ⟨-1, by
    rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by decide, neg_one_sq⟩⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨1, a, ?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
  · intro h
    have hv : (1 : ℚ) = -1 := congrArg (fun x : CommGroup.torsion ℚˣ ↦ (x.val : ℚ)) h
    norm_num at hv
  · have hx : IsOfFinOrder (x.val : ℚ) :=
      (Units.coeHom ℚ).isOfFinOrder ((CommGroup.mem_torsion _).mp x.property)
    rcases le_total (0 : ℚ) (x.val : ℚ) with h | h
    · exact Or.inl (Subtype.ext (Units.ext (hx.eq_one h)))
    · exact Or.inr (Subtype.ext (Units.ext (hx.eq_neg_one h)))

open Polynomial in
private theorem exists_primitive_cube_root_adjoin_finrank :
    ∃ ω : AlgebraicClosure ℚ, IsPrimitiveRoot ω 3 ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ {ω}) = 2 := by
  let p : ℚ[X] := X ^ 2 + X + 1
  have hdegree : p.degree = 2 := by
    simpa only [C_1, one_mul] using
      (degree_quadratic (b := (1 : ℚ)) (c := 1) (one_ne_zero : (1 : ℚ) ≠ 0))
  have hdeg : p.natDegree = 2 := natDegree_eq_of_degree_eq_some hdegree
  have hmonic : p.Monic := by
    simpa only [Monic, C_1, one_mul] using
      (leadingCoeff_quadratic (b := (1 : ℚ)) (c := 1) (one_ne_zero : (1 : ℚ) ≠ 0))
  have hirr : Irreducible p := by
    have hpone : p ≠ 1 := fun h ↦ by
      rw [h, natDegree_one] at hdeg
      omega
    refine (hmonic.irreducible_iff_lt_natDegree_lt hpone).mpr fun q _ hq hdvd ↦ ?_
    rw [hdeg, show Finset.Ioc 0 (2 / 2 : ℕ) = {1} from rfl, Finset.mem_singleton] at hq
    obtain ⟨x, hx⟩ := exists_root_of_natDegree_eq_one hq
    have hp := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans hdvd)
    have he : x ^ 2 + x + 1 = 0 := by
      simpa only [p, IsRoot.def, eval_add, eval_pow, eval_X, eval_one] using hp
    nlinarith only [he, sq_nonneg (2 * x + 1)]
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℚ (AlgebraicClosure ℚ))) (by
    rw [degree_map, hdegree]
    decide)
  have heval : aeval ω p = 0 := by
    simpa only [IsRoot.def, eval_map, aeval_def] using hω
  have hquad : ω ^ 2 + ω + 1 = 0 := by
    simpa only [p, map_add, map_pow, aeval_X, map_one] using heval
  have hcube : ω ^ 3 = 1 := by
    linear_combination (ω - 1) * hquad
  have hne : ω ≠ 1 := by
    intro h
    rw [h] at hquad
    norm_num at hquad
  have hprim : IsPrimitiveRoot ω 3 := IsPrimitiveRoot.iff_orderOf.mpr <|
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hcube)).resolve_left
      (fun h ↦ hne (orderOf_eq_one_iff.mp h))
  refine ⟨ω, hprim, ?_⟩
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ω),
    ← minpoly.eq_of_irreducible_of_monic hirr heval hmonic, hdeg]

-- Integrality of a base element descends along the injective map to the cover.
-- For the refined ring the constant coefficient would then be integral over ℤ.
private theorem cubic_half_plus {k : Type*} [Field k] [CharZero k]
    (E : CommAlgCat.FiniteEtale (HorizontalField k)) [Nontrivial E.obj] :
    let half := algebraMap (HorizontalField k) E.obj
        (algebraMap k (HorizontalField k) (2 : k)⁻¹)
    half ∈ modelPlus k (HorizontalField.powerSeriesSubring k) (op E) ∧
    half ∉ modelPlus k (refinedPlusSubring k) (op E) := by
  let half := algebraMap k (HorizontalField k) (2 : k)⁻¹
  let f := algebraMap (HorizontalField k) E.obj
  have hh : half ∈ HorizontalField.powerSeriesSubring k :=
    (HorizontalField.mem_powerSeriesSubring_iff k half).mpr ⟨_, rfl⟩
  constructor
  · exact isIntegral_algebraMap (x := (⟨f half, ⟨half, hh, rfl⟩⟩ :
      (HorizontalField.powerSeriesSubring k).map f))
  · intro hi
    let A := refinedPlusSubring k
    let B := A.map f
    let e := A.equivMapOfInjective f f.injective
    have he : B.subtype = (f.comp A.subtype).comp e.symm.toRingHom := by
      ext x
      exact (congrArg Subtype.val (e.apply_symm_apply x)).symm
    have hi' : B.subtype.IsIntegralElem (f half) := hi
    rw [he] at hi'
    have hA : IsIntegral A half := (hi'.of_comp).of_map f.injective
    have hmem := (mem_refinedPlusSubring_iff k half).mp
      (refinedPlusSubring_isIntegrallyClosed k half hA)
    have h₀ : IsIntegral ℤ ((2 : k)⁻¹) := by
      have hc := hmem.2
      change (HorizontalField.toLaurentSeries k
        (HorizontalField.ofPowerSeries k (PowerSeries.C ((2 : k)⁻¹)))).coeff 0 ∈ _ at hc
      rwa [ofPowerSeries_coeff_zero, PowerSeries.coeff_zero_C] at hc
    have hq : IsIntegral ℤ ((2 : ℚ)⁻¹) := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (B := k)).mp
      simpa only [map_inv₀, map_ofNat] using h₀
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
      have hn' : (n : ℚ) = (2 : ℚ)⁻¹ := hn
      rw [hn']
      norm_num
    have hz : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega

end JointArithmetic

section JointMovement

local notation "k" => AlgebraicClosure ℚ
local notation "A" => HorizontalField ℚ
local notation "K" => HorizontalField k

@[instance_reducible] private def geomFiberAlgebra (Ω : Type) [Field Ω] [Algebra K Ω] : Algebra K Ω :=
  ((algebraMap K Ω).comp (HorizontalField.map (algebraMap k k))).toAlgebra

-- A fixed point intertwines the action on its source with the Puiseux automorphism.
private theorem geomLift_fixed_eval {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (r : CompatibleZRoots k Ω) (δ : ScalarLift ℚ ℚ) (E : EquivariantGenericCover ℚ k)
    (x : (genericFiberFunctor ℚ ℚ k Ω).obj E) (d : E.alg.obj) (v : puiseuxField r)
    (hv : algHomWith_toRingHom (geomFiberAlgebra Ω) x d = (v : Ω))
    (h : (scalarLiftToGeomPi ℚ ℚ Ω r δ).asIso.hom.app E x = x) :
    algHomWith_toRingHom (geomFiberAlgebra Ω) x (E.act δ.scalar d) =
      (puiseuxAut ℚ ℚ r δ v : Ω) := by
  have he := congrArg (fun y : (genericFiberFunctor ℚ ℚ k Ω).obj E ↦
    algHomWith_toRingHom (geomFiberAlgebra Ω) y d) h
  let w : puiseuxField r := ⟨algHomWith_toRingHom (geomFiberAlgebra Ω) x (E.act δ.scalar d),
    finiteEtale_algHom_mem_puiseuxField ℚ r E.alg x _⟩
  have hw : (puiseuxAut ℚ ℚ r δ).symm w = v := Subtype.ext (he.trans hv)
  exact congrArg (fun t : puiseuxField r ↦ (t : Ω)) ((puiseuxAut ℚ ℚ r δ).symm_apply_eq.mp hw)

-- Starting the factorial tower at a primitive cube root and cubing each coordinate
-- gives an inertia element whose third coordinate is the original root.
private theorem cubic_inertia (ω : k) (hω : IsPrimitiveRoot ω 3) :
    ∃ ζ : ParameterInertia ℚ, ((ζ.coord 3 : kˣ) : k) = ω := by
  let a : kˣ := Units.mk0 ω (hω.ne_zero (by decide))
  let b (n : ℕ+) := factorialRootSeq a ((n : ℕ) - 1) ^ ((n : ℕ).factorial / (n : ℕ))
  have hb (n r : ℕ+) : b (n * r) ^ (r : ℕ) = b n := factorialRootSeq_compat a n r
  have hp (n : ℕ+) : b n ^ (n : ℕ) = a := by
    have h := hb 1 n
    rw [one_mul] at h
    exact h.trans (pow_one a)
  refine ⟨{ coord := fun n ↦ ⟨b n ^ 3, ?_⟩, compat := ?_ }, ?_⟩
  · rw [mem_rootsOfUnity, ← pow_mul, mul_comm, pow_mul, hp]
    exact Units.ext hω.pow_eq_one
  · intro n r
    change (b (n * r) ^ 3) ^ (r : ℕ) = b n ^ 3
    rw [← pow_mul, mul_comm 3, pow_mul, hb]
  · exact congrArg Units.val (hp 3)

private theorem cubic_inertia_moves {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (r : CompatibleZRoots k Ω) (E : EquivariantGenericCover ℚ k)
    (e : E.alg.obj ≃ₐ[K] AdjoinRoot
      (Polynomial.X ^ 3 - Polynomial.C (HorizontalField.ofPowerSeries k PowerSeries.X)))
    (ζ : ParameterInertia ℚ) (hζ : ((ζ.coord 3 : kˣ) : k) ≠ 1) :
    ∃ x : (genericFiberFunctor ℚ ℚ k Ω).obj E, (inertiaToGeomPi ℚ ℚ Ω r ζ).asIso.hom.app E x ≠ x := by
  let z := HorizontalField.ofPowerSeries k PowerSeries.X
  let f := Polynomial.X ^ 3 - Polynomial.C z
  have hr : r.root 3 ^ 3 = algebraMap K Ω z := by
    have h := r.root_pow 1 3
    rw [one_mul, r.root_one] at h
    exact h
  have hne : r.root 3 ≠ 0 := by
    have hi : Function.Injective (HorizontalField.ofPowerSeries k) :=
      fun _ _ h ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k) h
    intro h
    rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hr
    have hz : z ≠ 0 := (map_ne_zero_iff _ hi).mpr PowerSeries.X_ne_zero
    exact ((map_ne_zero (algebraMap K Ω)).mpr hz) hr.symm
  let i := (geomFiberAlgebra Ω).algebraMap
  have hf : f.eval₂ i (r.root 3) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hr]
    refine sub_eq_zero.mpr (congrArg (algebraMap K Ω)
      (show z = HorizontalField.map (algebraMap k k) z from ?_))
    apply (HorizontalField.toLaurentSeries k).injective
    ext n
    rfl
  let φ := AdjoinRoot.lift i (r.root 3) hf
  let x : (genericFiberFunctor ℚ ℚ k Ω).obj E := mkAlgHomWith (geomFiberAlgebra Ω)
    (φ.comp e.toRingEquiv.toRingHom) fun t ↦ by
      change φ (e (algebraMap K E.alg.obj t)) = i t
      rw [e.commutes]
      exact AdjoinRoot.lift_of hf
  let d := e.symm (AdjoinRoot.root f)
  let v : puiseuxField r := ⟨r.root 3, le_iSup (fun m : ℕ+ ↦
    IntermediateField.adjoin K {r.root m}) 3 (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩
  have hx : algHomWith_toRingHom (geomFiberAlgebra Ω) x d = r.root 3 :=
    (congrArg φ (e.apply_symm_apply (AdjoinRoot.root f))).trans (AdjoinRoot.lift_root hf)
  refine ⟨x, fun h ↦ ?_⟩
  let δ := ParameterInertia.toScalarLift ℚ ℚ ζ
  have hδ := (geomLift_fixed_eval r δ E x d v hx h).trans ((puiseuxAut_spec ℚ ℚ r δ).2 3)
  rw [show δ.scalar = 1 from rfl, E.act_one, hx] at hδ
  apply hζ
  apply (algebraMap k K).injective
  apply (algebraMap K Ω).injective
  rw [map_one, map_one]
  exact mul_right_cancel₀ hne (hδ.symm.trans (one_mul _).symm)

private def finiteSignKernel : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ) :=
  .ofSubgroup (Units.map (signHom : ℚ →*₀ SignType).toMonoidHom).ker

private theorem neg_one_not_mem_signKernel :
    QuotientGroup.mk (s := finiteSignKernel.toSubgroup) (-1 : ℚˣ) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff, finiteSignKernel, FiniteIndexNormalSubgroup.toSubgroup_ofSubgroup,
    MonoidHom.mem_ker]
  intro h
  have hv := congrArg Units.val h
  change SignType.sign (-1 : ℚ) = 1 at hv
  rw [sign_eq_neg_one_iff.mpr (show (-1 : ℚ) < 0 by norm_num)] at hv
  exact (by decide : (-1 : SignType) ≠ 1) hv

-- The regular action on the sheets of the constant integral cover.
private def scalarQuotientIntegralAction (N : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ)) :
    Action (CommAlgCat.FiniteEtale (𝓞 ℚ))ᵒᵖ ℚˣ := by
  let Q := (GrpCat.of ℚˣ) ⧸ N.toSubgroup
  let R := 𝓞 ℚ
  let B := CommAlgCat.FiniteEtale.of R (Q → R)
  let mapSheet (a : ℚˣ) : B.obj →ₐ[R] B.obj :=
    { toFun := fun f q ↦ f (QuotientGroup.mk a * q)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let μ (f : B.obj →ₐ[R] B.obj) := End.of
    (CommAlgCat.FiniteEtale.ofHom (R := R) (S := Q → R) (T := Q → R) f).op
  refine ⟨op B, { toFun := fun a ↦ μ (mapSheet a), map_one' := ?_, map_mul' := ?_ }⟩
  · have h : mapSheet 1 = AlgHom.id R B.obj := by
      refine AlgHom.ext fun f ↦ funext fun q ↦ ?_
      change f (QuotientGroup.mk (1 : ℚˣ) * q) = f q
      rw [QuotientGroup.mk_one, one_mul]
    exact congrArg μ h
  · intro a b
    have h : mapSheet (a * b) = (mapSheet b).comp (mapSheet a) := by
      refine AlgHom.ext fun f ↦ funext fun q ↦ ?_
      change f (QuotientGroup.mk (a * b) * q) = f (QuotientGroup.mk a * (QuotientGroup.mk b * q))
      rw [QuotientGroup.mk_mul, mul_assoc]
    exact congrArg μ h

private theorem geomLift_moves_sheet {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (r : CompatibleZRoots k Ω) (δ : ScalarLift ℚ ℚ) (E : EquivariantGenericCover ℚ k)
    (y : (genericFiberFunctor ℚ ℚ k Ω).obj E) (d : E.alg.obj)
    (h0 : algHomWith_toRingHom (geomFiberAlgebra Ω) y d = 0)
    (h1 : algHomWith_toRingHom (geomFiberAlgebra Ω) y (E.act δ.scalar d) = 1) :
    (scalarLiftToGeomPi ℚ ℚ Ω r δ).asIso.hom.app E y ≠ y := by
  intro h
  have he := geomLift_fixed_eval r δ E y d 0 h0 h
  rw [h1, map_zero] at he
  exact one_ne_zero he

private theorem scalarProj_ne_of_move {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (r : CompatibleZRoots k Ω) (δ : ScalarLift ℚ ℚ) (N : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ))
    (hδ : QuotientGroup.mk (s := N.toSubgroup) δ.scalar ≠ 1) :
    genericPiToScalar ℚ ℚ k Ω (scalarLiftToGeomPi ℚ ℚ Ω r δ) ≠ 1 := by
  classical
  let E := scalarQuotientCover ℚ k N
  let γ := scalarLiftToGeomPi ℚ ℚ Ω r δ
  let y : (genericFiberFunctor ℚ ℚ k Ω).obj E :=
    let _ := geomFiberAlgebra Ω
    (Algebra.ofId K Ω).comp (Pi.evalAlgHom K _ 1)
  let d : E.alg.obj := fun q ↦ if q = QuotientGroup.mk δ.scalar then 1 else 0
  have h0 : algHomWith_toRingHom (geomFiberAlgebra Ω) y d = 0 := by
    change (geomFiberAlgebra Ω).algebraMap (if 1 = QuotientGroup.mk δ.scalar then 1 else 0) = 0
    rw [ite_eq_right hδ.symm, map_zero]
  have h1 : algHomWith_toRingHom (geomFiberAlgebra Ω) y (E.act δ.scalar d) = 1 := by
    change (geomFiberAlgebra Ω).algebraMap (zScaleEquiv _ (d (QuotientGroup.mk δ.scalar * 1))) = 1
    rw [mul_one]
    simp only [d, ↓reduceIte, map_one]
  intro h
  apply geomLift_moves_sheet r δ E y d h0 h1
  have hs := genericPiToScalar_spec ℚ ℚ k Ω γ N
  rw [h] at hs
  exact hs

private theorem genericToIntegralPi_ne_of_move {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (Y : EquivariantFiniteEtaleCover M)
    (y : (genericFiberFunctor ℚ ℚ k Ω).obj ((restrictIntegralToGeneric M k).obj Y))
    (γ : Aut (genericFiberFunctor ℚ ℚ k Ω))
    (hmove : γ.asIso.hom.app ((restrictIntegralToGeneric M k).obj Y) y ≠ y) :
    genericToIntegralPi M k Ω γ ≠ 1 := by
  let _ : Algebra A Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let T := restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c
  let a := (horizontalToGenericFiberIso M Ω).app Y
  let b := (genericFiberBaseChangeIso ℚ ℚ ℚ k Ω).app (T.obj Y)
  let i := a ≪≫ b
  intro h
  have hh := congrArg (fun σ : Aut (horizontalFiberFunctor M Ω) ↦
    σ.asIso.hom.app Y (i.inv y)) h
  apply hmove
  have hi (z : (genericFiberFunctor ℚ ℚ k Ω).obj ((restrictIntegralToGeneric M k).obj Y)) :
      i.hom (i.inv z) = z :=
    congrArg (fun f ↦ f z) i.inv_hom_id
  change i.inv (γ.asIso.hom.app ((restrictIntegralToGeneric M k).obj Y) (i.hom (i.inv y))) =
    i.inv y at hh
  rw [hi] at hh
  exact (hi _).symm.trans ((congrArg i.hom hh).trans (hi y))

private theorem lifted_scalar_moves_integral {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (r : CompatibleZRoots k Ω) (δ : ScalarLift ℚ ℚ) (N : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ))
    (hδ : QuotientGroup.mk (s := N.toSubgroup) δ.scalar ≠ 1) :
    ∃ (Y : EquivariantFiniteEtaleCover M)
      (y : (genericFiberFunctor ℚ ℚ k Ω).obj ((restrictIntegralToGeneric M k).obj Y)),
      (scalarLiftToGeomPi ℚ ℚ Ω r δ).asIso.hom.app ((restrictIntegralToGeneric M k).obj Y) y ≠ y := by
  classical
  let Q := (GrpCat.of ℚˣ) ⧸ N.toSubgroup
  let B := 𝓞 ℚ
  let P := scalarQuotientIntegralAction N
  let Y := pullbackToQuotientObj M P
  let HE := (restrictToHorizontal M).obj Y
  let GE := (horizontalToArithmeticGeneric c).obj HE
  let E := (restrictIntegralToGeneric M k).obj Y
  let _ : Algebra B A := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let _ : Algebra A K := (HorizontalField.map (algebraMap ℚ k)).toAlgebra
  let _ : Algebra A Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let _ : Algebra B Ω := ((algebraMap A Ω).comp (algebraMap B A)).toAlgebra
  have : IsScalarTower B A Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let x : HE.alg.obj →ₐ[A] Ω := Algebra.TensorProduct.liftEquivRight B A (Q → B) Ω
    ((Algebra.ofId B Ω).comp (Pi.evalAlgHom B _ 1))
  let a := (horizontalToGenericFiberIso M Ω).app Y
  let b := (genericFiberBaseChangeIso ℚ ℚ ℚ k Ω).app GE
  let y : (genericFiberFunctor ℚ ℚ k Ω).obj E := (a ≪≫ b).hom x
  refine ⟨Y, y, ?_⟩
  -- Evaluate at the identity sheet. The characteristic function of the translated
  -- sheet changes from zero to one, even after both changes of scalars.
  let d (q : Q) : B := if q = QuotientGroup.mk δ.scalar then 1 else 0
  let v (p : Q → B) := (1 : A) ⊗ₜ[B] p
  let w (p : Q → B) : E.alg.obj := (1 : K) ⊗ₜ[A] (LogCoordAlg.mk (v p) : LogCoordAlg c HE)
  have hy (p : Q → B) : algHomWith_toRingHom (geomFiberAlgebra Ω) y (w p) = algebraMap B Ω (p 1) := by
    change (geomFiberAlgebra Ω).algebraMap 1 * x (v p) = _
    rw [map_one, one_mul]
    change algebraMap A Ω 1 * algebraMap B Ω (p 1) = _
    rw [map_one, one_mul]
  have hact : E.act δ.scalar (w d) =
      w (fun q ↦ d (QuotientGroup.mk δ.scalar * q)) := by
    have hHE : HE.act δ.scalar (v d) = v (fun q ↦ d (QuotientGroup.mk δ.scalar * q)) := by
      refine (restrictToHorizontal_obj_act M Y δ.scalar (v d)).trans ?_
      exact congrArg (fun t : A ↦ t ⊗ₜ[B] (fun q : Q ↦ d (QuotientGroup.mk δ.scalar * q)))
        (map_one (horizontalActionTestHom M δ.scalar).hom.toRingHom)
    refine (genericBaseChangeAct_tmul ℚ GE δ.scalar (1 : K) (LogCoordAlg.mk (v d))).trans ?_
    rw [map_one]
    exact congrArg (fun t : HE.alg.obj ↦ (1 : K) ⊗ₜ[A] (LogCoordAlg.mk t : LogCoordAlg c HE)) hHE
  apply geomLift_moves_sheet r δ E y (w d)
  · rw [hy d, show d 1 = 0 from ite_eq_right hδ.symm, map_zero]
  · rw [hact]
    refine (hy (fun q ↦ d (QuotientGroup.mk δ.scalar * q))).trans ?_
    rw [mul_one, show d (QuotientGroup.mk δ.scalar) = 1 from ite_eq_left rfl, map_one]

end JointMovement

/-- Paper: Complete IV.1.2.1–5, pp. 379–383. A single rational ground model supports the
generic point, the cubic cover with a fibre moved by parameter inertia, and an integral
cover with a geometric fibre on which a scalar quotient can be detected. -/
theorem jointGeneric :
    let k := AlgebraicClosure ℚ
    let Ω := AlgebraicClosure (HorizontalField k)
    let z := HorizontalField.ofPowerSeries k PowerSeries.X
    let polynomial := Polynomial.X ^ 3 - Polynomial.C z
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (H' : IntermediateField ℚ k) (_ : FiniteDimensional ℚ H')
      (r : CompatibleZRoots k Ω) (E : EquivariantGenericCover ℚ k)
      (_ : E.alg.obj ≃ₐ[HorizontalField k] AdjoinRoot polynomial)
      (ζ : ParameterInertia ℚ) (x : (genericFiberFunctor ℚ ℚ k Ω).obj E)
      (Y : EquivariantFiniteEtaleCover M),
      Module.finrank ℚ H' = 2 ∧ Nat.card (CommGroup.torsion ℚˣ) = 2 ∧
      (genericPoint M ℚ).coord 1 ≠ 0 ∧
      equivariantAnalyticModel ℚ k (refinedPlusSubring k) E ∧
      equivariantAnalyticModel ℚ k (HorizontalField.powerSeriesSubring k) E ∧
      (let half := algebraMap (HorizontalField k) E.alg.obj
          (algebraMap k (HorizontalField k) (2 : k)⁻¹)
       half ∈ modelPlus k (HorizontalField.powerSeriesSubring k) (op E.alg) ∧
       half ∉ modelPlus k (refinedPlusSubring k) (op E.alg)) ∧
      (inertiaToGeomPi ℚ ℚ Ω r ζ).asIso.hom.app E x ≠ x ∧
      ∃ (y : (genericFiberFunctor ℚ ℚ k Ω).obj ((restrictIntegralToGeneric M k).obj Y))
        (γ : Aut (genericFiberFunctor ℚ ℚ k Ω)),
        genericPiToScalar ℚ ℚ k Ω γ ≠ 1 ∧ genericToIntegralPi M k Ω γ ≠ 1 ∧
        γ.asIso.hom.app ((restrictIntegralToGeneric M k).obj Y) y ≠ y := by
  let k := AlgebraicClosure ℚ
  let Ω := AlgebraicClosure (HorizontalField k)
  obtain ⟨g, c, M, -, -, hpt, -⟩ := rational_perfectedDisc_nonvacuous
  have hgpt : (genericPoint M ℚ).coord 1 ≠ 0 := by
    intro h
    have hz : ((genericPoint M ℚ).coord 1 : HorizontalField ℚ) = 0 := h
    apply hpt
    exact ((horizontalLogEquiv_spec M).2.2 1).symm.trans
      ((congrArg (horizontalLogEquiv c) hz).trans (map_zero _))
  obtain ⟨ω, hω, hH'⟩ := exists_primitive_cube_root_adjoin_finrank
  let H' := IntermediateField.adjoin ℚ {ω}
  have hfin : FiniteDimensional ℚ H' :=
    Module.finite_of_finrank_pos (hH'.symm ▸ (by decide : 0 < 2))
  obtain ⟨r⟩ := exists_compatibleZRoots k Ω
  obtain ⟨b, hb⟩ := exists_rat_cubeRoot_hom
  obtain ⟨E, e, -, -⟩ := ratCubeRootCover_no_numberField_descent b hb
  obtain ⟨ζ, hζ⟩ := cubic_inertia ω hω
  obtain ⟨x, hx⟩ := cubic_inertia_moves r E e ζ (hζ.trans_ne (hω.ne_one (by decide)))
  have : Nontrivial E.alg.obj := (algHomWith_toRingHom (geomFiberAlgebra Ω) x).domain_nontrivial
  obtain ⟨hR, hO⟩ := (equivariant_refined_restriction ℚ k).1 E
  obtain ⟨δ, hδ, -⟩ := geometricGenericFibre_nonvacuous.2.1
  have hq : QuotientGroup.mk (s := finiteSignKernel.toSubgroup) δ.scalar ≠ 1 := by
    rw [show δ.scalar = -1 from hδ]
    exact neg_one_not_mem_signKernel
  obtain ⟨Y, y, hy⟩ := lifted_scalar_moves_integral M Ω r δ finiteSignKernel hq
  let γ := scalarLiftToGeomPi ℚ ℚ Ω r δ
  exact ⟨g, c, M, H', hfin, r, E, e, ζ, x, Y, hH', rat_torsion_card, hgpt, hR, hO,
    cubic_half_plus E.alg, hx, y, γ, scalarProj_ne_of_move r δ finiteSignKernel hq,
    genericToIntegralPi_ne_of_move M Ω Y y γ hy, hy⟩

end NonVacuityWitness

end Masullo.PartIV.Chapter1
