module

public import Masullo.PartIV.Chapter1.LocalGlobalCharacter
import Masullo.PartIV.Chapter1.LocalGlobalFull_Imports

/-! Complete §IV.1.7 (2026-12-13), classifying covers and the full global group, pp. 396–397. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalGlobalComparison

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped CategoryTheory.PreGaloisCategory TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Ehat" => ScalarGlobalCFT.Hat Eˣ
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "ΠB" => Gal((maximalUnramifiedExtension H) / H)

local notation "ιD" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ)
local notation "ιv" => Units.map (RingHom.toMonoidHom (algebraMap F E))

/-- Paper: Complete IV.1.7.3, p. 396. A continuous homomorphism to Fˣ
with the discrete topology. The domain has the ordinary local topology. -/
structure DiscreteMap (v : HeightOneSpectrum (𝓞 F)) where
  hom : (v.adicCompletion F)ˣ →* Fˣ
  continuous : @Continuous _ Fˣ inferInstance ⊥ hom

variable {A : ClosureData D} {p : Points M A}

section Classifying

variable (α : DiscreteMap D.v)

/-- The map to the discrete completion is continuous on local scalars. -/
theorem DiscreteMap.continuous_eta :
    Continuous (fun b : Eˣ ↦ ιD (α.hom b)) := by
  let _ : TopologicalSpace Fˣ := ⊥
  have h : Continuous (fun a : Fˣ ↦ ιD a) := continuous_bot
  exact h.comp α.continuous

/-- Paper: Complete (IV.1.7.3.1), p. 396. Extend α to the continuous
completion of Eˣ and the abstract profinite completion of D. -/
def alphaHat : Ehat →ₜ* Dhat :=
  ScalarGlobalCFT.lift
    ⟨(ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Fˣ)).hom.comp α.hom,
      DiscreteMap.continuous_eta (D := D) α⟩

/-- Paper: Complete (IV.1.7.3.1), p. 396. Evaluation of the completed homomorphism on local scalars. -/
theorem alphaHat_apply (b : Eˣ) : alphaHat (D := D) α (ScalarGlobalCFT.eta Eˣ b) =
    ιD (α.hom b) := by
  exact ScalarGlobalCFT.lift_eta _ b

/-- Paper: Complete IV.1.7.3, p. 396. Pullback from the classifying stack
of D over B in its finite étale presentation. Every test sees base change
from B through V, and the descent map on the coefficient algebra is the
given D-action evaluated on α(a). The last condition specifies morphisms. -/
structure ClassifyingPullback (M : IntegralModel c) (α : DiscreteMap D.v) where
  functor : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ ⥤ Cover M (Z D)
  inc : ∀ P (U : X M (integral D)), P.V.unop.obj →+* ((functor.obj P).alg U).obj
  baseChange : ∀ P (U : X M (integral D)),
    letI := (U.toV.comp (algebraMap (𝓞 H) V)).toAlgebra
    ∃ i : (U.test.carrier ⊗[𝓞 H] P.V.unop.obj) ≃ₐ[U.test.carrier] ((functor.obj P).alg U).obj,
      ∀ t, i (1 ⊗ₜ[𝓞 H] t) = inc P U t
  action : ∀ P {U W : X M (integral D)} (f : LocalCompletion.Arrow (Z D) U W)
    (t : P.V.unop.obj), (functor.obj P).pull f (inc P U t) =
      inc P W ((P.ρ (α.hom f.a)).asHom.unop.hom t)
  natural : ∀ {P Q} (f : P ⟶ Q) (U : X M (integral D)) (t : Q.V.unop.obj),
    (functor.map f).app U (inc Q U t) = inc P U (f.hom.unop.hom t)

section

open Algebra.TensorProduct

local notation "B" => 𝓞 H

private theorem classifying_tensor_ext {R S T U : Type*}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U] [Algebra R S] [Algebra R T]
    {f g : S ⊗[R] T →+* U} (h : ∀ s t, f (s ⊗ₜ[R] t) = g (s ⊗ₜ[R] t)) : f = g := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s t => exact h s t
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem classifying_base {U W : X M (Z D).base} (f : Arrow (Z D) U W) :
    f.φ.toRingHom.comp (U.toV.comp (algebraMap B V)) =
      W.toV.comp (algebraMap B V) := by
  have h : f.φ.toRingHom.comp U.coeff = W.coeff := f.coeff
  rw [← U.comm, ← W.comm, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]

@[reducible] private def classifyingFamily (P : Action (CommAlgCat.FiniteEtale.{0} B)ᵒᵖ Fˣ) : Family M (Z D) where
  alg U :=
    letI := (U.toV.comp (algebraMap B V)).toAlgebra
    CommAlgCat.FiniteEtale.of U.test.carrier (U.test.carrier ⊗[B] P.V.unop.obj)
  pull {U W} f :=
    letI := (U.toV.comp (algebraMap B V)).toAlgebra
    letI := (W.toV.comp (algebraMap B V)).toAlgebra
    let ρ := (P.ρ (α.hom f.a)).asHom.unop.hom.hom
    mapRingHom (RingHom.id B) f.φ.toRingHom ρ.toRingHom
      (classifying_base f) ρ.comp_algebraMap

private theorem classifyingFamily_tmul (P : Action (CommAlgCat.FiniteEtale.{0} B)ᵒᵖ Fˣ) {U W : X M (Z D).base}
    (f : Arrow (Z D) U W) (b : U.test.carrier) (t : P.V.unop.obj) :
    letI := (U.toV.comp (algebraMap B V)).toAlgebra
    letI := (W.toV.comp (algebraMap B V)).toAlgebra
    (classifyingFamily α P).pull f (b ⊗ₜ[B] t) =
      f.φ.toRingHom b ⊗ₜ[B] (P.ρ (α.hom f.a)).asHom.unop.hom t := by
  let _ := (U.toV.comp (algebraMap B V)).toAlgebra
  let _ := (W.toV.comp (algebraMap B V)).toAlgebra
  let ρ := (P.ρ (α.hom f.a)).asHom.unop.hom.hom
  exact mapRingHom_tmul (RingHom.id B) f.φ.toRingHom ρ.toRingHom
    (classifying_base f) ρ.comp_algebraMap b t

private theorem classifyingFamily_cartesian (P : Action (CommAlgCat.FiniteEtale.{0} B)ᵒᵖ Fˣ) {U W : X M (Z D).base}
    (f : Arrow (Z D) U W) :
    Cartesian (R := (classifyingFamily α P).alg U) (S := (classifyingFamily α P).alg W)
      f ((classifyingFamily α P).pull f) := by
  let _ := (U.toV.comp (algebraMap B V)).toAlgebra
  let _ := (W.toV.comp (algebraMap B V)).toAlgebra
  let _ := f.φ.toRingHom.toAlgebra
  let _ : IsScalarTower B U.test.carrier W.test.carrier :=
    IsScalarTower.of_algebraMap_eq' (classifying_base f).symm
  let ρ := ((P.ρAut (α.hom f.a)).asIso.unop)
  let e : P.V.unop.obj ≃ₐ[B] P.V.unop.obj :=
    AlgEquiv.ofAlgHom ρ.hom.hom.hom ρ.inv.hom.hom
      (congrArg (fun h : P.V.unop ⟶ P.V.unop ↦ h.hom.hom) ρ.inv_hom_id)
      (congrArg (fun h : P.V.unop ⟶ P.V.unop ↦ h.hom.hom) ρ.hom_inv_id)
  refine ⟨(cancelBaseChange B U.test.carrier W.test.carrier W.test.carrier P.V.unop.obj).trans
    (congr (AlgEquiv.refl : W.test.carrier ≃ₐ[W.test.carrier] W.test.carrier) e), ?_⟩
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b t =>
      rw [AlgEquiv.trans_apply, cancelBaseChange_tmul, congr_apply, Algebra.TensorProduct.map_tmul,
        classifyingFamily_tmul α P f b t, Algebra.smul_def, mul_one]
      rfl
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

private theorem classifyingFamily_continuous (P : Action (CommAlgCat.FiniteEtale.{0} B)ᵒᵖ Fˣ) :
    (classifyingFamily (M := M) α P).ContinuousAction := by
  intro U S z
  let _ := (U.toV.comp (algebraMap B V)).toAlgebra
  let _ : TopologicalSpace (U.test.carrier ⊗[B] P.V.unop.obj) :=
    moduleTopology U.test.carrier (U.test.carrier ⊗[B] P.V.unop.obj)
  let _ := ModuleTopology.continuousAdd U.test.carrier (U.test.carrier ⊗[B] P.V.unop.obj)
  let _ := ModuleTopology.continuousSMul U.test.carrier (U.test.carrier ⊗[B] P.V.unop.obj)
  induction z using TensorProduct.inductionOn with
  | tmul b t =>
      let _ : TopologicalSpace Fˣ := ⊥
      have hc : Continuous (fun a : S.group ↦ α.hom (S.act a).a) := by
        have hv : Continuous (fun a : S.group ↦ a.val.val) :=
          continuous_subtypeVal.comp continuous_subtypeVal
        exact (α.continuous.comp hv).congr fun a ↦ congrArg α.hom (S.scalar a).symm
      have ht : Continuous (fun d : Fˣ ↦
          (1 : U.test.carrier) ⊗ₜ[B] (P.ρ d).asHom.unop.hom t) := continuous_bot
      refine ((S.continuous b).smul (ht.comp hc)).congr fun a ↦ ?_
      calc
        _ = (S.act a).φ.toRingHom b ⊗ₜ[B] (P.ρ (α.hom (S.act a).a)).asHom.unop.hom t := by
          exact (TensorProduct.smul_tmul' _ (1 : U.test.carrier) _).trans
            (congrArg (fun b' ↦ b' ⊗ₜ[B] _) (mul_one _))
        _ = _ := (classifyingFamily_tmul α P (S.act a) b t).symm
  | add x y hx hy =>
      exact (hx.add hy).congr fun a ↦ (map_add ((classifyingFamily α P).pull (S.act a)) x y).symm

@[reducible] private def classifyingCover (P : Action (CommAlgCat.FiniteEtale.{0} B)ᵒᵖ Fˣ) : Cover M (Z D) where
  toFamily := classifyingFamily α P
  descent :=
    { cartesian := classifyingFamily_cartesian α P
      identity := by
        intro U f ha hφ
        let _ := (U.toV.comp (algebraMap B V)).toAlgebra
        apply classifying_tensor_ext
        intro b t
        rw [classifyingFamily_tmul α P f b t, ha, map_one, map_one, End.one_asHom, hφ]
        rfl
      composition := by
        intro U W T f h j ha hφ
        let _ := (U.toV.comp (algebraMap B V)).toAlgebra
        let _ := (W.toV.comp (algebraMap B V)).toAlgebra
        let _ := (T.toV.comp (algebraMap B V)).toAlgebra
        apply classifying_tensor_ext
        intro b t
        rw [RingHom.comp_apply, classifyingFamily_tmul α P j b t,
          classifyingFamily_tmul α P f b t, classifyingFamily_tmul α P h,
          ha, map_mul, map_mul, End.mul_asHom, unop_comp, hφ]
        rfl
      continuous := classifyingFamily_continuous α P }

private def classifyingFunctor : Action (CommAlgCat.FiniteEtale.{0} B)ᵒᵖ Fˣ ⥤ Cover M (Z D) where
  obj P := classifyingCover α P
  map {P Q} g :=
    { app U :=
        letI := (U.toV.comp (algebraMap B V)).toAlgebra
        Algebra.TensorProduct.map (AlgHom.id _ _) g.hom.unop.hom.hom
      natural := by
        intro U W a z
        let _ := (U.toV.comp (algebraMap B V)).toAlgebra
        let _ := (W.toV.comp (algebraMap B V)).toAlgebra
        induction z using TensorProduct.inductionOn with
        | tmul b t =>
            rw [classifyingFamily_tmul α Q a b t, Algebra.TensorProduct.map_tmul,
              Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply,
              classifyingFamily_tmul α P a]
            exact congrArg (a.φ.toRingHom b ⊗ₜ[B] ·) <|
              DFunLike.congr_fun (congrArg (fun k : P.V ⟶ Q.V ↦ k.unop.hom.hom)
                (g.comm (α.hom a.a)).symm) t
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy] }
  map_id P := by
    apply Cover.Hom.ext
    funext U
    let _ := (U.toV.comp (algebraMap B V)).toAlgebra
    apply AlgHom.toRingHom_injective
    apply classifying_tensor_ext
    intro b t
    exact Algebra.TensorProduct.map_tmul _ _ b t
  map_comp f g := by
    apply Cover.Hom.ext
    funext U
    let _ := (U.toV.comp (algebraMap B V)).toAlgebra
    apply AlgHom.toRingHom_injective
    apply classifying_tensor_ext
    intro b t
    simp only [RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl

end

/-- Paper: Complete IV.1.7.3, p. 396. Extension of structure group and change of coefficients give the indicated functor. -/
theorem classifying_nonempty (M : IntegralModel c) :
    Nonempty (ClassifyingPullback (D := D) M α) := by
  refine ⟨{ functor := classifyingFunctor α
            inc := fun P U ↦ letI := (U.toV.comp (algebraMap (𝓞 H) V)).toAlgebra
                             Algebra.TensorProduct.includeRight.toRingHom
            baseChange := fun P U ↦ ⟨AlgEquiv.refl, fun _ ↦ rfl⟩
            action := ?_
            natural := ?_ }⟩
  · intro P U W f t
    let _ := (U.toV.comp (algebraMap (𝓞 H) V)).toAlgebra
    let _ := (W.toV.comp (algebraMap (𝓞 H) V)).toAlgebra
    exact (classifyingFamily_tmul α P f 1 t).trans
      (congrArg (fun b ↦ b ⊗ₜ[𝓞 H] _) (map_one f.φ.toRingHom))
  · intro P Q f U t
    let _ := (U.toV.comp (algebraMap (𝓞 H) V)).toAlgebra
    exact Algebra.TensorProduct.map_tmul _ _ 1 t

/-- Paper: Complete IV.1.7.3, p. 396. Use Theorem IV.1.1.1.1 to pass
from global covers to equivariant coefficient covers before pulling back. -/
def fullPullback (T : ClassifyingPullback (D := D) M α) :
    EquivariantFiniteEtaleCover M ⥤ Cover M (Z D) :=
  letI := integralQuotient_pullback_isEquivalence M
  (pullbackToQuotient M).inv ⋙ T.functor

/-- On covers of the classifying stack this construction recovers the given functor. -/
theorem fullPullback_spec (T : ClassifyingPullback (D := D) M α) :
    Nonempty (pullbackToQuotient M ⋙ fullPullback α T ≅ T.functor) := by
  let _ := gluing_integralQuotient_pullback_isEquivalence M
  exact ⟨(pullbackToQuotient M).asEquivalence.funInvIdAssoc T.functor⟩

end Classifying

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete IV.1.7.3, p. 396. The map forgetting the puncture
induces an isomorphism to the fundamental group of the classifying stack,
specified by its action on every equivariant coefficient cover. -/
theorem classifying_iso (M : IntegralModel c) :
    ∃ i : Aut (globalFiber M Ω) ≃ₜ* Aut (pullbackToQuotient M ⋙ globalFiber M Ω),
      ∀ γ, (i γ).asIso = Functor.isoWhiskerLeft (pullbackToQuotient M) γ.asIso := by
  let L := pullbackToQuotient M
  let S := globalFiber M Ω
  let _ : L.IsEquivalence := gluing_integralQuotient_pullback_isEquivalence M
  let W := (Functor.whiskeringLeft _ _ FintypeCat.{0}).obj L
  let f := (Functor.FullyFaithful.ofFullyFaithful W).autMulEquivOfFullyFaithful S
  have hc : Continuous f := by
    rw [continuous_induced_rng]
    exact continuous_pi fun P ↦ (continuous_apply (L.obj P)).comp
      (continuous_induced_dom : Continuous (PreGaloisCategory.autEmbedding S))
  refine ⟨ContinuousMulEquiv.ofBijectiveOfCompact f.toMonoidHom hc f.bijective, ?_⟩
  intro γ
  exact congrArg Aut.asIso (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) γ)

/-- The product coordinates of IV.1.2.5 as a topological group equivalence. -/
def globalIso (M : IntegralModel c) : Aut (globalFiber M Ω) ≃ₜ* ΠB × Dhat where
  __ := IsHomeomorph.homeomorph (globalCoordinates M Ω) (integralPiToProd_spec M Ω).2.1
  map_mul' := (globalCoordinates M Ω).map_mul

/-- The equivalence uses precisely the horizontal coordinates. -/
theorem globalIso_apply (γ : Aut (globalFiber M Ω)) :
    globalIso Ω M γ = globalCoordinates M Ω γ := by
  rfl

variable (w : Reduction D) (α : DiscreteMap D.v)

/-- Paper: Complete (IV.1.7.3.1) (iv:full), p. 396. The full comparison
with target the actual global group. -/
def fullMap (p : Points M A) : Aut p.integralFiber →ₜ* Aut (globalFiber M Ω) :=
  (globalIso Ω M).symm.toContinuousMonoidHom.comp
    (((delta w).comp p.integralProjection).prod ((alphaHat (D := D) α).comp (theta p)))

/-- Paper: Complete IV.1.7.3, p. 396. A compatible path identifies the map
with pullback via the classifying stack. No map between punctures is required. -/
theorem fullMap_pullback (p : Points M A) (T : ClassifyingPullback (D := D) M α) :
    ∃ path : globalFiber M Ω ≅ fullPullback α T ⋙ p.integralFiber,
      induced (fullPullback α T) path = fullMap Ω w α p := by sorry

section

private theorem alphaHat_range (α : DiscreteMap D.v) :
    Set.range (alphaHat (D := D) α) = closure (Set.range (fun b : Eˣ ↦ ιD (α.hom b))) := by
  have h := image_closure_of_isCompact
    (s := Set.range (ScalarGlobalCFT.eta Eˣ)) (f := alphaHat (D := D) α)
    isClosed_closure.isCompact (alphaHat (D := D) α).continuous.continuousOn
  rw [(ScalarGlobalCFT.denseRange_eta Eˣ).closure_range, Set.image_univ, ← Set.range_comp] at h
  rw [show (alphaHat (D := D) α : Ehat → Dhat) ∘ ScalarGlobalCFT.eta Eˣ =
    (fun b ↦ ιD (α.hom b)) from funext (alphaHat_apply (D := D) α)] at h
  exact h

private theorem fullMap_coordinates (p : Points M A) (γ : Aut p.integralFiber) :
    globalCoordinates M Ω (fullMap Ω w α p γ) =
      (delta w (p.integralProjection γ), alphaHat (D := D) α (theta p γ)) := by
  rw [← globalIso_apply]
  exact (globalIso Ω M).apply_symm_apply _

end

/-- Paper: Complete (IV.1.7.3.1), p. 396. Formula in both product coordinates. -/
theorem fullMap_apply (e : Coordinates p) (γ : Aut p.integralFiber) :
    globalCoordinates M Ω (fullMap Ω w α p γ) =
      (delta w (e.overV γ).2, alphaHat (D := D) α (theta p γ)) := by
  rw [fullMap_coordinates, e.coefficientsV]

/-- Paper: Complete IV.1.7.3, p. 396. The closure is taken in D̂. -/
theorem fullMap_range (p : Points M A) :
    Set.range (fun γ ↦ globalCoordinates M Ω (fullMap Ω w α p γ)) =
      Set.range (delta w) ×ˢ closure (Set.range (fun b : Eˣ ↦ ιD (α.hom b))) := by
  calc
    _ = Set.range (Prod.map (id : ΠB → ΠB) (alphaHat (D := D) α) ∘ comparison w p) :=
      congrArg Set.range (funext (fullMap_coordinates Ω w α p))
    _ = _ := by
      rw [Set.range_comp, comparison_range, Set.prodMap_image_prod, Set.image_id,
        Set.image_univ, alphaHat_range]

/-- Paper: Complete IV.1.7.3, pp. 396–397. Both kernel conditions must hold. -/
theorem fullMap_kernel (e : Coordinates p) (γ : Aut p.integralFiber) :
    γ ∈ (fullMap Ω w α p).toMonoidHom.ker ↔
      (e.overV γ).2 ∈ (delta w).toMonoidHom.ker ∧
      theta p γ ∈ (alphaHat (D := D) α).toMonoidHom.ker := by
  let i := globalIso Ω M
  have h1 : i 1 = 1 := map_one i
  have hc : i (fullMap Ω w α p γ) =
      (delta w (e.overV γ).2, alphaHat (D := D) α (theta p γ)) :=
    (globalIso_apply Ω _).trans (fullMap_apply Ω w α e γ)
  calc
    _ ↔ fullMap Ω w α p γ = 1 := Iff.rfl
    _ ↔ i (fullMap Ω w α p γ) = i 1 := i.injective.eq_iff.symm
    _ ↔ _ := by
      rw [hc, h1]
      exact Prod.mk_eq_one

/-- Paper: Complete IV.1.7.3, p. 397. The geometric generic fibre has
trivial coefficient projection. -/
theorem fullMap_geometric (p : Points M A) (γ : Aut p.pc.fiber) :
    globalCoordinates M Ω (fullMap Ω w α p (p.fromη (p.fromC γ))) =
      (1, alphaHat (D := D) α (thetaC p γ)) := by
  rw [fullMap_coordinates, p.coefficient_residue, p.geometric_coefficients, map_one, map_one]
  rfl

/-- Paper: Complete IV.1.7.3, p. 397. On arithmetic generic fibres the
coefficient element enters through its residue. -/
theorem fullMap_arithmetic (e : Pinned p) (σ : GE) (τ : GK) :
    globalCoordinates M Ω (fullMap Ω w α p (p.fromη (e.overK.symm (σ, τ)))) =
      (delta w (res A τ), alphaHat (D := D) α
        ((ScalarGlobalCFT.localReciprocity F D.v).symm (ab σ) *
          xiPowers c D ((degree D (res A τ))⁻¹))) := by
  rw [fullMap_coordinates, p.coefficient_residue, ← e.coefficientsK,
    ContinuousMulEquiv.apply_symm_apply, scalar_arithmetic e]

section Examples

variable (D)

section

private def adicOrderHom : Eˣ →* Multiplicative ℤ where
  toFun b := Multiplicative.ofAdd (adicOrd D.v b)
  map_one' := congrArg Multiplicative.ofAdd (by
    simp only [Units.val_one, adicOrd, map_one, WithZero.log_one, neg_zero])
  map_mul' x y := congrArg Multiplicative.ofAdd (by
    rw [Units.val_mul, adicOrd, adicOrd, adicOrd, map_mul,
      WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
        ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]
    rfl)

private theorem adicOrd_of_mem_units (b : Eˣ) (hb : b ∈ D.units) : adicOrd D.v b = 0 := by
  obtain ⟨u, rfl⟩ := hb
  have hv : Valued.v ((u : D.v.adicCompletionIntegers F) : E) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
  exact (congrArg (fun x ↦ -WithZero.log x) hv).trans (by
    rw [WithZero.log_one, neg_zero])

end

/-- Paper: Complete IV.1.7.3, p. 396. Both examples factor through the
normalized valuation. The map to discrete D is continuous. -/
theorem existsUnique_valuationMap (a : Fˣ) :
    ∃! f : DiscreteMap D.v, ∀ b : Eˣ, f.hom b = a ^ adicOrd D.v b := by
  let f := (zpowersHom Fˣ a).comp (adicOrderHom D)
  have hf (b : Eˣ) : f b = a ^ adicOrd D.v b := rfl
  let _ : TopologicalSpace Fˣ := ⊥
  let _ : DiscreteTopology Fˣ := ⟨rfl⟩
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_one f
    apply (continuousAt_const (y := (1 : Fˣ))).congr_of_eventuallyEq
    filter_upwards [D.density.2.2.1.mem_nhds D.units.one_mem] with b hb
    rw [hf, adicOrd_of_mem_units D b hb, zpow_zero]
  refine ⟨⟨f, hcont⟩, hf, fun k hk ↦ ?_⟩
  rcases k with ⟨hom, hc⟩
  have heq : hom = f := MonoidHom.ext fun b ↦ (hk b).trans (hf b).symm
  subst hom
  rfl

/-- Paper: Complete IV.1.7.3, p. 396. The scalar map b ↦ a^v(b). -/
def valuationMap (a : Fˣ) : DiscreteMap D.v := (existsUnique_valuationMap D a).exists.choose

/-- Evaluation for an arbitrary generator. -/
theorem valuationMap_apply (a : Fˣ) (b : Eˣ) :
    (valuationMap D a).hom b = a ^ adicOrd D.v b := by
  exact (existsUnique_valuationMap D a).exists.choose_spec b

/-- The cardinality q is nonzero in the global field. -/
theorem q_ne_zero : (D.q : F) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt (lt_trans Nat.zero_lt_one D.q_spec.1)

/-- Paper: Complete IV.1.7.3, p. 396. The positive rational generator q. -/
@[expose] def qScalar : Fˣ := Units.mk0 (D.q : F) (q_ne_zero D)

/-- Paper: Complete IV.1.7.3, p. 396. The inverse normalized absolute
value lies in the embedded positive rationals and equals q^v(b). -/
theorem valuationMap_q (b : Eˣ) :
    ∃ r : ℚ, 0 < r ∧ (r : ℝ) = ‖(b : E)‖⁻¹ ∧ r = (D.q : ℚ) ^ adicOrd D.v b ∧
      ((valuationMap D (qScalar D)).hom b : F) = algebraMap ℚ F r := by
  have hp : (0 : ℚ) < D.q := by
    exact_mod_cast lt_trans Nat.zero_lt_one D.q_spec.1
  have hv : Valued.v (b : E) ≠ 0 := (Valuation.ne_zero_iff _).mpr b.ne_zero
  refine ⟨(D.q : ℚ) ^ adicOrd D.v b, zpow_pos hp _, ?_, rfl, ?_⟩
  · rw [Rat.cast_zpow, Rat.cast_natCast, FinitePlace.norm_def,
      WithZeroMulInt.toNNReal_neg_apply _ hv, NNReal.coe_zpow, NNReal.coe_natCast,
      adicOrd, zpow_neg, Place.q]
  · rw [valuationMap_apply, Units.val_zpow_eq_zpow_val, qScalar, Units.val_mk0,
      map_zpow₀, map_natCast]

section

private theorem adicOrd_zpow (b : Eˣ) (n : ℤ) :
    adicOrd D.v (b ^ n : Eˣ) = n * adicOrd D.v b := by
  have h := congrArg Multiplicative.toAdd (map_zpow (adicOrderHom D) b n)
  simpa only [toAdd_zpow, adicOrderHom, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, Int.zsmul_eq_mul] using h

end

/-- Paper: Complete IV.1.7.3, p. 396. Choosing a of order one preserves
the normalized valuation on every local scalar. -/
theorem valuationMap_preserves (a : Fˣ) (ha : adicOrd D.v (ιv a) = 1) (b : Eˣ) :
    adicOrd D.v (ιv ((valuationMap D a).hom b)) = adicOrd D.v b := by
  rw [valuationMap_apply, map_zpow, adicOrd_zpow, ha, mul_one]

/-- Paper: Complete IV.1.7.3, p. 396. Both choices discard the units. -/
theorem valuationMap_units (a : Fˣ) (b : Eˣ) (hb : b ∈ D.units) :
    (valuationMap D a).hom b = 1 := by
  rw [valuationMap_apply, adicOrd_of_mem_units D b hb, zpow_zero]

end Examples

section

variable (D) in
private theorem exists_global_order_one :
    ∃ a : Fˣ, adicOrd D.v (ιv a) = 1 := by
  obtain ⟨b, hb, hval, _⟩ := D.generator
  obtain ⟨a, rfl⟩ := hb
  exact ⟨a, by rw [adicOrd, hval, WithZero.log_exp, neg_neg]⟩

end

/-- Paper: Complete IV.1.7.3, p. 396. For either choice the second image
is procyclic, topologically generated by the chosen global element. -/
theorem valuationMap_image (p : Points M A) (a : Fˣ) :
    Set.range (fun γ ↦ (globalCoordinates M Ω (fullMap Ω w (valuationMap D a) p γ)).2) =
      (↑(Subgroup.zpowers (ιD a)).topologicalClosure : Set Dhat) := by
  have hs : Function.Surjective (theta p) := by
    intro z
    obtain ⟨γ, hγ⟩ := thetaC_surjective p z
    exact ⟨p.fromη (p.fromC γ), hγ⟩
  let η := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Fˣ)).hom
  have hz (b : Eˣ) : ιD ((valuationMap D a).hom b) = (ιD a) ^ adicOrd D.v b :=
    (congrArg η (valuationMap_apply D a b)).trans (map_zpow η a _)
  obtain ⟨u, hu⟩ := exists_global_order_one D
  have hpow (n : ℤ) : adicOrd D.v ((ιv u) ^ n : Eˣ) = n := by
    rw [adicOrd_zpow, hu, mul_one]
  have hr : Set.range (fun b : Eˣ ↦ ιD ((valuationMap D a).hom b)) =
      (Subgroup.zpowers (ιD a) : Set Dhat) := by
    apply Set.Subset.antisymm
    · intro z hz'
      obtain ⟨b, hb⟩ := hz'
      exact Subgroup.mem_zpowers_iff.mpr ⟨adicOrd D.v b, (hz b).symm.trans hb⟩
    · intro z hz'
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hz'
      refine ⟨(ιv u) ^ n, (hz _).trans ?_⟩
      exact (congrArg ((ιD a) ^ ·) (hpow n)).trans hn
  calc
    _ = Set.range ((alphaHat (D := D) (valuationMap D a)) ∘ theta p) :=
      congrArg Set.range (funext fun γ ↦ congrArg Prod.snd
        (fullMap_coordinates Ω w (valuationMap D a) p γ))
    _ = Set.range (alphaHat (D := D) (valuationMap D a)) := hs.range_comp _
    _ = _ := by rw [alphaHat_range, hr, Subgroup.topologicalClosure_coe]

section

private theorem eta_ne_one_of_adicOrd_ne_zero (a : Fˣ) (ha : adicOrd D.v (ιv a) ≠ 0) :
    ιD a ≠ 1 := by
  let n := adicOrd D.v (ιv a)
  let m := n.natAbs + 1
  let _ : NeZero m := ⟨Nat.succ_ne_zero _⟩
  let f : Fˣ →* Multiplicative (ZMod m) :=
    (Int.castAddHom (ZMod m)).toMultiplicative.comp
      ((adicOrderHom D).comp (Units.map (algebraMap F E).toMonoidHom))
  let N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ) := .ofSubgroup f.ker
  intro h
  have hq : (QuotientGroup.mk a : Fˣ ⧸ f.ker) = 1 :=
    congrArg (fun z : Dhat ↦ z.val N) h
  have hf : f a = 1 := MonoidHom.mem_ker.mp ((QuotientGroup.eq_one_iff a).mp hq)
  have hn : (n : ZMod m) = 0 := congrArg Multiplicative.toAdd hf
  exact ha (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd n m).mp hn)
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))

private theorem qScalar_adicOrd_ne_zero : adicOrd D.v (ιv (qScalar D)) ≠ 0 := by
  let _ := D.v.isMaximal
  let _ : Field (𝓞 F ⧸ D.v.asIdeal) := Ideal.Quotient.field D.v.asIdeal
  let _ : Finite (𝓞 F ⧸ D.v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient D.v.ne_bot
  let _ := Fintype.ofFinite (𝓞 F ⧸ D.v.asIdeal)
  have hmem : (D.q : 𝓞 F) ∈ D.v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast, Place.q, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero (𝓞 F ⧸ D.v.asIdeal)
  have hv : Valued.v ((ιv (qScalar D) : Eˣ) : E) < 1 := by
    have h : Valued.v (algebraMap F E (algebraMap (𝓞 F) F (D.q : 𝓞 F))) < 1 := by
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap]
      exact (D.v.intValuation_lt_one_iff_mem _).mpr hmem
    calc
      Valued.v ((ιv (qScalar D) : Eˣ) : E) = Valued.v (algebraMap F E (D.q : F)) := rfl
      _ = Valued.v (algebraMap F E (algebraMap (𝓞 F) F (D.q : 𝓞 F))) :=
        congrArg (fun y : F ↦ Valued.v (algebraMap F E y))
          (map_natCast (algebraMap (𝓞 F) F) D.q).symm
      _ < 1 := h
  have hv₀ : Valued.v ((ιv (qScalar D) : Eˣ) : E) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (ιv (qScalar D)).ne_zero
  intro h
  have hs := WithZero.exp_log hv₀
  rw [neg_eq_zero.mp h, WithZero.exp_zero] at hs
  exact (ne_of_lt hv) hs.symm

end

/-- Both examples give nonconstant pullbacks at the same place and on the
same geometric subgroup, with the prescribed topological generators. -/
theorem fullMap_examples (p : Points M A) :
    ∃ (a : Fˣ) (γ : Aut p.pc.fiber), adicOrd D.v (ιv a) = 1 ∧
      let x := p.fromη (p.fromC γ)
      (globalCoordinates M Ω (fullMap Ω w (valuationMap D a) p x)).2 = ιD a ∧
      (globalCoordinates M Ω (fullMap Ω w (valuationMap D (qScalar D)) p x)).2 = ιD (qScalar D) ∧
      ιD a ≠ 1 ∧ ιD (qScalar D) ≠ 1 := by
  obtain ⟨a, ha⟩ := exists_global_order_one D
  obtain ⟨γ, hγ⟩ := thetaC_surjective p (ScalarGlobalCFT.eta Eˣ (ιv a))
  have hgen (u : Fˣ) :
      (globalCoordinates M Ω (fullMap Ω w (valuationMap D u) p (p.fromη (p.fromC γ)))).2 = ιD u := by
    rw [fullMap_geometric, hγ, alphaHat_apply, valuationMap_apply, ha, zpow_one]
  exact ⟨a, γ, ha, hgen a, hgen (qScalar D),
    eta_ne_one_of_adicOrd_ne_zero a (ha.trans_ne zero_ne_one.symm),
    eta_ne_one_of_adicOrd_ne_zero (qScalar D) qScalar_adicOrd_ne_zero⟩

end Masullo.PartIV.Chapter1.LocalGlobalComparison
