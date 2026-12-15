module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Compatibility
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
ADIV §5.3. Completeness of the source after specialization to the crystalline quotient
and passage to the coefficient universe of the small site.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CochainComplex.DerivedExtensionScalars
open scoped Pointwise
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Quotient

variable {D : Type u} [CommRing D] (J : Ideal D)

local notation "qJ" => Ideal.Quotient.mk J
local notation "extJ" => Functor.mapHomologicalComplex (ModuleCat.extendScalars qJ) (ComplexShape.up ℤ)
local notation "resJ" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars qJ) (ComplexShape.up ℤ)
local notation "unitJ" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj qJ)

private def modMap (K : CochainComplex (ModuleCat.{u} D) ℤ) :
    K ⟶ (resJ).obj ((extJ).obj K) where
  f i := (unitJ).app (K.X i)
  comm' i j _ := ((unitJ).naturality (K.d i j)).symm

private theorem modMap_range (M : ModuleCat.{u} D) :
    (∀ x, (unitJ).app M x = 0 ↔ x ∈ J • (⊤ : Submodule D M)) ∧
      Function.Surjective ((unitJ).app M) := by
  let e : ((ModuleCat.extendScalars qJ ⋙ ModuleCat.restrictScalars qJ).obj M) ≃ₗ[D]
      (M ⧸ (J • (⊤ : Submodule D M))) :=
    TensorProduct.quotTensorEquivQuotSMul M J
  have he (x : M) : e ((unitJ).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul J x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private theorem modMap_iso (hJ : J = ⊥) (K : CochainComplex (ModuleCat.{u} D) ℤ) :
    IsIso (modMap J K) := by
  have (i : ℤ) : IsIso ((modMap J K).f i) := by
    obtain ⟨h, hs⟩ := modMap_range J (K.X i)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(injective_iff_map_eq_zero ((unitJ).app (K.X i)).hom).mpr (fun x hx => ?_), hs⟩
    have hx' := (h x).mp hx
    rwa [hJ, Submodule.bot_smul, Submodule.mem_bot] at hx'
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem modMap_ses (K : CochainComplex (ModuleCat.{u} D) ℤ)
    (d : D) (hJ : J = Ideal.span {d}) (hK : ∀ i, IsSMulRegular (K.X i) d) :
    ∃ w : (d • 𝟙 K) ≫ modMap J K = 0,
      (ShortComplex.mk (d • 𝟙 K) (modMap J K) w).ShortExact := by
  have h (M : ModuleCat.{u} D) : Function.Exact (fun x : M => d • x) ((unitJ).app M) := by
    intro x
    rw [(modMap_range J M).1, hJ, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
    rfl
  have w : (d • 𝟙 K) ≫ modMap J K = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (h _ _).mpr ⟨x, rfl⟩)
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  exact ModuleCat.shortComplex_shortExact _ (h _) (hK i) (modMap_range J _).2

private theorem mod_complete (hJ : J = ⊥ ∨ ∃ d, IsRegular d ∧ J = Ideal.span {d})
    (K : CochainComplex (ModuleCat.{u} D) ℤ) (hflat : ∀ i, Module.Flat D (K.X i))
    (I : Ideal D) (hc : IsDerivedComplete I (Q.obj K)) :
    IsDerivedComplete I (Q.obj ((resJ).obj ((extJ).obj K))) := by
  rcases hJ with hJ | ⟨d, hd, hJ⟩
  · have := modMap_iso J hJ K
    exact complete_of_iso I (Q.mapIso (asIso (modMap J K))) hc
  obtain ⟨w, hw⟩ := modMap_ses J K d hJ (fun i =>
    Module.Flat.isSMulRegular_of_isRegular hd)
  have t := triangleOfSES_distinguished hw
  have hs := isDerivedComplete_shift I hc 1
  exact fun a ha => isDerivedCompleteAt_of_distTriang
    (rot_of_distTriang _ (rot_of_distTriang _ t)) (hs a ha) (hs a ha)

/-- A quotient by a regular element, or by the zero ideal, preserves derived
completeness under derived extension of scalars. This applies to unbounded sources. -/
theorem quotient_complete (hJ : J = ⊥ ∨ ∃ d, IsRegular d ∧ J = Ideal.span {d})
    (I : Ideal D) (L : DerivedCategory (ModuleCat.{u} D)) (hc : IsDerivedComplete I L) :
    IsDerivedComplete (I.map qJ) ((scalarExtension qJ).obj L) := by
  obtain ⟨K, f, hK, hflat, hf, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u,u} (Q.objPreimage L)
  let e : Q.obj K ≅ L := asIso (Q.map f) ≪≫ Q.objObjPreimageIso L
  have h := mod_complete J hJ K hflat I (complete_of_iso I e.symm hc)
  let U := totalDerivedExtensionScalars.{u,u,0} qJ
  have hi : IsIso (U.comparison.app K) := U.comparison_isIso_of_kFlat K hK
  let i : (scalarExtension qJ).obj L ≅ Q.obj ((extJ).obj K) :=
    U.functor.mapIso e.symm ≪≫ @asIso _ _ _ _ (U.comparison.app K) hi
  let V := ModuleCat.restrictScalars.{u} qJ
  apply (isDerivedComplete_restrictScalars_iff _ _ qJ I _).mp
  exact complete_of_iso I (V.mapDerivedCategory.mapIso i ≪≫
    V.mapDerivedCategoryFactors.app ((extJ).obj K)).symm h

end Quotient

section Lift

attribute [local instance] products

variable {D : Type u} [CommRing D]

private def homologyLift (L : DerivedCategory (ModuleCat.{u} D)) (i : ℤ) :
    (homologyFunctor (ModuleCat.{u+1} D) i).obj
        ((ModuleCat.uliftFunctor.{u+1,u} D).mapDerivedCategory.obj L) ≅
      (ModuleCat.uliftFunctor.{u+1,u} D).obj ((homologyFunctor (ModuleCat.{u} D) i).obj L) :=
  let U := ModuleCat.uliftFunctor.{u+1,u} D
  let K := Q.objPreimage L
  let e := Q.objObjPreimageIso L
  (homologyFunctor _ i).mapIso (U.mapDerivedCategory.mapIso e.symm ≪≫
    U.mapDerivedCategoryFactors.app K) ≪≫
    (homologyFunctorFactors _ i).app ((U.mapHomologicalComplex _).obj K) ≪≫
    (K.sc i).mapHomologyIso U ≪≫
    U.mapIso (((homologyFunctorFactors _ i).app K).symm ≪≫ (homologyFunctor _ i).mapIso e)

private theorem iso_transfer {C : Type*} [Category* C] [Preadditive C] [Linear D C]
    [HasProductsOfShape ℕ C] {X Y : C} (e : X ≅ Y) (a : D) (h : IsDerivedCompleteAt Y a) :
    IsIso (oneSubSmulShift X a) := by
  rw [← isIso_comp_right_iff _ (Limits.Pi.map (fun _ : ℕ => e.hom)),
    oneSubSmulShift_naturality, isIso_comp_left_iff]
  exact isDerivedCompleteAt_iff_isIso.mp h

local instance liftProducts : HasProductsOfShape ℕ (ModuleCat.{u+1} D) :=
  ModuleCat.hasLimitsOfShape

private theorem lift_module (M : ModuleCat.{u} D) (a : D)
    (h : IsDerivedCompleteAt M a) :
    IsDerivedCompleteAt ((ModuleCat.uliftFunctor.{u+1,u} D).obj M) a := by
  let U : ModuleCat.{u} D ⥤ ModuleCat.{u+1} D := ModuleCat.uliftFunctor.{u+1,u} D
  have : PreservesLimitsOfSize.{u,u} U := inferInstanceAs
    (PreservesLimitsOfSize.{u,u} (ModuleCat.uliftFunctor.{u+1,u} D))
  have : PreservesLimitsOfSize.{0,0} U := preservesSmallestLimits_of_preservesLimits U
  exact isDerivedCompleteAt_map U M a h

/-- Lifting the coefficient universe of the complex preserves derived completeness. -/
theorem ulift_complete (I : Ideal D) (L : DerivedCategory (ModuleCat.{u} D))
    (hc : IsDerivedComplete I L) :
    IsDerivedComplete I ((ModuleCat.uliftFunctor.{u+1,u} D).mapDerivedCategory.obj L) := by
  intro a ha
  have h := hc a ha
  rw [isDerivedCompleteAt_iff_isIso, DerivedCategory.isIso_iff] at h ⊢
  intro i
  have hi := h i
  have h₀ := (isIso_homology_map_oneSubSmulShift_iff.{u,u} D L a i).mp hi
  refine (isIso_homology_map_oneSubSmulShift_iff.{u+1,u} D
    ((ModuleCat.uliftFunctor.{u+1,u} D).mapDerivedCategory.obj L) a i).mpr ?_
  exact iso_transfer (C := ModuleCat.{u+1} D) (homologyLift L i) a
    (lift_module _ _ (isDerivedCompleteAt_iff_isIso.mpr h₀))

end Lift

section Specialization

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation:max "pIdeal" T:arg => Ideal.span {(p.val : T)}

private theorem cartier (N : Normalization G) :
    IB = ⊥ ∨ ∃ d : B, IsRegular d ∧ IB = Ideal.span {d} := by
  rcases N.principal with h | ⟨d, hd, h⟩
  · exact Or.inl (by rw [h, Ideal.map_bot])
  let : IsNoetherianRing A := N.noetherian
  let : Module.Flat A (CompletedBase G p) :=
    Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  refine Or.inr ⟨toCompletedBase G p d, isLeftRegular_iff_isRegular.mp
    (hd.isSMulRegular.of_flat (S := CompletedBase G p)), ?_⟩
  rw [h, Ideal.map_span, Set.image_singleton]

local notation "S" => B ⧸ IB
attribute [local instance] products

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Specializing any p-completed complex over B
to S and lifting to the small-site module universe gives a derived p-complete source. -/
theorem completedFibre_complete (N : Normalization G) (M : DerivedCategory (ModuleCat.{u} B)) :
    let K := (completionFunctor (pIdeal B) (Submodule.fg_span_singleton _)).obj M
    IsDerivedComplete (pIdeal S) ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj
      ((scalarExtension (Ideal.Quotient.mk IB)).obj K)) := by
  intro K
  let I := pIdeal B
  have hI : I.FG := Submodule.fg_span_singleton _
  have H := DerivedCompletion.derivedCompletion_isReflection B (completionGenerators I hI).val
  rw [(completionGenerators I hI).property] at H
  have h : IsDerivedComplete I K := H.1 M
  have ht := quotient_complete IB (cartier p N) I K h
  rw [show I = pIdeal B from rfl, Ideal.map_span, Set.image_singleton, map_natCast] at ht
  exact ulift_complete _ _ ht

end Specialization

end Masullo.ADIV.PrimeComparison.CrystallineTower
