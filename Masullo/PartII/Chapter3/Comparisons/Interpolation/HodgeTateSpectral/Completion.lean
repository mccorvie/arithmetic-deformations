module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Limits
public import Masullo.PartII.Chapter3.PrimeBase.PrimePrism
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Derived completion of sections of a diagram

The telescope argument for a resolution is adapted from ADIV §3.2.
We apply the orthogonality argument of Complete II.3.7.1 to the derived
limit of a morphism of diagrams. The kernel and cokernel condition is
tested independently at each vertex.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Stacks.DerivedIndexing
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u

variable {A : Type u} [CommRing A] {I : Type u} [SmallCategory I]

section Telescope

/-- A linear functor intertwines the two telescope maps via its product comparison. -/
private theorem shift_map_iff {A C D : Type*} [CommRing A] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear A C] [Linear A D]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D] (F : C ⥤ D) [F.Additive] [F.Linear A]
    (M : C) (x : A) [IsIso (piComparison F (fun _ : ℕ => M))] :
    IsIso (F.map (oneSubSmulShift M x)) ↔ IsDerivedCompleteAt (F.obj M) x := by
  let e := piComparison F (fun _ : ℕ => M)
  have he : F.map (oneSubSmulShift M x) ≫ e = e ≫ oneSubSmulShift (F.obj M) x := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, piComparison_comp_π, ← F.map_comp, oneSubSmulShift_π,
      F.map_sub, F.map_smul, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub,
      Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_right_iff _ e, he, isIso_comp_left_iff]

private theorem complete_iso {A C : Type*} [CommRing A] [Category* C] [Preadditive C]
    [Linear A C] [HasProductsOfShape ℕ C] {M L : C} (e : M ≅ L) (x : A)
    (h : IsDerivedCompleteAt M x) : IsDerivedCompleteAt L x := by
  let k := Limits.Pi.map (fun _ : ℕ => e.hom)
  have : IsIso k := by
    refine ⟨Limits.Pi.map (fun _ : ℕ => e.inv), ?_, ?_⟩
    all_goals
      apply Pi.hom_ext
      intro n
      simp only [k, Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc,
        Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  have : IsIso (oneSubSmulShift M x) := h
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff k, ← oneSubSmulShift_naturality]
  infer_instance

private theorem single_complete {A C : Type*} [CommRing A] [Category* C] [Abelian C] [Linear A C]
    [HasProductsOfShape ℕ C] (M : C) (x : A) (h : IsDerivedCompleteAt M x) :
    IsIso (oneSubSmulShift ((CochainComplex.singleFunctor C 0).obj M) x) := by
  let S := (CochainComplex.singleFunctor C 0).obj M
  have hj (i : ℤ) : IsIso ((oneSubSmulShift S x).f i) := by
    let E := HomologicalComplex.eval C (.up ℤ) i
    have : E.Linear A := ⟨fun {_ _} _ _ => rfl⟩
    apply (shift_map_iff E S x).2
    by_cases hi : i = 0
    · subst i
      exact complete_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).symm x h
    · have hz : IsZero (E.obj S) := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi
      apply isDerivedCompleteAt_of_isNilpotent
      exact ⟨1, End.ext (hz.eq_of_src _ _)⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Exact products preserve the resolution map. On the product of injective resolutions,
the resulting quasi-isomorphism is a homotopy equivalence. -/
private theorem resolution_shift {A C : Type*} [CommRing A] [Category* C] [Abelian C] [Linear A C]
    [HasProductsOfShape ℕ C] [HasExactLimitsOfShape (Discrete ℕ) C]
    {M : C} (J : InjectiveResolution M) (x : A) (h : IsDerivedCompleteAt M x) :
    HomologicalComplex.homotopyEquivalences C (.up ℤ) (oneSubSmulShift J.cochainComplex x) := by
  have hprod : (∏ᶜ fun _ : ℕ => J.cochainComplex).IsKInjective :=
    Stacks.Injectives.KInjectiveProduct.product_mathlib_isKInjective _ fun _ =>
      CochainComplex.isKInjective_of_injective J.cochainComplex 0
  apply (CochainComplex.IsKInjective.quasiIso_iff _).mp
  let p := Limits.Pi.map (fun _ : ℕ => J.ι')
  have : QuasiIso p := by
    have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape (A := C) (I := ℕ)
    let g : Discrete.functor (fun _ : ℕ => (CochainComplex.singleFunctor C 0).obj M) ⟶
        Discrete.functor (fun _ : ℕ => J.cochainComplex) := Discrete.natTrans fun _ => J.ι'
    exact MorphismProperty.limMap (W := HomologicalComplex.quasiIso C (.up ℤ)) g
      fun _ => (inferInstance : QuasiIso J.ι')
  have := single_complete M x h
  apply (quasiIso_iff_comp_left p _).mp
  rw [← oneSubSmulShift_naturality]
  infer_instance

private theorem complex_pi_compare {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D]
    (F : C ⥤ D) [F.Additive] [PreservesLimitsOfShape (Discrete ℕ) F]
    (K : ℕ → CochainComplex C ℤ) :
    IsIso (piComparison (F.mapHomologicalComplex (.up ℤ)) K) := by
  let T := F.mapHomologicalComplex (.up ℤ)
  have hj (i : ℤ) : IsIso ((piComparison T K).f i) := by
    let E := HomologicalComplex.eval D (.up ℤ) i
    let E' := HomologicalComplex.eval C (.up ℤ) i
    change IsIso (E.map (piComparison T K))
    rw [← isIso_comp_right_iff _ (piComparison E _), ← Stacks.DerivedProducts.piComparison_comp_eq]
    change IsIso (piComparison (E' ⋙ F) K)
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Applying a product-preserving additive functor to the injective resolution preserves
the homotopy equivalence on its telescope. -/
private theorem derived_lim_complete {A C : Type*} [CommRing A] [Category* C] [Abelian C]
    [Linear A C] [HasProductsOfShape ℕ C] [HasExactLimitsOfShape (Discrete ℕ) C]
    {M : C} (J : InjectiveResolution M) (F : C ⥤ ModuleCat A) [F.Additive] [F.Linear A]
    [PreservesLimitsOfShape (Discrete ℕ) F] (x : A) (h : IsDerivedCompleteAt M x) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj J.cochainComplex)) x := by
  let T := F.mapHomologicalComplex (.up ℤ)
  let Q := DerivedCategory.Q (C := ModuleCat A)
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModuleCat A) (I := ℕ)
  have := complex_pi_compare F (fun _ : ℕ => J.cochainComplex)
  have : IsIso (piComparison (T ⋙ Q) (fun _ : ℕ => J.cochainComplex)) := by
    rw [Stacks.DerivedProducts.piComparison_comp_eq]
    infer_instance
  apply (shift_map_iff (T ⋙ Q) J.cochainComplex x).mp
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
  exact homotopyEquivalences_le_quasiIso _ _ _
    (F.homotopyEquivalences_mapHomologicalComplex_map _ (resolution_shift J x h))

private theorem shift_module_iff {A : Type*} [CommRing A] (M : ModuleCat A) (x : A) :
    IsDerivedCompleteAt M x ↔ Function.Bijective (fun z : ℕ → M => fun k => z k - x • z (k + 1)) := by
  let e := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let d := ModuleCat.ofHom (LinearMap.id - x • LinearMap.funLeft A M Nat.succ)
  have h : e.inv ≫ oneSubSmulShift M x = d ≫ e.inv := by
    apply Pi.hom_ext
    intro n
    simp only [e, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      ModuleCat.piIsoPi_inv_kernel_ι]
    ext z
    rfl
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff e.inv, h, isIso_comp_right_iff,
    ConcreteCategory.isIso_iff_bijective]
  rfl

private theorem diagram_complete {C : Type u} [SmallCategory C] (D : C ⥤ ModuleCat.{u} A) (x : A)
    (h : ∀ c, IsDerivedCompleteAt (D.obj c) x) : IsDerivedCompleteAt D x := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro c
  let E := (evaluation C (ModuleCat.{u} A)).obj c
  have : E.Linear A := ⟨fun {_ _} _ _ => rfl⟩
  exact (shift_map_iff E D x).mpr (h c)

/-- The derived limit of a diagram of adically complete modules is derived complete. -/
public theorem derivedRow_complete (D : I ⥤ ModuleCat.{u} A) (K : Ideal A)
    (h : ∀ i, IsAdicComplete K (D.obj i)) :
    IsDerivedComplete K (derivedRow D) := by
  let J := InjectiveResolution.of D
  let L := lim (J := I) (C := ModuleCat.{u} A)
  have : L.Linear A := by
    constructor
    intro M P g r
    apply limit.hom_ext
    intro j
    change limMap (r • g) ≫ _ = (r • limMap g) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]
  intro x hx
  apply complete_iso (derivedRow_resolution D J).some.symm x
  have : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{u} A) :=
    moduleCat_hasExactLimitsOfShape_discrete A ℕ
  apply derived_lim_complete J L x
  apply diagram_complete
  intro i
  apply (shift_module_iff _ _).mpr
  have := h i
  have eq : (fun z : ℕ → D.obj i => fun k => z k - x • z (k+1)) =
      ⇑(TauCeti.telescope (D.obj i) x) := funext fun z =>
    funext fun k => (TauCeti.telescope_apply x z k).symm
  rw [eq]
  exact (TauCeti.IsDerivedComplete.of_isAdicComplete (I := K) (M := D.obj i)).bijective hx

end Telescope

section Orthogonal
variable {B : Type u} [CommRing B]

/-- A derived-complete object receives only the zero map from an object on which the
completing element acts invertibly. -/
private theorem hom_zero_of_invertible_scalar {X Y : DerivedCategory (ModuleCat.{u} B)} {h : B} (hc : IsDerivedCompleteAt Y h)
    (hi : IsIso (h • 𝟙 X)) (f : X ⟶ Y) : f = 0 := by
  exact DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc
    ⟨fun _ _ e => (cancel_epi _).mp e,
      fun g => ⟨inv (h • 𝟙 X) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩ f

/-- A uniquely divisible cone gives a universal map to complexes complete at this scalar. -/
public theorem precomp_triangle {T : Triangle (DerivedCategory (ModuleCat.{u} B))} (hd : T ∈ distTriang (DerivedCategory (ModuleCat.{u} B)))
    {Y : DerivedCategory (ModuleCat.{u} B)} {h : B} (hc : IsDerivedCompleteAt Y h) (hi : IsIso (h • 𝟙 T.obj₃)) :
    Function.Bijective (fun f : T.obj₂ ⟶ Y => T.mor₁ ≫ f) := by
  constructor
  · intro f g he
    apply sub_eq_zero.mp
    obtain ⟨k, hk⟩ := T.yoneda_exact₂ hd (f - g)
      (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr he)
    rw [hk, hom_zero_of_invertible_scalar hc hi k, comp_zero]
  · intro f
    have hshift : IsIso (h • 𝟙 (T.obj₃⟦(-1 : ℤ)⟧)) := by
      rw [← (shiftFunctor (DerivedCategory (ModuleCat.{u} B)) (-1 : ℤ)).map_id, ← Functor.map_smul]
      infer_instance
    obtain ⟨k, hk⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang T hd) f
      (hom_zero_of_invertible_scalar hc hshift _)
    exact ⟨k, hk.symm⟩

private theorem reflection_iso_of_precomp {I : Ideal B} (hI : I.FG) {X Z : DerivedCategory (ModuleCat.{u} B)} (i : X ⟶ Z)
    (hz : _root_.IsDerivedComplete I Z)
    (hi : ∀ Y : DerivedCategory (ModuleCat.{u} B), _root_.IsDerivedComplete I Y → Function.Bijective (fun g : Z ⟶ Y => i ≫ g)) :
    ∃ e : (completionFunctor I hI).obj X ≅ Z, (completionUnit I hI).app X ≫ e.hom = i := by
  have H := DerivedCompletion.derivedCompletion_isReflection B (completionGenerators I hI).val
  rw [(completionGenerators I hI).property] at H
  let C := (completionFunctor I hI).obj X
  let η := (completionUnit I hI).app X
  have hη (Y : DerivedCategory (ModuleCat.{u} B)) (hY : _root_.IsDerivedComplete I Y) :
      Function.Bijective (fun g : C ⟶ Y => η ≫ g) := H.2 X Y hY
  have hC : _root_.IsDerivedComplete I C := H.1 X
  obtain ⟨f, hf : η ≫ _ = i⟩ := (hη Z hz).surjective i
  obtain ⟨g, hg : i ≫ _ = η⟩ := (hi C hC).surjective η
  refine ⟨⟨f, g, (hη C hC).injective ?_, (hi Z hz).injective ?_⟩, hf⟩
  · change η ≫ f ≫ g = η ≫ 𝟙 C
    rw [← Category.assoc, hf, hg, Category.comp_id]
  · change i ≫ g ≫ f = i ≫ 𝟙 Z
    rw [← Category.assoc, hg, hf, Category.comp_id]

end Orthogonal

section Comparison

open DerivedCategory

private theorem action_iso {V : Type*} [Category* V] [Preadditive V]
    {X Y : V} (e : X ≅ Y) (n : ℕ) (h : IsIso (n • 𝟙 Y)) : IsIso (n • 𝟙 X) := by
  rw [← isIso_comp_right_iff _ e.hom, Preadditive.nsmul_comp, Category.id_comp,
    ← Category.comp_id e.hom, ← Preadditive.comp_nsmul]
  infer_instance

private theorem precomp_limit {X Y : I ⥤ ModuleCat.{u} A} (u : X ⟶ Y)
    (L : Plus (I ⥤ ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A))
    [L.CommShift ℤ] [L.IsTriangulated] [L.Additive]
    (p : ℕ) (hk : IsIso (p • 𝟙 (kernel u))) (hq : IsIso (p • 𝟙 (cokernel u)))
    (W : DerivedCategory (ModuleCat.{u} A)) (hw : IsDerivedCompleteAt W (p : A)) :
    let F := Plus.singleFunctor _ 0 ⋙ L
    Function.Bijective (fun f : F.obj Y ⟶ W => F.map u ≫ f) := by
  intro F
  let a := factorThruImage u
  let b := image.ι u
  have hk' : IsIso (p • 𝟙 (kernel a)) :=
    action_iso (kernelCompMono a b).symm p
      ((congrArg (fun v : X ⟶ Y => IsIso (p • 𝟙 (kernel v))) (image.fac u)).mpr hk)
  have hq' : IsIso (p • 𝟙 (cokernel b)) :=
    action_iso (cokernelEpiComp b a).symm p
      ((congrArg (fun v : X ⟶ Y => IsIso (p • 𝟙 (cokernel v))) (image.fac u)).mpr hq)
  let S := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
  let T := ShortComplex.mk b (cokernel.π b) (cokernel.condition b)
  have hs : S.ShortExact := ⟨ShortComplex.exact_kernel a⟩
  have ht : T.ShortExact := ⟨ShortComplex.exact_cokernel b⟩
  have h₁ : IsIso ((p : A) • 𝟙 ((F.obj (kernel a))⟦(1 : ℤ)⟧)) := by
    rw [Nat.cast_smul_eq_nsmul, ← (shiftFunctor _ (1 : ℤ)).map_id, ← Functor.map_nsmul,
      ← F.map_id, ← Functor.map_nsmul]
    infer_instance
  have h₂ : IsIso ((p : A) • 𝟙 (F.obj (cokernel b))) := by
    rw [Nat.cast_smul_eq_nsmul, ← F.map_id, ← Functor.map_nsmul]
    infer_instance
  have ha := precomp_triangle (rot_of_distTriang _
    (L.map_distinguished _ (singleTrianglePlus_distinguished hs))) hw h₁
  have hb := precomp_triangle (L.map_distinguished _ (singleTrianglePlus_distinguished ht)) hw h₂
  change Function.Bijective (fun f : F.obj Y ⟶ W => F.map u ≫ f)
  have he : F.map u = F.map a ≫ F.map b :=
    (congrArg F.map (image.fac u).symm).trans (F.map_comp _ _)
  simp only [he, Category.assoc]
  exact ha.comp hb

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Suppose the map of
coefficient diagrams has uniquely `p`-divisible kernel and cokernel on
each object, and the target modules are complete. Taking the derived
limit computes the derived `p`-completion of the original derived limit. -/
public theorem complete_limit (p : ℕ) {X Y : I ⥤ ModuleCat.{u} A} (u : X ⟶ Y)
    (hk : ∀ i, Function.Bijective (fun x : LinearMap.ker (u.app i).hom => (p : A) • x))
    (hq : ∀ i, Function.Bijective
      (fun x : Y.obj i ⧸ LinearMap.range (u.app i).hom => (p : A) • x))
    (hc : ∀ i, IsAdicComplete (Ideal.span {(p : A)}) (Y.obj i)) :
    Nonempty ((completionFunctor (Ideal.span {(p : A)}) (Submodule.fg_span_singleton _)).obj
      (derivedRow X) ≅ derivedRow Y) := by
  have hk' : IsIso (p • 𝟙 (kernel u)) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro i
    rw [NatTrans.app_nsmul, NatTrans.id_app]
    apply action_iso ((PreservesKernel.iso ((evaluation I _).obj i) u) ≪≫
      ModuleCat.kernelIsoKer (u.app i))
    rw [← Nat.cast_smul_eq_nsmul A]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (hk i)
  have hq' : IsIso (p • 𝟙 (cokernel u)) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro i
    rw [NatTrans.app_nsmul, NatTrans.id_app]
    apply action_iso ((PreservesCokernel.iso ((evaluation I _).obj i) u) ≪≫
      ModuleCat.cokernelIsoRangeQuotient (u.app i))
    rw [← Nat.cast_smul_eq_nsmul A]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (hq i)
  let L := (lim (J := I) (C := ModuleCat.{u} A)).rightDerivedFunctorPlus ⋙ Plus.ι
  obtain ⟨e, _⟩ := reflection_iso_of_precomp (Submodule.fg_span_singleton (p : A))
    ((Plus.singleFunctor _ 0 ⋙ L).map u) (derivedRow_complete Y _ hc)
    (fun W hW => precomp_limit u L p hk' hq' W (hW _ (Ideal.mem_span_singleton_self _)))
  exact ⟨e⟩

end Comparison

end Masullo.ADIV.Interpolation.HodgeTateSpectral
