module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import StacksFrontier.Homology.Tor.DerivedTensor
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Regular.Category

/-! Complete, Part I, Chapter 3.

ADII v1, §10.5, p. 37. Computing derived reduction by a regular scalar `c`
on a termwise `c`-torsion-free representative for Equation (10.5.1). -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits MonoidalCategory CochainComplex.DerivedTensor
open scoped Pointwise

section RegularReduction

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]

/-- On each summand of the total tensor product, multiplying the second factor
by `c` acts as multiplication by `c`. -/
private theorem tensorHom_smul_right (P Q : CochainComplex (ModuleCat.{0} R) ℤ) (c : R) :
    HomologicalComplex.tensorHom (𝟙 P) (c • 𝟙 Q) = c • 𝟙 (tensorObj P Q) := by
  ext1 n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp only [curriedTensor_obj_obj, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
    HomologicalComplex.smul_f_apply, curriedTensor_obj_map, MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  exact (Category.comp_id _).symm

/-- Compute the action on the second factor `R[0]` using a K-flat representative
of the first factor, as in the quotient triangles of §10.1. -/
private theorem derivedTensor_smul_unit (K : DerivedCategory (ModuleCat.{0} R)) (c : R) :
    let U := (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)
    let F := (canonicalDerivedTensorProductFunctor R).obj K
    F.map (c • 𝟙 U) = c • 𝟙 (F.obj U) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative K
  let T := canonicalDerivedTensorProduct R
  let I := 𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ)
  have hI : I.KFlat := CochainComplex.KFlatHomotopyTensor.kFlat_unit
  let U := DerivedCategory.Q.obj I
  have h : (T.tensor.obj (DerivedCategory.Q.obj P)).map (c • 𝟙 U) =
      c • 𝟙 ((T.tensor.obj (DerivedCategory.Q.obj P)).obj U) := by
    have hn := T.comparison_naturality (𝟙 P) (c • 𝟙 I) hP hP hI hI
    rw [← cancel_mono (T.comparison P I hP hI).hom]
    simpa only [tensorHom_smul_right, Functor.map_smul, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] using hn
  change (T.tensor.obj K).map (c • 𝟙 U) = c • 𝟙 ((T.tensor.obj K).obj U)
  rw [← cancel_epi ((T.tensor.mapIso e).app U).hom]
  dsimp only [Iso.app_hom, Functor.mapIso_hom]
  rw [← (T.tensor.map e.hom).naturality, h, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

/-- A termwise regular scalar gives a short exact sequence of complexes ending
in the ordinary quotient, with no boundedness condition. -/
private theorem regular_cokernel_shortExact {c : R} (C : CochainComplex (ModuleCat.{0} R) ℤ)
    (hC : ∀ i, IsSMulRegular (C.X i) c) :
    (ShortComplex.mk _ _ (cokernel.condition (c • 𝟙 C))).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := HomologicalComplex.mono_of_mono_f (c • 𝟙 C) fun i =>
    (ModuleCat.mono_iff_injective _).mpr (hC i)

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. For a regular scalar `c`, derived tensor
with `R/(c)` computes the ordinary quotient of a termwise `c`-torsion-free
complex. Compare the triangle from the free resolution `R →ᶜ R` with that of
the short exact sequence `C →ᶜ C → C/c`. -/
theorem derivedTensor_regular_quotient {c : R} (hc : IsSMulRegular R c)
    (C : CochainComplex (ModuleCat.{0} R) ℤ) (hC : ∀ i, IsSMulRegular (C.X i) c) :
    Nonempty (((canonicalDerivedTensorProductFunctor R).obj (DerivedCategory.Q.obj C)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj
          (ModuleCat.of R (R ⧸ Ideal.span {c}))) ≅
      DerivedCategory.Q.obj (cokernel (c • 𝟙 C))) := by
  have hspan : Ideal.span {c} = c • (⊤ : Submodule R R) :=
    (Ideal.mul_top _).symm.trans (Submodule.ideal_span_singleton_smul c ⊤)
  rw [hspan]
  have hR := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R R) hc
  let K := DerivedCategory.Q.obj C
  let T := canonicalDerivedTensorProduct R
  let F := T.tensor.obj K
  let := T.commShift_right K
  let := T.exact_right K
  have h₁ := F.map_distinguished _ hR.singleTriangle_distinguished
  have h₂ := DerivedCategory.triangleOfSES_distinguished (regular_cokernel_shortExact C hC)
  let e := derivedTensorProductRightUnitorIso K
  refine ⟨(Pretriangulated.Triangle.π₃ (C := DerivedCategory (ModuleCat.{0} R))).mapIso
    (Pretriangulated.isoTriangleOfIso₁₂ _ _ h₁ h₂ e e ?_)⟩
  change F.map ((DerivedCategory.singleFunctor _ 0).map (c • 𝟙 (ModuleCat.of R R))) ≫ e.hom =
    e.hom ≫ DerivedCategory.Q.map (c • 𝟙 C)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, DerivedCategory.Q.map_smul,
    DerivedCategory.Q.map_id]
  exact (congrArg (· ≫ e.hom) (derivedTensor_smul_unit K c)).trans
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])

end RegularReduction

end Masullo.ADII.Hab
