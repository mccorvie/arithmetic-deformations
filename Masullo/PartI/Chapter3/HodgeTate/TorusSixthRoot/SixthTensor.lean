module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeDerived
import StacksFrontier.Homology.TorAmplitude.Comparison

/-!
Complete, Remark I.3.1.3.3, p. 78 (`1:eq:sixth-distinction`, lines 5808–5843).
ADII v1, Theorem 10.2.1, pp. 33–34 (`thm:hab-six`).

For the original Habiro envelope, identify the derived tensor in the category
of Habiro modules with the restriction of the ordinary specialized nerve.
This leaves the contraction of that nerve over the cyclotomic field as
the input to the computation of the fibre.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

section Tensor

open MonoidalCategory

variable {R T : Type} [CommRing R] [CommRing T]

/-- For a K-flat representative, tensoring with the module in degree zero
computes termwise extension of scalars followed by restriction. Resolve the
second factor only for the two-sided derived tensor comparison. -/
private theorem tensor_restrict_of_kFlat (f : R →+* T)
    (P : CochainComplex (ModuleCat.{0} R) ℤ) (hP : P.KFlat) :
    let U := ModuleCat.restrictScalars f
    let M := U.obj (ModuleCat.of T T)
    let G := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
    Nonempty (((canonicalDerivedTensorProductFunctor R).obj (DerivedCategory.Q.obj P)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj M) ≅
      DerivedCategory.Q.obj ((U.mapHomologicalComplex (.up ℤ)).obj (G.obj P))) := by
  intro U M G
  let S := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj M
  obtain ⟨L, p, hL, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution S
  have : QuasiIso ((tensorLeft P).map p) :=
    StacksDraft.TorAmplitude.quasiIso_tensorLeft_map P hP p
  let D := canonicalDerivedTensorProduct R
  let e := (StacksDraft.TorAmplitude.termwiseTensorSingleIso M).app P
  let b := (NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight M)
    (.up ℤ)).app P
  exact ⟨(D.tensor.obj (DerivedCategory.Q.obj P)).mapIso (asIso (DerivedCategory.Q.map p)).symm ≪≫
    D.comparison P L hP hL ≪≫ asIso (DerivedCategory.Q.map ((tensorLeft P).map p)) ≪≫
    DerivedCategory.Q.mapIso (e.symm ≪≫ b.symm)⟩

/-- The derived tensor with the underlying module of the target ring in
degree zero is the restriction of derived extension of scalars. Both sides
are computed on the same K-flat representative, with no flatness condition
on the ring map. -/
theorem derivedTensor_single_restrictScalars_iso (f : R →+* T)
    (C : DerivedCategory (ModuleCat.{0} R)) :
    let U := ModuleCat.restrictScalars f
    let M := U.obj (ModuleCat.of T T)
    Nonempty (((canonicalDerivedTensorProductFunctor R).obj C).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj M) ≅
      U.mapDerivedCategory.obj (derivedBaseChange f C)) := by
  intro U M
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative C
  obtain ⟨a⟩ := tensor_restrict_of_kFlat f P hP
  let F := (canonicalDerivedTensorProductFunctor R).flip.obj
    ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj M)
  let G := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
  let L := derivedExtensionScalarsGeneral.{0, 0, 0} f
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  exact ⟨F.mapIso e.symm ≪≫ a ≪≫ (U.mapDerivedCategoryFactors.app (G.obj P)).symm ≪≫
    U.mapDerivedCategory.mapIso ((asIso (L.comparison.app P)).symm ≪≫ L.functor.mapIso e)⟩

end Tensor

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "k" => CyclotomicField 6 ℚ
local notation "K₆" =>
  Functor.obj (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom 6))
    (ComplexShape.up ℤ)) (HomologicalComplex.extend (totalComplex habiroData torus)
      ComplexShape.embeddingUpNat)

/-- Paper: Complete Remark I.3.1.3.3, p. 78. The fibre of every cyclotomic
completion of the original torus nerve is computed by ordinary specialization
of the extended complex, restricted back to Habiro modules. -/
theorem zetaSixFibre_iso_ordinary {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    Nonempty (zetaSixFibre C ≅ (ModuleCat.restrictScalars (zetaHom 6)).mapDerivedCategory.obj
      (DerivedCategory.Q.obj K₆)) := by
  obtain ⟨a⟩ := derivedTensor_single_restrictScalars_iso (zetaHom 6) C
  obtain ⟨b⟩ := habiro_beta_normalization_raw torus (m := 6) (by decide) C hC
  exact ⟨a ≪≫ (ModuleCat.restrictScalars (zetaHom 6)).mapDerivedCategory.mapIso b.symm⟩

/-- Paper: Complete Remark I.3.1.3.3, p. 78. Given the contraction of the
ordinary specialized nerve over the field, the original torus fibre is
`k₆[0]` in the derived category of Habiro modules for every completion. -/
theorem torus_fibre_of_ordinary
    (h : Nonempty (DerivedCategory.Q.obj K₆ ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)))
    {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    Nonempty (zetaSixFibre C ≅ (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
      zetaSixModule) := by
  obtain ⟨a⟩ := zetaSixFibre_iso_ordinary hC
  obtain ⟨b⟩ := h
  let U := ModuleCat.restrictScalars (zetaHom 6)
  exact ⟨a ≪≫ U.mapDerivedCategory.mapIso b ≪≫
    (U.mapDerivedCategorySingleFunctor 0).app (ModuleCat.of k k)⟩

/-- Paper: Complete Remark I.3.1.3.3, p. 78. The first equality of
(I.3.1.3.10) follows from the ordinary contraction for the original nerve. -/
theorem torus_fibre_H1_of_ordinary
    (h : Nonempty (DerivedCategory.Q.obj K₆ ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)))
    {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) 1).obj (zetaSixFibre C)) := by
  obtain ⟨e⟩ := torus_fibre_of_ordinary h hC
  have hz := DerivedCategory.isZero_of_isLE
    ((DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj zetaSixModule) 0 1 (by decide)
  exact hz.of_iso ((DerivedCategory.homologyFunctor _ 1).mapIso e)

section DeRham

open HomologicalComplex

private theorem epi_of_exact_double {A : Type*} [Category A] [Abelian A] {X Y : A}
    (f : X ⟶ Y) (r : (ComplexShape.up ℕ).Rel 0 1) (he : (double f r).ExactAt 1) :
    Epi f := by
  have hg : ((double f r).sc' 0 1 2).g = 0 := double_d_eq_zero₁ f r 1 2 (by decide)
  rw [exactAt_iff' _ 0 1 2 ((ComplexShape.up ℕ).prev_eq' r)
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)),
    ShortComplex.exact_iff_epi _ hg] at he
  change Epi ((double f r).d 0 1) at he
  rwa [double_d f r Nat.zero_ne_one, epi_comp_iff_of_epi, epi_comp_iff_of_isIso] at he

local notation "L" => LaurentPolynomial (CyclotomicField 6 ℚ)

/-- Paper: ADII Theorem 10.2.1, p. 33. The class of `dx/x` obstructs
vanishing of the first cohomology even after restriction to Habiro modules. -/
theorem torus_deRham_H1_nonzero :
    ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) 1).obj
      (DerivedCategory.Q.obj (torusDeRham.extend ComplexShape.embeddingUpNat))) := by
  intro hz
  have hex : torusDeRham.ExactAt 1 :=
    (extend_exactAt_iff torusDeRham ComplexShape.embeddingUpNat (j := 1) (j' := 1) rfl).mp
      ((exactAt_iff_isZero_homology _ _).mpr
        (hz.of_iso ((DerivedCategory.homologyFunctorFactors _ 1).app _).symm))
  have hsurj : Function.Surjective (KaehlerDifferential.D k L) :=
    (ModuleCat.epi_iff_surjective _).mp (epi_of_exact_double _ _ hex)
  obtain ⟨φ, hφ⟩ := torus_deRham_H1
  let ω := (LaurentPolynomial.T (-1) : L) • KaehlerDifferential.D k L
    (LaurentPolynomial.T 1 : L)
  have hzero : (Submodule.Quotient.mk ω :
      Ω[L⁄k] ⧸ LinearMap.range (KaehlerDifferential.D k L).toLinearMap) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (hsurj ω)
  exact zero_ne_one ((map_zero φ).symm.trans ((congrArg φ hzero).symm.trans hφ))

end DeRham

/-- Paper: ADII Theorem 10.2.1, p. 33. Given the ordinary contraction,
the comparison (10.2.1) fails for every completion of the original torus
nerve, already in the derived category of Habiro modules. -/
theorem torus_comparison_fails_of_ordinary
    (h : Nonempty (DerivedCategory.Q.obj K₆ ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)))
    {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    IsEmpty (zetaSixFibre C ≅
      DerivedCategory.Q.obj (torusDeRham.extend ComplexShape.embeddingUpNat)) := by
  exact ⟨fun e => torus_deRham_H1_nonzero ((torus_fibre_H1_of_ordinary h hC).of_iso
    ((DerivedCategory.homologyFunctor _ 1).mapIso e.symm))⟩

end Masullo.ADII.Hab
