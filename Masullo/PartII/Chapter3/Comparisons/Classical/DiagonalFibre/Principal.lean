module

public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Complete, Part II, Chapter 3.

ADIV v1, §5.4. The length-one resolution of a principal Cartier quotient. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory HomologicalComplex
open CochainComplex.DerivedExtensionScalars
open scoped Pointwise
attribute [local instance] HasDerivedCategory.standard

universe u

section Principal

variable {S : Type u} [CommRing S] (I : Ideal S) (d : S)
local notation "qI" => Ideal.Quotient.mk I
local notation "extI" => Functor.mapHomologicalComplex (ModuleCat.extendScalars qI) (ComplexShape.up ℤ)
local notation "resI" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars qI) (ComplexShape.up ℤ)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj qI)

private theorem unit_exact (hI : I = Ideal.span {d}) (M : ModuleCat.{u} S) :
    Function.Exact (fun x : M => d • x) ((η).app M) ∧ Function.Surjective ((η).app M) := by
  let e : ((ModuleCat.extendScalars qI ⋙ ModuleCat.restrictScalars qI).obj M) ≃ₗ[S]
      (M ⧸ (I • (⊤ : Submodule S M))) :=
    TensorProduct.quotTensorEquivQuotSMul M I
  have he (x : M) : e ((η).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, hI,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def reductionUnit (K : CochainComplex (ModuleCat.{u} S) ℤ) :
    K ⟶ (resI).obj ((extI).obj K) where
  f i := (η).app (K.X i)
  comm' i j _ := ((η).naturality (K.d i j)).symm

private theorem reduction_shortExact (hI : I = Ideal.span {d})
    (K : CochainComplex (ModuleCat.{u} S) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) d) :
    ∃ w : (d • 𝟙 K) ≫ reductionUnit I K = 0,
      (ShortComplex.mk (d • 𝟙 K) (reductionUnit I K) w).ShortExact := by
  have w : (d • 𝟙 K) ≫ reductionUnit I K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((unit_exact I d hI (K.X i)).1 _).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  obtain ⟨hex, hs⟩ := unit_exact I d hI (K.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs

/-- A quasi-isomorphism between complexes of d-regular modules stays a
quasi-isomorphism modulo d. Compare the two multiplication triangles after
restriction to S, which detects quasi-isomorphisms. -/
theorem quasiIso_extendScalars_of_regular (hI : I = Ideal.span {d})
    {P K : CochainComplex (ModuleCat.{u} S) ℤ} (f : P ⟶ K) [QuasiIso f]
    (hP : ∀ i, IsSMulRegular (P.X i) d) (hK : ∀ i, IsSMulRegular (K.X i) d) :
    QuasiIso ((extI).map f) := by
  obtain ⟨wP, sP⟩ := reduction_shortExact I d hI P hP
  obtain ⟨wK, sK⟩ := reduction_shortExact I d hI K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := f
      τ₂ := f
      τ₃ := (resI).map ((extI).map f)
      comm₁₂ := by
        change f ≫ (d • 𝟙 K) = (d • 𝟙 P) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        exact ((η).naturality (f.f i)).symm }
  have hf : IsIso (DerivedCategory.Q.map f) := inferInstance
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars qI)).mp
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map sP sK a)
      (DerivedCategory.triangleOfSES_distinguished sP)
      (DerivedCategory.triangleOfSES_distinguished sK) hf hf)

/-- The canonical derived-to-ordinary comparison is an isomorphism for any
complex on which a regular generator of I acts injectively in each degree.
The comparison uses a K-flat replacement and needs no upper bound on K. -/
theorem isIso_quotientComparison_of_regular (hI : I = Ideal.span {d}) (hd : IsRegular d)
    (K : CochainComplex (ModuleCat.{u} S) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) d) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} qI).comparison.app K) := by
  let L := totalDerivedExtensionScalars.{u,u,0} qI
  obtain ⟨P, f, hP, hflat, hf, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} K
  have hreg (i : ℤ) : IsSMulRegular (P.X i) d :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular hd
  have hq := quasiIso_extendScalars_of_regular I d hI f hreg hK
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  have : IsIso ((extensionOfScalarsComplexGeneral.{u,0,u} qI).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f) :=
    L.functor.map_isIso (DerivedCategory.Q.map f)
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f ≫ L.comparison.app K) := by
    rw [L.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ L.functor).map f) _

end Principal

end Masullo.ADIV.PrimeComparison
