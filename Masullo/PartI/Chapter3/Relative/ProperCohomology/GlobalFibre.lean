module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre.BaseChange
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.FiniteStability

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, pp. 26–27 (`thm:s2-rel`, lines 1741–1754,
1767–1790, 1859–1866). Complete, Theorem I.3.5.5.1, pp. 107–108
(`1:thm:s2-rel`, lines 8357–8397, 8480–8489), and the finite cofibre
argument of Proposition I.3.5.4.1, p. 106 (`1:prop:s2-rel-fac`, lines 8316–8320).

The special fibre of relative hypercohomology. Properness and the
projectivity of de Rham cohomology enter only later in the argument. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.GlobalFibre

open CategoryTheory AlgebraicGeometry Masullo.ADII.Higher
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "t(" R ")" => algebraMap S Ah(R) h

section Coefficients

variable (R : Type) [CommRing R]

private theorem flat_includeRight :
    (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] S ⊗[ℤ] R).toRingHom.Flat := by
  have h₁ : (algebraMap R (R ⊗[ℤ] S)).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  have he : (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] S ⊗[ℤ] R).toRingHom =
      (Algebra.TensorProduct.comm ℤ R S).toRingHom.comp (algebraMap R (R ⊗[ℤ] S)) := by
    ext r
    rfl
  rw [he]
  exact RingHom.Flat.comp h₁
    (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm ℤ R S).bijective)

/-- The constant inclusion is flat for a finite type base over the integers. -/
theorem flat_constIncl [Algebra.FiniteType ℤ R] : (constIncl R).Flat := by
  have := Algebra.FiniteType.isNoetherianRing S (S ⊗[ℤ] R)
  exact RingHom.Flat.comp (flat_includeRight R)
    (RingHom.flat_algebraMap_iff.mpr (AdicCompletion.flat_of_isNoetherian _))

end Coefficients

variable {d : ℕ} {R : Type} [CommRing R] {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {F : ZFrame d R}
  {K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R))}
  {G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ}

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The derived special fibre of relative
global sections is de Rham hypercohomology. Both section objects use the
explicit choices in §9.3. The only input is the relative model. -/
theorem chartSections_specialFibre (hG : IsRelativeComplexModel F K G) :
    Nonempty ((totalDerivedExtensionScalars.{0,0,0} (constAug R)).functor.obj
      (chartSections f G) ≅ chartSections f (relDeRham R)) := by
  have : Algebra.Smooth ℤ R := zframe_smooth F
  obtain ⟨_, _, _, hc, ⟨W, u, v, huv⟩, _⟩ := hG
  obtain ⟨a⟩ := chartSections_baseChange t(R) (constIncl R) (constAug R) f G
    (Projectivity.constAug_comp_constIncl R) (Projectivity.ker_constAug R)
    (Projectivity.regular_parameter R) (flat_constIncl R)
    (fun U => hc ((relChartRings f).obj U))
  obtain ⟨b⟩ := chartSections_iso f u (fun U => (huv ((relChartRings f).obj U)).1)
  obtain ⟨c⟩ := chartSections_iso f v (fun U => (huv ((relChartRings f).obj U)).2)
  exact ⟨a ≪≫ b ≪≫ c.symm⟩

/-- The resolution used for relative sections agrees with the one in the
explicit chart computation, by the two choice equations. -/
theorem relEtaleSections_eq_chartSections {B : Type} [CommRing B]
    (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    relEtaleSections f L = chartSections f L := by
  rw [relEtaleSections_choice]
  have h : (exists_relResolution f L).choose =
      (exists_injective (exists_relEtaleComplex f L).choose).choose := by
    change (exists_injective (relEtaleComplex f L)).choose = _
    rw [relEtaleComplex_choice]
  simp only [h]
  rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Derived reduction of the actual relative
étale section object to de Rham hypercohomology for a relative model. -/
def relEtaleSections_specialFibre (hG : IsRelativeComplexModel F K G) :
    (totalDerivedExtensionScalars.{0,0,0} (constAug R)).functor.obj (relEtaleSections f G) ≅
      relEtaleSections f (relDeRham R) := by
  rw [relEtaleSections_eq_chartSections, relEtaleSections_eq_chartSections]
  exact (chartSections_specialFibre f hG).some

end Masullo.ADII.Scholze.GlobalFibre
