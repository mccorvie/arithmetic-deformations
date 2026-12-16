module

public import Masullo.AppendixA.Relative.Construction.IntegralQuasi
public import Masullo.AppendixA.Relative.Construction.IntegralPull
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.ModelAssembly
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.CyclotomicBaseChange
import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Derived

/-! Complete A.7.3.6. Derive the natural comparison with only N!
inverted and track change of precision through the canonical maps. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory RelativeTotal RelativeTotal.Precision
open ModelAssembly CochainComplex.DerivedExtensionScalars HomologicalComplex
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "hA" => algebraMap S (A) h
local notation "Am[" n "]" => (A) ⧸ (Ideal.span {hA} ^ n)
local notation "B[" n "," N "]" => Localization.Away ((Nat.factorial N : ℕ) : Am[n])
local notation "f[" n "," N "]" => coefficient R n N
local notation "c[" n "," N "]" => RingHom.comp (f[n,N]) (constIncl R)
local notation "D(" f ")" => totalDerivedExtensionScalars f
local notation "ι" => ComplexShape.embeddingUpNat
local notation "extN(" Z ")" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Z)

/-- The localized quotient still computes derived reduction of the
chosen nonnegative complex, by flatness of the localization. -/
theorem coefficient_comparison (m N : ℕ) (E : (smoothAlgebras R).FullSubcategory) :
    IsIso ((D(f[m,N])).comparison.app (((relativeComplex F).obj E).extend ι)) := by
  have hg : (algebraMap (Am[m]) (B[m,N])).Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat (B[m,N]) (Submonoid.powers (N.factorial : Am[m])))
  exact Hab.isIso_baseChange_comparison_comp_flat (Ideal.Quotient.mk _) _ hg _
    (relativeComplex_precision_comparison F m E)

variable {P : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex
  (ModuleCat.{0} (AdicCompletion (Ideal.span {algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] R) h}) (Polynomial ℤ ⊗[ℤ] R))) ℤ}
local notation "X" => P ⋙ DerivedCategory.Q
local notation "Y" => relDeRham R ⋙ extN(R) ⋙ DerivedCategory.Q
variable {m n M N : ℕ}

/-- The natural derived comparison under a specified strict realization
of the evaluated chain algebra. -/
def derived (κ : P ⟶ relativeComplex F ⋙ extN(A)) (hκ : ∀ E, QuasiIso (κ.app E))
    (hm : m ≤ M) :
    (X) ⋙ (D(f[m,M])).functor ≅ (Y) ⋙ (D(c[m,M])).functor :=
  derivedForms κ hκ (constIncl R) (f[m,M]) (integralComparison F (lattice F hm))
    (coefficient_comparison F m M) (fun E => integral_quasi F E hm)

/-- Transition to any lower order with the prescribed denominator
bounds is the pullback via the derived composition isomorphisms. -/
theorem derived_transition (κ : P ⟶ relativeComplex F ⋙ extN(A)) (hκ : ∀ E, QuasiIso (κ.app E))
    (hm : m ≤ M) (hn : n ≤ N) (hle : n ≤ m)
    (u : B[m,M] →+* B[n,N]) (e : u.comp (f[m,M]) = f[n,N])
    (E : (smoothAlgebras R).FullSubcategory) :
    pullCmp (constIncl R) (f[m,M]) u (f[n,N]) e ((X).obj E) ((Y).obj E)
      ((derived F κ hκ hm).hom.app E) = (derived F κ hκ hn).hom.app E := by
  apply (pull_square _ _ _ _ e _ _ _ _).mpr
  exact derivedForms_comp κ hκ (constIncl R) (f[m,M]) (integralComparison F (lattice F hm))
    (coefficient_comparison F m M) (fun U => integral_quasi F U hm) u (f[n,N]) e
    (integralComparison F (lattice F hn)) (coefficient_comparison F n N)
    (fun U => integral_quasi F U hn) E ((transition (f[m,M]) u (f[n,N]) e).app E)
    (fun j => ⟨coefficient_transition F E hm hn hle u e j,
      transition_gen E (f[m,M]) u (f[n,N]) e j⟩)

end Masullo.ADI.Scholze.Construction.IntegralOrbit
