module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Cochain
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Transition
import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Derived
import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Transport

/-!
# Relative rational comparison on a fixed étale frame

ADII v1, Theorem 9.3.1, pp. 26–27 (`thm:s2-rel`, lines 1741–1854),
equation (9.3.1) (`eq:s2-rational-rel`).
Complete, Theorem I.3.5.5.1, pp. 107–108 (`1:thm:s2-rel`, lines 8357–8474),
equation (I.3.5.5.2) (`1:eq:s2-rational-rel`).

For the fixed-frame part of the comparison we use Taylor coefficients of
the actual fibre dilations. The product of the invertible corrections on
the indices in each exterior symbol intertwines the two differentials.
The derived isomorphisms respect precision, with the composition maps of
`IsRelativeComplex`. No relative model or functoriality in the algebra
is assumed.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelFrame

open CategoryTheory KaehlerDifferential
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "H(" R ")" => algebraMap S Ah(R) h
local notation "T(" R "," m ")" => (Ah(R) ⧸ (hIdeal(Ah(R))) ^ m) ⊗[ℤ] ℚ

open CategoryTheory.Limits CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
local notation "ι" => ComplexShape.embeddingUpNat
local notation "F₀(" f ")" => ModuleCat.extendScalars f
local notation "Fℤ(" f ")" => Functor.mapHomologicalComplex (F₀(f)) (ComplexShape.up ℤ)
local notation "Fℕ(" f ")" => Functor.mapHomologicalComplex (F₀(f)) (ComplexShape.up ℕ)
open Precision

section Scalars

variable (R : Type) [CommRing R] (m : ℕ)

private def fractions : ℚ →+* T(R,m) :=
  (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℤ] T(R,m)).toRingHom

/-- The parameter has vanishing `m`-th power in the rational precision ring. -/
theorem ratPrecMap_h_pow : ratPrecMap R m H(R) ^ m = 0 := by
  rw [← map_pow, ratPrecMap, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m),
    map_zero]

end Scalars

variable {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable (L : RelFrame d e R E)

local notation "a(" m ")" => ratPrecMap R m
local notation "b(" m ")" => RingHom.comp (a(m)) (constIncl R)
local notation "ρ(" m ")" => ratPrecRed R m
local notation "Ω₁" => deRhamComplex R E
local notation "X₁" => HomologicalComplex.extend (relComplex L) ι
local notation "X₂" => HomologicalComplex.extend Ω₁ ι

/-- Paper: Complete equation (I.3.5.5.2), p. 108. At rational precision the
Taylor operators define a cochain isomorphism from the scalar extension
of relative de Rham forms to that of the relative Jackson complex. -/
def rationalCochainIso (m : ℕ) :
    (Fℕ(b(m))).obj Ω₁ ≅ (Fℕ(a(m))).obj L.relComplex :=
  cochainIso L (a(m)) (fractions R m) m (ratPrecMap_h_pow R m)

/-- In exterior coordinate `I`, the map on `1 ⊗ ω` applies the Taylor
factors for the parameters occurring in `I` to the coefficient of `ω`,
then embeds by constant lifts. -/
theorem rationalCochainIso_gen (m p : ℕ) (ω : ⋀[E]^p (Ω[E⁄R])) (I : Fin p ↪o Fin e) :
    array (a(m)) (relCoeff R E) (Fin p ↪o Fin e)
      ((L.rationalCochainIso m).hom.f p (gen (b(m)) ((Ω₁).X p) ω)) I =
      (constantsIso E (a(m)) m (ratPrecMap_h_pow R m)).hom
        (wedge L (b(m)) (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℤ] T(R,m)).toRingHom
          (a(m) H(R)) m (Finset.univ.image I)
          (gen (b(m)) (ModuleCat.of R E) ((L.formsBasis p).repr ω I))) := by
  rw [rationalCochainIso, cochainIso_f]
  exact degreeIso_gen L (a(m)) (fractions R m) m (ratPrecMap_h_pow R m) p ω I

/-- The first rational precision map is rationalization through the augmentation. -/
theorem ratPrecMap_one (R : Type) [CommRing R] :
    ((ratPrecMap R 1).comp (constIncl R)).comp (constAug R) = ratPrecMap R 1 :=
  factors_constAug _ (by simpa only [pow_one] using ratPrecMap_h_pow R 1)

/-- Paper: Complete proof of equation (I.3.5.5.2), p. 108. At precision one
the cochain map is the scalar extension of the inverse of the comparison
of relative forms with the special fibre from §9.3. -/
theorem rationalCochainIso_one :
    (L.rationalCochainIso 1).hom = (Fℕ(b(1))).map L.reductionIso.inv ≫
      (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp (constAug R) (b(1)))
        (.up ℕ)).inv.app L.relComplex ≫
        eqToHom (congrArg (fun f => (Fℕ(f)).obj L.relComplex) (ratPrecMap_one R)) :=
  cochainIso_reduction L (a(1)) (fractions R 1) 1 (ratPrecMap_h_pow R 1)
    (by simpa only [pow_one] using ratPrecMap_h_pow R 1)

/-- The degreewise comparison commutes with the precision transition. -/
theorem rationalCochainIso_comp (m p : ℕ) :
    (F₀(ρ(m))).map ((L.rationalCochainIso (m + 1)).hom.f p) ≫
        (ModuleCat.extendScalarsComp (a(m + 1)) (ρ(m))).inv.app (L.relComplex.X p) =
      (ModuleCat.extendScalarsComp (b(m + 1)) (ρ(m))).inv.app ((Ω₁).X p) ≫
        (L.rationalCochainIso m).hom.f p := by
  rw [rationalCochainIso, rationalCochainIso, cochainIso_f, cochainIso_f]
  exact degree_reduce L (a(m + 1)) (fractions R (m + 1)) m (ρ(m))
    (ratPrecMap_h_pow R (m + 1)) (ratPrecMap_h_pow R m) p

private def rationalIntIso (m : ℕ) :
    (Fℤ(b(m))).obj X₂ ≅ (Fℤ(a(m))).obj X₁ :=
  prolong (b(m)) (a(m)) (L.rationalCochainIso m)

private theorem rationalIntIso_comp (m : ℕ) :
    (Fℤ(ρ(m))).map (L.rationalIntIso (m + 1)).hom ≫
        (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp (a(m + 1)) (ρ(m)))
          (.up ℤ)).inv.app X₁ =
      (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp (b(m + 1)) (ρ(m)))
        (.up ℤ)).inv.app X₂ ≫ (L.rationalIntIso m).hom := by
  exact prolong_comp (b(m + 1)) (a(m + 1)) (ρ(m))
    (L.rationalCochainIso (m + 1)) (L.rationalCochainIso m) (L.rationalCochainIso_comp m)

include L in
private theorem forms_comparison (m : ℕ) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} (b(m))).comparison.app X₂) :=
  (totalDerivedExtensionScalars.{0,0,0} (b(m))).comparison_isIso_of_kFlat _ L.forms_kFlat

/-- Paper: ADII equation (9.3.1), p. 27 (Complete, equation (I.3.5.5.2),
p. 108). For a fixed relative frame, derived extension of the actual
relative Aomoto–Jackson complex along `ratPrecMap` agrees with derived
extension of relative de Rham forms via the constant inclusion. -/
def derivedRationalIso (m : ℕ) :
    (totalDerivedExtensionScalars.{0,0,0} (a(m))).functor.obj (DerivedCategory.Q.obj X₁) ≅
      (totalDerivedExtensionScalars.{0,0,0} (b(m))).functor.obj (DerivedCategory.Q.obj X₂) :=
  transport (a(m)) (b(m)) (L.rationalIntIso m).symm (L.rational_comparison_isIso m)
    (L.forms_comparison m)

/-- Under the canonical derived-to-termwise comparisons, the derived
isomorphism is induced by the inverse Taylor map, extended by zero to
negative degrees. -/
theorem derivedRationalIso_hom_comparison (m : ℕ) :
    (L.derivedRationalIso m).hom ≫
        (totalDerivedExtensionScalars.{0,0,0} (b(m))).comparison.app X₂ =
      (totalDerivedExtensionScalars.{0,0,0} (a(m))).comparison.app X₁ ≫
        DerivedCategory.Q.map
          (((HomologicalComplex.mapHomologicalComplexExtendIso (F₀(a(m))) L.relComplex ι).inv ≫
            ((ι).extendFunctor (ModuleCat.{0} T(R,m))).map (L.rationalCochainIso m).inv) ≫
              (HomologicalComplex.mapHomologicalComplexExtendIso (F₀(b(m))) Ω₁ ι).hom) :=
  transport_square (a(m)) (b(m)) (L.rationalIntIso m).symm
    (L.rational_comparison_isIso m) (L.forms_comparison m)

/-- Paper: Complete equation (I.3.5.5.2), p. 108. The fixed-frame comparisons
commute with reduction in `m` in the derived category, using precisely
the scalar tower isomorphisms and equalities of maps of §9.3. -/
theorem derivedRationalIso_comp (m : ℕ) :
    (totalDerivedExtensionScalars.{0,0,0} (ρ(m))).functor.map (L.derivedRationalIso (m + 1)).hom ≫
        (totalDerivedExtensionScalarsComp.{0,0} (b(m + 1)) (ρ(m))).hom.app
          (DerivedCategory.Q.obj X₂) ≫
        eqToHom (congrArg (fun f =>
          (totalDerivedExtensionScalars.{0,0,0} f).functor.obj (DerivedCategory.Q.obj X₂))
          (ratPrecRed_comp_const R m)) =
      (totalDerivedExtensionScalarsComp.{0,0} (a(m + 1)) (ρ(m))).hom.app
        (DerivedCategory.Q.obj X₁) ≫
        eqToHom (congrArg (fun f =>
          (totalDerivedExtensionScalars.{0,0,0} f).functor.obj (DerivedCategory.Q.obj X₁))
          (ratPrecRed_comp_ratPrecMap R m)) ≫
        (L.derivedRationalIso m).hom := by
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact transport_symm_comp (b(m + 1)) (a(m + 1)) (ρ(m))
    (L.rationalIntIso (m + 1)) (L.rationalIntIso m)
    (L.forms_comparison (m + 1)) (L.rational_comparison_isIso (m + 1))
    (L.forms_comparison m) (L.rational_comparison_isIso m) (L.rationalIntIso_comp m)

end Masullo.ADII.Scholze.RelFrame
