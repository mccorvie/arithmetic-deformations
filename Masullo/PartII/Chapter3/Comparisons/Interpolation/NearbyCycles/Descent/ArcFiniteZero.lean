module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcConeDivision

/-! Complete II.3.8.4.1. Injectivity on degree zero of the affine comparison
with finite coefficients, before making any descent assumption. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
universe u

open CategoryTheory Limits CochainComplex DerivedCategory HomologySequence
open PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard
local notation:max "H" i:arg => homologyFunctor AddCommGrpCat i

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ}

open AlgebraicGeometry
attribute [local instance] PrimeComparison.EtaleCoefficients.enoughInjectives

private theorem via {A B C D : AddCommGrpCat.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (i : A ≅ C) (j : B ≅ D) (e : f ≫ j.hom = i.hom ≫ g) (h : Mono g) : Mono f := by
  have : Mono (f ≫ j.hom) := by rw [e]; infer_instance
  exact mono_of_mono _ j.hom

private theorem transfer {A B : AddCommGrpCat.{u}} (i : A ≅ B) (m : ℕ)
    (h : Mono (m • 𝟙 B)) : Mono (m • 𝟙 A) := by
  refine via i i ?_ h
  rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]

private theorem to_cochains (f : K ⟶ L) (h : Mono ((H 0).map (Q.map f))) :
    Mono (HomologicalComplex.homologyMap f 0) :=
  via ((homologyFunctorFactors _ 0).symm.app _) ((homologyFunctorFactors _ 0).symm.app _)
    ((homologyFunctorFactors _ 0).inv.naturality f) h

private theorem regular {p : ℕ} (R : CommRingCat.{u}) (m : ℕ) [NeZero m] :
    Mono ((H 1).map (m • 𝟙 (Q.obj ((Generic.complex p).obj R)))) := by
  let W := AdicCompletion (Ideal.span {(p : R)}) R
  let Y := Spec (CommRingCat.of (Localization.Away (p : W)))
  let e := Generic.integralIso p R
  have h := GenericZero.regular_one Y m
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact transfer ((H 1).mapIso e) m h

variable {p : ℕ} {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}

/-- On any affine ring the actual recovery map after derived reduction
modulo any positive integer is injective in degree zero. -/
public theorem recovery_zero (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t)
    (m : ℕ) [NeZero m] (R : CommRingCat.{u}) :
    Mono (HomologicalComplex.homologyMap ((ArcResolution.modCoefficients m).map
      ((ArcResolution.recovery t).app R)) 0) := by
  let f := HomologicalComplex.extendMap ((ArcResolution.recovery t).app R) ComplexShape.embeddingUpNat
  have h := cone m f (derived t ht m R) (regular (p := p) R m)
  exact to_cochains ((PrimeComparison.FiniteFixed.reduction m).map f) h


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
