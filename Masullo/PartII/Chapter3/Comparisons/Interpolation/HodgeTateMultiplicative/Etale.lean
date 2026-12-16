module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Gluing
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-! Complete II.3.8.3.1. The comparison on the affine étale charts pulled back from X. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

section Coordinates

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

private def chartScalars (U : X.AffineEtale) : CommRingCat.of R ⟶ U.left.unop :=
  Spec.preimage (U.hom ≫ f)

private def chartAlgebra (U : X.AffineEtale) : CommAlgCat.{u} R :=
  letI : Algebra R U.left.unop := (chartScalars f U).hom.toAlgebra
  CommAlgCat.of R U.left.unop

private theorem chartScalars_comp {U V : X.AffineEtale} (g : U ⟶ V) :
    chartScalars f V ≫ g.left.unop = chartScalars f U := by
  have hw : Scheme.Spec.map g.left ≫ V.hom = U.hom := CostructuredArrow.w g.hom
  apply Spec.map_injective
  rw [Spec.map_comp, chartScalars, chartScalars, Spec.map_preimage, Spec.map_preimage,
    ← Category.assoc]
  exact congrArg (· ≫ f) hw

private def pullChart {U V : X.AffineEtale} (g : U ⟶ V) :
    chartAlgebra f V ⟶ chartAlgebra f U :=
  letI : Algebra R U.left.unop := (chartScalars f U).hom.toAlgebra
  letI : Algebra R V.left.unop := (chartScalars f V).hom.toAlgebra
  CommAlgCat.ofHom
    { toRingHom := g.left.unop.hom
      commutes' := fun r => congrArg (fun φ => φ.hom r) (chartScalars_comp f g) }

/-- The algebras on the small affine étale site as algebras over the base. -/
public def etaleRings : X.AffineEtaleᵒᵖ ⥤ CommAlgCat.{u} R where
  obj U := chartAlgebra f U.unop
  map g := pullChart f g.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The composite of an étale chart with the given smooth morphism is smooth. -/
public theorem etaleRings_smooth [Smooth f] (U : X.AffineEtaleᵒᵖ) :
    Algebra.Smooth R ((etaleRings f).obj U) := by
  have : Etale U.unop.hom := U.unop.prop
  have h : Smooth (Spec.map (chartScalars f U.unop)) := by
    rw [chartScalars, Spec.map_preimage]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at h
  let : Algebra R U.unop.left.unop := (chartScalars f U.unop).hom.toAlgebra
  exact RingHom.smooth_algebraMap.mp h

end Coordinates

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G) (p : Nat.Primes)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "D" => Scheme.AffineEtale.topology X

/-- Choose a finite set of generators and an Adams diagonal independently
on each affine étale chart. No compatibility of the choices is required. -/
public def etalePresentation (U : X.AffineEtaleᵒᵖ) :
    Presentation N p ((etaleRings f).obj U) := by
  letI := etaleRings_smooth f U
  let h := Algebra.FiniteType.out (R := A ⧸ G.I) (A := (etaleRings f).obj U)
  let V := (chart_exists N (etaleRings_smooth f U) h.choose h.choose_spec).choose
  let e := (resolutions_exist N V p).choose_spec
  exact ⟨V, e.choose, e.choose_spec.2⟩

/-- Paper: Complete Theorem II.3.8.3.1, p. 209, on the charts from X. Both
presheaves are evaluated after the Adams base change and completion. -/
public def etaleComparison (j : ℕ) :
    (presheafToSheaf D (ModuleCat.{u} C)).obj (twistedForms p (etaleRings f) j) ≅
    (presheafToSheaf D _).obj (classPresheaf (etaleRings f) (etalePresentation f N p) j) :=
  comparisonModules _ _ _ j

/-- On the small affine étale site of X, the associated comparison on
the underlying sections respects cup products in all pairs of degrees. -/
public theorem etaleComparison_mul (i j : ℕ) :
    let R := etaleRings f
    let M := etalePresentation f N p
    associatePair D (wedgePair R M i j) ≫ (comparisonSheaves R M D (i+j)).hom =
      prod.map (comparisonSheaves R M D i).hom (comparisonSheaves R M D j).hom ≫
        associatePair D (cupPair R M i j) :=
  comparisonSheaves_mul (etaleRings f) (etalePresentation f N p) D i j

end Masullo.ADIV.PrimeComparison.HodgeTateCup
