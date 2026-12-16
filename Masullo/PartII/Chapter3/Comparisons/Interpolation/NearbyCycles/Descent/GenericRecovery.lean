module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericResolve

/-! Complete II.3.8.4.1. Compare the original affine étale complex with
the derived sections of the generic cochains on perfect marked tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericUnit
universe u

open CategoryTheory Limits TauCeti PrimeComparison DerivedCategory AlgebraicGeometry
open GenericZero LiftConstants
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "Z" => ComplexShape.up ℤ

variable (p R)

/-- The original affine complex in the big étale cochain model. -/
@[expose] public def affine : CochainComplex AddCommGrpCat.{u+1} ℤ :=
  (Generic.complex p.val).obj (CommRingCat.of R)

/-- The map out of that model by the universal markings followed by the
unit of the derived functor of sections. -/
@[expose] public def comparison : Q.obj (affine p R) ⟶ sections p R :=
  Q.map (restrict p R) ≫ derive (ResidueFibre.sections p R) (model p R)

/-- An injective replacement exists with no change of universe or lower bound. -/
public theorem replacement :
    ∃ (I : CochainComplex.Plus (Sheaf (testTopology p R) AddCommGrpCat.{u+1}))
      (_ : I.obj.IsStrictlyGE 0) (_ : ∀ i, Injective (I.obj.X i))
      (t : model p R ⟶ I), QuasiIso t.hom := by
  have : (model p R).obj.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ (presheafToSheaf (testTopology p R) AddCommGrpCat.{u+1}).map_isZero
      (negative (unopUnop _ ⋙ Generic.onTests p R) i hi)
  obtain ⟨L, t, ht, hi, hL⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (model p R).obj 0
  exact ⟨⟨L, 0, hL⟩, hL, hi, ObjectProperty.homMk t, ht⟩

variable {p R} {I : CochainComplex.Plus (Sheaf (testTopology p R) AddCommGrpCat.{u+1})}

/-- The concrete restriction to sections of any chosen replacement. -/
@[expose] public def resolved (t : model p R ⟶ I) :
    affine p R ⟶ ((ResidueFibre.sections p R).mapHomologicalComplex Z).obj I.obj :=
  restrict p R ≫ ((ResidueFibre.sections p R).mapHomologicalComplex Z).map t.hom

/-- Testing the canonical map at any modulus on one injective replacement
is equivalent to testing it in the derived category. -/
public theorem comparison_iff (m : ℕ) [∀ i, Injective (I.obj.X i)]
    (t : model p R ⟶ I) (ht : QuasiIso t.hom) :
    IsIso ((FiniteFixed.derivedReduction m).map (comparison p R)) ↔
      QuasiIso ((FiniteFixed.reduction m).map (resolved t)) :=
  resolve_iff (ResidueFibre.sections p R) m (restrict p R) t ht

/-- Recovery on an injective replacement suffices to identify the original
small-site integral sections with the generic object on the marked site. -/
public theorem recover [∀ i, Injective (I.obj.X i)]
    (t : model p R ⟶ I) (ht : QuasiIso t.hom)
    (h : QuasiIso ((FiniteFixed.reduction p.val).map (resolved t))) :
    let W := AdicCompletion (Ideal.span {(p.val : R)}) R
    let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
    Nonempty (CommonTarget p.val (EtaleCoefficients.integralSections Y) (sections p R)) :=
  ⟨(CommonTarget.ofMap _ ((comparison_iff p.val t ht).mpr h)).pre
    (Generic.integralIso p.val (CommRingCat.of R)).symm⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericUnit
