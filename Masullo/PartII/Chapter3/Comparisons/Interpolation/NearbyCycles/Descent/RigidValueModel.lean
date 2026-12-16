module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidValueCone
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportResult
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpResult
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Acyclic.Concentration

/-! Complete II.3.8.4.1. The uncompleted big-site complex on affines and the
vanishing test for its scalar cone. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidValue
universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Generic
open PrimeComparison.EtaleCoefficients PrimeComparison.FiniteFixed DerivedCategory
attribute [local instance] HasDerivedCategory.standard
local notation:max "H" i:arg => DerivedCategory.homologyFunctor AddCommGrpCat i
local notation "emb" => ComplexShape.embeddingUpNat

/-- Affine integral cochains evaluated before any completion or localization. -/
@[expose] public def integral :
    CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  opOp _ ⋙ Scheme.Spec.op ⋙ Big.evaluate integers.cocomplex

/-- Integral cochains on any affine are termwise divisible by m. -/
public theorem divisible (m : ℕ) [NeZero m] (R : CommRingCat.{u}) :
    TorsionTotal.Divisible m (integral.obj R) := by
  intro i
  change Epi (m • 𝟙 (((Big.evaluate integers.cocomplex).obj (op (Spec R))).X i))
  rw [Big.evaluate_X]
  exact TorsionTotal.epi_sections.{_,_,u+1} Scheme.etaleTopology m (NeZero.ne m)
    (integers.cocomplex.X i) (Spec R)

private def comparison (R : CommRingCat.{u}) :
    Q.obj ((integral.obj R).extend emb) ≅ integralValue (Spec R) :=
  Big.evaluatedValueIso 0 _ integers

private theorem along {A B : AddCommGrpCat.{u}} (e : A ≅ B) (m : ℕ)
    (h : Mono (m • 𝟙 B)) : Mono (m • 𝟙 A) := by
  have : Mono ((m • 𝟙 A) ≫ e.hom) := by
    have eq : (m • 𝟙 A) ≫ e.hom = e.hom ≫ (m • 𝟙 B) := by
      rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]
    rw [eq]
    infer_instance
  exact mono_of_mono _ e.hom

/-- First integral étale cohomology has no m-torsion on any affine. -/
public theorem regular (m : ℕ) [NeZero m] (R : CommRingCat.{u}) :
    Mono ((H 1).map (m • 𝟙 (Q.obj ((integral.obj R).extend emb)))) := by
  have h := GenericZero.regular_one (Spec R) m
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h ⊢
  exact along ((H 1).mapIso (comparison R)) m h

private def finite (m : ℕ) [NeZero m] (R : CommRingCat.{u}) :
    Q.obj ((PrimeComparison.FiniteFixed.reduction m).obj ((integral.obj R).extend emb)) ≅ value (Spec R) m :=
  (derivedReductionIso m).symm.app _ ≪≫
    (PrimeComparison.FiniteFixed.derivedReduction m).mapIso (comparison R) ≪≫ integralReductionIso _ m

/-- Absolute integral closedness concentrates the scalar cone in degree zero. -/
public theorem concentrated (m : ℕ) [NeZero m] (R : CommRingCat.{u})
    (ha : IsAbsolutelyIntegrallyClosed R) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((H i).obj (Q.obj ((PrimeComparison.FiniteFixed.reduction m).obj ((integral.obj R).extend emb)))) :=
  (Acyclic.value_spec ha m i hi).of_iso ((H i).mapIso (finite m R))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidValue
