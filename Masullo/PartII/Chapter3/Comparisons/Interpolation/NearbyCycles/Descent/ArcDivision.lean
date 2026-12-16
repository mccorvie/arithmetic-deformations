module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRecoveryZero
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueSections

/-! Complete II.3.8.4.1. Divisibility of degree-zero classes is detected on a
single arc cover of the completed generic fibre. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
universe u

open CategoryTheory Limits HomologicalComplex Opposite

/-- The comparison reflects membership in the subgroup of multiples of m. -/
@[expose] public def ReflectsDivision (m : ℕ) {A B : AddCommGrpCat.{u}} (f : A ⟶ B) : Prop :=
  ∀ x, (∃ y, m • y = f x) → ∃ z, m • z = x

/-- Change the models for the source and target. -/
public theorem change_model {m : ℕ} {A B C D : AddCommGrpCat.{u}}
    {f : A ⟶ B} {i : B ⟶ D} (j : A ≅ C) {g : C ⟶ D}
    (he : f ≫ i = j.hom ≫ g) (h : ReflectsDivision m g) : ReflectsDivision m f := by
  rintro x ⟨y, hy⟩
  have e : i (f x) = g (j.hom x) := ConcreteCategory.congr_hom he x
  obtain ⟨z, hz⟩ := h (j.hom x) ⟨i y, by rw [← map_nsmul, hy, e]⟩
  exact ⟨j.inv z, by rw [← map_nsmul, hz, ← ConcreteCategory.comp_apply, Iso.hom_inv_id]; rfl⟩

open LiftConstants

variable {p : ℕ} {R S : CommRingCat.{u}}

/-- Locally constant integral functions are divisible by m if their
pullbacks are. Test the reductions as locally constant finite functions. -/
public theorem functions (m : ℕ) (f : R ⟶ S) (ha : IsArcAt p f.hom) :
    ReflectsDivision m ((Sharp.functions (ULift.{u+1} (ZMod 0))).map
      ((Big.punctured p).map f)) := by
  intro x hx
  let X := PrimeSpectrum ((Big.punctured p).obj R)
  let Y := PrimeSpectrum ((Big.punctured p).obj S)
  let a := Sharp.pull ((Big.punctured p).map f).hom
  change ∃ z : LocallyConstant X (ULift.{u+1} (ZMod 0)), m • z = x
  apply (reduce_zero_iff m X x).mp
  apply ArcClopen.injective f ha (ULift.{u+1} (ZMod m))
  exact (reduce_zero_iff m Y (LocallyConstant.comap a x)).mpr hx

/-- Integral degree-zero cohomology reflects divisibility on arc covers. -/
public theorem along_cover (m : ℕ) (f : R ⟶ S) (ha : IsArcAt p f.hom) :
    ReflectsDivision m (homologyMap ((Generic.cochains p).map f) 0) := by
  let e := Sharp.zero (ULift.{u+1} (ZMod 0)) Generic.integers
  let i := e.app ((Big.punctured p).obj R)
  let j := e.app ((Big.punctured p).obj S)
  exact change_model (i := j.hom) i
    (e.hom.naturality ((Big.punctured p).map f)) (functions m f ha)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
