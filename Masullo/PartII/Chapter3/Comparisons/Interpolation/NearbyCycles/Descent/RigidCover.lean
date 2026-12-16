module

public import TauCeti.RingTheory.RingHom.ArcCover
public import StacksFrontier.RingTheory.AbsolutelyIntegrallyClosed
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Acyclic.Absolutely
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Auxiliary algebra for Complete II.3.8.4.1, p. 211. We construct an integral
arc-cover by taking the integral closure in a product of geometric residue fields. -/

public section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidCover

universe u

section
open Polynomial

/-- A root in the ambient ring is integral over the integral closure and hence
over the original ring. This argument also works when the structure map has kernel. -/
theorem integralClosure_aic (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
    (h : IsAbsolutelyIntegrallyClosed A) : IsAbsolutelyIntegrallyClosed (integralClosure R A) := by
  apply isAbsolutelyIntegrallyClosed_of_exists_root
  intro p hp hd
  let i := algebraMap (integralClosure R A) A
  have hi : Function.Injective i := Subtype.val_injective
  obtain ⟨x, hx⟩ := h.exists_root (p.map i) (hp.map i)
    ((natDegree_map_eq_of_injective hi p).symm ▸ hd)
  rw [eval_map] at hx
  have hx' : IsIntegral (integralClosure R A) x := ⟨p, hp, hx⟩
  let y : integralClosure R A := ⟨x, isIntegral_trans x hx'⟩
  refine ⟨y, hi ?_⟩
  rw [map_zero, ← eval₂_at_apply]
  exact hx

end

section

private theorem cover_of_product (R : Type u) [CommRing R]
    (K : PrimeSpectrum R → Type u) [∀ p, Field (K p)] [∀ p, IsAlgClosed (K p)]
    (g : ∀ p, R →+* K p) (hg : ∀ p, RingHom.ker (g p) = p.asIdeal) :
    ∃ (S : Type u) (_ : CommRing S) (f : R →+* S),
      f.IsIntegral ∧ f.IsArcCover ∧ IsAbsolutelyIntegrallyClosed S := by
  let A := ∀ p, K p
  let _ : Algebra R A := (RingHom.pi g).toAlgebra
  let S := integralClosure R A
  let f := algebraMap R S
  have hf : f.IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  refine ⟨S, inferInstance, f, hf, ?_, integralClosure_aic R
    (Acyclic.product_aic K fun p => (isAbsolutelyIntegrallyClosed_iff_isAlgClosed _).mpr
      inferInstance)⟩
  apply RingHom.IsVCover.isArcCover
  apply RingHom.IsVCover.of_isIntegral_of_comap_surjective hf
  intro p
  -- Evaluation on the integral closure still restricts to g p on the base.
  let e : S →+* K p := (Pi.evalRingHom K p).comp S.val.toRingHom
  refine ⟨⟨RingHom.ker e, RingHom.ker_isPrime e⟩, PrimeSpectrum.ext ?_⟩
  exact hg p

end

/-- Every commutative ring admits an integral arc-cover by an absolutely integrally
closed ring in the same universe. -/
theorem exists_cover (R : Type u) [CommRing R] :
    ∃ (S : Type u) (_ : CommRing S) (f : R →+* S),
      f.IsIntegral ∧ f.IsArcCover ∧ IsAbsolutelyIntegrallyClosed S := by
  refine cover_of_product R (fun p => AlgebraicClosure p.asIdeal.ResidueField)
    (fun p => (algebraMap p.asIdeal.ResidueField _).comp
      (algebraMap R p.asIdeal.ResidueField)) ?_
  intro p
  ext r
  rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ (RingHom.injective _),
    Ideal.algebraMap_residueField_eq_zero]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidCover
