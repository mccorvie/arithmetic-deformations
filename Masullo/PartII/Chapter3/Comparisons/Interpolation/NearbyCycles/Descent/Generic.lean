module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LocalZero
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Acyclic.Concentration
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Principal

/-! Complete II.3.8.4.1. Local concentration on the mixed-characteristic
side with completion followed by inversion in the order of the theorem. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open CategoryTheory Limits Opposite AlgebraicGeometry PrimeComparison.EtaleCoefficients
open TauCeti
attribute [local instance] HasDerivedCategory.standard
universe u

private theorem closed_product (p : ℕ) [Fact p.Prime] (ι : Type u)
    (R : ι → Type u) [∀ i, CommRing (R i)] [∀ i, IsCell p (R i)] :
    _root_.IsAbsolutelyIntegrallyClosed
      (AdicCompletion (Ideal.span {(p : ∀ i, R i)}) (∀ i, R i)) := by
  have hc (i : ι) : IsAdicComplete (Ideal.span {(p : R i)}) (R i) :=
    IsCell.toIsAdicComplete (p := p)
  have : IsAdicComplete (Ideal.span {(p : ∀ i, R i)}) (∀ i, R i) :=
    IsAdicComplete.pi_span_singleton (fun i => (p : R i))
  let e := (AdicCompletion.ofAlgEquiv (Ideal.span {(p : ∀ i, R i)})).toRingEquiv
  apply isAbsolutelyIntegrallyClosed_of_surjective e.toRingHom e.surjective
  apply Acyclic.product_aic
  intro i
  have : TauCeti.IsAbsolutelyIntegrallyClosed (R i) :=
    IsCell.toIsAbsolutelyIntegrallyClosed (p := p)
  exact isAbsolutelyIntegrallyClosed_of_exists_root
    (fun f hf hd => TauCeti.IsAbsolutelyIntegrallyClosed.exists_root f hf hd)

/-- The empty product is allowed. The generic open is formed from the
completed product and need not be a disjoint union of the generic opens. -/
public theorem completed_product (p : ℕ) [Fact p.Prime] (ι : Type u)
    (R : ι → Type u) [∀ i, CommRing (R i)] [∀ i, IsCell p (R i)]
    (m : ℕ) [NeZero m] (n : ℤ) (hn : n ≠ 0) :
    let B := ∀ i, R i
    let W := AdicCompletion (Ideal.span {(p : B)}) B
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} n).obj
      (value (Spec (CommRingCat.of (Localization.Away (p : W)))) m)) :=
  Acyclic.value_away (closed_product p ι R) _ m n hn

/-- The nonzero-degree cohomology presheaves of any functorial model
of the generic étale values have zero associated sheaf. No compatibility
of the chosen objectwise identifications is needed for vanishing. -/
public theorem generic_local_zero (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    [HasWeakSheafify (topology.{u} p) AddCommGrpCat.{u+1}]
    (K : (CommRingCat.{u}ᵒᵖ)ᵒᵖ ⥤ DerivedCategory AddCommGrpCat.{u+1})
    (h : ∀ B : CommRingCat.{u}, let W := AdicCompletion (Ideal.span {(p : B)}) B
      Nonempty (K.obj (op (op B)) ≅ value (Spec (CommRingCat.of (Localization.Away (p : W)))) m))
    (n : ℤ) (hn : n ≠ 0) :
    IsZero ((presheafToSheaf (topology p) AddCommGrpCat.{u+1}).obj
      (K ⋙ DerivedCategory.homologyFunctor _ n)) := by
  apply sheafify_zero_on_products
  intro ι R _ _
  obtain ⟨e⟩ := h (CommRingCat.of (∀ i, R i))
  exact (completed_product p ι R m n hn).of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso e)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
