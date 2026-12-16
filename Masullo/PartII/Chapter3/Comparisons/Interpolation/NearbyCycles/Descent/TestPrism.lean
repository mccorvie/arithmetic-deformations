module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Covering
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Absolute.Comparison
import TauCeti.RingTheory.Perfectoid.Integral.Pi
import TauCeti.RingTheory.Prismatic.Ainf
import TauCeti.RingTheory.Prismatic.Orientation

/-! Complete II.3.8.4.1. Realization of the universal cell cover as the
quotient of a bounded perfect prism with the affine comparison. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open TauCeti PrimeComparison PadicTest
universe u

/-- Transport the monic root property from the test ring to the
small étale vanishing criterion. -/
public theorem closed_test {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B]
    (c : PadicTest p B) : _root_.IsAbsolutelyIntegrallyClosed c.ProdRing :=
  isAbsolutelyIntegrallyClosed_of_exists_root fun f hf hd =>
    TauCeti.IsAbsolutelyIntegrallyClosed.exists_root f hf hd

private theorem nonunit {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B]
    (c : PadicTest p B) : ¬ IsUnit (p : c.ProdRing) := by
  obtain ⟨i⟩ := c.nonempty
  intro h
  have h' := h.map (Pi.evalRingHom c.Cell i)
  rw [map_natCast] at h'
  exact IsCell.not_isUnit_p h'

private theorem prism_of_test (p : Nat.Primes) [Fact p.val.Prime]
    {B A : Type u} [CommRing B] [CommRing A]
    [Perfectoid.IsIntegralPerfectoid p.val A] [Fact (¬ IsUnit (p.val : A))]
    (g : B →+* A) (ha : IsArcAt p.val g) (hA : _root_.IsAbsolutelyIntegrallyClosed A) :
    ∃ (T : Type u) (_ : CommRing T) (_ : DeltaRing p.val T)
      (P : Prism p.val T) (e : T) (f : B →+* (T ⧸ P.ideal)),
      P.ideal = Ideal.span {e} ∧ P.IsBounded ∧
      Function.Bijective (DeltaRing.frobenius p.val T) ∧ IsArcAt p.val f ∧
      _root_.IsAbsolutelyIntegrallyClosed (T ⧸ P.ideal) ∧
      ∀ (D : RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal)))
        (L : RelativeLaurent D e), L.HasCommonTarget := by
  let T := WittVector p.val (PreTilt A p.val)
  let P := Prism.ainf p.val A
  let w : (T ⧸ P.ideal) ≃+* A := by
    rw [show P.ideal = _ from Prism.ainf_ideal]
    exact RingHom.quotientKerEquivOfSurjective
        (Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (p := p.val) (A := A))
  have ho : P.IsOrientable := Prism.isOrientable_ainf
  obtain ⟨d⟩ := ho.nonempty_orientation
  have hb : P.IsBounded := Prism.isBounded_ainf
  have hf : Function.Bijective (DeltaRing.frobenius p.val T) :=
    DeltaRing.isPerfect_iff.mp isPerfect_wittVector
  have hc := isAbsolutelyIntegrallyClosed_of_surjective w.symm.toRingHom w.symm.surjective
    hA
  refine ⟨T, inferInstance, inferInstance, P, d.gen, w.symm.toRingHom.comp g,
    d.ideal_eq, hb, hf, ha.comp (IsArcAt.equiv _ _), hc, ?_⟩
  exact fun D L => Absolute.common P L d.ideal_eq hb hf hc

/-- Every p-complete affine with nonempty generic fibre admits an
arc cover at p by the quotient of a bounded perfect prism. For every
relative Laurent presentation of this quotient over its own prism the
two integral complexes admit a common target invertible modulo p. -/
public theorem exists_cover (p : Nat.Primes) [Fact p.val.Prime]
    (B : Type u) [CommRing B] [IsAdicComplete (Ideal.span {(p.val : B)}) B]
    [Nontrivial (Localization.Away (p.val : B))] :
    ∃ (T : Type u) (_ : CommRing T) (_ : DeltaRing p.val T)
      (P : Prism p.val T) (e : T) (f : B →+* (T ⧸ P.ideal)),
      P.ideal = Ideal.span {e} ∧ P.IsBounded ∧
      Function.Bijective (DeltaRing.frobenius p.val T) ∧ IsArcAt p.val f ∧
      _root_.IsAbsolutelyIntegrallyClosed (T ⧸ P.ideal) ∧
      ∀ (D : RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal)))
        (L : RelativeLaurent D e), L.HasCommonTarget := by
  let c := coveringTest p.val B (nonempty_index p.val B)
  have hu : Fact (¬ IsUnit (p.val : c.ProdRing)) := ⟨nonunit c⟩
  exact prism_of_test p c.structureMap (test_arc p.val B _) (closed_test c)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
