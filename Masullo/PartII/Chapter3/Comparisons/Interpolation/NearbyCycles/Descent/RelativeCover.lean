module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PrismLift
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestPrism
import TauCeti.RingTheory.Perfectoid.Integral.Pi

/-! Complete II.3.8.4.1. The covering test can be taken over the original
perfect prism. Its orientation can be taken to be the transported generator. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open TauCeti PrimeComparison PadicTest
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} {B : Type u} [CommRing B]

/-- The cell quotient is identified with the cell ring via θ. -/
public def residueEquiv (q : ℕ) [Fact q.Prime] (A : Type u) [CommRing A]
    [Perfectoid.IsIntegralPerfectoid q A] [Fact (¬ IsUnit (q : A))] :
    (WittVector q (PreTilt A q) ⧸ (Prism.ainf q A).ideal) ≃+* A :=
  (Ideal.quotEquivOfEq Prism.ainf_ideal).trans
    (RingHom.quotientKerEquivOfSurjective
      (Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (p := q) (A := A)))

/-- Reduction of a Witt vector along the residue equivalence. -/
public theorem residueEquiv_mk (q : ℕ) [Fact q.Prime] (A : Type u) [CommRing A]
    [Perfectoid.IsIntegralPerfectoid q A] [Fact (¬ IsUnit (q : A))]
    (x : WittVector q (PreTilt A q)) :
    residueEquiv q A (Ideal.Quotient.mk _ x) = WittVector.fontaineTheta A q x := by
  rw [residueEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

/-- A lift of the structural map to the test prism and a compatible
arc cover on residues, with the absolute comparison on the new base. -/
public theorem relative_of_test (hf : Function.Bijective (DeltaRing.frobenius p.val T))
    (he : P.ideal = Ideal.span {e}) (j : (T ⧸ P.ideal) →+* B)
    {A : Type u} [CommRing A] [Perfectoid.IsIntegralPerfectoid p.val A]
    [Fact (¬ IsUnit (p.val : A))] (g : B →+* A) (ha : IsArcAt p.val g)
    (hc : _root_.IsAbsolutelyIntegrallyClosed A) :
    ∃ (S : Type u) (_ : CommRing S) (_ : DeltaRing p.val S) (Q : Prism p.val S)
      (φ : Prism.Hom P Q) (f : B →+* (S ⧸ Q.ideal)),
      (∀ x, f (j (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ (φ x)) ∧
      Q.ideal = Ideal.span {φ e} ∧ Q.IsBounded ∧
      Function.Bijective (DeltaRing.frobenius p.val S) ∧ IsArcAt p.val f ∧
      _root_.IsAbsolutelyIntegrallyClosed (S ⧸ Q.ideal) ∧
      ∀ (D : RelativeCech p (CommAlgCat.of (S ⧸ Q.ideal) (S ⧸ Q.ideal)))
        (L : RelativeLaurent D (φ e)), L.HasCommonTarget := by
  let S := WittVector p.val (PreTilt A p.val)
  let Q := Prism.ainf p.val A
  let φ := prismLift P hf (g.comp j)
  let w := residueEquiv p.val A
  have hφ : Q.ideal = Ideal.span {φ e} := prismLift_ideal P hf _ he
  have hb : Q.IsBounded := Prism.isBounded_ainf
  have hq : Function.Bijective (DeltaRing.frobenius p.val S) :=
    DeltaRing.isPerfect_iff.mp isPerfect_wittVector
  have h := isAbsolutelyIntegrallyClosed_of_surjective w.symm.toRingHom w.symm.surjective hc
  refine ⟨S, inferInstance, inferInstance, Q, φ, w.symm.toRingHom.comp g, ?_, hφ,
    hb, hq, ha.comp (IsArcAt.equiv _ _), h, fun D L ↦ Absolute.common Q L hφ hb hq h⟩
  intro x
  apply w.symm_apply_eq.mpr
  rw [show w = _ from (rfl : w = residueEquiv p.val A), residueEquiv_mk]
  exact (theta_prismLift P hf (g.comp j) x).symm

/-- Given a p-complete affine over the prism residue ring with nonempty
generic fibre, choose a relative covering test. -/
public theorem exists_relative_cover (hf : Function.Bijective (DeltaRing.frobenius p.val T))
    (he : P.ideal = Ideal.span {e}) (j : (T ⧸ P.ideal) →+* B)
    [IsAdicComplete (Ideal.span {(p.val : B)}) B]
    [Nontrivial (Localization.Away (p.val : B))] :
    ∃ (S : Type u) (_ : CommRing S) (_ : DeltaRing p.val S) (Q : Prism p.val S)
      (φ : Prism.Hom P Q) (f : B →+* (S ⧸ Q.ideal)),
      (∀ x, f (j (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ (φ x)) ∧
      Q.ideal = Ideal.span {φ e} ∧ Q.IsBounded ∧
      Function.Bijective (DeltaRing.frobenius p.val S) ∧ IsArcAt p.val f ∧
      _root_.IsAbsolutelyIntegrallyClosed (S ⧸ Q.ideal) ∧
      ∀ (D : RelativeCech p (CommAlgCat.of (S ⧸ Q.ideal) (S ⧸ Q.ideal)))
        (L : RelativeLaurent D (φ e)), L.HasCommonTarget := by
  let c := coveringTest p.val B (nonempty_index p.val B)
  have : Fact (¬ IsUnit (p.val : c.ProdRing)) := by
    obtain ⟨i⟩ := c.nonempty
    refine ⟨fun h ↦ IsCell.not_isUnit_p (p := p.val) (V := c.Cell i) ?_⟩
    simpa only [map_natCast] using h.map (Pi.evalRingHom c.Cell i)
  exact relative_of_test P hf he j c.structureMap (test_arc p.val B _) (closed_test c)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
