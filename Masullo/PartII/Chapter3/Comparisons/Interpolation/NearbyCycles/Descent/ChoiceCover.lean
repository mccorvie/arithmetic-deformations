module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceCanonical
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RelativeCover

/-! Complete II.3.8.4.1. Realizing the comparison on a covering
marked prism with the same target as integral specialization. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
open TauCeti CategoryTheory PrimeComparison EtaleCoefficients AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
    {C : CommAlgCat.{u} T} (Z : RelativeMark p R C) (e : T)

/-- The integral local comparison with target exactly the fixed
complex receiving the natural specialization from any relative presentation. -/
public def LocalComparison : Prop :=
  letI := Z.delta
  let B := C ⧸ Z.prism.ideal
  let W := AdicCompletion (Ideal.span {(p.val : B)}) B
  let η := Spec (CommRingCat.of (Localization.Away (p.val : W)))
  Nonempty (CommonTarget p.val (integralSections η)
    (fixedObject (constant (canonical Z e).frob)))

/-- Absolute comparison gives the local cospan on each such marked prism. -/
public theorem localComparison_of_closed
    (he : H = Ideal.span {e})
    (hf : Function.Bijective (@DeltaRing.frobenius p.val C _ _ Z.delta))
    (hc : letI := Z.delta
          _root_.IsAbsolutelyIntegrallyClosed (C ⧸ Z.prism.ideal)) :
    LocalComparison Z e := by
  let := Z.delta
  have hi : Z.prism.ideal = Ideal.span {algebraMap T C e} := by
    rw [Z.ideal_eq, he, Ideal.map_span, Set.image_singleton]
  have := orbit_localizes Z e
  let E := Localization (Completed.orbit p e C)
  let K := BaseOpen.laurent p Z.prism Z.bounded (algebraMap T C e) E
  exact Absolute.common Z.prism K hi Z.bounded hf hc

variable (P : Prism p.val T) (A : CommAlgCat.{u} (T ⧸ P.ideal))
local notation "W" => AdicCompletion (Ideal.span {(p.val : A)}) A

/-- A nonempty completed generic fibre admits a cover at p by a marked
prism on which the natural integral specialization has a comparison.
The two residue maps agree on the entire input algebra. -/
public theorem exists_comparable_mark
    (hf : Function.Bijective (DeltaRing.frobenius p.val T)) (he : P.ideal = Ideal.span {e})
    (h : Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W))))) :
    ∃ (B : CommAlgCat.{u} T) (Y : RelativeMark p A B),
      letI := Y.delta
      ∃ f : W →+* (B ⧸ Y.prism.ideal),
        (∀ x, Ideal.quotEquivOfEq Y.ideal_eq (f (algebraMap A (W) x)) = Y.mark x) ∧
        IsArcAt p.val f ∧ Function.Bijective (DeltaRing.frobenius p.val B) ∧
        _root_.IsAbsolutelyIntegrallyClosed (B ⧸ Y.prism.ideal) ∧ LocalComparison Y e := by
  have hn : Nontrivial (Localization.Away (p.val : W)) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp h
  have hc : IsAdicComplete (Ideal.map (algebraMap A (W)) (Ideal.span {(p.val : A)})) (W) :=
    (IsAdicComplete.map_algebraMap_iff (Ideal.span {(p.val : A)}) (W)).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hc
  let j := (algebraMap A (W)).comp (algebraMap (T ⧸ P.ideal) A)
  obtain ⟨S, _, δ, Q, φ, f, ho, _, hb, hq, ha, hcl, _⟩ := exists_relative_cover P hf he j
  let := φ.toRingHom.toAlgebra
  let B := CommAlgCat.of T S
  have hi : Q.ideal = P.ideal.map (algebraMap T S) := φ.map_ideal_eq.symm
  let Y : RelativeMark p A B :=
    { delta := δ
      prism := Q
      bounded := hb
      ideal_eq := hi
      delta_base := fun t ↦ (φ.map_delta t).symm
      mark := (Ideal.quotEquivOfEq hi).toRingHom.comp (f.comp (algebraMap A (W)))
      over_base := by
        intro t
        change Ideal.quotEquivOfEq hi (f (j (Ideal.Quotient.mk _ t))) = _
        rw [ho]
        exact Ideal.quotEquivOfEq_mk hi _ }
  exact ⟨B, Y, f, fun _ ↦ rfl, ha, hq, hcl, localComparison_of_closed Y e he hq hcl⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
