module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.EvaluateLaurent
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RelativeCover

/-! Complete II.3.8.4.1. Simultaneous specialization of the given affine
and its relative Laurent diagram along a single cover. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open TauCeti CategoryTheory PrimeComparison AlgebraicGeometry
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} {R : CommAlgCat.{u} (T ⧸ P.ideal)}
    {D : RelativeCech p R} (L : RelativeLaurent D e)

local notation "W" => AdicCompletion (Ideal.span {(p.val : R)}) R
local notation "ι" => algebraMap R (W)

/-- When the completed generic fibre is nonempty there is a cover at p
and a Frobenius-equivariant specialization of the original diagram to
a diagram admitting a common target. The map before localization realizes
the same residue point. This supplies local maps, without asserting descent. -/
public theorem exists_laurent_cover (hf : Function.Bijective (DeltaRing.frobenius p.val T))
    (he : P.ideal = Ideal.span {e})
    (h : Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W))))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : DeltaRing p.val S) (Q : Prism p.val S)
      (φ : Prism.Hom P Q) (f : W →+* (S ⧸ Q.ideal)) (hb : Q.IsBounded),
      IsArcAt p.val f ∧ Q.ideal = Ideal.span {φ e} ∧
      Function.Bijective (DeltaRing.frobenius p.val S) ∧
      _root_.IsAbsolutelyIntegrallyClosed (S ⧸ Q.ideal) ∧
      let E := Localization (BaseOpen.orbit p (φ e))
      let K := BaseOpen.laurent p Q hb (φ e) E
      K.HasCommonTarget ∧
      ∃ w : L.rings ⟶ K.rings, L.frob ≫ w = w ≫ K.frob ∧
        ∀ a, ∃ v : D.rings.obj a →+* S,
          (∀ x, v (algebraMap T (D.rings.obj a) x) = φ x) ∧
          (∀ r x, (D.point a).mark r = Ideal.Quotient.mk _ x →
            f (ι r) = Ideal.Quotient.mk _ (v x)) ∧
          ∀ x, (w.app a).hom (L.loc a x) = algebraMap S E (v x) := by
  have hn : Nontrivial (Localization.Away (p.val : W)) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp h
  have hc : IsAdicComplete (Ideal.map (ι) (Ideal.span {(p.val : R)})) (W) :=
    (IsAdicComplete.map_algebraMap_iff (Ideal.span {(p.val : R)}) (W)).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hc
  let j := (ι).comp (algebraMap (T ⧸ P.ideal) R)
  obtain ⟨S, _, _, Q, φ, f, ho, hi, hb, hq, ha, hcl, hK⟩ :=
    exists_relative_cover P hf he j
  refine ⟨S, inferInstance, inferInstance, Q, φ, f, hb, ha, hi, hq, hcl, hK _ _, ?_⟩
  exact evaluate_laurent P L Q φ (Localization (BaseOpen.orbit p (φ e))) hb
    (f.comp (ι)) ho

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
