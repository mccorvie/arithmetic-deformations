module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCommon
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ThetaLift
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointLift
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedUniversal

/-! Complete II.3.8.4.1. Realizing the two maps to the common untilt on a single marked test. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
local notation "M" => perfectMarking p B

variable {A W : Type u} [CommRing A] [CommRing W] [Fact (¬ IsUnit (p.val : A))]

private theorem recover_pair {Y Z : 𝒯} (w : (F).obj Z ≃+* A) (σ : Z.obj.ring →+* PreTilt A p.val)
    (hσ : ∀ x, PreTilt.coeff 0 (σ x) = Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (evaluate Z w x))
    (a : Y.obj.ring →+* W) (i : W ≃+* PreTilt A p.val) (g : (F).obj Y →+* A)
    (ha : ∀ y, PreTilt.coeff 0 (i (a y)) =
      Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (g (Ideal.Quotient.mk (P.ideal.map (algebraMap T Y.obj.ring)) y)))
    (s : Y ⟶ Z) (hs : w.toRingHom.comp ((F).map s).hom = g) :
    (i.symm.toRingHom.comp σ).comp s.hom.val.hom.toRingHom = a := by
  let := Y.obj.point.delta
  let q := Ideal.Quotient.mk (P.ideal.map (algebraMap T Y.obj.ring))
  have h : σ.comp s.hom.val.hom.toRingHom = i.toRingHom.comp a := by
    refine (unique_pretilt_lift (DeltaRing.isPerfect_iff.mp Y.property) (g.comp q)).unique ?_ ha
    intro y
    rw [RingHom.comp_apply, hσ]
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hs (q y))
  rw [RingHom.comp_assoc, h]
  exact RingHom.ext fun y ↦ i.symm_apply_apply (a y)

/-- Compatible residue maps to a single integral perfectoid algebra give
parallel arrows under the source. Their reductions recover the original
pair of maps to the tilt of that algebra. -/
public theorem realize (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    [Perfectoid.IsIntegralPerfectoid p.val A]
    {X Y : 𝒯} (f : X ⟶ Y) (a b : Y.obj.ring →+* W) (i : W ≃+* PreTilt A p.val)
    (g k : (F).obj Y →+* A) (h : g.comp ((F).map f).hom = k.comp ((F).map f).hom)
    (ha : ∀ y, PreTilt.coeff 0 (i (a y)) =
      Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (g (Ideal.Quotient.mk (P.ideal.map (algebraMap T Y.obj.ring)) y)))
    (hb : ∀ y, PreTilt.coeff 0 (i (b y)) =
      Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (k (Ideal.Quotient.mk (P.ideal.map (algebraMap T Y.obj.ring)) y))) :
    ∃ (Z : 𝒯) (s t : Y ⟶ Z) (π : Z.obj.ring →+* W), f ≫ s = f ≫ t ∧
      π.comp s.hom.val.hom.toRingHom = a ∧ π.comp t.hom.val.hom.toRingHom = b := by
  let ρ := g.comp ((M).app Y).hom
  have hk : k.comp ((M).app Y).hom = ρ := by
    dsimp only [ρ]
    rw [← MarkedCover.mark f, CommRingCat.hom_comp, ← RingHom.comp_assoc,
      ← RingHom.comp_assoc, h]
  obtain ⟨Z, w, hz⟩ := exists_realization P hp ρ
  obtain ⟨s, hs, _⟩ := hz.unique hp (X := Y) g rfl
  obtain ⟨t, ht, _⟩ := hz.unique hp (X := Y) k hk
  have hρ : (g.comp ((F).map f).hom).comp ((M).app X).hom = ρ := by
    rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, MarkedCover.mark]
  have he : f ≫ s = f ≫ t := by
    apply (hz.unique hp (X := X) _ hρ).unique
    · rw [Functor.map_comp, CommRingCat.hom_comp, ← RingHom.comp_assoc, hs]
    · rw [Functor.map_comp, CommRingCat.hom_comp, ← RingHom.comp_assoc, ht, h]
  let := Z.obj.point.delta
  obtain ⟨σ, hσ, _⟩ := unique_pretilt_lift (DeltaRing.isPerfect_iff.mp Z.property) (evaluate Z w)
  exact ⟨Z, s, t, i.symm.toRingHom.comp σ, he, recover_pair P w σ hσ a i g ha s hs,
    recover_pair P w σ hσ b i k hb t ht⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
