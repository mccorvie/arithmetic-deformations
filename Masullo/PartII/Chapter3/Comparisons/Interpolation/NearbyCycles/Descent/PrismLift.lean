module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ThetaLift
public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.Ainf
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

/-! Complete II.3.8.4.1. A residue map to an integral perfectoid test
ring determines the map from the original perfect prism to its Ainf prism. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open TauCeti

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
  {A : Type*} [CommRing A] [Perfectoid.IsIntegralPerfectoid p A] [Fact (¬ IsUnit (p : A))]
  (P : Prism p T)

/-- The unique prism map to Ainf inducing the chosen residue map. -/
public theorem unique_prism_lift (hf : Function.Bijective (DeltaRing.frobenius p T))
    (g : (T ⧸ P.ideal) →+* A) :
    ∃! φ : Prism.Hom P (Prism.ainf p A),
      ∀ x, WittVector.fontaineTheta A p (φ x) = g (Ideal.Quotient.mk P.ideal x) := by
  obtain ⟨f, he, hu⟩ := unique_theta_lift hf (g.comp (Ideal.Quotient.mk P.ideal))
  have hl : P.ideal.map f ≤ (Prism.ainf p A).ideal := by
    rw [Prism.ainf_ideal, Ideal.map_le_iff_le_comap]
    intro x hx
    change WittVector.fontaineTheta A p (f x) = 0
    exact (RingHom.congr_fun he x).trans (by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])
  refine ⟨⟨f, delta_of_witt hf.2 f, hl⟩, RingHom.congr_fun he, fun ψ hψ ↦ ?_⟩
  exact Prism.Hom.ext (hu ψ.toRingHom (RingHom.ext hψ))

/-- The chosen relative map from P to Ainf(A). -/
public def prismLift (hf : Function.Bijective (DeltaRing.frobenius p T))
    (g : (T ⧸ P.ideal) →+* A) : Prism.Hom P (Prism.ainf p A) :=
  (unique_prism_lift P hf g).choose

/-- Reduction of the prism lift is the specified map. -/
public theorem theta_prismLift (hf : Function.Bijective (DeltaRing.frobenius p T))
    (g : (T ⧸ P.ideal) →+* A) (x : T) :
    WittVector.fontaineTheta A p (prismLift P hf g x) = g (Ideal.Quotient.mk P.ideal x) :=
  (unique_prism_lift P hf g).choose_spec.1 x

/-- The image of the original generator generates the target ideal. -/
public theorem prismLift_ideal (hf : Function.Bijective (DeltaRing.frobenius p T))
    (g : (T ⧸ P.ideal) →+* A) {e : T} (he : P.ideal = Ideal.span {e}) :
    (Prism.ainf p A).ideal = Ideal.span {prismLift P hf g e} := by
  rw [← (prismLift P hf g).map_ideal_eq, he, Ideal.map_span, Set.image_singleton]
  rfl

/-- The lifted maps are compatible with changes of perfectoid test ring. -/
public theorem prismLift_natural (hf : Function.Bijective (DeltaRing.frobenius p T))
    (g : (T ⧸ P.ideal) →+* A) {B : Type*} [CommRing B]
    [Perfectoid.IsIntegralPerfectoid p B] [Fact (¬ IsUnit (p : B))] (a : A →+* B) :
    (WittVector.map (PreTilt.map p a)).comp (prismLift P hf g).toRingHom =
      (prismLift P hf (a.comp g)).toRingHom := by
  apply (unique_theta_lift hf ((a.comp g).comp (Ideal.Quotient.mk P.ideal))).unique
  · apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, WittVector.theta_natural, Prism.Hom.coe_toRingHom,
      theta_prismLift]
  · exact RingHom.ext (theta_prismLift P hf (a.comp g))

/-- A commuting triangle on residues gives a commuting triangle of
prisms. This also applies to refinements with a new source prism. -/
public theorem prismLift_comp (hf : Function.Bijective (DeltaRing.frobenius p T))
    (g : (T ⧸ P.ideal) →+* A) {S : Type*} [CommRing S] [DeltaRing p S]
    (Q : Prism p S) (hq : Function.Bijective (DeltaRing.frobenius p S))
    (k : (S ⧸ Q.ideal) →+* A) (a : Prism.Hom P Q)
    (h : ∀ x, k (Ideal.Quotient.mk Q.ideal (a x)) = g (Ideal.Quotient.mk P.ideal x)) :
    (prismLift Q hq k).comp a = prismLift P hf g := by
  apply (unique_prism_lift P hf g).unique
  · intro x
    rw [Prism.Hom.comp_apply, theta_prismLift, h]
  · exact theta_prismLift P hf g

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
