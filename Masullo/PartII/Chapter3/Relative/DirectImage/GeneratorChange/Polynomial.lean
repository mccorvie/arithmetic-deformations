module

public import Masullo.PartII.Chapter3.Completed.ChartSubstitutions
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Definition 3.1.3, p. 15. Characterization of finite
refinement morphisms by their polynomial lifts. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Substitution
open AlgebraicGeometry CategoryTheory
universe u
local notation "Δ" => SimplexCategory

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Z : Scheme.{u}}
    {f : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    {C D : DiagonalChart f}

private theorem polynomial_unique [Smooth f] (h : C.Refines D) {i j : Δ} (θ : i ⟶ j)
    (l : C.envelope i.len N →+* D.envelope j.len N)
    (hl : l.comp (C.polynomialMap i.len N) =
      (D.polynomialMap j.len N).comp (DiagonalChart.substitution h θ).toRingHom) :
    l = (DiagonalChart.envelopeMap N h θ).toRingHom := by
  have ha (r : A) : l (algebraMap A _ r) = algebraMap A _ r := by
    have hr := RingHom.congr_fun hl (MvPolynomial.C r)
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, DiagonalChart.substitution, MvPolynomial.rename_C] at hr
    exact hr
  let k : C.envelope i.len N →ₐ[A] D.envelope j.len N :=
    { __ := l, commutes' := ha }
  have e : k = DiagonalChart.envelopeMap N h θ :=
    (DiagonalChart.envelopeMap_exists N h θ).unique hl
      (DiagonalChart.envelopeMap_exists N h θ).exists.choose_spec
  exact congrArg AlgHom.toRingHom e

/-- Paper: ADIV Definition 3.1.3, p. 15. A map on finite coefficients
induced by a ring map with the specified action on polynomials is the
prescribed refinement, even if scalar compatibility was not supplied. -/
public theorem coefficient_unique [Smooth f] (h : C.Refines D)
    {i j : Δ} (θ : i ⟶ j) {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r)
    (t : C.coefficient i.len N m r →+* D.coefficient j.len N m' r')
    (l : C.envelope i.len N →+* D.envelope j.len N)
    (hl : l.comp (C.polynomialMap i.len N) =
      (D.polynomialMap j.len N).comp (DiagonalChart.substitution h θ).toRingHom)
    (ht : t.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp l) :
    t = DiagonalChart.coefficientMap N h θ hm hr := by
  have e := polynomial_unique h θ l hl
  apply RingHom.ext
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine (RingHom.congr_fun ht z).trans ?_
  exact (congrArg (Ideal.Quotient.mk (D.precisionIdeal j.len N m' r'))
    (RingHom.congr_fun e z)).trans Ideal.quotientMap_mk.symm

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Substitution
