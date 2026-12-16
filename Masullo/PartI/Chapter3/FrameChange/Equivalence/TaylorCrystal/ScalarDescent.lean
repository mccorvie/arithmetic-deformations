module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SquareAverage

/-! Complete I.3.5.7, p. 112. The equalizer of scalars on the actual
mixed cover is exactly the base ring. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory MixedTest Relative MvPolynomial
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

include A in
theorem triple_bound : DivisionBound (I(E.test)) (QCrys.qInteger E.test.q p) := by
  let c := fun i => A.left (F.lift.t i)
  let V := test A.test c (pair_bound A)
  obtain ⟨e,he⟩ := triple_iso A E
  have hq : e V.q = E.test.q := (RingHom.congr_fun he (C A.test.q)).trans
    ((evaluate_coeff _ _ _ _).trans (includePair A E).toric)
  exact divisionBound_retract (T := E.test) (U := V) e.symm.toRingHom e.toRingHom
    (e.symm_apply_eq.mpr hq.symm) (RingHom.ext e.apply_symm_apply)
    (divisionBound_qInteger A.test c (pair_bound A))

theorem scalar_descent (b : E.test.B)
    (h : ∀ ⦃T : (framed F p).FullSubcategory⦄ (f g : triple E ⟶ T),
      includePair A E ≫ f.hom = includePair A E ≫ g.hom → f.hom.map b = g.hom.map b) :
    ∃! x, A.toTest E.bc x = b := by
  obtain ⟨D⟩ := square_exists A E (Z := triple E) (includePair A E) (triple_bound A E)
  obtain ⟨r,h1,hr⟩ := average_exists A E
  obtain ⟨L,hs,hl⟩ := D.average r hr
  have hL : L 1 = 1 := by
    have ht := hl 1
    erw [h1,map_one (includePair A E).map] at ht
    erw [map_one D.j.hom.map] at ht
    exact ht
  refine ⟨r b,?_,fun x hx => ?_⟩
  · change (includePair A E).map (r b) = b
    rw [← hl,← h D.i D.j D.comm]
    have ht := hs b 1
    erw [mul_one,hL,mul_one] at ht
    exact ht
  · rw [← hx]
    have ht := hr x 1
    rw [mul_one,h1,mul_one] at ht
    exact ht.symm

end Masullo.ADII.Scholze.TaylorCrystal
