module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TripleIso
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FinitePresentation

/-! Complete I.3.5.7, p. 112. Complete faithful flatness of the
actual mixed cover adjoining the missing toric point. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

/-- The finite quotient comparison is bijective at every joint precision. -/
theorem specialize_bijective (n : ℕ) : Function.Bijective (specialize A E n) := by
  let c := fun i => A.left (F.lift.t i)
  let J := Ideal.span {(↑p), base A.test c A.test.q - 1}
  let ρ := MvPolynomial.map (σ := Fin d × ℕ) (Ideal.Quotient.mk (I(A.test) ^ n))
  obtain ⟨e,he⟩ := triple_iso A E
  have hp (z) : e (poly A.test c z) = tripleEval A E z := RingHom.congr_fun he z
  have hq : e (base A.test c A.test.q) = E.test.q :=
    (hp (C A.test.q)).trans ((evaluate_coeff _ _ _ _).trans (includePair A E).toric)
  have hj : (J ^ n).map e = I(E.test) ^ n := by
    rw [Ideal.map_pow,show J = _ from rfl,Ideal.map_span,Set.image_pair,map_natCast,map_sub,
      map_one,hq]
  have hs (z) :
      specialize A E n (Ideal.Quotient.mk _ (ρ z)) = Ideal.Quotient.mk _ (e (poly A.test c z)) :=
    (specialize_poly A E n z).trans (congrArg (Ideal.Quotient.mk _) (hp z).symm)
  constructor
  · suffices ∀ x, specialize A E n x = 0 → x = 0 from
      fun x y h => sub_eq_zero.mp (this (x-y) (by rw [map_sub,h,sub_self]))
    intro x hx
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    have surj : Function.Surjective ρ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨w,rfl⟩ := surj z
    rw [hs,Ideal.Quotient.eq_zero_iff_mem,← hj,Ideal.apply_mem_of_equiv_iff] at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hm := (poly_membership A.test c n w).mp hx
    rw [map_integral] at hm
    exact hm
  · intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,rfl⟩ := e.surjective z
    obtain ⟨w,hw⟩ := dense_poly A.test c n z
    refine ⟨Ideal.Quotient.mk _ (ρ w),?_⟩
    rw [hs,eq_comm,Ideal.Quotient.eq,← map_sub,← hj,Ideal.apply_mem_of_equiv_iff]
    exact hw

end Masullo.ADII.Scholze.TaylorCrystal.Relative

namespace Masullo.ADII.Scholze.TaylorCrystal

/-- Paper: Complete I.3.5.7, p. 112. The projection of the actual
mixed triple to its last two points is faithfully flat modulo every
power of (p,q−1), including at p=2. -/
theorem reduction_faithfullyFlat {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
    (A : MixedTest G H p) (E : MixedTriple F G H p) (n : ℕ) :
    (reduction A E n).FaithfullyFlat :=
  Relative.faithfullyFlat_of_specialize_bijective A E n (Relative.specialize_bijective A E n)

end Masullo.ADII.Scholze.TaylorCrystal
