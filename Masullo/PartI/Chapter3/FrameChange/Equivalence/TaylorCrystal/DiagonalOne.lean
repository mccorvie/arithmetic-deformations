module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Projection
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Overlap

/-! Complete I.3.5.7. At precision one the rational mixed diagonal
factors through the chosen ordinary special diagonal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Chart
open TauCeti MixedTest
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {F : ZFrame d R} {G : ZFrame e R} (H : Chart G p) (B : MixedTest F G p)
local notation "qH" => Ideal.Quotient.mk H.T.J

private theorem diagonal_one_q : B.diagonal 1 B.test.q = 1 := by
  have hh : r(R,1,p) (algebraMap S Ah(R) h) = 0 := by
    have hz : Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ 1) (algebraMap S Ah(R) h) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem,pow_one]
      exact Ideal.mem_span_singleton_self _
    rw [RingHom.comp_apply,RingHom.comp_apply,hz,map_zero,map_zero]
  rw [← B.endpoints.first,← RingHom.comp_apply,(B.diagonal_spec 1).1]
  change r(R,1,p) (algebraMap S Ah(R) (Polynomial.X - 1)) = 0 at hh
  rwa [map_sub,map_one,map_sub,map_one,sub_eq_zero] at hh

theorem diagonal_one_factor (t : B.test.B →+* H.T.B ⧸ H.T.J)
    (ht : t.comp B.left = (qH).comp H.a) (hr : t.comp (H.right B) = qH) :
    ∃ k : H.T.B ⧸ H.T.J →+* C(R,1,p), k.comp t = B.diagonal 1 ∧
      k.comp ((qH).comp H.a) = r(R,1,p) := by
  let f := (B.diagonal 1).comp (H.right B)
  have hj : H.T.J ≤ RingHom.ker f := by
    rw [H.base,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    rw [map_sub,map_one,RingHom.comp_apply,← H.point.first,← RingHom.comp_apply (H.right B),
      (H.right_spec B).2,B.endpoints.second,diagonal_one_q,sub_self]
  let k := Ideal.Quotient.lift H.T.J f hj
  have hk : k.comp qH = f := rfl
  have h1 : k.comp ((qH).comp H.a) = r(R,1,p) := by
    rw [← RingHom.comp_assoc,hk]
    exact (congrArg (B.diagonal 1).comp (H.right_spec B).2).trans (B.diagonal_spec 1).2.1
  refine ⟨k,B.diagonal_unique 1 _ ?_ ?_ (N := 2 * (1 - 1)) ?_,h1⟩
  · rw [RingHom.comp_assoc,ht,h1]
  · have hr' : t.comp B.right = (qH).comp H.a := by
      rw [← (H.right_spec B).2,← RingHom.comp_assoc,hr]
    rw [RingHom.comp_assoc,hr',h1]
  · intro z
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (t z)
    rw [RingHom.comp_apply,← hw]
    exact (B.diagonal_spec 1).2.2.2 (H.right B w)

end Masullo.ADII.Scholze.TaylorCrystal.Chart
