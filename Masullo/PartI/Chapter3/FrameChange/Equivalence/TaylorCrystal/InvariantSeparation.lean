module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairInvariant
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CoordinateExt

/-! Complete I.3.5.6.1. Detection of invariant sections by ordinary evaluation. -/
public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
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
local notation "u(" R ")" => algebraMap S Ah(R) h

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)

namespace PairInvariant

theorem scalar_ext {x y : B.test.B} (hx : ∀ i, (leftShift B i).map x = x)
    (hy : ∀ i, (leftShift B i).map y = y)
    (h : ∀ m, B.diagonal m x = B.diagonal m y) : x = y := by
  obtain ⟨H⟩ := chart_exists (p := p) G
  obtain ⟨v,rfl⟩ := pair_fixed_scalar B H x hx
  obtain ⟨w,rfl⟩ := pair_fixed_scalar B H y hy
  apply congrArg (H.right B)
  have := chart_complete H
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {H.a u(R)})).mpr
  intro m
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  obtain ⟨t,ht,_,he⟩ := chart_reduction H B (mixedTest G G p) m
  apply chart_kernel H m t ht
  apply completed_injective G m p
  rw [map_zero,← RingHom.comp_apply,he,map_sub,sub_eq_zero]
  exact h m

theorem fixed_ext (M : ModuleCat.{0} Ah(R)) [Module.Finite Ah(R) M] [Module.Projective Ah(R) M]
    {x y : (extendScalars B.right).obj M}
    (hx : Fixed B M x) (hy : Fixed B M y)
    (h : ∀ m, moved B.right (B.diagonal m) (B.diagonal_spec m).2.1 M x =
      moved B.right (B.diagonal m) (B.diagonal_spec m).2.1 M y) : x = y := by
  apply coordinate_ext B.right M
  intro l
  apply scalar_ext B (coord_fixed B M x hx l) (coord_fixed B M y hy l)
  intro m
  exact (coordinate_change B.right M l _ (B.diagonal_spec m).2.1 x).symm.trans
    ((congrArg (coordinate r(R,m,p) M l) (h m)).trans
      (coordinate_change B.right M l _ (B.diagonal_spec m).2.1 y))

end PairInvariant
end Masullo.ADII.Scholze.TaylorCrystal
