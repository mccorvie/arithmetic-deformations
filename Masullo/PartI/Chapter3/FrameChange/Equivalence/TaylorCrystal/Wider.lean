module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.GoodMatrix

import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Envelope
public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition

/-! Complete I.3.5.7. Common comparison over the widened factorial localization. -/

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

local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R,m))

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
  (D : MixedTriple F F G p) {m : ℕ}

/-- Both the local ring at the next precision and the old open ring
map to the old rational overlap over the wider open. -/
theorem wider_open (R : Type) [CommRing R] (m p : ℕ) :
    Nonempty (Bt(R,m) →ₐ[Ah(R)] C(R,m,p)) := by
  have := complete_p p Am(R,m)
  have hp : IsUnit (p : C(R,m,p)) := by
    rw [← map_natCast ι(R,m,p)]
    exact IsLocalization.Away.algebraMap_isUnit _
  let f := IsScalarTower.toAlgHom Ah(R) Am(R,m) C(R,m,p)
  have hu : IsUnit (f ((m+1+1).factorial : Am(R,m))) := by
    rw [map_natCast]
    exact MixedJets.factorial_unit L(R,m,p) hp _
  exact ⟨IsLocalization.Away.liftAlgHom _ hu⟩

theorem wider_comp (g : C(R,m+1,p) →ₐ[Ah(R)] C(R,m,p))
    (w : Bt(R,m) →ₐ[Ah(R)] C(R,m,p)) :
    g.comp (D.openAlg (m+1)) = w.comp (precNext R m) := by
  apply AlgHom.ext
  have he : (g.comp (D.openAlg (m+1))).toRingHom = (w.comp (precNext R m)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers ((m+1+1).factorial : Am(R,m+1)))
    apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext fun z => ((g.comp (D.openAlg (m+1))).commutes z).trans
      ((w.comp (precNext R m)).commutes z).symm
  exact RingHom.congr_fun he

@[expose] def WideSquare {A U V W C K : Type}
    [CommRing A] [CommRing U] [CommRing V] [CommRing W] [CommRing C] [CommRing K]
    [Algebra A U] [Algebra A V] [Algebra A W] [Algebra A C] [Algebra A K]
    (M : Type) [AddCommGroup M] [Module A M]
    (g : C →ₐ[A] K) (f : U →ₐ[A] C) (k : V →ₐ[A] K)
    (r : U →ₐ[A] W) (t : V →ₐ[A] W) : Prop :=
  ∀ (x : V ⊗[A] M) (y : U ⊗[A] M),
    r.toLinearMap.rTensor M y = t.toLinearMap.rTensor M x →
    g.toLinearMap.rTensor M (f.toLinearMap.rTensor M y) = k.toLinearMap.rTensor M x

private theorem tensor_wider {A U V W C K M : Type}
    [CommRing A] [CommRing U] [CommRing V] [CommRing W] [CommRing C] [CommRing K]
    [Algebra A U] [Algebra A V] [Algebra A W] [Algebra A C] [Algebra A K]
    [AddCommGroup M] [Module A M]
    (g : C →ₐ[A] K) (f : U →ₐ[A] C) (k : V →ₐ[A] K)
    (w : W →ₐ[A] K) (r : U →ₐ[A] W) (t : V →ₐ[A] W)
    (hg : g.comp f = w.comp r) (hk : w.comp t = k)
    : WideSquare M g f k r t := by
  intro x y hy
  rw [tensor_alg_comp,hg,← tensor_alg_comp,hy,tensor_alg_comp,hk]

/-- Open compatibility implies equality in the rational overlap after
every reduction. -/
theorem wider_square {M : Type} [AddCommGroup M] [Module Ah(R) M]
    (g : C(R,m+1,p) →ₐ[Ah(R)] C(R,m,p))
    : WideSquare M g (D.openAlg (m+1)) (D.openAlg m) (precNext R m) (precWiden R m) := by
  obtain ⟨w⟩ := wider_open R m p
  exact tensor_wider g (D.openAlg (m+1)) (D.openAlg m) w (precNext R m) (precWiden R m)
    (wider_comp D g w) (D.openAlg_unique m _)

end Masullo.ADII.Scholze.TaylorCrystal
