module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InvariantSeparation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Overlap
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Primewise
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Lifting

/-! Complete I.3.5.6.1. Lifting a compatible open family using invariant sections. -/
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

local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))

namespace PairInvariant
open QObj
variable {d e : ℕ} {R : Type} [CommRing R]
  (F : ZFrame d R) {G : ZFrame e R} (X : QObj G)

@[expose] def Compatible (x : ∀ m, precTensor R m X.M) : Prop :=
  ∀ m, LinearMap.rTensor X.M (precNext R m).toLinearMap
    (x (m + 1) : Bm(R,m+1) ⊗[Ah(R)] X.M) =
    (LinearMap.rTensor X.M (precWiden R m).toLinearMap
      (x m : Bm(R,m) ⊗[Ah(R)] X.M) : Bt(R,m) ⊗[Ah(R)] X.M)

theorem lift (x : ∀ m, precTensor R m X.M) (hx : Compatible X x)
    (hw : ∀ (p : ℕ) [Fact p.Prime], ∃ (B : MixedTest F G p) (D : MixedTriple F F G p)
      (w : (extendScalars B.right).obj X.M), Fixed B X.M w ∧
        ∀ m, moved B.right (B.diagonal m) (B.diagonal_spec m).2.1 X.M w =
          D.overlap m X.M (x m)) :
    ∃ v : X.M, ∀ m, precOf m v = x m := by
  have := X.finite
  have := X.projective
  refine (X.existsUnique_precOf x hx fun m => X.exists_precOf_of_completed m _ ?_).exists
  intro p hp _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨B,D,w,hf,he⟩ := hw p
  exact ⟨D.openAlg m,integral B X.M w hf m ((D.openAlg m).toLinearMap.rTensor X.M (x m))
    (he m)⟩

theorem lifted {p : ℕ} [Fact p.Prime] {F : ZFrame d R} (B : MixedTest F G p)
    (D : MixedTriple F F G p) (w : (extendScalars B.right).obj X.M)
    (hw : Fixed B X.M w) (v : X.M)
    (he : ∀ m, moved B.right (B.diagonal m) (B.diagonal_spec m).2.1 X.M w =
      D.overlap m X.M (precOf m v)) : w = gen B.right X.M v := by
  have := X.finite
  have := X.projective
  exact fixed_ext B X.M hw (of_gen B X.M v) fun m => (he m).trans
    ((D.overlap_gen m X.M v).trans (moved_gen _ _ _ _ _).symm)

end PairInvariant
end Masullo.ADII.Scholze.TaylorCrystal
