module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ActualHorizontal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.IntegralFunctor
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Modules
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Transport

/-! Complete I.3.5.6.1. Recover target-chart horizontality from the open comparisons. -/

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
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (X : QObj F) (Y : QObj G)
  (B : MixedTest F G p) (D : MixedTriple F F G p)
  (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)

open QObj
local notation "V" => System.single (system p X) H A E
local notation "η" => targetGen X B D H A E

theorem comparison_horizontal
    (k : (extendScalars H.a).obj Y.M ≅ (system p X).single H A E)
    (b : ∀ m, precTensor R m Y.M ≃ₗ[Bm(R,m)] precTensor R m X.M)
    (hb : ∀ m, OpenCompatible X Y m (b m))
    (hrep : ∀ m v, D.overlap m X.M (b m (precOf m v)) =
      moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M (η (k.hom (gen H.a Y.M v))))
    (sep : ∀ x y : V, (∀ m,
      moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M (η x) =
        moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M (η y)) → x = y) :
    ∀ j v, (system p X).singleD H A E j (k.hom (gen H.a Y.M v)) =
      k.hom (gen H.a Y.M (Y.conn.D j v)) := by
  intro j v
  apply sep
  intro m
  have h := overlap_horizontal B X D H A E m j _ _ (hrep m v)
  rw [← hb m j,precBaseChange_precOf,hrep] at h
  exact h.symm

theorem overlap_openPush (m : ℕ) (M : ModuleCat.{0} Ah(R)) (x : precTensor R m M) :
    D.overlap m M x = B.openPush m M x := by
  let u : precTensor R m M →+ (extendScalars r(R,m,p)).obj M :=
    (tensorIso _ (structure_eq R m p) M).hom.hom.toAddMonoidHom.comp
      ((D.openAlg m).toLinearMap.rTensor M).toAddMonoidHom
  let v : precTensor R m M →+ (extendScalars r(R,m,p)).obj M :=
    (B.openPush m M).hom.toAddMonoidHom
  have h : u = v := prec_test (u := u) (v := v)
    (fun w => (D.overlap_gen m M w).trans (B.openPush_gen m M w).symm) (B.openMap m)
  exact DFunLike.congr_fun h x

end Masullo.ADII.Scholze.TaylorCrystal
