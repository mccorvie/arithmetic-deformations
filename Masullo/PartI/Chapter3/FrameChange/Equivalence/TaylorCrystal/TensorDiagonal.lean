module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorAction

/-! Complete I.3.5.6.1. Pulling an extended vector back through the mixed comparison. -/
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
open QObj
open MonoidalCategory
namespace TensorSection
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
  {Φ : QObj F ⥤ QObj G}
  {b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M}
  {B : MixedTest F G p} {D : MixedTriple F F G p}

namespace Witness
variable (W : Witness Φ b B D) (X Y : QObj F)

private def extend (D : MixedTriple F F G p) (m : ℕ) (M : ModuleCat.{0} Ah(R)) :
    precTensor R m M →+ (extendScalars r(R,m,p)).obj M :=
  (tensorIso _ (structure_eq R m p) M).hom.hom.toAddMonoidHom.comp
    ((D.openAlg m).toLinearMap.rTensor M).toAddMonoidHom

theorem diag_all (m : ℕ) (x : precTensor R m (Φ.obj X).M) :
    (evaluate (B.diagonal m) (B.diagonal_spec m).1 (B.diagonal_spec m).2.1 (W.iso X)).hom
      (D.overlap m (Φ.obj X).M x) = D.overlap m X.M (b m X x) := by
  let e := evaluate (B.diagonal m) (B.diagonal_spec m).1 (B.diagonal_spec m).2.1 (W.iso X)
  let u := e.hom.hom.toAddMonoidHom.comp (extend (D := D) m (Φ.obj X).M)
  let v := (extend (D := D) m X.M).comp (b m X).toLinearMap.toAddMonoidHom
  suffices u = v from DFunLike.congr_fun this x
  refine prec_test (fun z => ?_) (D.openAlg m).toRingHom
  change e.hom (D.overlap m (Φ.obj X).M (precOf m z)) = D.overlap m X.M (b m X (precOf m z))
  rw [D.overlap_gen,evaluate_gen]
  exact W.diag X m z

theorem diag_inv (m : ℕ) (w : (extendScalars B.left).obj X.M)
    (x : precTensor R m X.M)
    (hw : moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M w = D.overlap m X.M x) :
    moved B.right (B.diagonal m) (B.diagonal_spec m).2.1 (Φ.obj X).M ((W.iso X).inv w) =
      D.overlap m (Φ.obj X).M ((b m X).symm x) := by
  let e := evaluate (B.diagonal m) (B.diagonal_spec m).1 (B.diagonal_spec m).2.1 (W.iso X)
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  refine (change_apply (B.diagonal m) (B.diagonal_spec m).1 (B.diagonal_spec m).2.1
    (W.iso X).hom e.hom (evaluate_gen _ _ _ _ ) _).trans ?_
  rw [Iso.inv_hom_id_apply]
  exact hw.trans ((congrArg (D.overlap m X.M) ((b m X).apply_symm_apply x).symm).trans
    (W.diag_all X m _).symm)

theorem diag_product (v : (Φ.obj X).M) (w : (Φ.obj Y).M) (m : ℕ) :
    moved B.left (B.diagonal m) (B.diagonal_spec m).1 (X ⊗ Y).M
      (mul X.M Y.M B.left (W.put X v) (W.put Y w)) =
    D.overlap m (X ⊗ Y).M
      (combine X.M Y.M Bm(R,m) (b m X (precOf m v)) (b m Y (precOf m w))) := by
  refine (moved_mul X.M Y.M B.left (B.diagonal m) (B.diagonal_spec m).1 _ _).trans ?_
  unfold put
  rw [W.diag,W.diag]
  exact (mul_tensor X.M Y.M _ (structure_eq R m p)
    ((D.openAlg m).toLinearMap.rTensor X.M (b m X (precOf m v)))
    ((D.openAlg m).toLinearMap.rTensor Y.M (b m Y (precOf m w)))).trans
    (congrArg (tensorIso _ (structure_eq R m p) (X ⊗ Y).M).hom
      (combine_change X.M Y.M (D.openAlg m) _ _).symm)

end Witness
end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
