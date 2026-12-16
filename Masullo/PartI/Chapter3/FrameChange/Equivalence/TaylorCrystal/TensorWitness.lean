module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InvariantLift
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartHorizontal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SourceShift
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest

/-! Complete I.3.5.6.1. Universal comparison data for constructing the tensor constraint. -/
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
  (Φ : QObj F ⥤ QObj G)
  (b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M)
  (B : MixedTest F G p) (D : MixedTriple F F G p)

@[expose] def MovesLeft
    (iso : ∀ X : QObj F, (extendScalars B.right).obj (Φ.obj X).M ≅ (extendScalars B.left).obj X.M) : Prop :=
  ∀ (X : QObj F) i v,
    moved B.right (leftShift B i).map (leftShift_right B i) (Φ.obj X).M
      ((iso X).inv (gen B.left X.M v)) = (iso X).inv (gen B.left X.M (X.conn.dilation i v))

@[expose] def MovesRight
    (iso : ∀ X : QObj F, (extendScalars B.right).obj (Φ.obj X).M ≅ (extendScalars B.left).obj X.M) : Prop :=
  ∀ (X : QObj F) j v,
    moved B.left (sigma B j) (sigma_left B j) X.M
      ((iso X).hom (gen B.right (Φ.obj X).M v)) =
      (iso X).hom (gen B.right (Φ.obj X).M ((Φ.obj X).conn.dilation j v))

@[expose] def Specializes
    (iso : ∀ X : QObj F, (extendScalars B.right).obj (Φ.obj X).M ≅ (extendScalars B.left).obj X.M) : Prop :=
  ∀ (X : QObj F) m v,
    moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M
      ((iso X).hom (gen B.right (Φ.obj X).M v)) =
      D.overlap m X.M (b m X (precOf m v))

structure Witness where
  iso : ∀ X : QObj F, (extendScalars B.right).obj (Φ.obj X).M ≅ (extendScalars B.left).obj X.M
  left : MovesLeft Φ B iso
  right : MovesRight Φ B iso
  diag : Specializes Φ b B D iso

private theorem collapsed {K : Type} [CommRing K] (M : ModuleCat.{0} K)
    (hz : (1 : K) = 0) (x y : M) : x = y := by
  rw [← one_smul K x, ← one_smul K y, hz, zero_smul, zero_smul]

private theorem collapse_order (R : Type) [CommRing R] (m p : ℕ) (hm : ¬ 0 < m) :
    (1 : C(R,m,p)) = 0 := by
  have hz := overlap_zero R m p
  have hh : u(R)^m = 1 := by rw [Nat.eq_zero_of_not_pos hm,pow_zero]
  rw [hh,map_one] at hz
  exact hz

theorem witness_exists (ht : MixedTransport F G Φ b) : Nonempty (Witness Φ b B D) := by
  obtain ⟨u,hd,hu⟩ := B.compares_of_mixedTransport ht
  refine ⟨⟨fun X => u.app X,?_,?_,?_⟩⟩
  · intro X i v
    exact ((B.specialize_gen u (shift_left B.endpoints i) (leftShift B i).map
      (leftShift B i).delta (leftShift B i).ideal (leftShift_left B i)
      (leftShift_right B i) X).2 v).symm.trans ((hd X).2 i v)
  · intro X j v
    exact ((B.specialize_gen u (shift_right B.endpoints j) (sigma B j)
      (sigma_delta B j) (rightShift B j).ideal (sigma_left B j) (sigma_right B j) X).1 v).symm.trans
      ((hd X).1 j v)
  · intro X m v
    by_cases hm : 0 < m
    · exact (hu m hm X v).trans (overlap_openPush B D m X.M _).symm
    · exact collapsed ((extendScalars r(R,m,p)).obj X.M) (collapse_order R m p hm) _ _

end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
