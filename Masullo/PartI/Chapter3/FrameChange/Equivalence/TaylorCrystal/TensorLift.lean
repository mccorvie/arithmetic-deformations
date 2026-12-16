module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorDiagonal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorRestriction

/-! Complete I.3.5.6.1. The normalized unit and products of two sections
lift integrally from the logarithmic comparison at all orders. -/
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

theorem dilation_one (F : ZFrame d R) (i : Fin d) :
    (unit F).conn.dilation i (1 : Ah(R)) = (1 : Ah(R)) := by
  have h1 := unit_leibniz F i 1 1
  simp only [smul_eq_mul,mul_one,map_one,one_mul] at h1
  have h0 : F.lift.partialOp i 1 = 0 := add_left_cancel (a := F.lift.partialOp i 1)
    (by rw [add_zero,← h1])
  change 1 + (algebraMap S Ah(R) h * F.lift.t i) • F.lift.partialOp i 1 = (1 : Ah(R))
  rw [h0,smul_zero,add_zero]

theorem fixed_one :
    PairInvariant.Fixed B (Φ.obj (unit F)).M
      ((W.iso (unit F)).inv (gen B.left (unit F).M (1 : Ah(R)))) := by
  intro i
  exact (W.left (unit F) i _).trans (congrArg (fun v => (W.iso (unit F)).inv
    (gen B.left (unit F).M v)) (dilation_one F i))

end Witness

variable {fiber : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M}

theorem lift_product (hl : IsLogFrameChange F G Φ fiber b) (ht : MixedTransport F G Φ b)
    (X Y : QObj F) (v : (Φ.obj X).M) (w : (Φ.obj Y).M) :
    ∃ t : (Φ.obj (X ⊗ Y)).M, ∀ m, b m (X ⊗ Y) (precOf m t) =
      combine X.M Y.M Bm(R,m) (b m X (precOf m v)) (b m Y (precOf m w)) := by
  suffices he : ∃ t : (Φ.obj (X ⊗ Y)).M, ∀ m, precOf m t = (b m (X ⊗ Y)).symm
      (combine X.M Y.M Bm(R,m) (b m X (precOf m v)) (b m Y (precOf m w))) from
    he.imp fun _ h m => ((b m (X ⊗ Y)).eq_symm_apply.mp (h m))
  apply PairInvariant.lift F _ _ (compatible_product hl X Y v w)
  intro p hp
  let A := mixedTest F G p
  let T := mixedTriple F F G p
  obtain ⟨W⟩ := witness_exists Φ b A T ht
  exact ⟨A,T,_,W.fixed_product X Y v w,fun m =>
    W.diag_inv (X ⊗ Y) m _ _ (W.diag_product X Y v w m)⟩

theorem lift_one (hl : IsLogFrameChange F G Φ fiber b) (ht : MixedTransport F G Φ b) :
    ∃ t : (Φ.obj (unit F)).M, ∀ m, b m (unit F) (precOf m t) =
      precOf (M := (unit F).M) m (1 : Ah(R)) := by
  suffices he : ∃ t : (Φ.obj (unit F)).M, ∀ m, precOf m t = (b m (unit F)).symm
      (precOf (M := (unit F).M) m (1 : Ah(R))) from
    he.imp fun _ h m => (b m (unit F)).eq_symm_apply.mp (h m)
  apply PairInvariant.lift F _ _ (compatible_unit hl)
  intro p hp
  let A := mixedTest F G p
  let T := mixedTriple F F G p
  obtain ⟨W⟩ := witness_exists Φ b A T ht
  refine ⟨A,T,_,W.fixed_one,fun m => W.diag_inv (unit F) m _ _ ?_⟩
  exact (moved_gen _ _ _ _ _).trans (T.overlap_gen m (unit F).M _).symm

end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
