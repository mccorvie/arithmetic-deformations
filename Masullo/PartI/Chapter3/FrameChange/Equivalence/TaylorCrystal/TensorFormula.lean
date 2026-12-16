module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorBilinear
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TraceDetection

/-! Complete I.3.5.6.1. Integral formula on the mixed test. -/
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

variable {fiber : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M}

namespace Witness
variable (W : Witness Φ b B D) (X Y : QObj F)

theorem put_product {μ} (hu : Product Φ b X Y μ)
    (v : (Φ.obj X).M) (w : (Φ.obj Y).M) :
    W.put (X ⊗ Y) (μ (v ⊗ₜ[Ah(R)] w)) = mul X.M Y.M B.left (W.put X v) (W.put Y w) := by
  have he := PairInvariant.lifted (Φ.obj (X ⊗ Y)) B D _ (W.fixed_product X Y v w)
    (μ (v ⊗ₜ[Ah(R)] w)) (fun m => by
      refine (W.diag_inv (X ⊗ Y) m _ _ (W.diag_product X Y v w m)).trans ?_
      rw [← hu,LinearEquiv.symm_apply_apply])
  exact (congrArg (W.iso (X ⊗ Y)).hom he.symm).trans (Iso.inv_hom_id_apply _ _)

theorem put_one (v : (Φ.obj (unit F)).M)
    (hv : ∀ m, b m (unit F) (precOf m v) = precOf (M := (unit F).M) m (1 : Ah(R))) :
    W.put (unit F) v = gen B.left (unit F).M (1 : Ah(R)) := by
  have he := PairInvariant.lifted (Φ.obj (unit F)) B D _ W.fixed_one v (fun m => by
    refine (W.diag_inv (unit F) m _ (precOf (M := (unit F).M) m (1 : Ah(R))) ?_).trans ?_
    · exact (moved_gen _ _ _ _ _).trans (D.overlap_gen m (unit F).M _).symm
    · rw [← hv,LinearEquiv.symm_apply_apply])
  exact (congrArg (W.iso (unit F)).hom he.symm).trans (Iso.inv_hom_id_apply _ _)

end Witness

theorem put_ext (ht : MixedTransport F G Φ b) (X : QObj F) (v w : (Φ.obj X).M)
    (he : ∀ (p : ℕ) [Fact p.Prime] (B : MixedTest F G p) (D : MixedTriple F F G p)
      (W : Witness Φ b B D), W.put X v = W.put X w) : v = w := by
  refine trace_detection (Φ.obj X) v w fun p hp m => ?_
  let A := mixedTest F G p
  let T := mixedTriple F F G p
  obtain ⟨W⟩ := witness_exists Φ b A T ht
  have h := (ModuleCat.mono_iff_injective (W.iso X).hom).mp inferInstance (he p A T W)
  rw [← moved_gen A.right (A.diagonal m) (A.diagonal_spec m).2.1,h,moved_gen]

end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
