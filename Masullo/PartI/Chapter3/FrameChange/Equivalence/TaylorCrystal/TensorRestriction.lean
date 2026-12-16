module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorTransition
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InvariantLift
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Lifting

/-! Complete I.3.5.6.1. The finite order product and unit are compatible
with restriction after pulling them back by the logarithmic comparison. -/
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
variable {d e : ℕ} {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
  {Φ : QObj F ⥤ QObj G}
  {b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M}
  {fiber : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M}

theorem compatible_inv (hl : IsLogFrameChange F G Φ fiber b) (X : QObj F)
    (x : ∀ m, precTensor R m X.M) (hx : PairInvariant.Compatible X x) :
    PairInvariant.Compatible (Φ.obj X) (fun m => (b m X).symm (x m)) := by
  intro m
  apply (localized_transition_iff (M := (Φ.obj X).M) (N := X.M) (precNext R m) (precWiden R m)
    (b (m+1) X) (b m X) (hl.2.2.2 m X) _ _).mp
  beta_reduce
  erw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact hx m

theorem compatible_product (hl : IsLogFrameChange F G Φ fiber b) (X Y : QObj F)
    (v : (Φ.obj X).M) (w : (Φ.obj Y).M) :
    PairInvariant.Compatible (Φ.obj (X ⊗ Y)) (fun m =>
      (b m (X ⊗ Y)).symm (combine X.M Y.M Bm(R,m)
        (b m X (precOf m v)) (b m Y (precOf m w)))) := by
  apply compatible_inv hl
  intro m
  exact (combine_change X.M Y.M (precNext R m) _ _).trans (by
    rw [hl.2.2.2 m X v,hl.2.2.2 m Y w]
    exact (combine_change X.M Y.M (precWiden R m) _ _).symm)

theorem compatible_unit (hl : IsLogFrameChange F G Φ fiber b) :
    PairInvariant.Compatible (Φ.obj (unit F)) (fun m => (b m (unit F)).symm
      (precOf (M := (unit F).M) m (1 : Ah(R)))) := by
  apply compatible_inv hl
  intro m
  beta_reduce
  erw [precOf,precOf,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,map_one,map_one]

end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
