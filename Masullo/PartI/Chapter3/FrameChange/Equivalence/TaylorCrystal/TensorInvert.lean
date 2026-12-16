module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorBilinear
import Mathlib.RingTheory.FiniteType
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Integral

/-! Complete I.3.5.6.1. Invertibility by reduction modulo h. -/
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

private theorem bij {I : Type} [AddCommGroup I] [Module Ah(R) I] (Z : QObj G)
    (u : I →ₗ[Ah(R)] Z.M) (e : I ≃ₗ[Ah(R)] Z.M)
    (he : ∀ v, precOf 1 (u v) = precOf 1 (e v)) : Function.Bijective u := by
  have := Z.finite
  have := isAdicComplete_base R
  refine OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap u e.injective ?_
  apply LinearMap.surjective_of_surjective_comp_mkQ u (hIdeal(Ah(R)))
    (IsAdicComplete.le_jacobson _)
  intro z
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨v, rfl⟩ := e.surjective w
  refine ⟨v, ?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    ← pow_one (hIdeal(Ah(R))), ← Z.precOf_eq_iff]
  exact he v

theorem product_bijective (hl : IsLogFrameChange F G Φ fiber b)
    (X Y : QObj F) {μ} (hu : Product Φ b X Y μ) : Function.Bijective μ := by
  let e := TensorProduct.congr (fiber X) (fiber Y)
  apply bij (Φ.obj (X ⊗ Y)) μ (e.trans (fiber (X ⊗ Y)).symm)
  intro v
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,precOf_add,precOf_add,hx,hy]
  | tmul x y =>
    apply (b 1 (X ⊗ Y)).injective
    rw [hu,hl.precIso_one,hl.precIso_one,hl.precIso_one]
    exact (prod_one 1 X Y (fiber X x) (fiber Y y)).trans
      (congrArg (precOf (M := (X ⊗ Y).M) 1) ((fiber (X ⊗ Y)).apply_symm_apply _).symm)

theorem unit_bijective (hl : IsLogFrameChange F G Φ fiber b)
    (ε : Ah(R) →ₗ[Ah(R)] (Φ.obj (unit F)).M)
    (hu : ∀ m, b m (unit F) (precOf m (ε 1)) = precOf (M := (unit F).M) m (1 : Ah(R))) :
    Function.Bijective ε := by
  apply bij (Φ.obj (unit F)) ε (fiber (unit F)).symm
  have he : precOf 1 (ε 1) = precOf 1 ((fiber (unit F)).symm (1 : Ah(R))) := by
    apply (b 1 (unit F)).injective
    rw [hu,hl.precIso_one]
    exact congrArg (precOf (M := (unit F).M) 1) ((fiber (unit F)).apply_symm_apply _).symm
  intro v
  rw [← mul_one v,← smul_eq_mul,map_smul]
  erw [map_smul (fiber (unit F)).symm,precOf_smul,precOf_smul,he]

end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
