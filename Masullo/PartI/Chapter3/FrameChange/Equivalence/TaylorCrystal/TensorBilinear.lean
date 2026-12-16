module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorLift
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorRules

/-! Complete I.3.5.6.1. Bilinearity of the lifted product. -/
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

@[expose] def Product (Φ : QObj F ⥤ QObj G)
    (b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M)
    (X Y : QObj F) (μ : ((Φ.obj X).M ⊗[Ah(R)] (Φ.obj Y).M) →ₗ[Ah(R)] (Φ.obj (X ⊗ Y)).M) : Prop :=
  ∀ m v w, b m (X ⊗ Y) (precOf m (μ (v ⊗ₜ[Ah(R)] w))) =
    combine X.M Y.M Bm(R,m) (b m X (precOf m v)) (b m Y (precOf m w))

theorem product_exists (hl : IsLogFrameChange F G Φ fiber b) (ht : MixedTransport F G Φ b)
    (X Y : QObj F) : ∃ μ, Product Φ b X Y μ := by
  choose t ht' using lift_product hl ht X Y
  suffices he : ∃ f : (Φ.obj X).M →ₗ[Ah(R)] (Φ.obj Y).M →ₗ[Ah(R)] (Φ.obj (X ⊗ Y)).M,
      ∀ x y, f x y = t x y by
    obtain ⟨f,hf⟩ := he
    exact ⟨TensorProduct.lift f,fun m x y => by rw [TensorProduct.lift.tmul,hf,ht']⟩
  refine ⟨LinearMap.mk₂ Ah(R) t ?_ ?_ ?_ ?_,fun _ _ => rfl⟩
  all_goals
    intro a v w
    refine (Φ.obj (X ⊗ Y)).precOf_ext fun m => (b m (X ⊗ Y)).injective ?_
    simp only [precOf_add,precOf_smul,map_add,map_smul,ht']
  · exact prod_addl m X Y _ _ _
  · exact prod_smull m X Y _ _ _
  · exact prod_addr m X Y _ _ _
  · exact prod_smulr m X Y _ _ _

end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
