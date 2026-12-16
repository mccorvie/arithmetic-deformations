module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorHorizontal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorInvert
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorCoherence

/-! Complete I.3.5.6.1. Both integral isomorphisms and their precision formulas. -/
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

@[expose] def OneSpec (Φ : QObj F ⥤ QObj G)
    (b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M)
    (one : unit G ≅ Φ.obj (unit F)) : Prop :=
  ∀ m, b m (unit F) (precOf m (one.hom.f (1 : Ah(R)))) =
    precOf (M := (unit F).M) m (1 : Ah(R))

@[expose] def TwoSpec (Φ : QObj F ⥤ QObj G)
    (b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M)
    (two : ∀ X Y, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y)) : Prop :=
  ∀ m X Y v w, b m (X ⊗ Y)
    (precOf m ((two X Y).hom.f (pair (Φ.obj X) (Φ.obj Y) v w))) =
    prod m X Y (b m X (precOf m v)) (b m Y (precOf m w))

structure Constraints (Φ : QObj F ⥤ QObj G)
    (b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M) where
  one : unit G ≅ Φ.obj (unit F)
  two : ∀ X Y, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y)
  one_spec : OneSpec Φ b one
  two_spec : TwoSpec Φ b two

theorem constraints (hl : IsLogFrameChange F G Φ fiber b) (ht : MixedTransport F G Φ b) :
    Nonempty (Constraints Φ b) := by
  obtain ⟨v,hv⟩ := lift_one hl ht
  let ε := LinearMap.toSpanSingleton Ah(R) _ v
  have he : ∀ m, b m (unit F) (precOf m (ε 1)) = precOf (M := (unit F).M) m (1 : Ah(R)) := by
    intro m
    rw [show ε 1 = v from one_smul Ah(R) v,hv]
  choose μ hu using product_exists hl ht
  refine ⟨⟨isoMk (LinearEquiv.ofBijective ε (unit_bijective hl ε he))
      (unit_horizontal ht ε he),
    fun X Y => isoMk (LinearEquiv.ofBijective (μ X Y) (product_bijective hl X Y (hu X Y)))
      (product_horizontal ht X Y (hu X Y)),he,fun m X Y => hu X Y m⟩⟩

theorem map_spec (hl : IsLogFrameChange F G Φ fiber b) (m : ℕ)
    {X Y : QObj F} (f : X ⟶ Y) (v : (Φ.obj X).M) :
    b m Y (precOf m ((Φ.map f).f v)) = precTensorMap m f.f (b m X (precOf m v)) := by
  rw [← precTensorMap_precOf]
  exact hl.2.1 m f _

theorem ext_pair {X Y Z : QObj G} {f g : X ⊗ Y ⟶ Z}
    (he : ∀ v w, f.f (pair X Y v w) = g.f (pair X Y v w)) : f = g :=
  QObj.hom_ext (TensorProduct.ext' he)

theorem ext_three {X Y Z T : QObj G} {f g : (X ⊗ Y) ⊗ Z ⟶ T}
    (he : ∀ v w z, f.f (pair (X ⊗ Y) Z (pair X Y v w) z) =
      g.f (pair (X ⊗ Y) Z (pair X Y v w) z)) : f = g :=
  QObj.hom_ext (TensorProduct.ext_threefold he)

end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
