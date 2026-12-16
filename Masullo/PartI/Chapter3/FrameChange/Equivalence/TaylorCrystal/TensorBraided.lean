module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorUnital

/-! Complete I.3.5.6.1. The braided comparison. -/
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
open TensorSection
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
  {Φ : QObj F ⥤ QObj G}
  {b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M}
  {B : MixedTest F G p} {D : MixedTriple F F G p}

variable {fiber : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M}

/-- Paper: Complete Theorem I.3.5.6.1, pp. 110–115. A logarithmic change of
frame with its integral mixed comparison carries a braided monoidal structure
whose unit and tensor maps realize the given comparisons at every precision. -/
theorem exists_braided (hl : IsLogFrameChange F G Φ fiber b) (ht : MixedTransport F G Φ b) :
    ∃ br : Φ.Braided, ∀ m, (letI := br; PrecUnit Φ m (b m) ∧ PrecTensor Φ m (b m)) := by
  obtain ⟨c⟩ := constraints hl ht
  let core : Φ.CoreMonoidal :=
    { εIso := c.one
      μIso := c.two
      μIso_hom_natural_left := c.left hl
      μIso_hom_natural_right := c.right hl
      associativity := c.assoc hl
      left_unitality := c.left_unit hl
      right_unitality := c.right_unit hl }
  let br : Φ.Braided :=
    { toMonoidal := core.toMonoidal
      braided := c.braid hl }
  exact ⟨br,fun m => ⟨c.one_spec m,c.two_spec m⟩⟩

end Masullo.ADII.Scholze.TaylorCrystal
