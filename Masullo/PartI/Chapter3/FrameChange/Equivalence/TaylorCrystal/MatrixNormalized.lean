module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MatrixTransition
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Ordinary

/-! Complete I.3.5.7. A single first-order normalization suffices for the highest h-degree at every order. -/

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

private theorem annihilated {A C M : Type} [CommRing A] [CommRing C]
    [Algebra A C] [AddCommGroup M] [Module A M] (a : A) (n : ℕ)
    (ha : algebraMap A C (a^(n+1)) = 0) {x y : C ⊗[A] M} (z : C ⊗[A] M)
    (hz : x - y = a^1 • z) : a^n • x = a^n • y := by
  apply sub_eq_zero.mp
  rw [← smul_sub,hz,← mul_smul,← pow_add,← IsScalarTower.algebraMap_smul C,ha,zero_smul]

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)
  {M : ModuleCat.{0} Ah(R)}
  (ε : (extendScalars B.right).obj M ≅ (extendScalars B.left).obj M)

/-- The highest-degree term of the local change is unchanged. -/
theorem matrix_normalized
    (he : evaluate (B.diagonal 1) (B.diagonal_spec 1).1 (B.diagonal_spec 1).2.1 ε = Iso.refl _)
    (n : ℕ) (x : C(R,n+1,p) ⊗[Ah(R)] M) :
    u(R)^n • inverseMatrix B ε (n+1) x = u(R)^n • x := by
  obtain ⟨_,g,_,_,hk,hx⟩ := matrix_transition B ε (Nat.succ_le_succ (Nat.zero_le n))
  have hone : ∀ z, inverseMatrix B ε 1 z = z := by
    intro z
    unfold inverseMatrix
    rw [he]
    exact backward_refl _ z
  have hz : g.toLinearMap.rTensor M (inverseMatrix B ε (n+1) x - x) = 0 := by
    rw [map_sub,hx,hone,sub_self]
  obtain ⟨z,hz'⟩ := hk _ hz
  exact annihilated _ n (overlap_zero R (n+1) p) z hz'

end Masullo.ADII.Scholze.TaylorCrystal
