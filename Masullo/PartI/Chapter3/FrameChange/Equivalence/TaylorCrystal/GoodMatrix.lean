module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.GoodPrime

/-! Complete I.3.5.7. The inverse comparison at a newly inverted prime takes every old open vector into the lattice. -/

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

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)

theorem tensor_alg_comp {A B C D M : Type} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [Algebra A B] [Algebra A C] [Algebra A D] [AddCommGroup M] [Module A M]
    (g : C →ₐ[A] D) (f : B →ₐ[A] C) (z : B ⊗[A] M) :
    g.toLinearMap.rTensor M (f.toLinearMap.rTensor M z) =
      (g.comp f).toLinearMap.rTensor M z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul b v => rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]; rfl

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)
  {M : ModuleCat.{0} Ah(R)}
  (ε : (extendScalars B.right).obj M ≅ (extendScalars B.left).obj M)
  (D : MixedTriple F F G p) {m : ℕ}

/-- At a prime not yet inverted, the old comparison is integral before
changing any basis. -/
theorem integral_matrix (hn : ¬p ∣ (m+1).factorial) (x : Bm(R,m) ⊗[Ah(R)] M) :
    inverseMatrix B ε m ((D.openAlg m).toLinearMap.rTensor M x) ∈
      LinearMap.range ((j(R,m,p)).toLinearMap.rTensor M) := by
  have hm : m < p := by
    have h : ¬p ≤ m + 1 := fun hl => hn (Nat.dvd_factorial (Fact.out : p.Prime).pos hl)
    omega
  obtain ⟨l,hl⟩ := integral_open D hn
  obtain ⟨f,hf,ha,hb⟩ := integral_diagonal B hm
  let y := l.toLinearMap.rTensor M x
  refine ⟨backward M (lattice_structure R m p) (evaluate f ha hb ε) y,?_⟩
  have he : (j(R,m,p)).toLinearMap.rTensor M y =
      (D.openAlg m).toLinearMap.rTensor M x := by
    unfold y
    rw [tensor_alg_comp,hl]
  rw [← he]
  exact backward_natural ε (lattice_structure R m p) (structure_eq R m p) f (B.diagonal m)
    ha hb (B.diagonal_spec m).1 (B.diagonal_spec m).2.1 j(R,m,p) rfl hf y

end Masullo.ADII.Scholze.TaylorCrystal
