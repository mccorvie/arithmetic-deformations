module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MatrixCorrection

/-! Complete I.3.5.7. Reflect the local integrality test back to the original lattice. -/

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
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))

private theorem backward_linear {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (M : ModuleCat.{0} A) {b : A →+* B} (hb : b = algebraMap A B)
    (e : (extendScalars b).obj M ≅ (extendScalars b).obj M) :
    ∃ f : B ⊗[A] M →ₗ[B] B ⊗[A] M, ∀ z, f z = backward M hb e z :=
  let t := tensorIso _ hb M
  ⟨(t.hom ≫ e.inv ≫ t.inv).hom,fun _ => rfl⟩

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {M : ModuleCat.{0} Ah(R)}

theorem inverse_linear (B : MixedTest F G p)
    (ε : (extendScalars B.right).obj M ≅ (extendScalars B.left).obj M) (m : ℕ) :
    ∃ f : C(R,m,p) ⊗[Ah(R)] M →ₗ[C(R,m,p)] C(R,m,p) ⊗[Ah(R)] M,
      ∀ z, f z = inverseMatrix B ε m z :=
  backward_linear M (structure_eq R m p)
    (evaluate (B.diagonal m) (B.diagonal_spec m).1 (B.diagonal_spec m).2.1 ε)

/-- The image lies in the integral lattice only if the input does. -/
@[expose] def Detects {A B C L : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing L]
    [Algebra A B] [Algebra A C] [Algebra A L]
    (M : Type) [AddCommGroup M] [Module A M] (h : A)
    (k : B →ₐ[A] C) (j : L →ₐ[A] C) (f : B ⊗[A] M →ₗ[A] C ⊗[A] M) : Prop :=
  ∀ b : B ⊗[A] M ≃ₗ[B] B ⊗[A] M,
    (∀ v : M, ∃ w, b (1 ⊗ₜ[A] v) = 1 ⊗ₜ[A] v + h • w) →
    (∀ v : M, f (b (1 ⊗ₜ[A] v)) ∈ LinearMap.range (j.toLinearMap.rTensor M)) →
    ∀ x, f (b x) ∈ LinearMap.range (j.toLinearMap.rTensor M) →
      k.toLinearMap.rTensor M x ∈ LinearMap.range (j.toLinearMap.rTensor M)

private theorem detects_of_linear {A B C L : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing L]
    [Algebra A B] [Algebra A C] [Algebra A L]
    (M : Type) [AddCommGroup M] [Module A M] (h : A)
    (k : B →ₐ[A] C) (j : L →ₐ[A] C) (f : C ⊗[A] M →ₗ[A] C ⊗[A] M)
    (hf : ∃ g : C ⊗[A] M →ₗ[C] C ⊗[A] M, ∀ z, g z = f z)
    (n : ℕ) (hn : algebraMap A C (h ^ n) = 0)
    (h1 : ∀ z, ∃ w, f z - z = h • w) :
    Detects M h k j (f.comp (k.toLinearMap.rTensor M)) :=
  fun b => reflect_smul k j b f hf h n hn h1

theorem reflect_matrix (B : MixedTest F G p) (D : MixedTriple F F G p)
    (ε : (extendScalars B.right).obj M ≅ (extendScalars B.left).obj M)
    (h1 : ∀ z, u(R)^0 • inverseMatrix B ε 1 z = u(R)^0 • z)
    (m : ℕ) (hm : 1 ≤ m)
    : Detects M (u(R)) (D.openAlg m) j(R,m,p) (localMatrix B ε D m) :=
  detects_of_linear M (u(R)) (D.openAlg m) j(R,m,p) (inverseMatrix B ε m)
    (inverse_linear B ε m) m (overlap_zero R m p) (matrix_correction B ε h1 m hm)

end Masullo.ADII.Scholze.TaylorCrystal
