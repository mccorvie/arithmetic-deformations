module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Wider
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LiftSquare

/-! Complete I.3.5.7. Integral compatibility at a fixed prime, including primes newly inverted at the next precision. -/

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

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)
  {M : ModuleCat.{0} Ah(R)}
  (ε : (extendScalars B.right).obj M ≅ (extendScalars B.left).obj M)
  (D : MixedTriple F F G p) {m : ℕ}

/-- Vectors in the localized module are tested in the single-chart coordinates. -/
@[expose] def localMatrix (m : ℕ) :
    Bm(R,m) ⊗[Ah(R)] M →ₗ[Ah(R)] C(R,m,p) ⊗[Ah(R)] M :=
  (inverseMatrix B ε m).comp ((D.openAlg m).toLinearMap.rTensor M)

/-- Lifting an integral vector through the widened localization. -/
@[expose] def WideIntegral {A U V W C K L T : Type}
    [CommRing A] [CommRing U] [CommRing V] [CommRing W] [CommRing C] [CommRing K]
    [CommRing L] [CommRing T]
    [Algebra A U] [Algebra A V] [Algebra A W] [Algebra A C] [Algebra A K]
    [Algebra A L] [Algebra A T]
    (M : Type) [AddCommGroup M] [Module A M] (a : A)
    (f : U ⊗[A] M →ₗ[A] C ⊗[A] M) (i : L →ₐ[A] C)
    (k : V ⊗[A] M →ₗ[A] K ⊗[A] M) (j : T →ₐ[A] K)
    (r : U →ₐ[A] W) (s : V →ₐ[A] W) : Prop :=
  ∀ (x : V ⊗[A] M) (y : U ⊗[A] M), k x ∈ LinearMap.range (j.toLinearMap.rTensor M) →
    r.toLinearMap.rTensor M y = s.toLinearMap.rTensor M x →
    ∃ v w, f y - i.toLinearMap.rTensor M v = a • w

private theorem wide_integral {A U V W C K L T : Type}
    [CommRing A] [CommRing U] [CommRing V] [CommRing W] [CommRing C] [CommRing K]
    [CommRing L] [CommRing T]
    [Algebra A U] [Algebra A V] [Algebra A W] [Algebra A C] [Algebra A K]
    [Algebra A L] [Algebra A T]
    (M : Type) [AddCommGroup M] [Module A M] (a : A)
    (f : U →ₐ[A] C) (i : L →ₐ[A] C)
    (k : V →ₐ[A] K) (j : T →ₐ[A] K)
    (r : U →ₐ[A] W) (s : V →ₐ[A] W)
    (b : C ⊗[A] M →ₗ[A] C ⊗[A] M) (c : K ⊗[A] M →ₗ[A] K ⊗[A] M)
    (t : L →ₐ[A] T) (g : C →ₐ[A] K) (ht : Function.Surjective t)
    (hg : g.toRingHom.comp i.toRingHom = j.toRingHom.comp t.toRingHom)
    (hk : ∀ z, g.toLinearMap.rTensor M z = 0 → ∃ w, z = a • w)
    (hr : ∀ z, g.toLinearMap.rTensor M (b z) = c (g.toLinearMap.rTensor M z))
    (hw : WideSquare M g f k r s) :
    WideIntegral M a (b.comp (f.toLinearMap.rTensor M)) i
      (c.comp (k.toLinearMap.rTensor M)) j r s := by
  intro x y hx hy
  refine integral_mod_of_square i j t g ht hg a hk _ ?_
  rw [LinearMap.comp_apply,hr,hw x y hy]
  exact hx

theorem matrix_integral (m : ℕ) :
    WideIntegral M (u(R)^m) (localMatrix B ε D (m+1)) j(R,m+1,p)
      (localMatrix B ε D m) j(R,m,p) (precNext R m) (precWiden R m) := by
  obtain ⟨t,g,ht,hg,hk,hr⟩ := matrix_transition B ε (Nat.le_succ m)
  exact wide_integral M (u(R)^m) (D.openAlg (m+1)) j(R,m+1,p)
    (D.openAlg m) j(R,m,p) (precNext R m) (precWiden R m)
    (inverseMatrix B ε (m+1)) (inverseMatrix B ε m)
    t g ht hg hk hr (wider_square D g)

end Masullo.ADII.Scholze.TaylorCrystal
