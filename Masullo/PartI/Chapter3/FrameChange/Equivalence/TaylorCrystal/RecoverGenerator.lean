module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ReflectLocal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Primewise

/-! Complete I.3.5.7. Testing the integral image of the patched lattice by ordinary evaluations at the primes. -/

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
  {F : ZFrame d R} {G : ZFrame e R} {M : ModuleCat.{0} Ah(R)}

/-- Integrality at one prime in the coordinates of the target chart. -/
@[expose] def LocalChoice.Integral (V : LocalChoice F G M p) (m : ℕ)
    (x : Bm(R,m) ⊗[Ah(R)] M) : Prop :=
  localMatrix V.B V.ε V.D m x ∈ LinearMap.range ((j(R,m,p)).toLinearMap.rTensor M)

theorem LocalChoice.detects (V : LocalChoice F G M p) (m : ℕ) (hm : 1 ≤ m) :
    Detects M (u(R)) (V.D.openAlg m) j(R,m,p) (localMatrix V.B V.ε V.D m) :=
  reflect_matrix V.B V.D V.ε (matrix_normalized V.B V.ε V.first 0) m hm

private theorem pos_of_factor {m p : ℕ} (hp : p.Prime) (hh : p ∣ (m+1).factorial) :
    1 ≤ m := by
  cases m
  · exact (hp.not_dvd_one (by simpa using hh)).elim
  · exact Nat.succ_le_succ (Nat.zero_le _)

open QObj

/-- The local integral tests on an open vector suffice to recover a
global generator after undoing the chosen change of coordinates. -/
theorem recover_generator (X : QObj F)
    (U : ∀ p : ℕ, [Fact p.Prime] → LocalChoice F G X.M p)
    (m : ℕ) (b : (Bm(R,m) ⊗[Ah(R)] X.M) ≃ₗ[Bm(R,m)] (Bm(R,m) ⊗[Ah(R)] X.M))
    (hb : ∀ v : X.M, ∃ w : Bm(R,m) ⊗[Ah(R)] X.M, b ((1 : Bm(R,m)) ⊗ₜ[Ah(R)] v) = ((1 : Bm(R,m)) ⊗ₜ[Ah(R)] v) + u(R) • w)
    (hi : ∀ (v : X.M) (p : ℕ) [Fact p.Prime], (U p).Integral m (b (1 ⊗ₜ[Ah(R)] v)))
    (x : (Bm(R,m) ⊗[Ah(R)] X.M)) (hx : ∀ (p : ℕ) [Fact p.Prime], (U p).Integral m (b x)) :
    ∃ v : X.M, (1 ⊗ₜ[Ah(R)] v) = x := by
  refine X.exists_precOf_of_completed m x (fun p hp hd => ?_)
  let _ : Fact p.Prime := ⟨hp⟩
  let V := U p
  refine ⟨V.D.openAlg m,?_⟩
  obtain ⟨y,hy⟩ := V.detects m (pos_of_factor hp hd) b hb (fun v => hi v p) x (hx p)
  exact ⟨y,hy.symm⟩

end Masullo.ADII.Scholze.TaylorCrystal
