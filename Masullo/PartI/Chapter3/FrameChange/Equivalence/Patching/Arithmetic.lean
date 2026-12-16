module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Simultaneous
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Correction
public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition
public import Mathlib.Data.Nat.PrimeFin

/-! Complete I.3.5.7. Apply additive patching to the actual arithmetic
square at h-adic precision m with (m+1)! inverted. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
local notation "L(" A "," p ")" => AdicCompletion (Ideal.span {((p : ℕ) : A)}) A
local notation "C(" A "," p ")" => Localization.Away (p : L(A,p))
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))

variable (R : Type) [CommRing R] (m : ℕ)

theorem factorial_unit (p : ℕ) (hp : p ∈ P(m)) : IsUnit (p : Bm(R,m)) := by
  rw [← map_natCast (algebraMap Am(R,m) Bm(R,m))]
  exact IsLocalization.Away.isUnit_of_dvd _
    (Nat.cast_dvd_cast (Nat.mem_primeFactors.mp hp).2.1)

/-- All local principal parts can be prescribed on the open factor. -/
theorem factorial_approximation
    (k : ∀ p : P(m), Bm(R,m) →ₐ[Ah(R)] C(Am(R,m),p)) :
    Approximation (R := Ah(R)) (I := ↥P(m)) (B := Bm(R,m))
      (C := fun p => C(Am(R,m),p)) (L := fun p => L(Am(R,m),p))
      (fun p => (k p).toLinearMap)
      (fun p => (IsScalarTower.toAlgHom Ah(R) L(Am(R,m),p)
        C(Am(R,m),p)).toLinearMap) := by
  let f (p : P(m)) : Bm(R,m) →ₐ[Am(R,m)] C(Am(R,m),p) :=
    { (k p).toRingHom with
      commutes' a := by
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
        exact (k p).commutes a }
  exact simultaneous _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1) (factorial_unit R m) f

theorem precNext_surjective : Function.Surjective (precNext R m) := by
  intro x
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj
    ((Nat.factorial (m+1+1) : ℕ) : Am(R,m)) x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  let N := Nat.factorial (m+1+1)
  have hu : IsUnit (N : Bm(R,m+1)) := by
    rw [← map_natCast (algebraMap Am(R,m+1) Bm(R,m+1))]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨y,hy⟩ := ((hu.pow n).dvd : (N : Bm(R,m+1)) ^ n ∣ precMap R (m+1) a)
  refine ⟨y,((hu.pow n).map (precNext R m)).mul_right_cancel ?_⟩
  rw [← map_mul,mul_comm y,← hy,map_pow,map_natCast]
  rw [map_natCast] at ha
  rw [ha,precNext,IsLocalization.Away.liftAlgHom_apply,precMap,RingHom.comp_apply,
    IsLocalization.Away.lift_eq]
  rfl

end Masullo.ADII.Scholze.Patching
