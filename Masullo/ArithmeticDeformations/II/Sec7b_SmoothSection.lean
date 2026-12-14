module

public import Masullo.Foundations.DividedPowers.Factorial
public import Mathlib.RingTheory.Smooth.Basic
public import StacksFrontier.RingTheory.DividedPowers.Ring.Basic
import Masullo.ArithmeticDeformations.II.Sec7b_SmoothSection_Imports

/-! # Smooth lifting to the factorial completion

ADII v1, Lemma 7.1.2, pp. 13–14 (`lem:choices`, lines 800–810), and Proposition
7.2.2, p. 15 (`prop:classfun`, lines 875–896, 916). For the objectwise comparison
with the smooth identity presentation we choose compatible lifts at positive
factorial levels. The choices need not be natural in the smooth algebra. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open scoped Pointwise

variable {A : Type} [CommRing A] (D : DividedPowerRing.{0})
local notation "F" => pdSystem D.dividedPowers

/-- The first factorial ideal is the distinguished divided power ideal. -/
theorem factorial_level_one : (F).level 1 = D.ideal := by
  change (Nat.factorial 1 : D) • D.dividedPowers.pdFiltration 1 = _
  rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]

/-- Projection to level one, with target identified with the residue ring. -/
def factorialProjection : (F).limit →+* D ⧸ D.ideal :=
  (Ideal.quotEquivOfEq (factorial_level_one D)).toRingHom.comp
    (TauCeti.ringTowerLimit.π (A := fun n ↦ D ⧸ (F).level n) (F).step 1)

/-- The projection reads the first positive coordinate of the compatible family. -/
theorem factorialProjection_apply (x : (F).limit) :
    factorialProjection D x = Ideal.quotEquivOfEq (factorial_level_one D) (x.val 1) :=
  congrArg (Ideal.quotEquivOfEq (factorial_level_one D))
    (TauCeti.ringTowerLimit.π_apply (A := fun n ↦ D ⧸ (F).level n) (F).step 1 x)

/-- Projection on the image of the original ring is the quotient map. -/
@[simp] theorem factorialProjection_of (x : D) :
    factorialProjection D ((F).of x) = Ideal.Quotient.mk D.ideal x := by
  rw [factorialProjection_apply]
  exact Ideal.quotEquivOfEq_mk _ x

section

/-- Stacks 07K4 over the integers, phrased for a surjection with nil kernel. -/
private theorem lift_of_nil_ker [Algebra.Smooth ℤ A] {B C : Type} [CommRing B] [CommRing C]
    (p : B →+* C) (hp : Function.Surjective p) (hn : Ideal.IsLocallyNilpotent (RingHom.ker p))
    (g : A →+* C) : ∃ f : A →+* B, p.comp f = g := by
  let e := RingHom.quotientKerEquivOfSurjective hp
  obtain ⟨f, hf⟩ := main_theorem07K4 ℤ A B _ hn (e.symm.toRingHom.comp g).toIntAlgHom
  exact ⟨f.toRingHom, RingHom.ext fun a ↦
    (RingHom.quotientKerEquivOfSurjective_apply_mk hp (f a)).symm.trans
      ((congrArg e (AlgHom.congr_fun hf a)).trans (e.apply_symm_apply _))⟩

/-- Paper: ADII Proposition 7.2.2, p. 15. At precision `n + 2`, each element
in the kernel of reduction to precision `n + 1` has vanishing `(n + 2)`nd power. -/
private theorem step_ker_nil (n : ℕ) :
    Ideal.IsLocallyNilpotent (RingHom.ker ((F).step (n + 1))) := by
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a ∈ (F).level (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx)
  have hi : a ∈ D.ideal := (factorial_level_one D).le ((F).anti (Nat.succ_pos n) ha)
  refine ⟨n + 2, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, ← D.dividedPowers.factorial_mul_dpow_eq_pow hi]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨_, D.dividedPowers.dpow_mem_pdFiltration hi, rfl⟩

/-- Choose the positive levels recursively from the prescribed first map.
The zeroth component is forced by compatibility, so we need no lift across `p 0`. -/
private theorem lift_to_tower {B : ℕ → Type} [∀ n, Ring (B n)]
    (p : ∀ n, B (n + 1) →+* B n)
    (h : ∀ n, ∀ u : A →+* B (n + 1), ∃ v : A →+* B (n + 2), (p (n + 1)).comp v = u)
    (g : A →+* B 1) :
    ∃ s : A →+* TauCeti.ringTowerLimit p, (TauCeti.ringTowerLimit.π p 1).comp s = g := by
  let f : ∀ n, A →+* B (n + 1) :=
    Nat.rec (motive := fun n ↦ A →+* B (n + 1)) g fun n u ↦ (h n u).choose
  let t : ∀ n, A →+* B n
    | 0 => (p 0).comp g
    | n + 1 => f n
  have ht (n : ℕ) : (p n).comp (t (n + 1)) = t n := by
    cases n with
    | zero => rfl
    | succ n => exact (h n (f n)).choose_spec
  let H := TauCeti.isRingTowerLimit_ringTowerLimit p
  exact ⟨H.liftRingHom t ht, H.comp_liftRingHom t ht 1⟩

end

/-- A map from a smooth ℤ-algebra to the residue ring of a divided power ring
lifts to its factorial completion. -/
theorem exists_factorialLift [Algebra.Smooth ℤ A] (g : A →+* D ⧸ D.ideal) :
    ∃ s : A →+* (F).limit, (factorialProjection D).comp s = g := by
  let e := Ideal.quotEquivOfEq (factorial_level_one D)
  obtain ⟨s, hs⟩ := lift_to_tower (B := fun n ↦ D ⧸ (F).level n) (F).step
    (fun n ↦ lift_of_nil_ker _ (Ideal.Quotient.factor_surjective _) (step_ker_nil D n))
    (e.symm.toRingHom.comp g)
  exact ⟨s, RingHom.ext fun a ↦
    (congrArg e (RingHom.congr_fun hs a)).trans (e.apply_symm_apply (g a))⟩

/-- A choice of lift of the residue map `g` to the factorial completion. -/
def factorialLift [Algebra.Smooth ℤ A] (g : A →+* D ⧸ D.ideal) : A →+* (F).limit :=
  (exists_factorialLift D g).choose

/-- The chosen lift reduces to the prescribed map. -/
@[simp] theorem factorialProjection_comp_factorialLift [Algebra.Smooth ℤ A]
    (g : A →+* D ⧸ D.ideal) :
    (factorialProjection D).comp (factorialLift D g) = g :=
  (exists_factorialLift D g).choose_spec

section Augmentation

variable (π : D →+* A)

/-- Extension of the augmentation to the factorial completion through level one. -/
def factorialAugmentation (hker : RingHom.ker π = D.ideal) : (F).limit →+* A :=
  (Ideal.Quotient.lift D.ideal π (fun _ hx ↦ RingHom.mem_ker.mp (hker.ge hx))).comp
    (factorialProjection D)

/-- The completed augmentation can be evaluated on any representative at level one. -/
theorem factorialAugmentation_eq_of_val_one (hker : RingHom.ker π = D.ideal)
    {z : (F).limit} {x : D} (hx : z.val 1 = Ideal.Quotient.mk ((F).level 1) x) :
    factorialAugmentation D π hker z = π x := by
  rw [factorialAugmentation, RingHom.comp_apply, factorialProjection_apply, hx,
    Ideal.quotEquivOfEq_mk, Ideal.Quotient.lift_mk]

/-- The completed augmentation agrees with the original augmentation on `D`. -/
@[simp] theorem factorialAugmentation_of (hker : RingHom.ker π = D.ideal) (x : D) :
    factorialAugmentation D π hker ((F).of x) = π x :=
  factorialAugmentation_eq_of_val_one D π hker rfl

variable [Algebra.Smooth ℤ A]

/-- A section obtained by lifting the inverse of the residue isomorphism. -/
def factorialSection (hπ : Function.Surjective π) (hker : RingHom.ker π = D.ideal) :
    A →+* (F).limit :=
  factorialLift D ((Ideal.quotEquivOfEq hker).toRingHom.comp
    (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom)

/-- On the residue of `x`, the first coordinate of the section is the class of `x`. -/
theorem factorialSection_val_one (hπ : Function.Surjective π)
    (hker : RingHom.ker π = D.ideal) (x : D) :
    (factorialSection D π hπ hker (π x)).val 1 = Ideal.Quotient.mk ((F).level 1) x := by
  apply (Ideal.quotEquivOfEq (factorial_level_one D)).injective
  rw [← factorialProjection_apply, Ideal.quotEquivOfEq_mk, factorialSection,
    ← RingHom.comp_apply, factorialProjection_comp_factorialLift]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.quotEquivOfEq_mk]

/-- The chosen section splits the completed augmentation as ring homomorphisms. -/
@[simp] theorem factorialAugmentation_comp_factorialSection (hπ : Function.Surjective π)
    (hker : RingHom.ker π = D.ideal) :
    (factorialAugmentation D π hker).comp (factorialSection D π hπ hker) = RingHom.id A := by
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := hπ a
  exact factorialAugmentation_eq_of_val_one D π hker (factorialSection_val_one D π hπ hker x)

/-- A surjection with smooth target and kernel the divided power ideal admits
a section after factorial completion of its source. -/
theorem exists_factorialSection (hπ : Function.Surjective π) (hker : RingHom.ker π = D.ideal) :
    ∃ s : A →+* (F).limit, (factorialAugmentation D π hker).comp s = RingHom.id A :=
  ⟨factorialSection D π hπ hker, factorialAugmentation_comp_factorialSection D π hπ hker⟩

end Augmentation

end Masullo.ADII.Affine.ClassicalCech
