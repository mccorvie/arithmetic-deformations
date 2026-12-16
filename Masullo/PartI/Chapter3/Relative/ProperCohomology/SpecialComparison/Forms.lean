module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Scalars
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Lift
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Words
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-! Complete I.3.5.5.1, pp. 107–108, and ADII Theorem 9.3.1, p. 26.
The relative forms map from the factorial completion of the diagonal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline RelativeNerve RelativeTotal
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val)
open scoped Simplicial PiTensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "Z₀" => botDPRing A₀
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}
local notation "D(" E "," n ")" =>
  CompatibleTarget.object (Presentation.envelope (identity F E) n)
local notation "Z(" E "," a ")" => (Functor.obj (Functor.obj (diagonalAlgebras F) E) a : CommAlgCat R)

open KaehlerDifferential
local notation "Ω(" E "," n ")" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "V(" E "," n ")" => Z(E,⦋n⦌)

section

private theorem regular {L : Type} [CommRing L] [Algebra.Smooth ℤ L] (k : ℕ) :
    IsSMulRegular L (k.factorial : L) := by
  rw [← map_natCast (algebraMap ℤ L), isSMulRegular_algebraMap_iff]
  exact Module.Flat.isSMulRegular_of_isRegular
    (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))

include F in
theorem forms_regular (E : Sm) (n m : ℕ) (hm : m ≠ 0) :
    IsSMulRegular Ω(E,n) m := by
  have := smooth_int F E
  have : Algebra.Smooth R E.obj := E.property
  have : Module.Projective E.obj Ω(E,n) := exteriorPower.instProjective n
  have : Module.Flat E.obj Ω(E,n) := Module.Flat.of_projective
  have : Module.Flat ℤ Ω(E,n) := Module.Flat.trans ℤ E.obj _
  have h : IsSMulRegular Ω(E,n) (m : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm))
  intro x y e
  apply h
  simpa only [Nat.cast_smul_eq_nsmul] using e

variable (E : (smoothAlgebras R).FullSubcategory) {n : ℕ}

/-- A pure tensor in the completed identity presentation. -/
@[expose] def word (a : Fin (n+1) → E.obj) : V(E,n) :=
  ∏ i, vertex F E ⦋n⦌ i (a i)

private theorem lift_jet {T : Type} [CommRing T] [Algebra E.obj T] [Algebra R T]
    [IsScalarTower R E.obj T] (p : T →+* E.obj)
    (v : Fin (n+1) → E.obj →ₐ[R] T)
    (ht : ∀ k : ℕ, IsSMulRegular T (k.factorial : T))
    (hp : RingHom.ker p ^ (2^n) = ⊥) (hb : ∀ x, p (algebraMap E.obj T x) = x)
    (hv : ∀ i x, p (v i x) = x)
    (hi : ∀ i x, v i x - algebraMap E.obj T x ∈ TauCeti.factorialDvdPowIdeal T) :
    ∃ g : V(E,n) →+* T,
      (∀ i x, g (vertex F E ⦋n⦌ i x) = v i x) ∧
      ∀ z z', readLevel D(E,n) (2^n) z = readLevel D(E,n) (2^n) z' → g z = g z' := by
  let : Algebra Z₀ T := ((algebraMap R T).comp F.x.toRingHom).toAlgebra
  let a (w : E.obj →ₐ[R] T) : (base F E).R →ₐ[Z₀] T :=
    { w.toRingHom with commutes' := fun t => w.commutes (F.x t) }
  have := smooth_int F E
  exact (identity F E).jetLift p ht (regular (L := E.obj)) hp
    (a (IsScalarTower.toAlgHom R E.obj T)) (fun i => a (v i)) hb hv hi

/-- The ordered relative wedge is well defined on the completed PD ring.
It factors through the indicated finite level. -/
theorem exists_forms (n : ℕ) :
    ∃ b : V(E,n) →ₗ[R] Ω(E,n),
      (∀ a : Fin (n+1) → E.obj, b (word F E a) =
        a 0 • exteriorPower.ιMulti E.obj n (fun i => D R E.obj (a i.succ))) ∧
      ∀ x y, readLevel D(E,n) (2^n) x = readLevel D(E,n) (2^n) y → b x = b y := by
  have : Algebra.Smooth R E.obj := E.property
  have : Algebra.Smooth ℤ R := smooth_int F (baseObject R)
  obtain ⟨T, _, _, _, _, p, v, l, hp, hp₀, hpv, ht, hv, hl⟩ :=
    Jets.augmented R E.obj regular n
  let w : Fin (n+1) → E.obj →ₐ[R] T :=
    Fin.cons (IsScalarTower.toAlgHom R E.obj T) v
  have hw (i : Fin (n+1)) (x : E.obj) : p (w i x) = x ∧
      w i x - algebraMap E.obj T x ∈ TauCeti.factorialDvdPowIdeal T := by
    cases i using Fin.cases with
    | zero =>
      refine ⟨hp₀ x, ?_⟩
      change algebraMap E.obj T x - algebraMap E.obj T x ∈ _
      rw [sub_self]
      exact Ideal.zero_mem _
    | succ i => exact ⟨hpv i x, hv i x⟩
  obtain ⟨g, hg, hc⟩ := lift_jet F E p w ht hp hp₀ (fun i x => (hw i x).1)
    (fun i x => (hw i x).2)
  have hg' (r : R) : g (algebraMap R V(E,n) r) = algebraMap R T r := by
    rw [← vertex_scalar F E ⦋n⦌ 0, hg]
    exact (w 0).commutes r
  let g' : V(E,n) →ₐ[R] T := { g with commutes' := hg' }
  refine ⟨(l.restrictScalars R).comp g'.toLinearMap, fun a => ?_,
    fun x y h => congrArg l (hc x y h)⟩
  change l (g (∏ i, vertex F E ⦋n⦌ i (a i))) = _
  simp only [map_prod, hg]
  rw [Fin.prod_univ_succ]
  change l (algebraMap E.obj T (a 0) * ∏ i, v i (a i.succ)) = _
  rw [← Algebra.smul_def, map_smul, hl (fun i => a i.succ)]

/-- Paper: Complete I.3.5.5.1, pp. 107–108. The degree n relative comparison. -/
def forms (n : ℕ) : V(E,n) →ₗ[R] Ω(E,n) := (exists_forms F E n).choose

theorem forms_word (a : Fin (n+1) → E.obj) :
    forms F E n (word F E a) =
      a 0 • exteriorPower.ιMulti E.obj n (fun i => D R E.obj (a i.succ)) :=
  (exists_forms F E n).choose_spec.1 a

theorem forms_level (n : ℕ) (x y : V(E,n))
    (e : readLevel D(E,n) (2^n) x = readLevel D(E,n) (2^n) y) :
    forms F E n x = forms F E n y := (exists_forms F E n).choose_spec.2 x y e

theorem word_ext {E' : Sm} {m : ℕ} (f g : V(E,n) →ₗ[R] Ω(E',m)) (k : ℕ)
    (hf : ∀ x y, readLevel D(E,n) k x = readLevel D(E,n) k y → f x = f y)
    (hg : ∀ x y, readLevel D(E,n) k x = readLevel D(E,n) k y → g x = g y)
    (hw : ∀ a, f (word F E a) = g (word F E a)) : f = g :=
  LinearMap.ext ((identity F E).words_ext (forms_regular F E' m)
    f.toAddMonoidHom g.toAddMonoidHom k hf hg hw)

end

end Masullo.ADII.Scholze.SpecialComparison
