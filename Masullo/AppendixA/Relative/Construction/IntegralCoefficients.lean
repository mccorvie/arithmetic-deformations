module

public import Masullo.AppendixA.Relative.Construction.IntegralTransition
public import Masullo.AppendixA.Relative.Construction.Layers
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Reduction
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge

/-! Complete A.7.3.6. At every order m ≤ N keep N! inverted.
The lattice inside the Part I coefficient ring is canonical. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory RelativeTotal RelativeTotal.Precision
open scoped TensorProduct
local notation "S" => Polynomial ℤ
variable {P D : Type} [CommRing P] [CommRing D] (t : P)
local notation "Q[" n "]" => P ⧸ (Ideal.span (singleton t : Set P) ^ n)
local notation "L[" n "," l "]" => Localization.Away (l : Q[n])
local notation "π[" n "]" => Ideal.Quotient.mk (Ideal.span (singleton t : Set P) ^ n)
local notation "f[" n "," l "]" => RingHom.comp (algebraMap (Q[n]) (L[n,l])) (π[n])

/-- Extending a ring map to the localized precision quotient. -/
theorem lift (n l : ℕ) (g : P →+* D) (hg : g t ^ n = 0) (hu : IsUnit (l : D)) :
    ∃ u : L[n,l] →+* D, u.comp (f[n,l]) = g := by
  have hk : (Ideal.span {t}) ^ n ≤ RingHom.ker g := by
    rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker, map_pow]
    exact hg
  let v := Ideal.Quotient.lift _ g (fun _ hx => RingHom.mem_ker.mp (hk hx))
  have hv : IsUnit (v (l : Q[n])) := by rw [map_natCast]; exact hu
  exact ⟨IsLocalization.Away.lift _ hv,
    RingHom.ext fun x => IsLocalization.Away.lift_eq _ hv ((π[n]) x)⟩

/-- A localized transition is determined by the original coefficient map. -/
theorem ext (n l : ℕ) (u v : L[n,l] →+* D) (he : u.comp (f[n,l]) = v.comp (f[n,l])) :
    u = v := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (l : Q[n]))
  apply RingHom.ext
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact RingHom.congr_fun he x

private theorem rational_inj (P : Type) [CommRing P] [Module.Flat ℤ P] :
    Function.Injective (algebraMap P (P ⊗[ℤ] ℚ)) := by
  let a := Algebra.linearMap ℤ ℚ
  have ha : Function.Injective a := Int.cast_injective
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := P) a ha
  intro x y he
  have h : x ⊗ₜ[ℤ] (1 : ℤ) = y ⊗ₜ[ℤ] (1 : ℤ) := hi (by
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      show a 1 = 1 from map_one (algebraMap ℤ ℚ)]
    exact he)
  simpa only [TensorProduct.rid_tmul, one_smul] using congrArg (TensorProduct.rid ℤ P) h

private theorem rational_unit (P : Type) [CommRing P] (l : ℕ) (hl : l ≠ 0) :
    IsUnit (algebraMap P (P ⊗[ℤ] ℚ) (l : P)) := by
  let q : ℚ →+* P ⊗[ℤ] ℚ := Algebra.TensorProduct.includeRight.toRingHom
  rw [map_natCast, ← map_natCast q]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hl)).map q

/-- The canonical inclusion after inverting N!. -/
def embed (P : Type) [CommRing P] (N : ℕ) :
    Localization.Away (N.factorial : P) →+* (P ⊗[ℤ] ℚ) :=
  IsLocalization.Away.lift _ (rational_unit P _ (Nat.factorial_ne_zero N))

theorem embed_apply (P : Type) [CommRing P] (N : ℕ) (x : P) :
    embed P N (algebraMap P _ x) = algebraMap P (P ⊗[ℤ] ℚ) x :=
  IsLocalization.Away.lift_eq _ (rational_unit P _ (Nat.factorial_ne_zero N)) x

theorem embed_injective (P : Type) [CommRing P] [Module.Flat ℤ P] (N : ℕ) :
    Function.Injective (embed P N) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (N.factorial : P))]
  intro x y
  refine ⟨fun he => congrArg _ he, fun he => ?_⟩
  rw [embed_apply, embed_apply] at he
  exact congrArg _ (rational_inj P he)

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "hA" => algebraMap S (A) h
local notation "Am[" n "]" => (A) ⧸ (Ideal.span {hA} ^ n)
local notation "Bm[" n "," N "]" => Localization.Away ((Nat.factorial N : ℕ) : Am[n])

variable (R) in
/-- A fixed localization throughout the induction on precision. -/
@[expose] def coefficient (m N : ℕ) : (A) →+* Bm[m,N] :=
  (algebraMap (Am[m]) _).comp (Ideal.Quotient.mk _)

variable (R) in
theorem coefficient_nil (m N : ℕ) : coefficient R m N hA ^ m = 0 := by
  rw [← map_pow, coefficient, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _), map_zero]

variable (R) in
theorem coefficient_unit {m N : ℕ} (h : m ≤ N) :
    IsUnit (m.factorial : Bm[m,N]) := by
  have hu : IsUnit (algebraMap (Am[m]) (Bm[m,N]) (N.factorial : Am[m])) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_natCast] at hu
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) hu

variable (R) in
theorem embed_coefficient (m N : ℕ) :
    (embed (Am[m]) N).comp (coefficient R m N) = ratPrecMap R m :=
  RingHom.ext fun x => embed_apply (Am[m]) N (Ideal.Quotient.mk _ x)

/-- The integral lattice of the m-th rational comparison, with only N!
inverted. Its injectivity uses smoothness of the framed base. -/
def lattice {m N : ℕ} (hm : m ≤ N) :
    Lattice (coefficient R m N) (embed (Am[m]) N) where
  q := rational R m
  inj := by
    have : Algebra.Smooth ℤ R := zframe_smooth F
    have := quotient_flat hA (constAug R) (Projectivity.ker_constAug R)
      (Projectivity.regular_parameter R) m
    exact embed_injective _ _
  precision := m
  vanishes := coefficient_nil R m N
  unit := coefficient_unit R hm

end Masullo.ADI.Scholze.Construction.IntegralOrbit
