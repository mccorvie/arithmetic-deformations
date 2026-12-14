module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Vertical
import Mathlib.Tactic.Ring

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`), lines 7844–7848.
After clearing a power of q, the substitution is polynomial. This gives
semilinearity on the normalized summands without choosing coordinates
for their completions. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech
open CategoryTheory Masullo.ADII.Affine ToricPresentation
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "ι" => algebraMap S Sh
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" B ")" => B ⧸ Ideal.span {algebraMap S B h}

private theorem clear_X (b : ℤ) :
    ∃ t u : S, IsUnit (ι t) ∧ ι t * qPow b (ι Polynomial.X) = ι u := by
  obtain ⟨w, hw⟩ := qPow_X b
  refine ⟨Polynomial.X ^ (-b).toNat, Polynomial.X ^ b.toNat, ?_, ?_⟩
  · rw [map_pow]
    exact w.pow _
  · rw [map_pow, map_pow, hw]
    have he := w.unit_spec
    generalize w.unit = v at he ⊢
    rw [← he, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
    rw [show ((-b).toNat : ℤ) + b = b.toNat by omega]

private theorem clear_scalar (b : ℤ) (r : S) :
    ∃ t u : S, IsUnit (ι t) ∧ ι t * qPow b (ι r) = ι u := by
  induction r using Polynomial.induction_on with
  | C z =>
    refine ⟨1, Polynomial.C z, by rw [map_one]; exact isUnit_one, ?_⟩
    rw [map_one, one_mul, show Polynomial.C z = (z : S) from map_intCast Polynomial.C z]
    simp only [map_intCast]
  | add x y hx hy =>
    obtain ⟨t, u, ht, he⟩ := hx
    obtain ⟨v, w, hv, hf⟩ := hy
    refine ⟨t * v, v * u + t * w, by rw [map_mul]; exact ht.mul hv, ?_⟩
    rw [map_mul, map_add, map_add, map_add, map_mul, map_mul, ← he, ← hf]
    ring
  | monomial n z ih =>
    obtain ⟨t, u, ht, he⟩ := ih
    obtain ⟨v, w, hv, hf⟩ := clear_X b
    refine ⟨t * v, u * w, by rw [map_mul]; exact ht.mul hv, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, map_mul ι (Polynomial.C z * _), map_mul (qPow b),
      map_mul ι u w, ← he, ← hf]
    ring

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R) (b : ℤ)

private theorem weighted_clear (s : IntegralOp U (qPow b)) (f : Module.End S U.coeff)
    (r t u : S) (he : ι t * qPow b (ι r) = ι u) (x : U.coeff) :
    t • f (s.s (r • x)) = u • f (s.s x) := by
  have hs (z : S) : algebraMap S U.coeff z = baseMap U (ι z) :=
    (Parameter.scalar_poly U z).symm
  rw [Algebra.smul_def r, map_mul s.s, scalar_apply, map_scalar, Algebra.smul_def t,
    Algebra.smul_def u, hs t, hs u, ← mul_assoc, ← map_mul, he]

variable (A : SmoothZ) (φ : red(R) ≃+* A.obj)

private theorem star_clear (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a : ℕ) {n : ℕ} (J : Fin n ↪o Fin e) (r t u : S) (he : ι t * qPow b (ι r) = ι u)
    (x : (U.blocks (a+1)).coeff) :
    t • starSymbol U b A φ h₀ hb hu a J (r • x) = u • starSymbol U b A φ h₀ hb hu a J x := by
  rw [star_apply, star_apply]
  exact weighted_clear (U.blocks (a+1)) b (toric (U.blocks (a+1)) A φ b h₀ hb)
    (weight (U.blocks (a+1)) b (starUnit U b hu a) (starIndex a) J) r t u he x

private def ev (a n : ℕ) (J : Fin n ↪o Fin e) (x : (U.column a).X n) :
    (U.blocks (a+1)).coeff := (x J).val

private theorem ev_smul (a n : ℕ) (J : Fin n ↪o Fin e) (x : (U.column a).X n) (r : S) :
    ev U a n J (r • x) = r • ev U a n J x := by rfl

private theorem column_clear (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a n : ℕ) (r t u : S) (he : ι t * qPow b (ι r) = ι u) (x : (U.column a).X n) :
    t • columnAction U b A φ h₀ hb hu a n (r • x) = u • columnAction U b A φ h₀ hb hu a n x := by
  funext J
  apply Subtype.ext
  have heval (z : (U.column a).X n) :
      ev U a n J (columnAction U b A φ h₀ hb hu a n z) =
        starSymbol U b A φ h₀ hb hu a J (ev U a n J z) :=
    columnAction_val U b A φ h₀ hb hu a n z J
  change ev U a n J (t • columnAction U b A φ h₀ hb hu a n (r • x)) =
    ev U a n J (u • columnAction U b A φ h₀ hb hu a n x)
  rw [ev_smul, ev_smul, heval, heval, ev_smul]
  exact star_clear U b A φ h₀ hb hu a J r t u he _

/-- The column endomorphism followed by any inclusion into an h-completed
term respects polynomial scalars, twisted by the given integer power. -/
theorem columnAction_smul (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a n : ℕ) {M : ModuleCat.{0} S} (f : (U.column a).X n ⟶ M) (r : S) (x : (U.column a).X n) :
    AdicCompletion.of Ih M (f (columnAction U b A φ h₀ hb hu a n (r • x))) =
      qPow b (ι r) • AdicCompletion.of Ih M (f (columnAction U b A φ h₀ hb hu a n x)) := by
  obtain ⟨t, u, ht, he⟩ := clear_scalar b r
  apply ht.smul_left_cancel.mp
  rw [smul_smul, he, algebraMap_smul, algebraMap_smul, ← map_smul (AdicCompletion.of Ih M),
    ← map_smul (AdicCompletion.of Ih M), ← map_smul f.hom, ← map_smul f.hom,
    column_clear U b A φ h₀ hb hu a n r t u he]

end Masullo.ADII.Scholze.QPowerCech
