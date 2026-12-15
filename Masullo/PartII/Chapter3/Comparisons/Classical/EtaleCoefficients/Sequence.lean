module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-! Finite constant coefficients for the affine formula of ADIV, Theorem 5.5.1. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.EtaleCoefficients

open AlgebraicGeometry CategoryTheory Limits

universe u

section Groups

variable (p r : ℕ)

/-- Multiplication by `p` on representatives, with the modulus increased by one power. -/
@[expose] def inclusion :
    AddCommGrpCat.of (ZMod (p ^ r)) ⟶ AddCommGrpCat.of (ZMod (p ^ (r + 1))) :=
  AddCommGrpCat.ofHom (ZMod.lift (p ^ r)
    ⟨(Int.castAddHom _).comp (AddMonoidHom.mulLeft (p : ℤ)), by
      change (((p : ℤ) * (p ^ r : ℕ) : ℤ) : ZMod (p ^ (r + 1))) = 0
      rw [← Nat.cast_mul, ← pow_succ', Int.cast_natCast, ZMod.natCast_self]⟩)

/-- Reduction of representatives modulo `p`. -/
@[expose] def reduction :
    AddCommGrpCat.of (ZMod (p ^ (r + 1))) ⟶ AddCommGrpCat.of (ZMod p) :=
  AddCommGrpCat.ofHom (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r))
    (ZMod p)).toAddMonoidHom

theorem inclusion_intCast (a : ℤ) :
    inclusion p r (a : ZMod (p ^ r)) = (((p : ℤ) * a : ℤ) : ZMod (p ^ (r + 1))) :=
  ZMod.lift_coe _ _ _

theorem reduction_intCast (a : ℤ) :
    reduction p r (a : ZMod (p ^ (r + 1))) = (a : ZMod p) :=
  map_intCast (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r)) (ZMod p)) a

/-- The successive coefficient sequence in abelian groups. -/
@[expose] def sequence : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (inclusion p r) (reduction p r) (by
    ext x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    change reduction p r (inclusion p r (a : ZMod (p ^ r))) = 0
    rw [inclusion_intCast, reduction_intCast, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul])

theorem sequence_shortExact [NeZero p] : (sequence p r).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).2 ?_)
    ((AddCommGrpCat.mono_iff_injective _).2 ?_)
    ((AddCommGrpCat.epi_iff_surjective _).2 ?_)
  · intro x hx
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (x : ZMod (p ^ (r + 1)))
    change reduction p r (a : ZMod (p ^ (r + 1))) = 0 at hx
    rw [reduction_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨b, rfl⟩ := hx
    exact ⟨(b : ZMod (p ^ r)), inclusion_intCast p r b⟩
  · apply (injective_iff_map_eq_zero (inclusion p r).hom).2
    intro x hx
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (x : ZMod (p ^ r))
    change inclusion p r (a : ZMod (p ^ r)) = 0 at hx
    rw [inclusion_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_succ',
      Nat.cast_mul, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (NeZero.ne p))] at hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hx
  · exact ZMod.castHom_surjective (dvd_pow_self p (Nat.succ_ne_zero r))

/-- The same sequence with all three carriers lifted to the coefficient universe. -/
@[expose] def liftedSequence : ShortComplex AddCommGrpCat.{u} :=
  (sequence p r).map AddCommGrpCat.uliftFunctor.{u, 0}

theorem liftedSequence_shortExact [NeZero p] : (liftedSequence.{u} p r).ShortExact :=
  (sequence_shortExact p r).map_of_exact AddCommGrpCat.uliftFunctor.{u, 0}

/-- Reduction between any two levels of the prime-power tower. -/
@[expose] def reducePower {r s : ℕ} (h : r ≤ s) :
    AddCommGrpCat.of (ZMod (p ^ s)) ⟶ AddCommGrpCat.of (ZMod (p ^ r)) :=
  AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ r))).toAddMonoidHom

theorem reducePower_intCast {r s : ℕ} (h : r ≤ s) (a : ℤ) :
    reducePower p h (a : ZMod (p ^ s)) = (a : ZMod (p ^ r)) :=
  map_intCast (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ r))) a

/-- Reduction is a morphism of the three-term sequences with identity on
the final term. -/
@[expose] def transition {r s : ℕ} (h : r ≤ s) : sequence p s ⟶ sequence p r where
  τ₁ := reducePower p h
  τ₂ := reducePower p (Nat.succ_le_succ h)
  τ₃ := 𝟙 _
  comm₁₂ := by
    ext x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (x : ZMod (p ^ s))
    change inclusion p r (reducePower p h (a : ZMod (p ^ s))) =
      reducePower p (Nat.succ_le_succ h) (inclusion p s (a : ZMod (p ^ s)))
    rw [reducePower_intCast, inclusion_intCast, inclusion_intCast, reducePower_intCast]
  comm₂₃ := by
    ext x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (x : ZMod (p ^ (s + 1)))
    change reduction p r (reducePower p (Nat.succ_le_succ h) (a : ZMod (p ^ (s + 1)))) =
      reduction p s (a : ZMod (p ^ (s + 1)))
    rw [reducePower_intCast, reduction_intCast, reduction_intCast]

end Groups

variable (η : Scheme.{u})

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The constant sheaf of lifted residue groups
on the small étale site, with modulus `m`. -/
@[expose] def coefficients (m : ℕ) : Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1} :=
  (constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).obj
    (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))

/-- The successive coefficient sequence on the small étale site of `η`. -/
@[expose] def sheafSequence (p r : ℕ) :
    ShortComplex (Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1}) :=
  (liftedSequence.{u+1} p r).map (constantSheaf η.smallEtaleTopology _)

theorem sheafSequence_shortExact (p r : ℕ) [NeZero p] :
    (sheafSequence η p r).ShortExact :=
  (liftedSequence_shortExact.{u+1} p r).map_of_exact
    (Functor.const _ ⋙ presheafToSheaf η.smallEtaleTopology _)

/-- The transition between successive extensions on the étale site. -/
@[expose] def sheafTransition (p : ℕ) {r s : ℕ} (h : r ≤ s) :
    sheafSequence η p s ⟶ sheafSequence η p r :=
  (constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).mapShortComplex.map
    (AddCommGrpCat.uliftFunctor.{u+1, 0}.mapShortComplex.map (transition p h))

theorem sheafTransition_τ₃ (p : ℕ) {r s : ℕ} (h : r ≤ s) :
    (sheafTransition η p h).τ₃ = 𝟙 (coefficients η p) := by
  let U := AddCommGrpCat.uliftFunctor.{u+1, 0} ⋙
    constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}
  exact U.map_id (AddCommGrpCat.of (ZMod p))

end Masullo.ADIV.PrimeComparison.EtaleCoefficients
