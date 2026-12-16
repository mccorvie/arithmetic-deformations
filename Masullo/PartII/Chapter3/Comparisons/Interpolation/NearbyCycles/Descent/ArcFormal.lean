module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Tests
public import TauCeti.RingTheory.RingHom.ArcCover
public import Mathlib.RingTheory.Localization.Away.Basic
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ClosedPoint
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.Extension

/-! Complete II.3.8.4.1, p. 211. Ordinary arc covers used for formal
glueing along the generic fibre and for the diagonal of completion. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFormal

open scoped TensorProduct
open Algebra.TensorProduct

universe u

section
variable {R S V : Type u} [CommRing R] [CommRing S] [CommRing V] {p : ℕ}

private theorem away_lift (f : R →+* S) (φ : R →+* V) (hp : IsUnit (p : V)) :
    ∃ ψ : S × Localization.Away (p : R) →+* V,
      ψ.comp (f.prod (algebraMap R (Localization.Away (p : R)))) = φ := by
  have hu : IsUnit (φ (p : R)) := by rwa [map_natCast]
  let g : Localization.Away (p : R) →+* V := IsLocalization.Away.lift (p : R) hu
  refine ⟨g.comp (RingHom.snd _ _), ?_⟩
  rw [RingHom.comp_assoc, RingHom.snd_comp_prod]
  exact RingHom.ext (IsLocalization.Away.lift_eq (p : R) hu)

private theorem complete_extension [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (hp : ¬ IsUnit (p : V)) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsLocalRing W) (j : V →+* W),
      Function.Injective j ∧ IsLocalHom j ∧ IsAdicComplete (Ideal.span {(p : W)}) W := by
  by_cases hn : (p : V) = 0
  · refine ⟨V, inferInstance, inferInstance, RingHom.id V, Function.injective_id,
      inferInstance, ?_⟩
    rw [Ideal.span_singleton_eq_bot.mpr hn]
    infer_instance
  obtain ⟨W, _, _, _, _, j, hc, hne, hj⟩ :=
    TauCeti.exists_isAdicComplete_of_isLocalRing (IsRegular.of_ne_zero hn) hp
  have hi := injective_at_parameter j (p : V) hp hne
  rw [map_natCast] at hc
  exact ⟨W, inferInstance, inferInstance, j, hi, hj, hc⟩

/-- Adjoining the open where p is invertible turns a map inducing bijections
on p-complete tests into an ordinary arc cover. -/
public theorem cover_of_completeTests {f : R →+* S} (h : CompleteTests p f) :
    (f.prod (algebraMap R (Localization.Away (p : R)))).IsArcCover := by
  rw [RingHom.isArcCover_iff]
  intro V _ _ _ _ φ
  by_cases hp : IsUnit (p : V)
  · obtain ⟨ψ, he⟩ := away_lift f φ hp
    exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, RingHom.id V,
      ψ, Function.injective_id, inferInstance, he⟩
  obtain ⟨W, _, _, j, hi, _, hc⟩ := complete_extension hp
  obtain ⟨ψ, hψ, _⟩ := h W (j.comp φ)
  obtain ⟨U, i, d, v, r, k, hk, hkl⟩ := j.exists_krullDimLE_one_injective_isLocalHom_comp hi
  refine ⟨U, i, d, v, r, k.comp j, k.comp (ψ.comp (RingHom.fst _ _)), hk, hkl, ?_⟩
  rw [RingHom.comp_assoc, RingHom.comp_assoc, RingHom.fst_comp_prod, hψ, RingHom.comp_assoc]

/-- Rank at most one suffices for uniqueness of a lift where p is a nonunit,
by embedding the valuation domain into a p-complete ring. -/
public theorem unique_of_completeTests {f : R →+* S} (h : CompleteTests p f)
    (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (hp : ¬ IsUnit (p : V)) (v w : S →+* V) (he : v.comp f = w.comp f) : v = w := by
  obtain ⟨W, _, _, j, hi, _, hc⟩ := complete_extension hp
  apply (RingHom.cancel_left hi).mp
  apply (h W (j.comp (w.comp f))).unique
  · rw [RingHom.comp_assoc, he]
  · rw [RingHom.comp_assoc]

end

/-- The diagonal and the open where p is invertible cover the fibre product
if the two restrictions of each remaining arc test agree. -/
public theorem diagonal_cover (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (p : ℕ)
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V],
      ¬ IsUnit (p : V) → ∀ v w : B →+* V,
        v.comp (algebraMap A B) = w.comp (algebraMap A B) → v = w) :
    ((lmul' A (S := B)).toRingHom.prod
      (algebraMap (B ⊗[A] B) (Localization.Away (p : B ⊗[A] B)))).IsArcCover := by
  apply RingHom.IsArcCover.of_forall_exists_comp_eq
  intro V _ _ _ _ φ
  by_cases hp : IsUnit (p : V)
  · exact away_lift _ φ hp
  let i : B →ₐ[A] B ⊗[A] B := includeLeft
  let j : B →ₐ[A] B ⊗[A] B := includeRight
  have he : φ.comp i.toRingHom = φ.comp j.toRingHom := by
    apply h V hp
    ext x
    change φ (i (algebraMap A B x)) = φ (j (algebraMap A B x))
    rw [i.commutes, j.commutes]
  refine ⟨(φ.comp i.toRingHom).comp (RingHom.fst _ _), ?_⟩
  rw [RingHom.comp_assoc, RingHom.fst_comp_prod]
  apply Algebra.TensorProduct.ringHom_ext
  · ext x
    change φ (i (lmul' A (x ⊗ₜ[A] (1 : B)))) = φ (i x)
    rw [lmul'_apply_tmul, mul_one]
  · ext x
    change φ (i (lmul' A ((1 : B) ⊗ₜ[A] x))) = φ (j x)
    rw [lmul'_apply_tmul, one_mul]
    exact RingHom.congr_fun he x

local notation:max "K(" R "," p ")" => AdicCompletion (Ideal.span {((p : ℕ) : R)}) R

/-- The completion and the generic open form an ordinary arc cover. -/
public theorem completion_cover (R : Type u) [CommRing R] (p : ℕ) :
    ((algebraMap R K(R,p)).prod (algebraMap R (Localization.Away (p : R)))).IsArcCover :=
  cover_of_completeTests (completion_tests p)

/-- The diagonal of completion and the generic open form an ordinary arc cover. -/
public theorem completion_diagonal_cover (R : Type u) [CommRing R] (p : ℕ) :
    ((lmul' R (S := K(R,p))).toRingHom.prod
      (algebraMap (K(R,p) ⊗[R] K(R,p))
        (Localization.Away (p : K(R,p) ⊗[R] K(R,p))))).IsArcCover :=
  diagonal_cover R K(R,p) p (unique_of_completeTests (completion_tests p))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFormal
