module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Quotient
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! The quotient of the original p-factor and the generators needed
to detect maps to a p-adically separated ring in ADII Theorem 9.2.1. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti
open scoped TensorProduct

local notation "S" => Polynomial ℤ
universe u v
variable (p : Nat.Primes)
variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]
  (V : Setup P R)

local notation "P₀" => CommAlgCat.of P P
local notation "Ph" => primeCompletion p P₀
local notation "E" => CommAlgCat.of P (V.E p)
local notation "F" => primeCompletion p E
local notation "L" => RingHom.ker (V.primeFactorAug p)

local notation "R₀" => R ⧸ level (algebraMap S R h) 1
local notation "W" => AdicCompletion (Ideal.span {(p.val : R₀)}) R₀
local notation "v₀" => RingHom.comp (Ideal.Quotient.mk (level (algebraMap S R h) 1)) V.ε.toRingHom

section Original

/-- The special fibre of a presentation is the quotient by the equations
and h. -/
theorem special_kernel : RingHom.ker v₀ = V.toPresentation.a := by
  have hh : v₀ (algebraMap S P h) = 0 := by
    change Ideal.Quotient.mk _ (V.ε (algebraMap S P h)) = 0
    rw [AlgHom.commutes, Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
    exact Ideal.mem_span_singleton_self _
  rw [Presentation.a]
  refine le_antisymm (fun x hx => ?_) (sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hh))
  · change Ideal.Quotient.mk _ (V.ε x) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one] at hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨y, hy⟩ := V.onto r
    refine Submodule.mem_sup.mpr ⟨x - algebraMap S P h * y, ?_, _, Ideal.mem_span_singleton.mpr
      (dvd_mul_right _ y), sub_add_cancel _ _⟩
    change V.ε (x - algebraMap S P h * y) = 0
    rw [map_sub, map_mul, AlgHom.commutes, hy, ← hr, sub_self]
  · intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]

/-- The completed p-factor augmentation agrees on P with reduction by
the presentation followed by reduction modulo h and p-adic completion. -/
theorem factorAug_coeff :
    (V.primeFactorAug p).comp (algebraMap P F) = (algebraMap R₀ W).comp v₀ := by
  apply RingHom.ext
  intro x
  have hr : V.rho (algebraMap P V.D x) = algebraMap P V.toPresentation.C x := by
    obtain ⟨e, he⟩ := V.rho_factors
    rw [he, RingHom.comp_apply]
    exact e.commutes x
  change V.primeAugmentation p (primeCompletionMap p (A := E) (A' := V.B)
    (V.factorToB p) (algebraMap P F x)) = _
  rw [(primeCompletionMap p (A := E) (A' := V.B) (V.factorToB p)).commutes x]
  refine ((V.exists_primeAugmentation p).exists.choose_spec (algebraMap P V.B x)).trans ?_
  have hBD : toCompletion V.B (algebraMap P V.B x) = algebraMap P V.D x :=
    (toCompletion V.B).commutes x
  change algebraMap R₀ W (V.toPresentation.specialAug (V.rho (toCompletion V.B
    (algebraMap P V.B x)))) = _
  rw [hBD, hr, ← RingHom.comp_apply V.toPresentation.specialAug,
    V.toPresentation.specialAug_spec.1]
  rfl

/-- The completed augmentation kills the Taylor variable. -/
theorem factorAug_h : V.primeFactorAug p (parameter F) = 0 := by
  have hh : algebraMap S P h ∈ RingHom.ker v₀ := by
    rw [special_kernel]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  change V.primeFactorAug p (algebraMap P F (algebraMap S P h)) = 0
  rw [← RingHom.comp_apply, factorAug_coeff, RingHom.comp_apply, RingHom.mem_ker.mp hh, map_zero]

/-- Surjectivity of the actual completed augmentation. -/
theorem factorAug_onto : Function.Surjective (V.primeFactorAug p) := by
  have hc : IsAdicComplete (primeIdeal p F) F := by
    have he := AdicCompletion.isAdicComplete_self (primeIdeal p E)
      (Submodule.fg_span (Set.toFinite _))
    rw [primeIdeal, Ideal.map_span, Set.image_pair, map_natCast] at he
    exact he
  refine padic_onto p.val (primeIdeal p F) (V.primeFactorAug p) ?_ ?_
  · rw [primeIdeal, Ideal.map_span, Set.image_pair, map_natCast, factorAug_h, Ideal.span_pair_zero]
  · intro b
    have hv : Function.Surjective v₀ := Ideal.Quotient.mk_surjective.comp V.onto
    obtain ⟨x, rfl⟩ := hv b
    exact ⟨algebraMap P F x, RingHom.congr_fun (factorAug_coeff p V) x⟩

end Original

section Detection

variable {T : Type*} [CommRing T] [IsHausdorff (Ideal.span {(p.val : T)}) T]

/-- On maps killing the augmentation ideal, agreement on the original
ambient ring determines a map out of the p-factor. -/
theorem factorAug_ext {f g : F →+* T} (hf : L ≤ RingHom.ker f) (hg : L ≤ RingHom.ker g)
    (he : f.comp (algebraMap P F) = g.comp (algebraMap P F)) : f = g := by
  let π := V.primeFactorAug p
  let a := π.liftOfSurjective (factorAug_onto p V) ⟨f, hf⟩
  let b := π.liftOfSurjective (factorAug_onto p V) ⟨g, hg⟩
  have ha : a.comp π = f := π.liftOfSurjective_comp _ ⟨_, hf⟩
  have hb : b.comp π = g := π.liftOfSurjective_comp _ ⟨_, hg⟩
  have hab : a = b := by
    apply padic_hom_ext p.val
    apply RingHom.ext
    intro z
    have hv : Function.Surjective v₀ := Ideal.Quotient.mk_surjective.comp V.onto
    obtain ⟨x, rfl⟩ := hv z
    change a (((algebraMap R₀ W).comp v₀) x) = b (((algebraMap R₀ W).comp v₀) x)
    rw [← factorAug_coeff]
    exact ((RingHom.congr_fun ha _).trans (RingHom.congr_fun he x)).trans
      (RingHom.congr_fun hb _).symm
  rw [← ha, ← hb, hab]

/-- Agreement on P determines maps from the ambient completion if the
common image of h is zero. -/
theorem ambient_zero_ext {f g : Ph →+* T}
    (he : f.comp (algebraMap P Ph) = g.comp (algebraMap P Ph)) (hh : g (parameter Ph) = 0) :
    f = g := by
  let J : Ideal P := primeIdeal p P₀
  let I := Ideal.span {(p.val : T)}
  have hg : J.map (g.comp (algebraMap P Ph)) ≤ I := by
    have hz : (g.comp (algebraMap P Ph)) (algebraMap S P h) = 0 := hh
    change Ideal.map _ (Ideal.span {(p.val : P), algebraMap S P h}) ≤ I
    rw [Ideal.map_span, Set.image_pair, map_natCast, hz, Ideal.span_pair_zero]
  refine AdicCompletion.ringHom_ext (I := J) (J := I) (Submodule.fg_span (Set.toFinite _))
    (g := f) (h := g) ?_ ?_ he
  · change J.map (algebraMap P Ph) ≤ I.comap f
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, he]
    exact hg
  · change J.map (algebraMap P Ph) ≤ I.comap g
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact hg

end Detection

end Masullo.ADII.Scholze.PeriodEnvelope
