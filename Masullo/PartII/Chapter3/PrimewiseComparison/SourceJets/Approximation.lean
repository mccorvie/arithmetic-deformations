module

public import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets.Pushout
import Mathlib.RingTheory.FiniteType
import StacksFrontier.RingTheory.Flat.LocalCriteria.FibreCriteria
import Mathlib.RingTheory.Flat.Localization

/-!
# Flatness of polynomial complete intersections on a regular fibre

Reduce the finitely many equations to a finitely generated subring of the
coefficient ring. Reflect regularity at the contracted point, use the
Noetherian criterion there, then extend flatness back to the original point.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.FibreCriterion

open MvPolynomial

private theorem lift_list {Y Z : Type*} (f : Y → Z) (xs : List Z)
    (h : ∀ x ∈ xs, x ∈ Set.range f) : ∃ ys : List Y, ys.map f = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, rfl⟩ := h x List.mem_cons_self
    obtain ⟨ys, rfl⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, rfl⟩

private theorem exists_coefficients {B σ : Type*} [CommRing B] (xs : List (MvPolynomial σ B)) :
    ∃ (A : Subalgebra ℤ B), IsNoetherianRing A ∧
      ∃ ys : List (MvPolynomial σ A), ys.map (MvPolynomial.map A.val.toRingHom) = xs := by
  classical
  let s := xs.toFinset.biUnion fun x => x.coeffs
  let A := Algebra.adjoin ℤ (s : Set B)
  have : Algebra.FiniteType ℤ A := .adjoin_of_finite s.finite_toSet
  refine ⟨A, Algebra.FiniteType.isNoetherianRing ℤ A, lift_list _ xs ?_⟩
  intro x hx
  apply mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  exact ⟨⟨a, Algebra.subset_adjoin (Finset.mem_biUnion.mpr
    ⟨x, List.mem_toFinset.mpr hx, ha⟩ : a ∈ s)⟩, rfl⟩

/-- The local criterion is used only on a Noetherian ambient algebra. -/
private theorem noetherian_flat_local_criterion {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    [IsNoetherianRing B] [IsNoetherianRing R] [Module.Flat B R] (z : Ideal R) [z.IsPrime]
    (xs : List R) :
    let W := Localization.AtPrime z
    let l := algebraMap R W
    let a := z.comap (algebraMap B R)
    let I := (a.map (algebraMap B R)).map l
    RingTheory.Sequence.IsRegular (W ⧸ I) (xs.map ((Ideal.Quotient.mk I).comp l)) →
      ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp (algebraMap B R))).Flat := by
  intro W l a I hreg
  have : a.IsPrime := Ideal.comap_isPrime _ _
  have : z.LiesOver a := ⟨rfl⟩
  let V := Localization.AtPrime a
  let : Algebra V W := Localization.AtPrime.algebraOfLiesOver a z
  have : IsLocalHom (algebraMap V W) := Localization.isLocalHom_localRingHom a z _ rfl
  have : Module.Flat V W := (Module.flat_iff_of_isLocalization V a.primeCompl W).mpr inferInstance
  have hmax : (IsLocalRing.maximalIdeal V).map (algebraMap V W) = I := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal a V, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    exact ((Ideal.map_map _ _).trans (congrArg (Ideal.map · a)
      (IsScalarTower.algebraMap_eq B R W).symm)).symm
  have hreg' : RingTheory.Sequence.IsRegular (W ⧸ (IsLocalRing.maximalIdeal V).map (algebraMap V W))
      ((xs.map l).map (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal V).map (algebraMap V W)))) := by
    rw [hmax, List.map_map]
    exact hreg
  have hh := (Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal
    (R := V) (S := W) hreg').2 (xs.map l).length
  rw [List.take_length, ← Ideal.map_ofList] at hh
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans B V _)



/-- Flatness of a localized finite polynomial quotient at a regular point
of the sequence on the fibre, with no finiteness hypothesis on the base. -/
public theorem flat_polynomial_of_regular {B σ : Type*} [CommRing B] [Finite σ]
    (z : Ideal (MvPolynomial σ B)) [z.IsPrime] (xs : List (MvPolynomial σ B)) :
    let l := algebraMap _ (Localization.AtPrime z)
    let I := ((z.comap C).map C).map l
    RingTheory.Sequence.IsRegular (Localization.AtPrime z ⧸ I)
      (xs.map ((Ideal.Quotient.mk I).comp l)) →
      ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp C)).Flat := by
  obtain ⟨A, hA, ys, rfl⟩ := exists_coefficients xs
  intro l I h
  apply flat_polynomial_quotient
  apply noetherian_flat_local_criterion (B := A)
  exact regular_at_contraction A.val.toRingHom z ys h

end Masullo.ADIV.PrimeComparison.FibreCriterion
