module

public import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets.Residue
import Mathlib.Algebra.MvPolynomial.Monad
import StacksFrontier.RingTheory.Flat.QuotientMap
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! Reflection of regularity from a polynomial fibre to any chosen coefficient subring. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.FibreCriterion

open MvPolynomial RingTheory

universe u v

private theorem quotientLocal {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (f : A →+* B) [IsLocalHom f] (I : Ideal A) (J : Ideal B)
    (h : I ≤ J.comap f) [Nontrivial (B ⧸ J)] :
    IsLocalHom (Ideal.quotientMap J f h) := by
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  constructor
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (isUnit_of_map_unit f x (isUnit_of_map_unit (Ideal.Quotient.mk J) _ hx)).map _

variable {σ : Type v} {A B : Type u} [CommRing A] [CommRing B]
    (k : A →+* B) (z : Ideal (MvPolynomial σ B)) [z.IsPrime]

local notation "u₀" => MvPolynomial.map (σ := σ) k
local notation "y" => z.comap u₀
local notation "l" => algebraMap (MvPolynomial σ A) (Localization.AtPrime y)
local notation "m" => algebraMap (MvPolynomial σ B) (Localization.AtPrime z)
local notation "I" => Ideal.map (C (σ := σ)) (Ideal.comap C y)
local notation "J" => Ideal.map (C (σ := σ)) (z.comap C)

/-- Regularity on the polynomial fibre over B descends to the polynomials
over A, at the contracted prime. -/
public theorem regular_at_contraction (xs : List (MvPolynomial σ A))
    (h : Sequence.IsRegular (Localization.AtPrime z ⧸ (J).map m)
      ((xs.map u₀).map ((Ideal.Quotient.mk ((J).map m)).comp m))) :
    Sequence.IsRegular (Localization.AtPrime y ⧸ (I).map l)
      (xs.map ((Ideal.Quotient.mk ((I).map l)).comp l)) := by
  let f := Localization.localRingHom y z u₀ rfl
  have hf (x) : f (l x) = m (u₀ x) := Localization.localRingHom_to_map _ _ _ _ _
  have ha : (y).comap C = (z.comap C).comap k := by
    rw [Ideal.comap_comap, Ideal.comap_comap, map_comp_C]
  have hj : (I).map l ≤ ((J).map m).comap f := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, show f.comp l = (m).comp u₀ by
        exact RingHom.ext hf, ← Ideal.map_map]
    apply Ideal.map_mono
    rw [Ideal.map_map, map_comp_C, ← Ideal.map_map, ha]
    exact Ideal.map_mono Ideal.map_comap_le
  let v := Ideal.quotientMap _ f hj
  have hn := h.nontrivial
  have : Nontrivial (Localization.AtPrime y ⧸ (I).map l) := v.domain_nontrivial
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk ((I).map l)) Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk ((J).map m)) Ideal.Quotient.mk_surjective
  have : IsLocalHom f := Localization.isLocalHom_localRingHom _ _ _ _
  have : IsLocalHom v := quotientLocal f _ _ hj
  have hv : v.Flat := by
    let D := Algebra.algebraMapSubmonoid (MvPolynomial σ A ⧸ I) (y).primeCompl
    apply flat_of_loc D v
    let g := Ideal.quotientMap ((J).map m) m Ideal.le_comap_map
    have hg : g.Flat := RingHom.flat_quotientMap m (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat _ z.primeCompl)) _
    let q := (Ideal.Quotient.mk ((J).map m)).comp m
    apply flat_residue k z rfl ha q _ g hg (fun _ => rfl)
    · intro x
      exact congrArg (Ideal.Quotient.mk _) (hf x)
    · intro x hx
      exact (IsLocalization.map_units (Localization.AtPrime z) (⟨x,hx⟩ : z.primeCompl)).map (Ideal.Quotient.mk ((J).map m))
  apply regular_of_flat v hv
  rw [List.map_map] at h ⊢
  have eq : v.comp ((Ideal.Quotient.mk ((I).map l)).comp l) =
      ((Ideal.Quotient.mk ((J).map m)).comp m).comp u₀ :=
    RingHom.ext fun x => congrArg (Ideal.Quotient.mk _) (hf x)
  have ht : (⇑v ∘ ⇑((Ideal.Quotient.mk ((I).map l)).comp l)) =
      (⇑((Ideal.Quotient.mk ((J).map m)).comp m) ∘ ⇑u₀) := funext fun x => DFunLike.congr_fun eq x
  rwa [ht]

end Masullo.ADIV.PrimeComparison.FibreCriterion
