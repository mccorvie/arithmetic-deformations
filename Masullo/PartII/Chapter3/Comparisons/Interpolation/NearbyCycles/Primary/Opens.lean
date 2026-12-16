module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.Common
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Common
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Empty
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.EtaleZero
import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded
import TauCeti.RingTheory.AdicCompletion.Principal
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! Complete II.3.8.4.1. The base comparison from vanishing of higher
mod-p étale cohomology on both generic opens. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Primary

open AlgebraicGeometry CategoryTheory Limits DerivedCategory PrimeComparison
open EtaleCoefficients TauCeti BaseOpen
attribute [local instance] HasDerivedCategory.standard
universe u

local notation:max "H" i:arg => homologyFunctor AddCommGrpCat i

private theorem concentrated (X : Scheme.{u}) (m : ℕ)
    (h : ∀ n : ℕ, 0 < n → IsZero ((H (n : ℤ)).obj (value X m))) :
    ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj (value X m)) := by
  intro i hi
  by_cases hi' : i < 0
  · let I := coefficientResolution X m
    let O := Scheme.Etale.mk (𝟙 X)
    let e : model I O ≅ value X m := modelIso I (identityTerminal X)
    have : (model I O).IsGE 0 := by
      change (Q.obj ((((sections X O).mapHomologicalComplex _).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat)).IsGE 0
      infer_instance
    exact (isZero_of_isGE (model I O) 0 i hi').of_iso ((H i).mapIso e.symm)
  · have eq : (i.toNat : ℤ) = i := by omega
    exact eq ▸ h i.toNat (by omega)

private theorem empty_away (R : Type u) [CommRing R] [Subsingleton R] (p : ℕ) :
    let W := AdicCompletion (Ideal.span {(p : R)}) R
    IsEmpty (Spec (CommRingCat.of (Localization.Away (p : W)))) := by
  intro W
  let A := Localization.Away (p : W)
  let f := (algebraMap W A).comp (algebraMap R W)
  have h := congrArg f (Subsingleton.elim 0 1)
  rw [map_zero, map_one] at h
  exact PrimeSpectrum.isEmpty_iff_subsingleton.mpr (subsingleton_of_zero_eq_one h)

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (orbit p e) E]
    {A : RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal))}
    (L : RelativeLaurent A e)

local notation "B" => T ⧸ P.ideal
local notation "η" => Spec (CommRingCat.of (Localization.Away (p.val : B)))
local notation "σ" => Spec (CommRingCat.of (E ⧸ Ideal.span {(p.val : E)}))

/-- For the base algebra, vanishing of higher mod-p cohomology on the two
opens gives a common target for every relative presentation. The comparison
in degree zero includes the case of p-torsion in the base. -/
public theorem common_of_vanishing (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T))
    (hη : ∀ n : ℕ, 0 < n → IsZero ((H (n : ℤ)).obj (value (η) p.val)))
    (hσ : ∀ n : ℕ, 0 < n → IsZero ((H (n : ℤ)).obj (value (σ) p.val))) :
    L.HasCommonTarget := by
  rcases subsingleton_or_nontrivial (B) with h | h
  · exact common_of_integral L (integral_of_empty P perf he L (empty_away (B) p.val))
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  let D : P.Orientation := ⟨e, he⟩
  have := boundedPrism_residue_complete P hb D
  have : Fact (¬IsUnit (p.val : B)) :=
    ⟨IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self _)⟩
  have : IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p.val T)^[n] D.gen))) E :=
    inferInstanceAs (IsLocalization (orbit p e) E)
  let i := integralReductionIso (η) p.val
  let j := singleReductionIso P E he hb perf
  let z : (H 0).obj (value (σ) p.val) ≅ (H 0).obj (value (η) p.val) :=
    PrismTilt.genericEtaleZero P D E hb perf p.val
  rw [common_iff_single P E L he hb]
  apply common_of_concentrated p.property
  · exact fun n hn => (concentrated (η) p.val hη n hn).of_iso ((H n).mapIso i)
  · exact fun n hn => (concentrated (σ) p.val hσ n hn).of_iso ((H n).mapIso j)
  · exact (H 0).mapIso i ≪≫ z.symm ≪≫ (H 0).mapIso j.symm

end Masullo.ADIV.Interpolation.NearbyCycles.Primary
