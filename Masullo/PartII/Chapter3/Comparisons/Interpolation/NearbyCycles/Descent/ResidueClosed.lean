module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueSequence
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointLift
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Absolute.Approximation
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.TiltOpen
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Absolute.Residue
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Complete II.3.8.4.1. Solvability of Artin–Schreier on the tilted
open of a perfect marked test with absolutely integrally closed residue. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

open CategoryTheory TauCeti Coherent Reflection PrimeComparison
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

private theorem solve (P : Prism p.val T) (D : P.Orientation) (E : Type u) [CommRing E]
    [Algebra T E] [IsLocalization (BaseOpen.orbit p D.gen) E]
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (h : _root_.IsAbsolutelyIntegrallyClosed (T ⧸ P.ideal)) :
    Function.Surjective (fun y : ModP E p.val ↦ y - y ^ p.val) := by
  let π := Ideal.Quotient.mk (Ideal.span {(p.val : T)})
  have hz : (p.val : ModP T p.val) = 0 := killed p.val (CommRingCat.of T)
  have hc := PrismTilt.reduction_complete P D hp
  rw [D.ideal_eq, Ideal.map_span, Set.image_singleton] at hc
  have hct : Completed.Contracts p.val (π D.gen) :=
    Completed.contracts_of_complete p.property hz .of_isAdicComplete
  let := (Ideal.quotientMap (Ideal.span {(p.val : E)}) (algebraMap T E)
    (Ideal.span_natCast_le_comap (n := p.val))).toAlgebra
  have : IsLocalization.Away (π D.gen) (ModP E p.val) := by
    change IsLocalization (Submonoid.powers (π D.gen)) (ModP E p.val)
    rw [← PrismTilt.orbit_mod]
    apply IsLocalization.of_surjective (BaseOpen.orbit p D.gen) E π Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective rfl
    simp only [π, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast, le_refl]
  have hR := isAbsolutelyIntegrallyClosed_quotient _ (Ideal.span {(p.val : T ⧸ P.ideal)}) h
  exact Absolute.surjective p.property hz (PrismTilt.perfect hp) (π D.gen)
    (S := ModP E p.val) hct (Absolute.root_mod P D hR.exists_root)

/-- Laurent ring of the test, before taking the closed fibre. -/
@[expose] public def laurentRing (e : T) (X : 𝒫) : CommRingCat.{u} :=
  (coefficients p R e).obj X.obj

/-- Exactness on the actual orbit localization, including the
surjectivity part of the Artin–Schreier sequence. -/
public theorem exact_of_closed (he : H = Ideal.span {e}) (X : 𝒫)
    (h : _root_.IsAbsolutelyIntegrallyClosed ((Generic.perfectResidue p R).obj X)) :
    (residueSequence p (laurentRing e X)).ShortExact := by
  let := X.obj.point.delta
  have := Choices.orbit_localizes X.obj.point e
  apply (residue_shortExact_iff _ _).mpr
  apply solve X.obj.point.prism ⟨_, equation X.obj he⟩
    (Localization (Completed.orbit p e X.obj.ring)) (DeltaRing.isPerfect_iff.mp X.property)
  rw [X.obj.point.ideal_eq]
  exact h


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
