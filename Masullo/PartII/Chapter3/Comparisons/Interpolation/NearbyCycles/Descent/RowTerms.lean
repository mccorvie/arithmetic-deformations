module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowUnit
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectFixed
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.QuasiIso

/-! Complete II.3.8.4.1. Apply the comparison row to the universal
maps of marked prisms and then to every term of the Čech diagram. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing CategoryTheory PrimeComparison ArtinSchreier Coherent Choices
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

local notation:max "π" A:arg => Ideal.Quotient.mk (Ideal.span {(p.val : A)})
local notation:max "Q" A:arg => (A ⧸ Ideal.span {(p.val : A)})

private theorem canonical_localizes {S : Type u} [CommRing S] (s : Submonoid S) :
    letI := (algebraMap S (Localization s)).toAlgebra
    IsLocalization s (Localization s) := by
  rw [toAlgebra_algebraMap]
  infer_instance

/-- The reduction of any universal map of tests is exact on the
Artin–Schreier rows of the canonical localizations. -/
public theorem test_row (he : H = Ideal.span {e})
    {X Y : Test p R} (f : X ⟶ Y)
    (hy : Perfect Y) (hu : UniversalRing e f) :
    Perfection.Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val)
      (((modPrime p).map ((coefficients p R e).map f)).hom) := by
  let := X.point.delta
  let := Y.point.delta
  let d := algebraMap T X.ring e
  let v := f.val.hom.toRingHom
  have hv : v d = algebraMap T Y.ring e := f.val.hom.commutes e
  let α := (canonical X.point e).loc
  let β := (canonical Y.point e).loc
  let : Algebra (Q X.ring) (Q ((coefficients p R e).obj X)) := (reduce p.val α).toAlgebra
  let : Algebra (Q Y.ring) (Q ((coefficients p R e).obj Y)) := (reduce p.val β).toAlgebra
  have : IsLocalization.Away (π X.ring d) (Q ((coefficients p R e).obj X)) :=
    Completed.reduced_localizes p e X.ring ((coefficients p R e).obj X) α
      (canonical_localizes (Completed.orbit p e X.ring))
  have : IsLocalization.Away (π Y.ring (v d)) (Q ((coefficients p R e).obj Y)) := by
    rw [hv]
    exact Completed.reduced_localizes p e Y.ring ((coefficients p R e).obj Y) β
      (canonical_localizes (Completed.orbit p e Y.ring))
  refine unit_row p (d := d) (v := v) (U := Q ((coefficients p R e).obj X)) (V := Q ((coefficients p R e).obj Y)) hy
    ⟨f.property.1⟩ hu ?_ (Completed.reduction_complete p e X.ring X.point.prism (equation X he))
    ?_ (reduce p.val ((coefficients p R e).map f).hom) ?_
  · rw [hv]
    exact test_complete Y he
  · rw [hv]
    exact Completed.reduction_complete p e Y.ring Y.point.prism (equation Y he)
  · intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (π ((coefficients p R e).obj Y)) (changeRing_loc X.point Y.point e f.val x)

variable {D : RelativeCech p R}

/-- The integral map of Laurent diagrams becomes a quasi-isomorphism
on alternating Artin–Schreier fibres. No smoothness is needed here. -/
public theorem quasiIso_comparison (he : H = Ideal.span {e}) (E : RelativeLaurent D e) :
    QuasiIso ((alternatingFibre p).map (comparison he E)) := by
  have h : QuasiIso ((alternatingFibre p).map
      (Functor.whiskerRight (unit he D) (coefficients p R e))) := by
    apply Perfection.quasiIso_alternatingFibre
    intro a
    exact test_row he _ (perfect_obj he D a) (unit_property he D a)
  erw [Reflection.comparison, Functor.map_comp]
  exact quasiIso_comp ((alternatingFibre p).map (Global.orbitIso E).hom)
    ((alternatingFibre p).map (Functor.whiskerRight (unit he D) (coefficients p R e)))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
