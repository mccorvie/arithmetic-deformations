module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Continuity
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Envelope

/-! Testing finite-precision additive maps on products of vertices.
No torsion hypothesis on the relative PD envelope is needed. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline
open Affine.ClassicalCech (complete completeMap completeMap_val)
open scoped PiTensorProduct

theorem readLevel_mono {D : DividedPowerRing.{0}} {i j : ℕ} (h : i ≤ j) {x y : complete D}
    (e : readLevel D j x = readLevel D j y) : readLevel D i x = readLevel D i y :=
  ((pdSystem D.dividedPowers).compat x h).symm.trans ((congrArg
    (Ideal.Quotient.factor ((pdSystem D.dividedPowers).anti h)) e).trans
      ((pdSystem D.dividedPowers).compat y h))

theorem readLevel_map {D T : DividedPowerRing.{0}} (g : D ⟶ T) {i : ℕ}
    {x y : complete D} (e : readLevel D i x = readLevel D i y) :
    readLevel T i (completeMap g x) = readLevel T i (completeMap g y) := by
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (readLevel D i x)
  exact (completeMap_val g _ i z hz.symm).trans
    (completeMap_val g _ i z (hz.trans e).symm).symm

namespace Presentation
variable {K : Type} [CommRing K] (U : Presentation K)
local notation "Z₀" => botDPRing K
variable {n : ℕ}
local notation "T" => PiTensorProduct (botDPRing K) (fun _ : Fin (n+1) => Presentation.P U)
local notation "ε" => AffineCris.tensorAugmentation (Presentation.base U) (Presentation.π U) n
local notation "D" => CompatibleTarget.object (envelope U n)

private theorem multiple (z : D) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ a : T, (U.envelope n).map a = m • z :=
  ADIV.PrimeComparison.crystallineEnvelope_multiple
    (ambientEnvelope Z₀ (algebraMap Z₀ T) (RingHom.ker (ε).toRingHom)) z

private theorem tprod_vertex (v : Fin (n+1) → U.P) :
    (U.envelope n).map (PiTensorProduct.tprod Z₀ v) = ∏ i, U.vertex i (v i) := by
  let t : (Fin (n+1) → U.P) →* T := PiTensorProduct.tprodMonoidHom Z₀
  have h := congrArg ((U.envelope n).map.toMonoidHom.comp t) (Finset.univ_prod_mulSingle v)
  rw [map_prod] at h
  exact h.symm

private theorem scaled_vertex (r : Z₀) (v : Fin (n+1) → U.P) :
    ∃ w : Fin (n+1) → U.P,
      (U.envelope n).map (r • PiTensorProduct.tprod Z₀ v) = ∏ i, U.vertex i (w i) := by
  refine ⟨Function.update v 0 (r • v 0), ?_⟩
  rw [← tprod_vertex, MultilinearMap.map_update_smul, Function.update_eq_self, RingHom.id_apply]

/-- A product of vertex values determines any finite-precision additive
map out of the completed compatible PD envelope into a torsion-free group,
provided the values are specified for all such products. -/
theorem words_ext {M : Type} [AddCommGroup M]
    (ht : ∀ m : ℕ, m ≠ 0 → IsSMulRegular M m)
    (f g : complete D →+ M) (k : ℕ)
    (hf : ∀ x y, readLevel D k x = readLevel D k y → f x = f y)
    (hg : ∀ x y, readLevel D k x = readLevel D k y → g x = g y)
    (hw : ∀ w : Fin (n+1) → U.P,
      f (∏ i, (pdSystem (D).dividedPowers).of (U.vertex i (w i))) =
      g (∏ i, (pdSystem (D).dividedPowers).of (U.vertex i (w i)))) (x : complete D) :
    f x = g x := by
  let j : D →+* complete D := (pdSystem (D).dividedPowers).of
  have ha (a : T) : f (j ((U.envelope n).map a)) = g (j ((U.envelope n).map a)) := by
    induction a using PiTensorProduct.induction_on with
    | add a b e e' => rw [map_add, map_add, map_add, map_add, e, e']
    | smul_tprod r v =>
      obtain ⟨w, hw'⟩ := U.scaled_vertex r v
      rw [hw', map_prod]
      exact hw w
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (readLevel D k x)
  refine (hf x (j z) hz.symm).trans (Eq.trans ?_ (hg (j z) x hz))
  obtain ⟨m,hm,a,he⟩ := U.multiple z
  specialize ha a
  rw [he, map_nsmul, map_nsmul, map_nsmul] at ha
  exact ht m hm ha

end Presentation

end Masullo.ADII.Scholze.SpecialComparison
