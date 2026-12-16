module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Continuity

/-! Evaluate a GB presentation in a nilpotent family of displacements.
The common reduction is the augmentation of the presentation. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Presentation

open CategoryTheory Crystalline TauCeti
open Affine.ClassicalCech (complete)
open scoped PiTensorProduct

variable {K : Type} [CommRing K] (U : Presentation K)
local notation "Z₀" => botDPRing K
variable {n : ℕ}
local notation "ε" => AffineCris.tensorAugmentation (Presentation.base U) (Presentation.π U) n
local notation "D" => CompatibleTarget.object (envelope U n)

variable {T : Type} [CommRing T] [Algebra (botDPRing K) T]

private theorem lift_vertices (I : Ideal T) (γ : DividedPowers I)
    (b : U.base.R →ₐ[Z₀] T) (v : Fin (n+1) → U.base.R →ₐ[Z₀] T)
    (hv : ∀ i x, v i x - b x ∈ I) :
    ∃ g : D ⟶ DividedPowerRing.of T I γ, ∀ i x, g (U.vertex i x) = v i (U.π x) := by
  obtain ⟨t, ht⟩ := U.tensorLift (fun i => (v i).comp U.π)
  let q := Ideal.Quotient.mkₐ Z₀ I
  have he : q.comp t = (q.comp b).comp ε := by
    apply PiTensorProduct.algHom_ext
    intro i
    rw [AlgHom.comp_assoc, ht, AlgHom.comp_assoc,
      show (ε).comp (PiTensorProduct.singleAlgHom i) = U.π from
        (AffineCris.exists_tensorAugmentation U.base U.π n).exists.choose_spec i]
    exact AlgHom.ext fun x => Ideal.Quotient.eq.mpr (hv i (U.π x))
  have hk : (RingHom.ker (ε).toRingHom).map t.toRingHom ≤ I := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    change t x ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (AlgHom.congr_fun he x).trans
      ((congrArg (q.comp b) (RingHom.mem_ker.mp hx)).trans (map_zero _))
  obtain ⟨g,hg,-⟩ := U.envelopeLift (DividedPowerRing.of T I γ) t.toRingHom hk
  exact ⟨g, fun i x => (RingHom.congr_fun hg (PiTensorProduct.singleAlgHom i x)).trans
    (AlgHom.congr_fun (ht i) x)⟩

/-- A family of vertices with a common residue in an augmented nilpotent
algebra defines a finite-precision map from the factorial PD completion. -/
theorem jetLift {m : ℕ} (p : T →+* U.base.R)
    (ht : ∀ k : ℕ, IsSMulRegular T (k.factorial : T))
    (hl : ∀ k : ℕ, IsSMulRegular U.base.R (k.factorial : U.base.R))
    (hp : RingHom.ker p ^ m = ⊥) (b : U.base.R →ₐ[Z₀] T)
    (v : Fin (n+1) → U.base.R →ₐ[Z₀] T)
    (hb : ∀ x, p (b x) = x) (hv : ∀ i x, p (v i x) = x)
    (hi : ∀ i x, v i x - b x ∈ factorialDvdPowIdeal T) :
    ∃ g : complete D →+* T,
      (∀ i x, g ((pdSystem (D).dividedPowers).of (U.vertex i x)) = v i (U.π x)) ∧
      ∀ z z', readLevel D m z = readLevel D m z' → g z = g z' := by
  let I := RingHom.ker p ⊓ factorialDvdPowIdeal T
  have hn : I ^ m = ⊥ :=
    bot_unique ((Ideal.pow_right_mono inf_le_left m).trans hp.le)
  obtain ⟨g,hg⟩ := U.lift_vertices I (jetPowers p ht hl) b v
    (fun i x => ⟨RingHom.mem_ker.mpr (by rw [map_sub, hv, hb, sub_self]), hi i x⟩)
  obtain ⟨f,hf,hc⟩ := complete_lift g ht hn
  exact ⟨f, fun i x => (hf _).trans (hg i x), hc⟩

end Masullo.ADII.Scholze.SpecialComparison.Presentation
