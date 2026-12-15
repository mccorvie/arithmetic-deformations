module

public import Masullo.GeneralBases.Sec6a
public import StacksFrontier.AlgebraicGeometry.Crystalline.SpecDividedPowerScheme

/-! The GB crystalline site of a scheme over the residue of an affine PD base. -/

public section
noncomputable section
namespace Masullo.ADIV

open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry
universe u

section ResiduePDHelpers

private theorem residuePD_extendsOfKilled {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A}
    (δ : DividedPowers I) (f : A →+* B) (h : I ≤ RingHom.ker f) : δ.Extends f := by
  have he := (Ideal.map_eq_bot_iff_le_ker f).mpr h
  let ε : DividedPowers (I.map f) := he.symm ▸ dividedPowersBot B
  refine ⟨ε, ?_⟩
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨le_rfl, fun n hn x hx ↦ ?_⟩
  rw [RingHom.mem_ker.mp (h hx), ε.dpow_eval_zero hn,
    RingHom.mem_ker.mp (h (δ.dpow_mem hn hx))]

end ResiduePDHelpers

variable {Z : Scheme.{u}} {B : DividedPowerRing.{u}} {R : CommRingCat.{u}}
variable (p : Z ⟶ Spec R) (q : B →+* R)

/-- Paper: Complete Equation (II.3.5.2.7), p. 189. On every pair of affine opens the prescribed
powers on the base extend to the closed scheme, since the base ideal maps to zero. -/
theorem residuePD_extends (hq : B.ideal ≤ RingHom.ker q)
    (V : (DividedPowerScheme.specDividedPowerScheme B).scheme.affineOpens) (W : Z.affineOpens)
    (h : W.1 ≤ (p ≫ Spec.map (CommRingCat.ofHom q)) ⁻¹ᵁ V.1) :
    ((DividedPowerScheme.specDividedPowerScheme B).dividedPowers.dividedPowers (op V.1)).Extends
      ((p ≫ Spec.map (CommRingCat.ofHom q)).appLE V.1 W.1 h).hom := by
  apply residuePD_extendsOfKilled
  change Crystalline.sectionIdeal (Spec (CommRingCat.of B)).sheaf
    (DividedPowerScheme.specDividedPowerIdeal B) (op V.1) ≤ _
  rw [← DividedPowerScheme.specDividedPowerIdeal_affine B V]
  refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
  have hc := congrArg (fun g : ↑B →+* Γ(Z, W.1) => g x)
    (DividedPowerScheme.appLE_comp_specSectionHom Z B (p ≫ Spec.map (CommRingCat.ofHom q))
      V.1 W.1 h)
  have hk : (CommRingCat.ofHom q ≫ (Scheme.ΓSpecIso R).inv) = _ :=
    Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q)
  have hq0 : (CommRingCat.ofHom q).hom x = 0 := RingHom.mem_ker.mp (hq hx)
  have h0 : ((p ≫ Spec.map (CommRingCat.ofHom q)).appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) x = 0 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply,
      ← CommRingCat.comp_apply (Scheme.ΓSpecIso (CommRingCat.of B)).inv, ← hk,
      CommRingCat.comp_apply, hq0, map_zero, map_zero]
  exact hc.trans (by rw [RingHom.comp_apply, h0, map_zero])

/-- Paper: Complete Equation (II.3.5.2.7), p. 189. The GB situation over Spec of the given
divided-power ring, with its quasi-coherent ideal and the powers induced on each open. -/
@[expose] def residuePDSituation (hq : B.ideal ≤ RingHom.ker q) : GlobalCris.Situation.{u} where
  S := DividedPowerScheme.specDividedPowerScheme B
  X := Z
  f := p ≫ Spec.map (CommRingCat.ofHom q)
  extends_pd := residuePD_extends p q hq

end Masullo.ADIV
