module

public import Masullo.PartII.Chapter3.Crystals.Examples.Jets
public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals

/-! Complete, Part II, Chapter 3.

ADIV Example 4.1.3. Square-zero lists and the vertex reduction. -/

noncomputable section
namespace Masullo.ADIV.Torus
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth

open AffineCharts DiagonalChart
open scoped Pointwise
variable {B : CrystalSpace.{0}} {C : DiagonalChart B.toBase}
  {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}
local notation "R₀" => botDPRing (B.ring ⧸ B.prism.I)

/-- Base map on an ordinary thickening of the chart. -/
@[expose] public def baseMap (T : Cris S) : B.ring →+* T.B :=
  (algebraMap R₀ T.B).comp (Ideal.Quotient.mk B.prism.I)

private theorem test_exists (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (a : SimplexCategory) (v : Fin (a.len+1) → C.V → T.B)
    (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val) :
    ∃ k : (C.pdEnvelope a.len).object ⟶ T.B,
      k.toRingHom.comp (C.pdEnvelope a.len).structureMap.toRingHom = algebraMap R₀ T.B ∧
      k.toRingHom.comp (C.pdEnvelope a.len).algebraMap.toRingHom =
        MvPolynomial.eval₂Hom (algebraMap R₀ T.B) (fun i => v i.1 i.2) ∧
      (ρ.toRingHom.comp T.augmentation.toRingHom).comp
        (k.toRingHom.comp (C.pdEnvelope a.len).algebraMap.toRingHom) =
          MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun i => i.2.val) := by
  let D := C.pdEnvelope a.len
  let base : (B.ring ⧸ B.prism.I) →+* T.B := algebraMap R₀ T.B
  let b : MvPolynomial (Fin (a.len+1) × C.V) (B.ring ⧸ B.prism.I) →+* T.B :=
    MvPolynomial.eval₂Hom base (fun i => v i.1 i.2)
  let ε := MvPolynomial.eval₂Hom (openScalars B.toBase C.U)
    (fun i : Fin (a.len+1) × C.V => i.2.val)
  have he : (ρ.toRingHom.comp T.augmentation.toRingHom).comp b = ε := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact (congrArg ρ (T.augmentation.commutes z)).trans (RingHom.congr_fun hρ z)
    · intro i
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact hv _ _
  have hK : (RingHom.ker ε).map b ≤ T.B.ideal := by
    rw [Ideal.map_le_iff_le_comap, ← T.ker_eq]
    intro x hx
    exact RingHom.mem_ker.mpr (ρ.injective (((RingHom.congr_fun he x).trans
      (RingHom.mem_ker.mp hx)).trans (map_zero ρ).symm))
  obtain ⟨k, hk, hd⟩ := envelope_exists D T.B b hK (isDPMorphism_bot _ _)
  refine ⟨DividedPowers.DPMorphism.mk' hd, ?_, hk, ?_⟩
  · change k.comp D.structureMap.toRingHom = _
    rw [← D.algebraMap_comp, ← RingHom.comp_assoc, hk]
    exact RingHom.ext (fun z => MvPolynomial.eval₂Hom_C _ _ z)
  · change (ρ.toRingHom.comp T.augmentation.toRingHom).comp (k.comp D.algebraMap.toRingHom) = ε
    rw [hk]
    exact he

/-- A list of lifts to a square-zero PD thickening gives a fibre test
at the chosen precision with exactly those values on polynomial sections. -/
public theorem list_test (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (hT : T.B.dividedPowers.pdFiltration 2 = ⊥)
    (a : SimplexCategory) (v : Fin (a.len+1) → C.V → T.B)
    (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val) :
    ∃ (k : (C.pdEnvelope a.len).object ⟶ T.B)
      (h : IsFibreTest (B := B) (C := C) ρ ⟨a,2,4,T,k⟩),
      Values (C := C) (a := a) (FibreTest.scalar ⟨⟨a,2,4,T,k⟩,h⟩) (baseMap (B := B) T) v := by
  obtain ⟨k, hb, hk, he⟩ := test_exists hρ T a v hv
  have good : IsFibreTest (B := B) (C := C) ρ ⟨a,2,4,T,k⟩ := by
    refine isFibreTest_iff.mpr ⟨hb, he, sup_le ?_ ?_⟩
    · obtain ⟨e, he⟩ := C.discrete_fibre a.len B.normalization
      intro x hx
      have hx' := Ideal.map_mono (Ideal.pow_le_self (show (2 : ℕ+).val ≠ 0 from by decide)) hx
      show k.toRingHom (C.reduction a.len B.normalization x) = 0
      rw [← he, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx', map_zero, map_zero]
    · intro x hx
      let q := C.reduction a.len B.normalization
      have hl := C.reduction_upper a.len B.normalization 4 (Ideal.mem_map_of_mem q hx)
      have hh := pd_le k.isDPMorphism 4 hl
      have hz : (pdSystem T.B.dividedPowers).level 2 = ⊥ := by
        change ((2 : ℕ).factorial : T.B) • T.B.dividedPowers.pdFiltration 2 = ⊥
        rw [hT]
        exact Submodule.smul_bot' _
      exact Ideal.mem_bot.mp (hz ▸ (pdSystem T.B.dividedPowers).anti (by decide : 2 ≤ 4) hh)
  refine ⟨k, good, ?_⟩
  let u : FibreTest B C S ρ := ⟨⟨a,2,4,T,k⟩,good⟩
  apply RingHom.ext
  intro p
  refine (u.scalar_apply (C.polynomialMap a.len B.normalization p)).trans ?_
  have hl : u.tuple.lift = k :=
    LiftedChart.lift_mk (B := B) (C := C) (S := S) (m := 2) (r := 4) k
  refine (congrArg (fun z : (C.pdEnvelope a.len).object ⟶ T.B =>
    z.toRingHom (C.reduction a.len B.normalization (C.polynomialMap a.len B.normalization p))) hl).trans ?_
  refine (congrArg k.toRingHom (RingHom.congr_fun
    (C.reduction_exists a.len B.normalization).exists.choose_spec p)).trans ?_
  exact (RingHom.congr_fun hk (MvPolynomial.map (Ideal.Quotient.mk B.prism.I) p)).trans
    (MvPolynomial.eval₂Hom_map_hom _ _ _ _)

public theorem residue_values
    (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    {T : Cris S} {a : SimplexCategory} {v : Fin (a.len+1) → C.V → T.B}
    (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val)
    {α : R C a →+* T.B} (hα : Values α (baseMap (B := B) T) v) :
    (ρ.toRingHom.comp T.augmentation.toRingHom).comp (α.comp (poly C a)) = C.evaluation a.len := by
  unfold Values at hα
  rw [hα]
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [DiagonalChart.evaluation, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    exact (congrArg ρ (T.augmentation.commutes _)).trans (RingHom.congr_fun hρ _)
  · intro i
    simp only [DiagonalChart.evaluation, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
    exact hv _ _


/-- The vertex of a lift reduces along a surjection with nil kernel. -/
public theorem vertex_nil (hc : B.prism.IsICrystalline)
    (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    {T : Cris S} (hi : Function.Injective T.augmentation)
    {v : Fin 1 → C.V → T.B} (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val)
    {α : R C (.mk 0) →+* T.B} (hα : Values α (baseMap (B := B) T) v) :
    Function.Surjective α ∧ ∀ x ∈ RingHom.ker α, IsNilpotent x := by
  let e := ρ.toRingHom.comp T.augmentation.toRingHom
  have hj : Function.Injective e := ρ.injective.comp hi
  let ε := (e.comp α).comp (coeff C (.mk 0)).symm.toRingHom
  have he : (ε.comp (Ideal.Quotient.mk (C.precisionIdeal 0 B.normalization 2 4))).comp
      (C.polynomialMap 0 B.normalization) = C.evaluation 0 :=
    residue_values hρ hv hα
  have hs : Function.Surjective ε := by
    intro y
    obtain ⟨z, hz⟩ := C.generates y
    obtain ⟨w, rfl⟩ := MvPolynomial.map_surjective (σ := C.V) (Ideal.Quotient.mk B.prism.I)
      Ideal.Quotient.mk_surjective z
    let p := MvPolynomial.rename (fun v : C.V => ((0 : Fin 1), v)) w
    refine ⟨_, (RingHom.congr_fun he p).trans ?_⟩
    rw [DiagonalChart.evaluation, show p = _ from (rfl : p = MvPolynomial.rename
      (fun v : C.V => ((0 : Fin 1), v)) w), MvPolynomial.eval₂Hom_rename]
    exact (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk B.prism.I)
      (Subtype.val : C.V → Γ(B.scheme, C.U)) (openScalars B.toBase C.U) w).symm.trans hz
  constructor
  · intro y
    obtain ⟨z,hz⟩ := hs (e y)
    exact ⟨(coeff C (.mk 0)).symm z, hj hz⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := (coeff C (.mk 0)).symm.surjective x
    have heq : augmentation B.normalization C 0 2 4 = ε :=
      (augmentation_exists B.normalization C 0 2 4).unique
        (augmentation_exists B.normalization C 0 2 4).exists.choose_spec ⟨hs,he⟩
    have hz : z ∈ RingHom.ker (augmentation B.normalization C 0 2 4) := by
      rw [heq]
      exact RingHom.mem_ker.mpr ((congrArg e (RingHom.mem_ker.mp hx)).trans (map_zero _))
    exact (augmentation_nil B.normalization C 0 hc 2 4 z hz).map (coeff C (.mk 0)).symm

end Masullo.ADIV.Torus
