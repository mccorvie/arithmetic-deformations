module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Principal
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Gluing
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Forms

/-! Scalar identifications at both first-order faces of a closed affine. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite ModuleCat
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth
universe u

variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
local notation "Sp" => specialFibreSituation B
local notation "R₀" => botDPRing (B.ring ⧸ B.prism.I)
local notation "c" => specialFibreChart B C
variable {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}

/-- Identification of two presentations of the same thickening. -/
structure Identification (ρ : S.R ≃+* Γ(B.scheme, C.U)) (T : Cris S) (Y : Cris (c).base) where
  ring : T.B ≃+* Y.B
  pd : T.B.dividedPowers.IsDPMorphism Y.B.dividedPowers ring.toRingHom
  base : ∀ z : R₀, ring (algebraMap R₀ T.B z) =
    algebraMap (c).A Y.B (openScalars (𝟙 _) (c).V.1 z)
  aug : ∀ x, Y.augmentation (ring x) = ρ (T.augmentation x)

section FirstOrder
local notation "A₀" => B.ring ⧸ B.prism.I
/-- Pulling base sections back along the structural map recovers the original scalars. -/
private theorem base_open (w : GlobalCris.Chart Sp) (z : A₀) :
    algebraMap w.A w.base.R (openScalars (𝟙 _) w.V.1 z) = openScalars B.toBase w.U.1 z := by
  have h := DividedPowerScheme.appLE_comp_specSectionHom B.scheme (botDPRing (A₀))
    (Sp).f w.V.1 w.U.1 w.over
  have hf : (Sp).f = B.toBase := by
    change B.toBase ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id, Category.comp_id]
  have h' : (algebraMap w.A w.base.R).comp (DividedPowerScheme.specSectionHom
      (botDPRing (A₀)) w.V.1) = openScalars B.toBase w.U.1 := by
    refine h.trans ?_
    rw [hf]
    rfl
  unfold openScalars
  rw [Scheme.Hom.id_appTop, Category.id_comp]
  exact RingHom.congr_fun h' z

private theorem dp_zero {D T : DividedPowerRing.{u}} (k : D →+* T)
    (h : D.ideal ≤ RingHom.ker k) : D.dividedPowers.IsDPMorphism T.dividedPowers k := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨(Ideal.map_eq_bot_iff_le_ker k |>.mpr h).le.trans bot_le, fun n hn x hx => ?_⟩
  rw [RingHom.mem_ker.mp (h (D.dividedPowers.dpow_mem hn hx)), RingHom.mem_ker.mp (h hx),
    T.dividedPowers.dpow_eval_zero hn]

attribute [local instance] chart_finiteType specialFibre_smooth
variable [Algebra.FiniteType (botDPRing (B.ring ⧸ B.prism.I)) S.R]

/-- Change of affine presentation on a closed thickening and its principal parts. -/
theorem identify (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (hT : Function.Bijective T.augmentation) :
    let Y := trivialThickening (c).base
    ∃ (q : Identification (C := C) ρ T Y)
      (q' : Identification (C := C) ρ T.firstOrder Y.firstOrder)
      (τ : T.Omega →ₛₗ[q.ring.toRingHom] Y.Omega),
      (∀ x, τ (T.d x) = Y.d (q.ring x)) ∧
      ∀ s x, q'.ring ((face T s).hom x) = (face Y s).hom (q.ring x) := by
  intro Y
  let q : T.B ≃+* (c).base.R := (RingEquiv.ofBijective T.augmentation.toRingHom hT).trans ρ
  have ht : T.B.ideal = ⊥ := T.ker_eq.symm.trans
    ((RingHom.injective_iff_ker_eq_bot T.augmentation.toRingHom).mp hT.1)
  have hp : T.B.dividedPowers.IsDPMorphism Y.B.dividedPowers q.toRingHom :=
    dp_zero (D := T.B) (T := Y.B) q.toRingHom (ht.le.trans bot_le)
  have hb (z : R₀) : q (algebraMap R₀ T.B z) =
      algebraMap (c).A Y.B (openScalars (𝟙 _) (c).V.1 z) :=
    (congrArg ρ (T.augmentation.commutes z)).trans
      ((RingHom.congr_fun hρ z).trans (base_open (c) z).symm)
  obtain ⟨p, hsurj, h⟩ := chart_scalars C
  have : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
  have : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv q.symm
  obtain ⟨l, hl⟩ := omega T (K := (c).A) (R := (c).base.R) p hsurj q (fun z =>
    (congrArg ρ (T.augmentation.commutes z)).trans
      ((RingHom.congr_fun hρ z).trans (h z).symm)) ht
  let idr : Y.B ≃+* (c).base.R := RingEquiv.refl _
  have : RingHomInvPair idr.toRingHom idr.symm.toRingHom := RingHomInvPair.of_ringEquiv idr
  have : RingHomInvPair idr.symm.toRingHom idr.toRingHom := RingHomInvPair.of_ringEquiv idr.symm
  obtain ⟨j, hj⟩ := omega Y (K := (c).A) (R := (c).base.R) (RingHom.id (c).A) Function.surjective_id idr (fun _ => rfl) rfl
  let q' : T.B ≃+* Y.B := q
  let j' : KaehlerDifferential (c).A (c).base.R →ₛₗ[idr.symm.toRingHom] Y.Omega :=
    j.symm.toLinearMap
  let τ : T.Omega →ₛₗ[q'.toRingHom] Y.Omega := {
    toFun := fun w => j' (l.toLinearMap w)
    map_add' := fun x y => by rw [map_add, map_add]
    map_smul' := fun r w => by rw [map_smulₛₗ, map_smulₛₗ]; rfl }
  have hd (x : T.B) : τ (T.d x) = Y.d (q x) :=
    j.symm_apply_eq.mpr ((hl x).trans (hj (q x)).symm)
  obtain ⟨g, hg, ha, hf⟩ := principal_equiv (X := T) (Y := Y) ρ q' hp (fun _ => rfl) τ
    (j.symm.bijective.comp l.bijective) hd
  refine ⟨⟨q, hp, hb, fun _ => rfl⟩, ⟨g, hg, ?_, ha⟩, τ, hd, hf⟩
  intro z
  exact (congrArg g ((face T .right).hom.commutes z).symm).trans ((hf _ _).trans
    ((congrArg (face Y .right).hom (hb z)).trans ((face Y .right).hom.commutes _)))

end FirstOrder
end Masullo.ADIV.FibreConnection
