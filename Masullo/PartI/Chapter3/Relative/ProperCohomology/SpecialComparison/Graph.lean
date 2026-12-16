module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Tensor
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.DerivationLimit
import StacksFrontier.AlgebraicGeometry.Crystalline.ModuleDifferentials.FirstOrderExtension

/-! Extension of relative vertex derivations to the actual GB envelope.
The square-zero calculation adapts the first-order argument of ADII
Sec7f_PDUniversal to the compatible envelope over the common block. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Presentation

open CategoryTheory Crystalline
open scoped PiTensorProduct
universe u
section FirstOrder
variable {B : DividedPowerRing.{u}} {M : Type u} [AddCommGroup M] [Module B M]
  [Module Bᵐᵒᵖ M] [IsCentralScalar B M]

private theorem extension_dpow (k : ℕ) (z : TrivSqZeroExt B M)
    (hz : z ∈ firstOrderExtensionIdeal B M) :
    (firstOrderExtension_dividedPowers B M).choose.dpow (k + 1) z =
      (B.dividedPowers.dpow (k + 1) z.fst, B.dividedPowers.dpow k z.fst • z.snd) := by
  cases k with
  | zero =>
    have hz' : z.fst ∈ B.ideal := hz
    rw [(firstOrderExtension_dividedPowers B M).choose.dpow_one hz,
      B.dividedPowers.dpow_one hz', B.dividedPowers.dpow_zero hz', one_smul]
    exact TrivSqZeroExt.ext rfl rfl
  | succ k =>
    obtain ⟨h₁, h₂⟩ :=
      (firstOrderExtension_dividedPowers B M).choose_spec.1 (k + 2) z (by omega) hz
    exact TrivSqZeroExt.ext h₁ h₂

private theorem projection_pd :
    (firstOrderExtension_dividedPowers B M).choose.IsDPMorphism B.dividedPowers
      (TrivSqZeroExt.fstHom B B M).toRingHom := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr le_rfl, fun n hn z hz ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (congrArg TrivSqZeroExt.fst (extension_dpow (B := B) k z hz)).symm

/-- The second coordinate of a PD section satisfies the PD chain rule, and
conversely the chain rule makes the graph a PD map. -/
private theorem graph_pd_iff (g : B →+* TrivSqZeroExt B M) (hg : ∀ x, (g x).fst = x) :
    B.dividedPowers.IsDPMorphism (firstOrderExtension_dividedPowers B M).choose g ↔
      ∀ (k : ℕ) (x : B), x ∈ B.ideal →
        (g (B.dividedPowers.dpow (k + 1) x)).snd = B.dividedPowers.dpow k x • (g x).snd := by
  rw [DividedPowers.isDPMorphism_iff]
  have hmem (x : B) (hx : x ∈ B.ideal) : g x ∈ firstOrderExtensionIdeal B M := by
    change (g x).fst ∈ B.ideal
    rwa [hg]
  refine ⟨fun h k x hx ↦ ?_, fun h ↦
    ⟨Ideal.map_le_iff_le_comap.mpr hmem, fun n hn x hx ↦ ?_⟩⟩
  · have he := h.2 (k + 1) (Nat.succ_ne_zero k) x hx
    rw [extension_dpow k _ (hmem x hx), hg] at he
    exact (congrArg TrivSqZeroExt.snd he).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [extension_dpow k _ (hmem x hx), hg]
    exact TrivSqZeroExt.ext (hg _).symm (h k x hx).symm


end FirstOrder

variable {K : Type} [CommRing K] (U : Presentation K) {n : ℕ}
local notation "Z₀" => botDPRing K
local notation "T" => PiTensorProduct (botDPRing K) (fun _ : Fin (n+1) => Presentation.P U)
local notation "ε" => AffineCris.tensorAugmentation (Presentation.base U) (Presentation.π U) n
local notation "B" => CompatibleTarget.object (envelope U n)
variable {M : Type} [AddCommGroup M] [Module (U.envelope n).object M]

private theorem lift_graph [Module (U.envelope n).objectᵐᵒᵖ M]
    [IsCentralScalar (U.envelope n).object M]
    (d : Fin (n+1) → U.P →+ M)
    (hb : ∀ i a, d i (algebraMap Z₀ U.P a) = 0)
    (hl : ∀ i x y, d i (x*y) = U.vertex i x • d i y + U.vertex i y • d i x) :
    ∃ g : B →+* TrivSqZeroExt B M,
      (B).dividedPowers.IsDPMorphism (firstOrderExtension_dividedPowers B M).choose g ∧
      (∀ x, (g x).fst = x) ∧ ∀ i x, (g (U.vertex i x)).snd = d i x := by
  let := ((TrivSqZeroExt.inlHom B M).comp
    ((U.envelope n).map.comp (algebraMap Z₀ T))).toAlgebra
  let a (i : Fin (n+1)) : U.P →ₐ[Z₀] TrivSqZeroExt B M :=
    { toFun x := (U.vertex i x, d i x)
      map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
      map_one' := TrivSqZeroExt.ext (map_one _) (by
        change d i 1 = 0
        simpa only [map_one] using hb i 1)
      map_add' x y := TrivSqZeroExt.ext (map_add _ x y) (map_add _ x y)
      map_mul' x y := TrivSqZeroExt.ext (map_mul _ x y) (by
        change d i (x*y) = U.vertex i x • d i y + MulOpposite.op (U.vertex i y) • d i x
        rw [op_smul_eq_smul, hl])
      commutes' x := TrivSqZeroExt.ext (U.vertex_base i x) (hb i x) }
  obtain ⟨t,ht⟩ := U.tensorLift a
  let f := (TrivSqZeroExt.fstHom B B M).toRingHom
  have hf : f.comp t.toRingHom = (U.envelope n).map := by
    let := ((U.envelope n).map.comp (algebraMap Z₀ T)).toAlgebra
    let g : TrivSqZeroExt B M →ₐ[Z₀] B := { f with commutes' := fun _ => rfl }
    let b : T →ₐ[Z₀] B := { (U.envelope n).map with commutes' := fun _ => rfl }
    have he : g.comp t = b := by
      apply PiTensorProduct.algHom_ext
      intro i
      rw [AlgHom.comp_assoc, ht]
      rfl
    exact congrArg AlgHom.toRingHom he
  let L := DividedPowerRing.of (TrivSqZeroExt B M) _ (firstOrderExtension_dividedPowers B M).choose
  have hk : (RingHom.ker (ε).toRingHom).map t.toRingHom ≤ L.ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    change (f.comp t.toRingHom) x ∈ (B).ideal
    rw [hf]
    exact (U.envelope n).carries (Ideal.mem_map_of_mem _ hx)
  obtain ⟨g,hg,-⟩ := U.envelopeLift L t.toRingHom hk
  have hv (i : Fin (n+1)) (x : U.P) : g (U.vertex i x) = a i x :=
    (RingHom.congr_fun hg (PiTensorProduct.singleAlgHom i x)).trans (AlgHom.congr_fun (ht i) x)
  let p : L ⟶ B := DividedPowers.DPMorphism.mk' projection_pd
  have he : g ≫ p = 𝟙 B := U.vertex_ext _ _ fun i x => congrArg f (hv i x)
  exact ⟨g.toRingHom, g.isDPMorphism, fun x => ConcreteCategory.congr_hom he x,
    fun i x => congrArg TrivSqZeroExt.snd (hv i x)⟩

/-- Derivations on the tensor factors vanishing on the common block
extend uniquely by the divided-power chain rule. -/
theorem vertex_derivation
    (d : Fin (n+1) → U.P →+ M)
    (hb : ∀ i a, d i (algebraMap Z₀ U.P a) = 0)
    (hl : ∀ i x y, d i (x*y) = U.vertex i x • d i y + U.vertex i y • d i x) :
    ∃! δ : DividedPowerDerivation ℤ B (algebraMap ℤ B) M,
      ∀ i x, δ (U.vertex i x) = d i x := by
  let _ : Module (B)ᵐᵒᵖ M :=
    Module.compHom M (RingEquiv.toOpposite (B)).symm.toRingHom
  let _ : IsCentralScalar (B) M := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨g, hpd, hfst, hsnd⟩ := U.lift_graph d hb hl
  let L := ((TrivSqZeroExt.sndHom (B) M).toAddMonoidHom.comp
    g.toAddMonoidHom).toIntLinearMap
  let D : Derivation ℤ (B) M := Derivation.mk' L (fun x y ↦ by
    change (g (x * y)).snd = x • (g y).snd + y • (g x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, hfst, hfst])
  let Δ : DividedPowerDerivation ℤ (B) (algebraMap ℤ (B)) M :=
    { toDerivation := D
      map_ringHom' := D.map_algebraMap
      map_dpow' := fun n hn x hx ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact (graph_pd_iff g hfst).mp hpd k x hx }
  refine ⟨Δ, hsnd, fun D' hD' ↦ ?_⟩
  let g' : (B) →+* TrivSqZeroExt (B) M :=
    { toFun := fun x ↦ (x, D' x)
      map_one' := TrivSqZeroExt.ext rfl D'.toDerivation.map_one_eq_zero
      map_mul' := fun x y ↦ TrivSqZeroExt.ext rfl (D'.leibniz x y)
      map_zero' := TrivSqZeroExt.ext rfl D'.map_zero
      map_add' := fun x y ↦ TrivSqZeroExt.ext rfl (D'.map_add x y) }
  have hpd' := (graph_pd_iff g' (fun _ ↦ rfl)).mpr
    (fun k x hx ↦ D'.map_dpow (k + 1) (Nat.succ_pos k) x hx)

  let L := DividedPowerRing.of (TrivSqZeroExt B M) _ (firstOrderExtension_dividedPowers B M).choose
  have he : (DividedPowers.DPMorphism.mk' hpd' : B ⟶ L) =
      DividedPowers.DPMorphism.mk' hpd :=
    U.vertex_ext _ _ fun i x => TrivSqZeroExt.ext (hfst _).symm
      ((hD' i x).trans (hsnd i x).symm)
  have he' (x : B) : g' x = g x := ConcreteCategory.congr_hom he x
  exact DividedPowerDerivation.ext fun x => congrArg TrivSqZeroExt.snd (he' x)

end Masullo.ADII.Scholze.SpecialComparison.Presentation
