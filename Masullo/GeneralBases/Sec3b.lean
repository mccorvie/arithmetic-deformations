module

public import Masullo.GeneralBases.Sec3a
public import Mathlib.Order.Fin.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import Masullo.GeneralBases.Sec3b_Imports

/-! # Completed connections, curvature and the factorial condition -/

public section
noncomputable section
namespace Masullo
open CategoryTheory
open scoped TensorProduct Classical

universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S}

namespace CrystalPresentation.ModuleSystem
variable (M : T.ModuleSystem)

section

private theorem span_range_d_eq_top (X : Cris S) :
    Submodule.span X.B (Set.range X.d) = ⊤ := by
  let p := Submodule.span X.B (Set.range X.d)
  have hq : p.mkQ = 0 := (X.d_universal (0 : Crystalline.DividedPowerDerivation A X.B
      (algebraMap A X.B) (X.Omega ⧸ p))).unique
    (fun b ↦ Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span ⟨b, rfl⟩))
    (fun _ ↦ rfl)
  rw [eq_top_iff]
  intro ω _
  have : p.mkQ ω = 0 := by rw [hq]; rfl
  exact (Submodule.Quotient.mk_eq_zero p).mp this

private theorem tensor_omega_addMonoidHom_ext {X : Cris S} {V : Type*} [AddCommGroup V]
    [Module X.B V] {G : Type*} [AddCommGroup G]
    {f g : V ⊗[X.B] X.Omega →+ G}
    (h : ∀ (m : V) (b : X.B), f (m ⊗ₜ[X.B] X.d b) = g (m ⊗ₜ[X.B] X.d b)) :
    f = g := by
  ext z
  refine TensorProduct.inductionOn z (fun m ω ↦ ?_) (fun x y hx hy ↦ by simp only [map_add, hx, hy])
  have hω : ω ∈ Submodule.span X.B (Set.range X.d) := by
    rw [span_range_d_eq_top]; trivial
  induction hω using Submodule.span_induction generalizing m with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact h m b
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | smul c x _ hx =>
    rw [← TensorProduct.smul_tmul]
    exact hx (c • m)

private def fiberQuot (r : ℕ) : T.envelope.object →+* (T.fiber r).B :=
  Ideal.Quotient.mk (T.filtration.level (r+1))

private theorem fiberQuot_surjective (r : ℕ) : Function.Surjective (fiberQuot (T := T) r) :=
  Ideal.Quotient.mk_surjective

private theorem ringStep_fiberQuot (r : ℕ) (x : T.envelope.object) :
    T.ringStep r (fiberQuot (T := T) (r+1) x) = fiberQuot (T := T) r x :=
  rfl

private theorem ringStep_parameterMap (r : ℕ) (t : T.P) :
    T.ringStep r (T.parameterMap (r+1) t) = T.parameterMap r t :=
  rfl

private theorem ringStep_algebraMap (r : ℕ) (a : A) :
    T.ringStep r (algebraMap A (T.fiber (r+1)).B a) = algebraMap A (T.fiber r).B a :=
  rfl

private theorem fiberQuot_isDPMorphism (r : ℕ) :
    T.envelope.object.dividedPowers.IsDPMorphism (T.fiber r).B.dividedPowers
      (fiberQuot (T := T) r) :=
  truncatedCompatibleEnvelope_isDPMorphism A (algebraMap A T.P) (RingHom.ker T.π.toRingHom)
    ⟨(r+1).factorial, Nat.factorial_pos _⟩ ⟨r+1, Nat.zero_lt_succ _⟩

private theorem mem_fiber_ideal_iff (r : ℕ) (x : (T.fiber r).B) :
    x ∈ (T.fiber r).B.ideal ↔
      ∃ y ∈ T.envelope.object.ideal, fiberQuot (T := T) r y = x := by
  change x ∈ T.envelope.object.ideal.map (fiberQuot (T := T) r) ↔ _
  constructor
  · intro hx
    refine Submodule.span_induction
      (p := fun z _ ↦ ∃ y ∈ T.envelope.object.ideal, fiberQuot (T := T) r y = z)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · exact ⟨0, Ideal.zero_mem _, map_zero _⟩
    · rintro _ _ _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, Ideal.add_mem _ hy₁ hy₂, map_add _ _ _⟩
    · rintro c _ _ ⟨y, hy, rfl⟩
      obtain ⟨c', rfl⟩ := fiberQuot_surjective (T := T) r c
      exact ⟨c' * y, Ideal.mul_mem_left _ c' hy, by rw [map_mul]; rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact Ideal.mem_map_of_mem _ hy

private theorem ringStep_isDPMorphism (r : ℕ) :
    (T.fiber (r+1)).B.dividedPowers.IsDPMorphism (T.fiber r).B.dividedPowers (T.ringStep r) := by
  have h1 := fiberQuot_isDPMorphism (T := T) (r+1)
  have h0 := fiberQuot_isDPMorphism (T := T) r
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_, fun n _ x hx ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (mem_fiber_ideal_iff (T := T) (r+1) x).mp hx
    exact (mem_fiber_ideal_iff (T := T) r _).mpr ⟨y, hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := (mem_fiber_ideal_iff (T := T) (r+1) x).mp hx
    rw [ringStep_fiberQuot, h0.dpow_comp (n := n) y hy, ← ringStep_fiberQuot (T := T) r,
      ← h1.dpow_comp (n := n) y hy]

private def omegaStepDerivation (r : ℕ) :
    letI : Module (T.fiber (r+1)).B (T.fiber r).Omega :=
      Module.compHom (T.fiber r).Omega (T.ringStep r)
    Crystalline.DividedPowerDerivation A (T.fiber (r+1)).B
      (algebraMap A (T.fiber (r+1)).B) (T.fiber r).Omega :=
  letI : Module (T.fiber (r+1)).B (T.fiber r).Omega :=
    Module.compHom (T.fiber r).Omega (T.ringStep r)
  { toFun := fun b ↦ (T.fiber r).d (T.ringStep r b)
    map_add' := fun x y ↦ by simp only [map_add]
    map_smul' := fun n x ↦ by
      simp only [RingHom.id_apply, map_zsmul]
    map_one_eq_zero' := by
      change (T.fiber r).d (T.ringStep r 1) = 0
      rw [map_one, (T.fiber r).d.toDerivation.map_one_eq_zero]
    leibniz' := fun x y ↦ by
      change (T.fiber r).d (T.ringStep r (x * y)) = _
      rw [map_mul, (T.fiber r).d.leibniz]
      rfl
    map_ringHom' := fun a ↦ by
      change (T.fiber r).d (T.ringStep r (algebraMap A (T.fiber (r+1)).B a)) = 0
      rw [ringStep_algebraMap, (T.fiber r).d.map_ringHom]
    map_dpow' := fun n hn x hx ↦ by
      change (T.fiber r).d (T.ringStep r ((T.fiber (r+1)).B.dividedPowers.dpow n x)) = _
      have hpd := ringStep_isDPMorphism (T := T) r
      have hx' : T.ringStep r x ∈ (T.fiber r).B.ideal :=
        hpd.ideal_comp (Ideal.mem_map_of_mem _ hx)
      rw [← hpd.dpow_comp (n := n) x hx, (T.fiber r).d.map_dpow n hn _ hx',
        hpd.dpow_comp (n := n - 1) x hx]
      rfl }

private def omegaStep (r : ℕ) :
    letI : Module (T.fiber (r+1)).B (T.fiber r).Omega :=
      Module.compHom (T.fiber r).Omega (T.ringStep r)
    (T.fiber (r+1)).Omega →ₗ[(T.fiber (r+1)).B] (T.fiber r).Omega :=
  letI : Module (T.fiber (r+1)).B (T.fiber r).Omega :=
    Module.compHom (T.fiber r).Omega (T.ringStep r)
  ((T.fiber (r+1)).d_universal (omegaStepDerivation (T := T) r)).exists.choose

private theorem omegaStep_d (r : ℕ) (b : (T.fiber (r+1)).B) :
    letI : Module (T.fiber (r+1)).B (T.fiber r).Omega :=
      Module.compHom (T.fiber r).Omega (T.ringStep r)
    omegaStep (T := T) r ((T.fiber (r+1)).d b) = (T.fiber r).d (T.ringStep r b) := by
  let _ : Module (T.fiber (r+1)).B (T.fiber r).Omega :=
    Module.compHom (T.fiber r).Omega (T.ringStep r)
  exact ((T.fiber (r+1)).d_universal (omegaStepDerivation (T := T) r)).exists.choose_spec b

end

/-- Paper: GB (3.2.2), p. 11. The adjacent map on module-valued PD one-forms
is determined by reduction of a section and of the differentiated scalar. -/
theorem existsUnique_formStep (r : ℕ) :
    ∃! g : M.level (r+1) ⊗[(T.fiber (r+1)).B] (T.fiber (r+1)).Omega →+
        M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega,
      ∀ m b, g (m ⊗ₜ[(T.fiber (r+1)).B] (T.fiber (r+1)).d b) =
        M.step r m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.ringStep r b) := by
  let _ : Module (T.fiber (r+1)).B (T.fiber r).Omega :=
    Module.compHom (T.fiber r).Omega (T.ringStep r)
  let _ : Module (T.fiber (r+1)).B (M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega) :=
    Module.compHom _ (T.ringStep r)
  let bil : M.level (r+1) →ₗ[(T.fiber (r+1)).B] (T.fiber (r+1)).Omega →ₗ[(T.fiber (r+1)).B]
      M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega :=
    { toFun := fun m ↦
        { toFun := fun ω ↦ M.step r m ⊗ₜ[(T.fiber r).B] omegaStep (T := T) r ω
          map_add' := fun ω₁ ω₂ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun b ω ↦ by
            rw [map_smul, RingHom.id_apply]
            exact TensorProduct.tmul_smul (T.ringStep r b) (M.step r m) _ }
      map_add' := fun m₁ m₂ ↦ by
        ext ω
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.add_tmul]
      map_smul' := fun b m ↦ by
        ext ω
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smulₛₗ]
        exact TensorProduct.smul_tmul' (T.ringStep r b) (M.step r m) _ }
  refine ⟨(TensorProduct.lift bil).toAddMonoidHom, fun m b ↦ ?_, fun g hg ↦ ?_⟩
  · show M.step r m ⊗ₜ[(T.fiber r).B] omegaStep (T := T) r ((T.fiber (r+1)).d b) = _
    rw [omegaStep_d]
  · refine tensor_omega_addMonoidHom_ext fun m b ↦ ?_
    rw [hg m b]
    show _ = M.step r m ⊗ₜ[(T.fiber r).B] omegaStep (T := T) r ((T.fiber (r+1)).d b)
    rw [omegaStep_d]

/-- Paper: GB (3.2.2), p. 11. Transition on module-valued one-forms. -/
@[expose] def formStep (r : ℕ) := (M.existsUnique_formStep r).exists.choose

/-- Paper: GB (3.2.2), p. 11. Reduction on generators of the tensor product. -/
theorem formStep_tmul_d (r : ℕ) (m : M.level (r+1)) (b : (T.fiber (r+1)).B) :
    M.formStep r (m ⊗ₜ[(T.fiber (r+1)).B] (T.fiber (r+1)).d b) =
      M.step r m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.ringStep r b) :=
  (M.existsUnique_formStep r).exists.choose_spec m b

section

private theorem extension_dpow_succ {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L]
    (k : ℕ) (y : TrivSqZeroExt B L) (hy : y ∈ Crystalline.firstOrderExtensionIdeal B L) :
    (Crystalline.firstOrderExtension_dividedPowers B L).choose.dpow (k + 1) y =
      (B.dividedPowers.dpow (k + 1) y.fst, B.dividedPowers.dpow k y.fst • y.snd) := by
  cases k with
  | zero =>
    have hy' : y.fst ∈ B.ideal := hy
    rw [(Crystalline.firstOrderExtension_dividedPowers B L).choose.dpow_one hy,
      B.dividedPowers.dpow_one hy', B.dividedPowers.dpow_zero hy', one_smul]
    exact TrivSqZeroExt.ext rfl rfl
  | succ k =>
    obtain ⟨hfst, hsnd⟩ :=
      (Crystalline.firstOrderExtension_dividedPowers B L).choose_spec.1 (k + 2) y (by omega) hy
    exact TrivSqZeroExt.ext hfst hsnd

private theorem extension_graph_pd_iff {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L]
    (D : B → L) (g : B →+* TrivSqZeroExt B L) (hg : ∀ x, g x = (x, D x)) :
    B.dividedPowers.IsDPMorphism (Crystalline.firstOrderExtension_dividedPowers B L).choose g ↔
      ∀ (k : ℕ) (x : B), x ∈ B.ideal →
        D (B.dividedPowers.dpow (k + 1) x) = B.dividedPowers.dpow k x • D x := by
  rw [DividedPowers.isDPMorphism_iff]
  have hmem (x : B) (hx : x ∈ B.ideal) : g x ∈ Crystalline.firstOrderExtensionIdeal B L := by
    rw [hg]; exact hx
  refine ⟨fun h k x hx ↦ ?_, fun h ↦
    ⟨Ideal.map_le_iff_le_comap.mpr hmem, fun n hn x hx ↦ ?_⟩⟩
  · have he := h.2 (k + 1) (Nat.succ_ne_zero k) x hx
    rw [extension_dpow_succ k _ (hmem x hx), hg, hg] at he
    exact (congrArg TrivSqZeroExt.snd he).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [extension_dpow_succ k _ (hmem x hx), hg, hg]
    exact TrivSqZeroExt.ext rfl (h k x hx).symm

private theorem extension_compatible {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L]
    (f : A →+* B) (hf : Crystalline.DividedPowerRing.IsCompatible A B f) :
    Crystalline.DividedPowerRing.IsCompatible A
      (.of (TrivSqZeroExt B L) _ (Crystalline.firstOrderExtension_dividedPowers B L).choose)
      ((TrivSqZeroExt.inlHom B L).comp f) := by
  obtain ⟨ε, hA, hB⟩ := hf
  let C := DividedPowerRing.of B _ ε
  let R := TrivSqZeroExt B L
  let i := TrivSqZeroExt.inlHom B L
  let p := (TrivSqZeroExt.fstHom B B L).toRingHom
  let J := Crystalline.firstOrderExtensionIdeal B L
  let J' := Crystalline.firstOrderExtensionIdeal C L
  have hsum : J + A.ideal.map (i.comp f) = J' := by
    rw [Ideal.add_eq_sup, ← Ideal.map_map]
    refine le_antisymm (sup_le ?_ ?_) ?_
    · exact Ideal.comap_mono (show B.ideal ≤ B.ideal + A.ideal.map f by
        rw [Ideal.add_eq_sup]; exact le_sup_left)
    · exact Ideal.map_le_iff_le_comap.mpr (fun x hx ↦
        show p (i x) ∈ C.ideal from (show A.ideal.map f ≤ C.ideal by
          rw [show C.ideal = B.ideal + A.ideal.map f from rfl, Ideal.add_eq_sup]
          exact le_sup_right) hx)
    · intro y hy
      have hy' : y.fst ∈ B.ideal ⊔ A.ideal.map f := by
        rw [← Ideal.add_eq_sup]; exact hy
      obtain ⟨x, hx, z, hz, he⟩ := Submodule.mem_sup.mp hy'
      let a : TrivSqZeroExt B L := (x, y.snd)
      have hyx : a ∈ J := hx
      have hdecomp : a + i z = y := TrivSqZeroExt.ext he (add_zero y.snd)
      exact hdecomp ▸ Submodule.add_mem_sup hyx (Ideal.mem_map_of_mem i hz)
  let δ := (Crystalline.firstOrderExtension_dividedPowers C L).choose
  let γ := (Crystalline.firstOrderExtension_dividedPowers B L).choose
  have hbase : A.dividedPowers.IsDPMorphism δ (i.comp f) :=
    (Crystalline.firstOrderExtension_dividedPowers C L).choose_spec.2.comp _ hA
  have hJ : J ≤ J' := by rw [← hsum, Ideal.add_eq_sup]; exact le_sup_left
  have hpres : γ.IsDPMorphism δ (RingHom.id R) := by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨by rw [Ideal.map_id]; exact hJ, fun n hn y hy ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hy' : y.fst ∈ B.ideal := hy
    show δ.dpow (k + 1) y = γ.dpow (k + 1) y
    refine (extension_dpow_succ (B := C) k y (hJ hy)).trans
      (Eq.trans ?_ (extension_dpow_succ (B := B) k y hy).symm)
    exact TrivSqZeroExt.ext (hB.dpow_comp (n := k + 1) _ hy')
      (congrArg (· • y.snd) (hB.dpow_comp (n := k) _ hy'))
  show ∃ η : DividedPowers (J + A.ideal.map (i.comp f)), _ ∧ _
  exact hsum.symm ▸ (show ∃ η : DividedPowers J',
    A.dividedPowers.IsDPMorphism η (i.comp f) ∧ γ.IsDPMorphism η (RingHom.id R) from
    ⟨δ, hbase, hpres⟩)

private theorem extensionProjection_pd {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L] :
    (Crystalline.firstOrderExtension_dividedPowers B L).choose.IsDPMorphism B.dividedPowers
      (TrivSqZeroExt.fstHom B B L).toRingHom := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr le_rfl, fun n hn y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (congrArg TrivSqZeroExt.fst (extension_dpow_succ (B := B) k y hy)).symm

private theorem existsUnique_envelopeDerivation {L : Type u} [AddCommGroup L]
    [Module T.envelope.object L]
    (D₀ : letI : Module T.P L := Module.compHom L T.envelope.map
          letI : Module A L := Module.compHom L (T.envelope.map.comp (algebraMap A T.P))
          letI : IsScalarTower A T.P L := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
          Derivation A T.P L) :
    ∃! D : Crystalline.DividedPowerDerivation A T.envelope.object
        (T.envelope.map.comp (algebraMap A T.P)) L,
      ∀ t : T.P, D (T.envelope.map t) = D₀ t := by
  let _ : Module T.envelope.objectᵐᵒᵖ L :=
    Module.compHom L (RingEquiv.toOpposite T.envelope.object).symm.toRingHom
  let _ : IsCentralScalar T.envelope.object L := ⟨fun _ _ ↦ rfl⟩
  let _ : Module T.P L := Module.compHom L T.envelope.map
  let _ : Module A L := Module.compHom L (T.envelope.map.comp (algebraMap A T.P))
  let _ : IsScalarTower A T.P L := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let E : DividedPowerRing.{u} :=
    .of (TrivSqZeroExt T.envelope.object L) _
      (Crystalline.firstOrderExtension_dividedPowers T.envelope.object L).choose
  let g₀ : T.P →+* E :=
    { toFun := fun t ↦ (T.envelope.map t, D₀ t)
      map_one' := TrivSqZeroExt.ext (map_one T.envelope.map) D₀.map_one_eq_zero
      map_mul' := fun x y ↦ TrivSqZeroExt.ext (map_mul T.envelope.map x y) (by
        change D₀ (x * y) = T.envelope.map x • D₀ y + T.envelope.map y • D₀ x
        exact D₀.leibniz x y)
      map_zero' := TrivSqZeroExt.ext (map_zero T.envelope.map) (map_zero D₀)
      map_add' := fun x y ↦ TrivSqZeroExt.ext (map_add T.envelope.map x y) (map_add D₀ x y) }
  have hg₀_base : g₀.comp (algebraMap A T.P) =
      (TrivSqZeroExt.inlHom T.envelope.object L).comp (T.envelope.map.comp (algebraMap A T.P)) := by
    ext a
    · rfl
    · exact D₀.map_algebraMap a
  let U : CompatibleTarget A (algebraMap A T.P) (RingHom.ker T.π.toRingHom) :=
    { object := E
      map := g₀
      carries := Ideal.map_le_iff_le_comap.mpr fun t ht ↦
        show T.envelope.map t ∈ T.envelope.object.ideal from
          T.envelope.carries (Ideal.mem_map_of_mem _ ht)
      compat := hg₀_base ▸ extension_compatible (T.envelope.map.comp (algebraMap A T.P))
        T.envelope.compat }
  have huniv : IsCompatibleEnvelope A (algebraMap A T.P) (RingHom.ker T.π.toRingHom) T.envelope :=
    compatibleEnvelope_isCompatibleEnvelope A (algebraMap A T.P) (RingHom.ker T.π.toRingHom)
  obtain ⟨G, ⟨hGmap, hGpd⟩, hGuniq⟩ := huniv U
  have hfst : (TrivSqZeroExt.fstHom T.envelope.object T.envelope.object L).toRingHom.comp G =
      RingHom.id T.envelope.object := by
    refine (huniv T.envelope).unique ⟨?_, extensionProjection_pd.comp _ hGpd⟩
      ⟨RingHom.id_comp _, (DividedPowers.DPMorphism.id T.envelope.object.dividedPowers).isDPMorphism⟩
    ext t
    exact congrArg TrivSqZeroExt.fst (DFunLike.congr_fun hGmap t)
  have hGfst : ∀ x : T.envelope.object, (G x).fst = x := fun x ↦ DFunLike.congr_fun hfst x
  have hGeq : ∀ x : T.envelope.object, G x = (x, (G x).snd) :=
    fun x ↦ TrivSqZeroExt.ext (hGfst x) rfl
  let D : Crystalline.DividedPowerDerivation A T.envelope.object
      (T.envelope.map.comp (algebraMap A T.P)) L :=
    { toFun := fun x ↦ (G x).snd
      map_add' := fun x y ↦ congrArg TrivSqZeroExt.snd (map_add G x y)
      map_smul' := fun n x ↦ by
        simp only [RingHom.id_apply]
        change (G (n • x)).snd = n • (G x).snd
        rw [map_zsmul]; rfl
      map_one_eq_zero' := congrArg TrivSqZeroExt.snd (map_one G)
      leibniz' := fun x y ↦ by
        have hm := congrArg TrivSqZeroExt.snd (map_mul G x y)
        change (G (x * y)).snd = _
        rw [hm]
        change (G x).fst • (G y).snd + (G y).fst • (G x).snd = _
        rw [hGfst x, hGfst y]
        rfl
      map_ringHom' := fun a ↦ by
        change (G (T.envelope.map (algebraMap A T.P a))).snd = 0
        have ha := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hGmap (algebraMap A T.P a))
        exact ha.trans (D₀.map_algebraMap a)
      map_dpow' := fun n hn x hx ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact (extension_graph_pd_iff (fun y ↦ (G y).snd) G hGeq).mp hGpd k x hx }
  refine ⟨D, fun t ↦ ?_, fun D' hD' ↦ ?_⟩
  · exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hGmap t)
  · let G' : T.envelope.object →+* E :=
      { toFun := fun x ↦ (x, D' x)
        map_one' := TrivSqZeroExt.ext rfl D'.toDerivation.map_one_eq_zero
        map_mul' := fun x y ↦ TrivSqZeroExt.ext rfl (D'.leibniz x y)
        map_zero' := TrivSqZeroExt.ext rfl D'.map_zero
        map_add' := fun x y ↦ TrivSqZeroExt.ext rfl (D'.map_add x y) }
    have hG'map : G'.comp T.envelope.map = g₀ := by
      ext t
      · rfl
      · exact hD' t
    have hG'pd : T.envelope.object.dividedPowers.IsDPMorphism E.dividedPowers G' :=
      (extension_graph_pd_iff (fun x ↦ D' x) G' (fun _ ↦ rfl)).mpr
        (fun k x hx ↦ D'.map_dpow (k + 1) (Nat.succ_pos k) x hx)
    have hEq : G' = G := hGuniq G' ⟨hG'map, hG'pd⟩
    ext x
    exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hEq x)

private theorem span_range_d_parameterMap_eq_top (r : ℕ) :
    Submodule.span (T.fiber r).B
      (Set.range fun t : T.P ↦ (T.fiber r).d (T.parameterMap r t)) = ⊤ := by
  let W := Submodule.span (T.fiber r).B
    (Set.range fun t : T.P ↦ (T.fiber r).d (T.parameterMap r t))
  let Q := (T.fiber r).Omega ⧸ W
  let _ : Module T.envelope.object Q := Module.compHom Q (fiberQuot (T := T) r)
  let _ : Module T.P Q := Module.compHom Q T.envelope.map
  let _ : Module A Q := Module.compHom Q (T.envelope.map.comp (algebraMap A T.P))
  let _ : IsScalarTower A T.P Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let D : Crystalline.DividedPowerDerivation A T.envelope.object
      (T.envelope.map.comp (algebraMap A T.P)) Q :=
    { toFun := fun x ↦ W.mkQ ((T.fiber r).d (fiberQuot (T := T) r x))
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun n x ↦ by simp only [RingHom.id_apply, map_zsmul]
      map_one_eq_zero' := by
        change W.mkQ ((T.fiber r).d (fiberQuot (T := T) r 1)) = 0
        rw [map_one, (T.fiber r).d.toDerivation.map_one_eq_zero, map_zero]
      leibniz' := fun x y ↦ by
        change W.mkQ ((T.fiber r).d (fiberQuot (T := T) r (x * y))) = _
        rw [map_mul, (T.fiber r).d.leibniz, map_add, map_smul, map_smul]
        rfl
      map_ringHom' := fun a ↦ by
        change W.mkQ ((T.fiber r).d (algebraMap A (T.fiber r).B a)) = 0
        rw [(T.fiber r).d.map_ringHom, map_zero]
      map_dpow' := fun n hn x hx ↦ by
        change W.mkQ ((T.fiber r).d (fiberQuot (T := T) r (T.envelope.object.dividedPowers.dpow n x))) = _
        have hpd := fiberQuot_isDPMorphism (T := T) r
        have hx' : fiberQuot (T := T) r x ∈ (T.fiber r).B.ideal :=
          hpd.ideal_comp (Ideal.mem_map_of_mem _ hx)
        rw [← hpd.dpow_comp (n := n) x hx, (T.fiber r).d.map_dpow n hn _ hx',
          hpd.dpow_comp (n := n - 1) x hx, map_smul]
        rfl }
  have hD0 : D = 0 := (existsUnique_envelopeDerivation (T := T) (L := Q) 0).unique
    (fun t ↦ (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨t, rfl⟩))
    (fun _ ↦ rfl)
  have hmk : W.mkQ = 0 := ((T.fiber r).d_universal
      (0 : Crystalline.DividedPowerDerivation A (T.fiber r).B (algebraMap A _) Q)).unique
    (fun b ↦ by
      obtain ⟨x, rfl⟩ := fiberQuot_surjective (T := T) r b
      exact congrArg (fun E : Crystalline.DividedPowerDerivation A T.envelope.object _ Q ↦ E x) hD0)
    (fun _ ↦ rfl)
  rw [eq_top_iff]
  intro ω _
  exact (Submodule.Quotient.mk_eq_zero W).mp (DFunLike.congr_fun hmk ω)

private theorem tensor_omega_addMonoidHom_ext_P {r : ℕ} {V : Type*} [AddCommGroup V]
    [Module (T.fiber r).B V] {G : Type*} [AddCommGroup G]
    {f g : V ⊗[(T.fiber r).B] (T.fiber r).Omega →+ G}
    (h : ∀ (m : V) (t : T.P),
      f (m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r t)) =
      g (m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r t))) :
    f = g := by
  ext z
  refine TensorProduct.inductionOn z (fun m ω ↦ ?_) (fun x y hx hy ↦ by simp only [map_add, hx, hy])
  have hω : ω ∈ Submodule.span (T.fiber r).B
      (Set.range fun t : T.P ↦ (T.fiber r).d (T.parameterMap r t)) := by
    rw [span_range_d_parameterMap_eq_top]; trivial
  induction hω using Submodule.span_induction generalizing m with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    exact h m t
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | smul c x _ hx =>
    rw [← TensorProduct.smul_tmul]
    exact hx (c • m)

private theorem pdDerivation_list_prod_mem {B : DividedPowerRing.{u}} {f : A →+* B} {L : Type*}
    [AddCommGroup L] [Module B L] (D : Crystalline.DividedPowerDerivation A B f L)
    (l : List (ℕ × B)) (hl : ∀ p ∈ l, p.2 ∈ B.ideal) :
    ∀ m : ℕ, m + 1 ≤ (l.map Prod.fst).sum →
      D (l.map fun p ↦ B.dividedPowers.dpow p.1 p.2).prod ∈
        B.dividedPowers.pdFiltration m • (⊤ : Submodule B L) := by
  induction l with
  | nil => intro m hm; simp at hm
  | cons hd tl ih =>
    intro m hm
    rcases hd with ⟨k, y⟩
    have hy : y ∈ B.ideal := hl (k, y) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.2 ∈ B.ideal := fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hm ⊢
    rw [D.leibniz]
    set P := (tl.map fun p ↦ B.dividedPowers.dpow p.1 p.2).prod
    set S := (tl.map Prod.fst).sum
    refine Submodule.add_mem _ ?_ ?_
    · by_cases hS : S = 0
      · have hP1 : P = 1 := by
          have hall : ∀ p ∈ tl, p.1 = 0 := by
            intro p hp
            have hle : p.1 ≤ S := List.le_sum_of_mem (List.mem_map_of_mem hp)
            omega
          have hmap : (tl.map fun p ↦ B.dividedPowers.dpow p.1 p.2) =
              List.replicate tl.length (1 : B) := by
            refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
            simp only [List.getElem_map, List.getElem_replicate]
            have hmem := List.getElem_mem (l := tl) (by simpa using hi)
            rw [hall _ hmem, B.dividedPowers.dpow_zero (htl _ hmem)]
          dsimp only [P]
          rw [hmap, List.prod_replicate, one_pow]
        rw [hP1, D.toDerivation.map_one_eq_zero, smul_zero]
        exact Submodule.zero_mem _
      · have hSpos : 1 ≤ S := Nat.pos_of_ne_zero hS
        have hDP : D P ∈ B.dividedPowers.pdFiltration (S - 1) • (⊤ : Submodule B L) :=
          ih htl (S - 1) (by omega)
        have hdk : B.dividedPowers.dpow k y ∈ B.dividedPowers.pdFiltration k := by
          simpa using B.dividedPowers.prod_dpow_mem_pdFiltration (s := {()})
            (e := fun _ ↦ k) (x := fun _ ↦ y) (fun _ _ ↦ hy) le_rfl
        have hmem := Submodule.smul_mem_smul hdk hDP
        rw [← smul_assoc, smul_eq_mul] at hmem
        exact Submodule.smul_mono_left
          ((B.dividedPowers.pdFiltration_mul_le k (S - 1)).trans
            (B.dividedPowers.pdFiltration_antitone (by omega))) hmem
    · by_cases hk : k = 0
      · rw [hk, B.dividedPowers.dpow_zero hy, D.toDerivation.map_one_eq_zero, smul_zero]
        exact Submodule.zero_mem _
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        rw [D.map_dpow k hkpos y hy, smul_smul]
        have hPmem : P ∈ B.dividedPowers.pdFiltration S := by
          have := B.dividedPowers.pdFiltration_eq_span_of_eq_span (S := (B.ideal : Set B))
            (by simp) S
          rw [this]
          exact Ideal.subset_span ⟨tl, htl, le_rfl, rfl⟩
        have hdk : B.dividedPowers.dpow (k - 1) y ∈ B.dividedPowers.pdFiltration (k - 1) := by
          simpa using B.dividedPowers.prod_dpow_mem_pdFiltration (s := {()})
            (e := fun _ ↦ k - 1) (x := fun _ ↦ y) (fun _ _ ↦ hy) le_rfl
        have hmul : P * B.dividedPowers.dpow (k - 1) y ∈ B.dividedPowers.pdFiltration m :=
          B.dividedPowers.pdFiltration_antitone (by omega)
            (B.dividedPowers.pdFiltration_mul_le S (k - 1) (Ideal.mul_mem_mul hPmem hdk))
        exact Submodule.smul_mem_smul hmul trivial

private theorem pdDerivation_mem_pdFiltration_smul {B : DividedPowerRing.{u}} {f : A →+* B}
    {L : Type*} [AddCommGroup L] [Module B L] (D : Crystalline.DividedPowerDerivation A B f L)
    (n : ℕ) {x : B} (hx : x ∈ B.dividedPowers.pdFiltration (n + 1)) :
    D x ∈ B.dividedPowers.pdFiltration n • (⊤ : Submodule B L) := by
  have hspan := B.dividedPowers.pdFiltration_eq_span_of_eq_span (S := (B.ideal : Set B))
    (by simp) (n + 1)
  rw [hspan] at hx
  refine Submodule.span_induction
    (p := fun z _ ↦ z ∈ B.dividedPowers.pdFiltration (n + 1) →
      D z ∈ B.dividedPowers.pdFiltration n • (⊤ : Submodule B L))
    ?_ ?_ ?_ ?_ hx (by rw [hspan]; exact hx)
  · rintro _ ⟨l, hl, hsum, rfl⟩ _
    exact pdDerivation_list_prod_mem D l hl n hsum
  · intro _; rw [map_zero]; exact Submodule.zero_mem _
  · intro x y hx' hy' ihx ihy _
    have hx'' : x ∈ B.dividedPowers.pdFiltration (n + 1) := by rw [hspan]; exact hx'
    have hy'' : y ∈ B.dividedPowers.pdFiltration (n + 1) := by rw [hspan]; exact hy'
    rw [map_add]
    exact Submodule.add_mem _ (ihx hx'') (ihy hy'')
  · intro c x hx' ihx _
    have hx'' : x ∈ B.dividedPowers.pdFiltration (n + 1) := by rw [hspan]; exact hx'
    change D (c * x) ∈ _
    rw [D.leibniz]
    refine Submodule.add_mem _ (Submodule.smul_mem _ c (ihx hx'')) ?_
    exact Submodule.smul_mem_smul
      (B.dividedPowers.pdFiltration_antitone (Nat.le_succ n) hx'') trivial

private def envelopeOmegaDeriv :
    letI : Algebra T.P T.envelope.object := T.envelope.map.toAlgebra
    Crystalline.DividedPowerDerivation A T.envelope.object
      (T.envelope.map.comp (algebraMap A T.P))
      (T.envelope.object ⊗[T.P] KaehlerDifferential A T.P) :=
  letI : Algebra T.P T.envelope.object := T.envelope.map.toAlgebra
  letI : Module T.P (T.envelope.object ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ T.envelope.map
  letI : Module A (T.envelope.object ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (T.envelope.map.comp (algebraMap A T.P))
  letI : IsScalarTower A T.P (T.envelope.object ⊗[T.P] KaehlerDifferential A T.P) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let D₀ : Derivation A T.P (T.envelope.object ⊗[T.P] KaehlerDifferential A T.P) :=
    { toFun := fun t ↦ (1 : T.envelope.object) ⊗ₜ[T.P] KaehlerDifferential.D A T.P t
      map_add' := fun x y ↦ by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun a t ↦ by
        simp only [RingHom.id_apply]
        rw [(KaehlerDifferential.D A T.P).map_smul a t, ← algebraMap_smul T.P a _,
          ← TensorProduct.smul_tmul]
        change (T.envelope.map (algebraMap A T.P a) * 1) ⊗ₜ[T.P] KaehlerDifferential.D A T.P t =
          T.envelope.map (algebraMap A T.P a) •
            ((1 : T.envelope.object) ⊗ₜ[T.P] KaehlerDifferential.D A T.P t)
        rw [TensorProduct.smul_tmul', smul_eq_mul]
      map_one_eq_zero' := by
        change (1 : T.envelope.object) ⊗ₜ[T.P] KaehlerDifferential.D A T.P 1 = 0
        rw [Derivation.map_one_eq_zero, TensorProduct.tmul_zero]
      leibniz' := fun x y ↦ by
        change (1 : T.envelope.object) ⊗ₜ[T.P] KaehlerDifferential.D A T.P (x * y) =
          T.envelope.map x • ((1 : T.envelope.object) ⊗ₜ[T.P] KaehlerDifferential.D A T.P y) +
          T.envelope.map y • ((1 : T.envelope.object) ⊗ₜ[T.P] KaehlerDifferential.D A T.P x)
        rw [Derivation.leibniz, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
          ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        rfl }
  (existsUnique_envelopeDerivation (T := T) D₀).exists.choose

private theorem envelopeOmegaDeriv_map (t : T.P) :
    letI : Algebra T.P T.envelope.object := T.envelope.map.toAlgebra
    envelopeOmegaDeriv (T := T) (T.envelope.map t) =
      (1 : T.envelope.object) ⊗ₜ[T.P] KaehlerDifferential.D A T.P t := by
  let _ : Algebra T.P T.envelope.object := T.envelope.map.toAlgebra
  exact (existsUnique_envelopeDerivation (T := T) (L := T.envelope.object ⊗[T.P] KaehlerDifferential A T.P) _).exists.choose_spec t

private def envelopeToFiberForms (r : ℕ) :
    letI : Algebra T.P T.envelope.object := T.envelope.map.toAlgebra
    letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
    letI : Module T.envelope.object ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
      Module.compHom _ (fiberQuot (T := T) r)
    (T.envelope.object ⊗[T.P] KaehlerDifferential A T.P) →ₗ[T.envelope.object]
      ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
  letI : Algebra T.P T.envelope.object := T.envelope.map.toAlgebra
  letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
  letI : Module T.envelope.object ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (fiberQuot (T := T) r)
  letI : IsScalarTower T.P T.envelope.object ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    IsScalarTower.of_algebraMap_smul fun p z ↦ by
      change (fiberQuot (T := T) r (T.envelope.map p)) • z = p • z
      rfl
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b ↦
        { toFun := fun ω ↦ fiberQuot (T := T) r b ⊗ₜ[T.P] ω
          map_add' := fun _ _ ↦ TensorProduct.tmul_add ..
          map_smul' := fun p ω ↦ by
            simp only [RingHom.id_apply]
            change fiberQuot (T := T) r b ⊗ₜ[T.P] (p • ω) =
              fiberQuot (T := T) r (T.envelope.map p) • (fiberQuot (T := T) r b ⊗ₜ[T.P] ω)
            rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
            rfl }
      map_add' := fun b₁ b₂ ↦ by
        ext ω; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.add_tmul]
      map_smul' := fun b₁ b₂ ↦ by
        ext ω
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, map_mul]
        change (fiberQuot (T := T) r b₁ * fiberQuot (T := T) r b₂) ⊗ₜ[T.P] ω =
          fiberQuot (T := T) r b₁ • (fiberQuot (T := T) r b₂ ⊗ₜ[T.P] ω)
        rw [TensorProduct.smul_tmul', smul_eq_mul] }

private theorem envelopeToFiberForms_kills_level (r : ℕ) (x : T.envelope.object)
    (hx : x ∈ T.filtration.level (r+2)) :
    letI : Algebra T.P T.envelope.object := T.envelope.map.toAlgebra
    letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
    envelopeToFiberForms (T := T) r (envelopeOmegaDeriv (T := T) x) = 0 := by
  let _ : Algebra T.P T.envelope.object := T.envelope.map.toAlgebra
  let _ : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
  let _ : Module T.envelope.object ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (fiberQuot (T := T) r)
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have hDy := pdDerivation_mem_pdFiltration_smul (envelopeOmegaDeriv (T := T)) (r+1) hy
  have h1 : envelopeOmegaDeriv (T := T) ((((r+2).factorial : ℕ) : T.envelope.object) • y) =
      (((r+2).factorial : ℕ) : T.envelope.object) • envelopeOmegaDeriv (T := T) y := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact map_nsmul (envelopeOmegaDeriv (T := T)).toDerivation _ y
  rw [h1]
  have hmem : (((r+2).factorial : ℕ) : T.envelope.object) • envelopeOmegaDeriv (T := T) y ∈
      T.filtration.level (r+1) • (⊤ : Submodule T.envelope.object _) := by
    refine Submodule.smul_induction_on hDy (fun c hc z _ ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
    · rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
      have hc' : (((r+1).factorial : ℕ) : T.envelope.object) * c ∈ T.filtration.level (r+1) :=
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨c, hc, rfl⟩
      exact Submodule.smul_mem_smul (Ideal.mul_mem_left _ _ hc') trivial
    · rw [smul_add]; exact Submodule.add_mem _ hz₁ hz₂
  refine Submodule.smul_induction_on hmem (fun c hc z _ ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
  · have hsmul : envelopeToFiberForms (T := T) r (c • z) =
        fiberQuot (T := T) r c • envelopeToFiberForms (T := T) r z :=
      LinearMap.map_smul (envelopeToFiberForms (T := T) r) c z
    rw [hsmul]
    have hq0 : fiberQuot (T := T) r c = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hc
    rw [hq0, zero_smul]
  · rw [map_add, hz₁, hz₂, add_zero]

private def omegaBackStepDeriv (r : ℕ) :
    letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
    letI : Module (T.fiber (r+1)).B ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
      Module.compHom _ (T.ringStep r)
    Crystalline.DividedPowerDerivation A (T.fiber (r+1)).B
      (algebraMap A (T.fiber (r+1)).B)
      ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
  letI : Algebra T.P T.envelope.object := T.envelope.map.toAlgebra
  letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
  letI : Module (T.fiber (r+1)).B ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (T.ringStep r)
  letI : Module T.envelope.object ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (fiberQuot (T := T) r)
  let f : T.envelope.object → ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    fun x ↦ envelopeToFiberForms (T := T) r (envelopeOmegaDeriv (T := T) x)
  have hf_sub : ∀ x y, fiberQuot (T := T) (r+1) x = fiberQuot (T := T) (r+1) y → f x = f y := by
    intro x y hxy
    have hmem : x - y ∈ T.filtration.level (r+2) :=
      (Ideal.Quotient.eq).mp hxy
    have h0 := envelopeToFiberForms_kills_level (T := T) r (x - y) hmem
    simp only [f, map_sub] at h0 ⊢
    exact sub_eq_zero.mp h0
  let lift : (T.fiber (r+1)).B → ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    fun b ↦ f (fiberQuot_surjective (T := T) (r+1) b).choose
  have hlift : ∀ x, lift (fiberQuot (T := T) (r+1) x) = f x := fun x ↦
    hf_sub _ x (fiberQuot_surjective (T := T) (r+1) _).choose_spec
  { toFun := lift
    map_add' := fun b₁ b₂ ↦ by
      obtain ⟨x₁, rfl⟩ := fiberQuot_surjective (T := T) (r+1) b₁
      obtain ⟨x₂, rfl⟩ := fiberQuot_surjective (T := T) (r+1) b₂
      rw [← map_add, hlift, hlift, hlift]
      simp only [f, map_add]
    map_smul' := fun n b ↦ by
      obtain ⟨x, rfl⟩ := fiberQuot_surjective (T := T) (r+1) b
      simp only [RingHom.id_apply]
      rw [← map_zsmul, hlift, hlift]
      simp only [f, map_zsmul]
    map_one_eq_zero' := by
      change lift (fiberQuot (T := T) (r+1) 1) = 0
      rw [hlift]
      simp only [f, Derivation.map_one_eq_zero, map_zero]
    leibniz' := fun b₁ b₂ ↦ by
      obtain ⟨x₁, rfl⟩ := fiberQuot_surjective (T := T) (r+1) b₁
      obtain ⟨x₂, rfl⟩ := fiberQuot_surjective (T := T) (r+1) b₂
      change lift (fiberQuot (T := T) (r+1) x₁ * fiberQuot (T := T) (r+1) x₂) =
        fiberQuot (T := T) (r+1) x₁ • lift (fiberQuot (T := T) (r+1) x₂) +
        fiberQuot (T := T) (r+1) x₂ • lift (fiberQuot (T := T) (r+1) x₁)
      rw [← map_mul, hlift, hlift, hlift]
      simp only [f, Crystalline.DividedPowerDerivation.leibniz, map_add, map_smul]
      rfl
    map_ringHom' := fun a ↦ by
      change lift (fiberQuot (T := T) (r+1) (T.envelope.map (algebraMap A T.P a))) = 0
      rw [hlift]
      exact (congrArg (envelopeToFiberForms (T := T) r)
        ((envelopeOmegaDeriv (T := T)).map_ringHom a)).trans (map_zero _)
    map_dpow' := fun n hn b hb ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_fiber_ideal_iff (T := T) (r+1) b).mp hb
      have hpd := fiberQuot_isDPMorphism (T := T) (r+1)
      change lift ((T.fiber (r+1)).B.dividedPowers.dpow n (fiberQuot (T := T) (r+1) x)) =
        (T.fiber (r+1)).B.dividedPowers.dpow (n - 1) (fiberQuot (T := T) (r+1) x) •
          lift (fiberQuot (T := T) (r+1) x)
      rw [hpd.dpow_comp (n := n) x hx, hpd.dpow_comp (n := n - 1) x hx, hlift, hlift]
      simp only [f, (envelopeOmegaDeriv (T := T)).map_dpow n hn x hx, map_smul]
      rfl }

private def omegaBackStep (r : ℕ) :
    letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
    letI : Module (T.fiber (r+1)).B ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
      Module.compHom _ (T.ringStep r)
    (T.fiber (r+1)).Omega →ₗ[(T.fiber (r+1)).B]
      ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
  letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
  letI : Module (T.fiber (r+1)).B ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (T.ringStep r)
  ((T.fiber (r+1)).d_universal (omegaBackStepDeriv (T := T) r)).exists.choose

private theorem omegaBackStep_d_parameterMap (r : ℕ) (t : T.P) :
    letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
    letI : Module (T.fiber (r+1)).B ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
      Module.compHom _ (T.ringStep r)
    omegaBackStep (T := T) r ((T.fiber (r+1)).d (T.parameterMap (r+1) t)) =
      (1 : (T.fiber r).B) ⊗ₜ[T.P] KaehlerDifferential.D A T.P t := by
  let _ : Algebra T.P T.envelope.object := T.envelope.map.toAlgebra
  let _ : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
  let _ : Module (T.fiber (r+1)).B ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (T.ringStep r)
  let _ : Module T.envelope.object ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (fiberQuot (T := T) r)
  let _ : IsScalarTower T.P T.envelope.object ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hspec : omegaBackStep (T := T) r ((T.fiber (r+1)).d (T.parameterMap (r+1) t)) =
      omegaBackStepDeriv (T := T) r (T.parameterMap (r+1) t) :=
    ((T.fiber (r+1)).d_universal (omegaBackStepDeriv (T := T) r)).exists.choose_spec
      (T.parameterMap (r+1) t)
  rw [hspec]
  change omegaBackStepDeriv (T := T) r (fiberQuot (T := T) (r+1) (T.envelope.map t)) = _
  have hstep : omegaBackStepDeriv (T := T) r (fiberQuot (T := T) (r+1) (T.envelope.map t)) =
      envelopeToFiberForms (T := T) r (envelopeOmegaDeriv (T := T) (T.envelope.map t)) := by
    let x := T.envelope.map t
    have hmem : (fiberQuot_surjective (T := T) (r+1) (fiberQuot (T := T) (r+1) x)).choose - x ∈
        T.filtration.level (r+2) :=
      Ideal.Quotient.eq.mp (fiberQuot_surjective (T := T) (r+1) _).choose_spec
    have h0 := envelopeToFiberForms_kills_level (T := T) r _ hmem
    simp only [map_sub] at h0
    exact sub_eq_zero.mp h0
  rw [hstep, envelopeOmegaDeriv_map]
  exact TensorProduct.AlgebraTensorModule.lift_tmul ..

private def contractFiberForms (r : ℕ) (v : M.level r) :
    letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
    letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    letI : SMulCommClass T.P (T.fiber r).B (M.level r) :=
      ⟨fun p b m ↦ by
        change T.parameterMap r p • (b • m) = b • (T.parameterMap r p • m)
        rw [smul_comm]⟩
    ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) →ₗ[(T.fiber r).B]
      (M.level r ⊗[T.P] KaehlerDifferential A T.P) :=
  letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
  letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
  letI : SMulCommClass T.P (T.fiber r).B (M.level r) :=
    ⟨fun p b m ↦ by
      change T.parameterMap r p • (b • m) = b • (T.parameterMap r p • m)
      rw [smul_comm]⟩
  letI : IsScalarTower T.P (T.fiber r).B (M.level r ⊗[T.P] KaehlerDifferential A T.P) :=
    IsScalarTower.of_algebraMap_smul fun p z ↦ by
      refine TensorProduct.inductionOn z (fun m η ↦ ?_)
        (fun x y hx hy ↦ by simp only [smul_add, hx, hy])
      change (T.parameterMap r p • m) ⊗ₜ[T.P] η = (T.parameterMap r p • m) ⊗ₜ[T.P] η
      rfl
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b ↦
        { toFun := fun ω ↦ (b • v) ⊗ₜ[T.P] ω
          map_add' := fun _ _ ↦ TensorProduct.tmul_add ..
          map_smul' := fun p ω ↦ by
            simp only [RingHom.id_apply]
            rw [← TensorProduct.smul_tmul]
            change (T.parameterMap r p • (b • v)) ⊗ₜ[T.P] ω =
              (T.parameterMap r p • (b • v)) ⊗ₜ[T.P] ω
            rfl }
      map_add' := fun b₁ b₂ ↦ by
        ext ω; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_smul,
          TensorProduct.add_tmul]
      map_smul' := fun b₁ b₂ ↦ by
        ext ω
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_smul]
        rw [TensorProduct.smul_tmul'] }

private def formBackStep (r : ℕ) :
    letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    M.level (r+1) ⊗[(T.fiber (r+1)).B] (T.fiber (r+1)).Omega →+
      M.level r ⊗[T.P] KaehlerDifferential A T.P :=
  letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
  letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
  letI : SMulCommClass T.P (T.fiber r).B (M.level r) :=
    ⟨fun p b m ↦ by
      change T.parameterMap r p • (b • m) = b • (T.parameterMap r p • m)
      rw [smul_comm]⟩
  letI : Module (T.fiber (r+1)).B ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (T.ringStep r)
  letI : Module (T.fiber (r+1)).B (M.level r ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (T.ringStep r)
  let bil : M.level (r+1) →ₗ[(T.fiber (r+1)).B]
      (T.fiber (r+1)).Omega →ₗ[(T.fiber (r+1)).B]
        (M.level r ⊗[T.P] KaehlerDifferential A T.P) :=
    { toFun := fun m ↦
        { toFun := fun ω ↦ contractFiberForms M r (M.step r m) (omegaBackStep (T := T) r ω)
          map_add' := fun _ _ ↦ by simp only [map_add]
          map_smul' := fun b ω ↦ by
            simp only [RingHom.id_apply]
            rw [LinearMap.map_smul (omegaBackStep (T := T) r) b ω]
            change contractFiberForms M r (M.step r m)
              (T.ringStep r b • omegaBackStep (T := T) r ω) = _
            rw [LinearMap.map_smul]
            rfl }
      map_add' := fun m₁ m₂ ↦ by
        ext ω
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
        refine TensorProduct.inductionOn (omegaBackStep (T := T) r ω) (fun b η ↦ ?_)
          (fun x y hx hy ↦ by simp only [map_add, hx, hy]; abel)
        change (b • (M.step r m₁ + M.step r m₂)) ⊗ₜ[T.P] η =
          (b • M.step r m₁) ⊗ₜ[T.P] η + (b • M.step r m₂) ⊗ₜ[T.P] η
        rw [smul_add, TensorProduct.add_tmul]
      map_smul' := fun b m ↦ by
        ext ω
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smulₛₗ]
        refine TensorProduct.inductionOn (omegaBackStep (T := T) r ω) (fun c η ↦ ?_)
          (fun x y hx hy ↦ by simp only [map_add, hx, hy]; rw [smul_add])
        change (c • (T.ringStep r b • M.step r m)) ⊗ₜ[T.P] η =
          T.ringStep r b • ((c • M.step r m) ⊗ₜ[T.P] η)
        rw [smul_comm, TensorProduct.smul_tmul'] }
  (TensorProduct.lift bil).toAddMonoidHom

private theorem formBackStep_tmul_d (r : ℕ) (m : M.level (r+1)) (t : T.P) :
    letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    formBackStep M r (m ⊗ₜ[(T.fiber (r+1)).B] (T.fiber (r+1)).d (T.parameterMap (r+1) t)) =
      M.step r m ⊗ₜ[T.P] KaehlerDifferential.D A T.P t := by
  let _ : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
  let _ : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
  let _ : SMulCommClass T.P (T.fiber r).B (M.level r) :=
    ⟨fun p b m ↦ by
      change T.parameterMap r p • (b • m) = b • (T.parameterMap r p • m)
      rw [smul_comm]⟩
  let _ : Module (T.fiber (r+1)).B ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (T.ringStep r)
  change contractFiberForms M r (M.step r m)
    (omegaBackStep (T := T) r ((T.fiber (r+1)).d (T.parameterMap (r+1) t))) = _
  rw [omegaBackStep_d_parameterMap]
  change ((1 : (T.fiber r).B) • M.step r m) ⊗ₜ[T.P] KaehlerDifferential.D A T.P t = _
  rw [one_smul]

private def kaehlerToOmega (r : ℕ) :
    letI : Module T.P (T.fiber r).Omega := Module.compHom (T.fiber r).Omega (T.parameterMap r)
    KaehlerDifferential A T.P →ₗ[T.P] (T.fiber r).Omega :=
  letI : Module T.P (T.fiber r).Omega := Module.compHom (T.fiber r).Omega (T.parameterMap r)
  letI : Module A (T.fiber r).Omega := Module.compHom (T.fiber r).Omega (algebraMap A (T.fiber r).B)
  letI : IsScalarTower A T.P (T.fiber r).Omega :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let D : Derivation A T.P (T.fiber r).Omega :=
    { toFun := fun t ↦ (T.fiber r).d (T.parameterMap r t)
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun a t ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [map_mul, (T.fiber r).d.leibniz]
        have h0 : (T.fiber r).d (T.parameterMap r (algebraMap A T.P a)) = 0 :=
          (T.fiber r).d.map_ringHom a
        rw [h0, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := by
        change (T.fiber r).d (T.parameterMap r 1) = 0
        rw [map_one, (T.fiber r).d.toDerivation.map_one_eq_zero]
      leibniz' := fun x y ↦ by
        change (T.fiber r).d (T.parameterMap r (x * y)) = _
        rw [map_mul, (T.fiber r).d.leibniz]
        rfl }
  D.liftKaehlerDifferential

private theorem kaehlerToOmega_D (r : ℕ) (t : T.P) :
    letI : Module T.P (T.fiber r).Omega := Module.compHom (T.fiber r).Omega (T.parameterMap r)
    kaehlerToOmega (T := T) r (KaehlerDifferential.D A T.P t) =
      (T.fiber r).d (T.parameterMap r t) := by
  let _ : Module T.P (T.fiber r).Omega := Module.compHom (T.fiber r).Omega (T.parameterMap r)
  let _ : Module A (T.fiber r).Omega := Module.compHom (T.fiber r).Omega (algebraMap A (T.fiber r).B)
  let _ : IsScalarTower A T.P (T.fiber r).Omega :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact Derivation.liftKaehlerDifferential_comp_D _ t

private def levelFormMap (r : ℕ) :
    letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    M.level r ⊗[T.P] KaehlerDifferential A T.P →+
      M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega :=
  letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
  letI : Module T.P (T.fiber r).Omega := Module.compHom (T.fiber r).Omega (T.parameterMap r)
  letI : Module T.P (M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega) :=
    Module.compHom _ (T.parameterMap r)
  let bil : M.level r →ₗ[T.P] KaehlerDifferential A T.P →ₗ[T.P]
      (M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega) :=
    { toFun := fun v ↦
        { toFun := fun ω ↦ v ⊗ₜ[(T.fiber r).B] kaehlerToOmega (T := T) r ω
          map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun p ω ↦ by
            simp only [RingHom.id_apply]
            rw [LinearMap.map_smul (kaehlerToOmega (T := T) r) p ω]
            change v ⊗ₜ[(T.fiber r).B] (T.parameterMap r p • kaehlerToOmega (T := T) r ω) =
              T.parameterMap r p • (v ⊗ₜ[(T.fiber r).B] kaehlerToOmega (T := T) r ω)
            rw [TensorProduct.tmul_smul] }
      map_add' := fun v₁ v₂ ↦ by
        ext ω; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          TensorProduct.add_tmul]
      map_smul' := fun p v ↦ by
        ext ω
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        change (T.parameterMap r p • v) ⊗ₜ[(T.fiber r).B] kaehlerToOmega (T := T) r ω =
          T.parameterMap r p • (v ⊗ₜ[(T.fiber r).B] kaehlerToOmega (T := T) r ω)
        rw [TensorProduct.smul_tmul'] }
  (TensorProduct.lift bil).toAddMonoidHom

private theorem levelFormMap_tmul_D (r : ℕ) (v : M.level r) (t : T.P) :
    letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    levelFormMap M r (v ⊗ₜ[T.P] KaehlerDifferential.D A T.P t) =
      v ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r t) := by
  let _ : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
  let _ : Module T.P (T.fiber r).Omega := Module.compHom (T.fiber r).Omega (T.parameterMap r)
  change v ⊗ₜ[(T.fiber r).B] kaehlerToOmega (T := T) r (KaehlerDifferential.D A T.P t) = _
  rw [kaehlerToOmega_D]

private def projLinearP (r : ℕ) :
    letI : Module T.P M.limit := Module.compHom M.limit T.toCompletion
    letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    M.limit →ₗ[T.P] M.level r :=
  letI : Module T.P M.limit := Module.compHom M.limit T.toCompletion
  letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
  { toFun := M.proj r
    map_add' := map_add (M.proj r)
    map_smul' := fun t m ↦ by
      simp only [RingHom.id_apply]
      change M.proj r (T.toCompletion t • m) = T.parameterMap r t • M.proj r m
      rw [map_smulₛₗ, T.scalarProjection_toCompletion] }

private def stepLinearP (r : ℕ) :
    letI : Module T.P (M.level (r+1)) := Module.compHom (M.level (r+1)) (T.parameterMap (r+1))
    letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    M.level (r+1) →ₗ[T.P] M.level r :=
  letI : Module T.P (M.level (r+1)) := Module.compHom (M.level (r+1)) (T.parameterMap (r+1))
  letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
  { toFun := M.step r
    map_add' := map_add (M.step r)
    map_smul' := fun t m ↦ by
      simp only [RingHom.id_apply]
      change M.step r (T.parameterMap (r+1) t • m) = T.parameterMap r t • M.step r m
      rw [map_smulₛₗ, ringStep_parameterMap] }

private theorem formBackStep_comp_levelFormMap (r : ℕ)
    (y : letI : Module T.P (M.level (r+1)) := Module.compHom (M.level (r+1)) (T.parameterMap (r+1))
         M.level (r+1) ⊗[T.P] KaehlerDifferential A T.P) :
    letI : Module T.P (M.level (r+1)) := Module.compHom (M.level (r+1)) (T.parameterMap (r+1))
    letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    formBackStep M r (levelFormMap M (r+1) y) =
      (stepLinearP M r).rTensor (KaehlerDifferential A T.P) y := by
  let _ : Module T.P (M.level (r+1)) := Module.compHom (M.level (r+1)) (T.parameterMap (r+1))
  let _ : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
  refine TensorProduct.inductionOn y (fun v ω ↦ ?_)
    (fun x₁ x₂ hx₁ hx₂ ↦ by simp only [map_add, hx₁, hx₂])
  have hω : ω ∈ Submodule.span T.P (Set.range (KaehlerDifferential.D A T.P)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction generalizing v with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    rw [levelFormMap_tmul_D, formBackStep_tmul_d, LinearMap.rTensor_tmul]
    rfl
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x₁ x₂ _ _ hx₁ hx₂ => simp only [TensorProduct.tmul_add, map_add, hx₁, hx₂]
  | smul p x _ hx =>
    rw [← TensorProduct.smul_tmul]
    exact hx (p • v)

private theorem levelFormMap_comp_formBackStep (r : ℕ)
    (u : M.level (r+1) ⊗[(T.fiber (r+1)).B] (T.fiber (r+1)).Omega) :
    letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    levelFormMap M r (formBackStep M r u) = M.formStep r u := by
  let _ : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
  exact DFunLike.congr_fun (tensor_omega_addMonoidHom_ext_P (T := T)
    (f := (levelFormMap M r).comp (formBackStep M r)) (g := M.formStep r) fun m t ↦ by
    simp only [AddMonoidHom.comp_apply]
    rw [formBackStep_tmul_d, levelFormMap_tmul_D, M.formStep_tmul_d, ringStep_parameterMap]) u

private theorem tensor_limit_fin_comparison (n : ℕ) :
    letI : Module T.P M.limit := Module.compHom M.limit T.toCompletion
    letI : ∀ r, Module T.P (M.level r) := fun r ↦ Module.compHom (M.level r) (T.parameterMap r)
    (∀ z : M.limit ⊗[T.P] (Fin n → T.P),
      (∀ r, (projLinearP M r).rTensor (Fin n → T.P) z = 0) → z = 0) ∧
    (∀ y : ∀ r, M.level r ⊗[T.P] (Fin n → T.P),
      (∀ r, (stepLinearP M r).rTensor (Fin n → T.P) (y (r+1)) = y r) →
      ∃ z : M.limit ⊗[T.P] (Fin n → T.P),
        ∀ r, (projLinearP M r).rTensor (Fin n → T.P) z = y r) := by
  let _ : Module T.P M.limit := Module.compHom M.limit T.toCompletion
  let _ : ∀ r, Module T.P (M.level r) := fun r ↦ Module.compHom (M.level r) (T.parameterMap r)
  let eLim : M.limit ⊗[T.P] (Fin n → T.P) ≃ₗ[T.P] (Fin n → M.limit) :=
    (TensorProduct.piRight T.P T.P M.limit (fun _ : Fin n ↦ T.P)).trans
      (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.rid T.P M.limit)
  let eLev : ∀ r, M.level r ⊗[T.P] (Fin n → T.P) ≃ₗ[T.P] (Fin n → M.level r) := fun r ↦
    (TensorProduct.piRight T.P T.P (M.level r) (fun _ : Fin n ↦ T.P)).trans
      (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.rid T.P (M.level r))
  have heProj : ∀ r (z : M.limit ⊗[T.P] (Fin n → T.P)) (i : Fin n),
      eLev r ((projLinearP M r).rTensor (Fin n → T.P) z) i = M.proj r (eLim z i) := by
    intro r z i
    refine TensorProduct.inductionOn z (fun m f ↦ ?_)
      (fun x₁ x₂ hx₁ hx₂ ↦ by simp only [map_add, Pi.add_apply, hx₁, hx₂])
    simp only [LinearMap.rTensor_tmul, eLev, eLim, LinearEquiv.trans_apply,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      LinearEquiv.piCongrRight_apply, TensorProduct.rid_tmul]
    exact ((projLinearP M r).map_smul (f i) m).symm
  have heStep : ∀ r (w : M.level (r+1) ⊗[T.P] (Fin n → T.P)) (i : Fin n),
      eLev r ((stepLinearP M r).rTensor (Fin n → T.P) w) i = M.step r (eLev (r+1) w i) := by
    intro r w i
    refine TensorProduct.inductionOn w (fun m f ↦ ?_)
      (fun x₁ x₂ hx₁ hx₂ ↦ by simp only [map_add, Pi.add_apply, hx₁, hx₂])
    simp only [LinearMap.rTensor_tmul, eLev, LinearEquiv.trans_apply,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      LinearEquiv.piCongrRight_apply, TensorProduct.rid_tmul]
    exact ((stepLinearP M r).map_smul (f i) m).symm
  constructor
  · intro z hz
    apply eLim.injective
    ext i
    rw [map_zero, Pi.zero_apply]
    refine M.separated _ 0 fun r ↦ ?_
    rw [map_zero, ← heProj r z i, hz r, map_zero, Pi.zero_apply]
  · intro y hy
    have hcompat : ∀ i r, M.step r (eLev (r+1) (y (r+1)) i) = eLev r (y r) i := fun i r ↦ by
      rw [← heStep r (y (r+1)) i, hy r]
    choose m hm using fun i ↦ M.lift (fun r ↦ eLev r (y r) i) (hcompat i)
    refine ⟨eLim.symm m, fun r ↦ (eLev r).injective (funext fun i ↦ ?_)⟩
    rw [heProj, eLim.apply_symm_apply, hm i r]

end

/-- Paper: GB (3.2.2), p. 11. The canonical map from the ordinary tensor
with presentation differentials identifies it with all compatible families of
finite PD one-forms. Here tensor associativity writes M ⊗_D̂ (D̂ ⊗_P Ω¹) as
M ⊗_P Ω¹. Also ADI (A.3.9), p. 111. -/
theorem tensorForms_comparison :
    letI : Module T.P M.limit := Module.compHom M.limit T.toCompletion
    ∃! p : M.limit ⊗[T.P] (KaehlerDifferential A T.P) →+
        (∀ r, M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega),
      (∀ (m : M.limit) (t : T.P) r, p (m ⊗ₜ[T.P] KaehlerDifferential.D A T.P t) r =
        M.proj r m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r t)) ∧
      Function.Injective p ∧ ∀ x, x ∈ Set.range p ↔ ∀ r, M.formStep r (x (r+1)) = x r := by
  let _ : Module T.P M.limit := Module.compHom M.limit T.toCompletion
  let _ : ∀ r, Module T.P (M.level r) := fun r ↦ Module.compHom (M.level r) (T.parameterMap r)
  let p : M.limit ⊗[T.P] KaehlerDifferential A T.P →+
      (∀ r, M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega) :=
    AddMonoidHom.pi fun r ↦
      (levelFormMap M r).comp ((projLinearP M r).rTensor (KaehlerDifferential A T.P)).toAddMonoidHom
  have hp_gen : ∀ (m : M.limit) (t : T.P) r,
      p (m ⊗ₜ[T.P] KaehlerDifferential.D A T.P t) r =
        M.proj r m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r t) := fun m t r ↦ by
    change levelFormMap M r ((projLinearP M r).rTensor _ (m ⊗ₜ[T.P] KaehlerDifferential.D A T.P t)) = _
    rw [LinearMap.rTensor_tmul]
    exact levelFormMap_tmul_D M r (M.proj r m) t
  have hp_ext : ∀ q : M.limit ⊗[T.P] KaehlerDifferential A T.P →+
      (∀ r, M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega),
      (∀ m t r, q (m ⊗ₜ[T.P] KaehlerDifferential.D A T.P t) r =
        M.proj r m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r t)) → q = p := by
    intro q hq
    ext z r
    refine TensorProduct.inductionOn z (fun m ω ↦ ?_)
      (fun x₁ x₂ hx₁ hx₂ ↦ by simp only [map_add, Pi.add_apply, hx₁, hx₂])
    have hω : ω ∈ Submodule.span T.P (Set.range (KaehlerDifferential.D A T.P)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction generalizing m with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact (hq m t r).trans (hp_gen m t r).symm
    | zero => simp only [TensorProduct.tmul_zero, map_zero, Pi.zero_apply]
    | add x₁ x₂ _ _ hx₁ hx₂ => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hx₁, hx₂]
    | smul c x _ hx =>
      rw [← TensorProduct.smul_tmul]
      exact hx (c • m)
  obtain ⟨n, π, ι, _, _, hπι⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective T.P (KaehlerDifferential A T.P)
  obtain ⟨hfin_inj, hfin_surj⟩ := tensor_limit_fin_comparison M n
  have hlim_inj : ∀ z : M.limit ⊗[T.P] KaehlerDifferential A T.P,
      (∀ r, (projLinearP M r).rTensor (KaehlerDifferential A T.P) z = 0) → z = 0 := by
    intro z hz
    have hιz : ι.lTensor M.limit z = 0 := hfin_inj _ fun r ↦ by
      have hcomm : (projLinearP M r).rTensor (Fin n → T.P) (ι.lTensor M.limit z) =
          ι.lTensor (M.level r) ((projLinearP M r).rTensor (KaehlerDifferential A T.P) z) := by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
          LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
      rw [hcomm, hz r, map_zero]
    have hid : π.lTensor M.limit (ι.lTensor M.limit z) = z := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hπι, LinearMap.lTensor_id,
        LinearMap.id_apply]
    rw [← hid, hιz, map_zero]
  have hlim_surj : ∀ y : ∀ r, M.level r ⊗[T.P] KaehlerDifferential A T.P,
      (∀ r, (stepLinearP M r).rTensor (KaehlerDifferential A T.P) (y (r+1)) = y r) →
      ∃ z : M.limit ⊗[T.P] KaehlerDifferential A T.P,
        ∀ r, (projLinearP M r).rTensor (KaehlerDifferential A T.P) z = y r := by
    intro y hy
    have hcompat : ∀ r, (stepLinearP M r).rTensor (Fin n → T.P)
        (ι.lTensor (M.level (r+1)) (y (r+1))) = ι.lTensor (M.level r) (y r) := fun r ↦ by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
        LinearMap.comp_apply, hy r]
    obtain ⟨w, hw⟩ := hfin_surj (fun r ↦ ι.lTensor (M.level r) (y r)) hcompat
    refine ⟨π.lTensor M.limit w, fun r ↦ ?_⟩
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply, hw r, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hπι,
      LinearMap.lTensor_id, LinearMap.id_apply]
  have hback_p : ∀ (z : M.limit ⊗[T.P] KaehlerDifferential A T.P) (r : ℕ),
      formBackStep M r (p z (r+1)) = (projLinearP M r).rTensor (KaehlerDifferential A T.P) z := by
    intro z r
    change formBackStep M r (levelFormMap M (r+1) ((projLinearP M (r+1)).rTensor _ z)) = _
    rw [formBackStep_comp_levelFormMap, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have hcomp : (stepLinearP M r).comp (projLinearP M (r+1)) = projLinearP M r :=
      LinearMap.ext fun m ↦ M.compat r m
    rw [hcomp]
  have hp_inj : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    refine hlim_inj z fun r ↦ ?_
    rw [← hback_p z r, hz, Pi.zero_apply, map_zero]
  have hp_range : ∀ x, x ∈ Set.range p ↔ ∀ r, M.formStep r (x (r+1)) = x r := by
    intro x
    constructor
    · rintro ⟨z, rfl⟩ r
      rw [← levelFormMap_comp_formBackStep M r (p z (r+1)), hback_p z r]
      rfl
    · intro hx
      let y : ∀ r, M.level r ⊗[T.P] KaehlerDifferential A T.P :=
        fun r ↦ formBackStep M r (x (r+1))
      have hy : ∀ r, (stepLinearP M r).rTensor (KaehlerDifferential A T.P) (y (r+1)) = y r := by
        intro r
        dsimp only [y]
        rw [← formBackStep_comp_levelFormMap, levelFormMap_comp_formBackStep, hx (r+1)]
      obtain ⟨z, hz⟩ := hlim_surj y hy
      refine ⟨z, funext fun r ↦ ?_⟩
      change levelFormMap M r ((projLinearP M r).rTensor _ z) = x r
      rw [hz r]
      dsimp only [y]
      rw [levelFormMap_comp_formBackStep, hx r]
  exact ⟨p, ⟨hp_gen, hp_inj, hp_range⟩, fun q hq ↦ hp_ext q hq.1⟩

/-- Paper: ADI Definition A.3.2.11, p. 112. At printed level n the factorial
submodule is the image of multiplication by n! on M_n. -/
@[expose] def factorialMultiples (r : ℕ) : Submodule (T.fiber r).B (M.level r) :=
  LinearMap.range ((r+1).factorial • (LinearMap.id : M.level r →ₗ[(T.fiber r).B] M.level r))

end CrystalPresentation.ModuleSystem

/-- Paper: GB Definition 3.2.1, p. 11. A continuous connection on the limit.
Equation (3.2.2) identifies its target with compatible families of finite PD
one-forms. Continuity is expressed in the projection-kernel neighborhood basis.
The product rule at each projection includes all completed scalars and implies
linearity over A since the PD derivations vanish on A. -/
structure Connection (M : T.ModuleSystem) where
  eval : ∀ r, M.limit →+ M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega
  compat : ∀ r m, M.formStep r (eval (r+1) m) = eval r m
  continuous : ∀ r, ∃ s, ∀ m, M.proj s m = 0 → eval r m = 0
  leibniz : ∀ r (a : T.CompletedRing) (m : M.limit),
    eval r (a • m) = M.proj r m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.scalarProjection r a) +
      T.scalarProjection r a • eval r m

namespace Connection
variable {M : T.ModuleSystem} (c : Connection M)

/-- Paper: GB Definition 3.2.1, p. 11. A family of additive maps is exactly
one completed connection when it is compatible, continuous in the projection
topology, and satisfies the scalar Leibniz identity at every level. -/
theorem existsUnique_iff (g : ∀ r, M.limit →+ M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega) :
    (∃! c : Connection M, c.eval = g) ↔
      (∀ r m, M.formStep r (g (r+1) m) = g r m) ∧
      (∀ r, ∃ s, ∀ m, M.proj s m = 0 → g r m = 0) ∧
      ∀ r (a : T.CompletedRing) (m : M.limit),
        g r (a • m) = M.proj r m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.scalarProjection r a) +
          T.scalarProjection r a • g r m := by
  constructor
  · rintro ⟨c, rfl, -⟩
    exact ⟨c.compat, c.continuous, c.leibniz⟩
  · rintro ⟨hcompat, hcont, hleib⟩
    refine ⟨⟨g, hcompat, hcont, hleib⟩, rfl, ?_⟩
    rintro ⟨e, _, _, _⟩ rfl
    rfl

/-- Paper: GB Definition 3.2.3, p. 11. At each positive level the projection of
the connection factors through an actual connection with values in PD differentials. -/
@[expose] def IsCartesian : Prop :=
  ∀ r, ∃ cₙ : TauCeti.ModuleConnection (T.fiber r).d.toDerivation (M.level r),
    ∀ m, cₙ (M.proj r m) = c.eval r m

/-- Paper: GB Definition 3.2.1, p. 11. The projection of the completed
connection respects scalar multiplication by the prescribed base ring. -/
theorem eval_base_smul (r : ℕ) (a : A) (m : M.limit) :
    c.eval r (a • m) = algebraMap A (T.fiber r).B a • c.eval r m := by
  rw [M.base_smul a m, c.leibniz, T.scalarProjection_toCompletion]
  have hd : (T.fiber r).d (T.parameterMap r (algebraMap A T.P a)) = 0 :=
    (T.fiber r).d.map_ringHom a
  rw [hd, TensorProduct.tmul_zero, zero_add]
  rfl

section

private def frameEquiv (q : T.Frame) : KaehlerDifferential A T.P ≃ₗ[T.P] (Fin q.dim → T.P) :=
  letI : Algebra (MvPolynomial (Fin q.dim) A) T.P :=
    (MvPolynomial.aeval (R := A) q.coord).toRingHom.toAlgebra
  letI : IsScalarTower A (MvPolynomial (Fin q.dim) A) T.P :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (MvPolynomial.aeval_C _ a).symm
  letI : Algebra.Etale (MvPolynomial (Fin q.dim) A) T.P := q.etale
  let e₁ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial (Fin q.dim) A) T.P
  let e₂ := (KaehlerDifferential.mvPolynomialBasis A (Fin q.dim)).equivFun
  let e₃ : T.P ⊗[MvPolynomial (Fin q.dim) A] (Fin q.dim → MvPolynomial (Fin q.dim) A) ≃ₗ[T.P]
      (Fin q.dim → T.P) :=
    (TensorProduct.piRight (MvPolynomial (Fin q.dim) A) T.P T.P
      (fun _ : Fin q.dim ↦ MvPolynomial (Fin q.dim) A)).trans
      (LinearEquiv.piCongrRight fun _ ↦
        TensorProduct.AlgebraTensorModule.rid (MvPolynomial (Fin q.dim) A) T.P T.P)
  e₁.symm.trans ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T.P T.P) e₂).trans e₃)

private theorem frameEquiv_D_coord (q : T.Frame) (j : Fin q.dim) :
    frameEquiv (T := T) q (KaehlerDifferential.D A T.P (q.coord j)) = Pi.single j 1 := by
  let _ : Algebra (MvPolynomial (Fin q.dim) A) T.P :=
    (MvPolynomial.aeval (R := A) q.coord).toRingHom.toAlgebra
  let _ : IsScalarTower A (MvPolynomial (Fin q.dim) A) T.P :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (MvPolynomial.aeval_C _ a).symm
  have _ : Algebra.Etale (MvPolynomial (Fin q.dim) A) T.P := q.etale
  have hcoord : q.coord j = algebraMap (MvPolynomial (Fin q.dim) A) T.P (MvPolynomial.X j) :=
    (MvPolynomial.aeval_X q.coord j).symm
  ext k
  unfold frameEquiv
  simp only [LinearEquiv.trans_apply]
  rw [hcoord, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp only [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply,
    Module.Basis.equivFun_apply, KaehlerDifferential.mvPolynomialBasis_repr_D_X,
    Finsupp.single_apply, Pi.single_apply]
  by_cases h : k = j
  · subst h
    simp only [↓reduceIte]
    change TensorProduct.AlgebraTensorModule.rid (MvPolynomial (Fin q.dim) A) T.P T.P (1 ⊗ₜ 1) = 1
    simp only [TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]
  · simp only [h, Ne.symm h, ↓reduceIte]
    change TensorProduct.AlgebraTensorModule.rid (MvPolynomial (Fin q.dim) A) T.P T.P (1 ⊗ₜ 0) = 0
    rw [TensorProduct.tmul_zero, map_zero]

private theorem frameEquiv_symm_apply (q : T.Frame) (f : Fin q.dim → T.P) :
    (frameEquiv (T := T) q).symm f = ∑ j, f j • KaehlerDifferential.D A T.P (q.coord j) := by
  apply (frameEquiv (T := T) q).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  ext k
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, frameEquiv_D_coord, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem kaehler_eq_sum_frame (q : T.Frame) (ω : KaehlerDifferential A T.P) :
    ω = ∑ j, frameEquiv (T := T) q ω j • KaehlerDifferential.D A T.P (q.coord j) := by
  rw [← frameEquiv_symm_apply, LinearEquiv.symm_apply_apply]

private def tensorFrameEquiv (q : T.Frame) (N : Type*) [AddCommGroup N] [Module T.P N] :
    N ⊗[T.P] KaehlerDifferential A T.P ≃ₗ[T.P] (Fin q.dim → N) :=
  (LinearEquiv.lTensor N (frameEquiv (T := T) q)).trans
    ((TensorProduct.piRight T.P T.P N (fun _ : Fin q.dim ↦ T.P)).trans
      (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.rid T.P N))

private theorem tensorFrameEquiv_tmul (q : T.Frame) (N : Type*) [AddCommGroup N] [Module T.P N]
    (n : N) (ω : KaehlerDifferential A T.P) (j : Fin q.dim) :
    tensorFrameEquiv (T := T) q N (n ⊗ₜ[T.P] ω) j = frameEquiv (T := T) q ω j • n := by
  simp only [tensorFrameEquiv, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply,
    TensorProduct.rid_tmul]

private theorem tensorFrameEquiv_symm_apply (q : T.Frame) (N : Type*) [AddCommGroup N]
    [Module T.P N] (v : Fin q.dim → N) :
    (tensorFrameEquiv (T := T) q N).symm v =
      ∑ j, v j ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord j) := by
  apply (tensorFrameEquiv (T := T) q N).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  ext k
  simp only [Finset.sum_apply, tensorFrameEquiv_tmul, frameEquiv_D_coord, Pi.single_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem tensorFrameEquiv_rTensor (q : T.Frame) {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module T.P N₁] [AddCommGroup N₂] [Module T.P N₂]
    (φ : N₁ →ₗ[T.P] N₂) (z : N₁ ⊗[T.P] KaehlerDifferential A T.P) (j : Fin q.dim) :
    tensorFrameEquiv (T := T) q N₂ (φ.rTensor (KaehlerDifferential A T.P) z) j =
      φ (tensorFrameEquiv (T := T) q N₁ z j) := by
  refine TensorProduct.inductionOn z (fun n ω ↦ ?_)
    (fun x y hx hy ↦ by simp only [map_add, Pi.add_apply, hx, hy])
  rw [LinearMap.rTensor_tmul, tensorFrameEquiv_tmul, tensorFrameEquiv_tmul, map_smul]

private theorem formBackStep_tensorComparison (M : T.ModuleSystem)
    (p : letI : Module T.P M.limit := Module.compHom M.limit T.toCompletion
         M.limit ⊗[T.P] KaehlerDifferential A T.P →+
           ∀ r, M.level r ⊗[(T.fiber r).B] (T.fiber r).Omega)
    (hp : letI : Module T.P M.limit := Module.compHom M.limit T.toCompletion
          ∀ (m : M.limit) (t : T.P) r,
            p (m ⊗ₜ[T.P] KaehlerDifferential.D A T.P t) r =
              M.proj r m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r t))
    (r : ℕ)
    (z : letI : Module T.P M.limit := Module.compHom M.limit T.toCompletion
         M.limit ⊗[T.P] KaehlerDifferential A T.P) :
    letI : Module T.P M.limit := Module.compHom M.limit T.toCompletion
    letI : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    M.formBackStep r (p z (r+1)) = (M.projLinearP r).rTensor (KaehlerDifferential A T.P) z := by
  let _ : Module T.P M.limit := Module.compHom M.limit T.toCompletion
  let _ : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
  refine TensorProduct.inductionOn z (fun m ω ↦ ?_)
    (fun x y hx hy ↦ by simp only [map_add, Pi.add_apply, hx, hy])
  have hω : ω ∈ Submodule.span T.P (Set.range (KaehlerDifferential.D A T.P)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction generalizing m with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    rw [hp m t (r+1), M.formBackStep_tmul_d, M.compat r m, LinearMap.rTensor_tmul]
    rfl
  | zero => simp only [TensorProduct.tmul_zero, map_zero, Pi.zero_apply]
  | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hx, hy]
  | smul a x _ hx =>
    rw [← TensorProduct.smul_tmul]
    exact hx (a • m)

end

/-- Paper: ADI Definition A.3.2.8, p. 112. In a fixed étale chart the unique
continuous component operators expand the connection in the basis dt_j. The
expansion is tested in every finite PD quotient, where the dt_j may be dependent. -/
theorem existsUnique_components (q : T.Frame) :
    ∃! θ : Fin q.dim → M.limit →ₗ[A] M.limit,
      (∀ j r, ∃ s, ∀ m, M.proj s m = 0 → M.proj r (θ j m) = 0) ∧
      ∀ r m, c.eval r m = ∑ j,
        M.proj r (θ j m) ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r (q.coord j)) := by
  let _ : Module T.P M.limit := Module.compHom M.limit T.toCompletion
  obtain ⟨p, ⟨hp_gen, hp_inj, hp_range⟩, _⟩ := M.tensorForms_comparison
  have hlift : ∀ m : M.limit, ∃ z : M.limit ⊗[T.P] KaehlerDifferential A T.P,
      p z = fun r ↦ c.eval r m := fun m ↦
    (hp_range (fun r ↦ c.eval r m)).mpr (fun r ↦ c.compat r m)
  let Z : M.limit → M.limit ⊗[T.P] KaehlerDifferential A T.P := fun m ↦ (hlift m).choose
  have hZ : ∀ m r, p (Z m) r = c.eval r m := fun m r ↦ congrFun (hlift m).choose_spec r
  have hZ_add : ∀ m₁ m₂, Z (m₁ + m₂) = Z m₁ + Z m₂ := fun m₁ m₂ ↦ hp_inj (funext fun r ↦ by
    rw [map_add, Pi.add_apply, hZ, hZ, hZ, map_add])
  have hp_base_smul : ∀ (a : A) (z : M.limit ⊗[T.P] KaehlerDifferential A T.P) (r : ℕ),
      p (algebraMap A T.P a • z) r = algebraMap A (T.fiber r).B a • p z r := by
    intro a z r
    refine TensorProduct.inductionOn z (fun m ω ↦ ?_)
      (fun x y hx hy ↦ by simp only [smul_add, map_add, Pi.add_apply, hx, hy])
    have hω : ω ∈ Submodule.span T.P (Set.range (KaehlerDifferential.D A T.P)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction generalizing m with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      rw [TensorProduct.smul_tmul', hp_gen, hp_gen]
      change M.proj r (T.toCompletion (algebraMap A T.P a) • m) ⊗ₜ[(T.fiber r).B] _ = _
      rw [map_smulₛₗ, T.scalarProjection_toCompletion, TensorProduct.smul_tmul']
      rfl
    | zero => simp only [TensorProduct.tmul_zero, smul_zero, map_zero, Pi.zero_apply]
    | add x y _ _ hx hy =>
      simp only [TensorProduct.tmul_add, smul_add, map_add, Pi.add_apply, hx, hy]
    | smul b x _ hx =>
      rw [← TensorProduct.smul_tmul]
      exact hx (b • m)
  have hZ_smul : ∀ (a : A) (m : M.limit), Z (a • m) = algebraMap A T.P a • Z m := fun a m ↦
    hp_inj (funext fun r ↦ by rw [hZ, c.eval_base_smul, hp_base_smul, hZ])
  let θ : Fin q.dim → M.limit →ₗ[A] M.limit := fun j ↦
    { toFun := fun m ↦ tensorFrameEquiv (T := T) q M.limit (Z m) j
      map_add' := fun m₁ m₂ ↦ by rw [hZ_add, map_add, Pi.add_apply]
      map_smul' := fun a m ↦ by
        simp only [RingHom.id_apply]
        rw [hZ_smul, map_smul, Pi.smul_apply]
        exact (M.base_smul a _).symm }
  have hθ_cont : ∀ j r, ∃ s, ∀ m, M.proj s m = 0 → M.proj r (θ j m) = 0 := by
    intro j r
    let _ : Module T.P (M.level r) := Module.compHom (M.level r) (T.parameterMap r)
    obtain ⟨s, hs⟩ := c.continuous (r+1)
    refine ⟨s, fun m hm ↦ ?_⟩
    have h0 : p (Z m) (r+1) = 0 := (hZ m (r+1)).trans (hs m hm)
    have hback := formBackStep_tensorComparison M p hp_gen r (Z m)
    rw [h0, map_zero] at hback
    have hcoord := tensorFrameEquiv_rTensor (T := T) q (M.projLinearP r) (Z m) j
    rw [← hback, map_zero, Pi.zero_apply] at hcoord
    exact hcoord.symm
  have hθ_sum : ∀ r m, c.eval r m = ∑ j,
      M.proj r (θ j m) ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r (q.coord j)) := by
    intro r m
    have hZeq : Z m = ∑ j, θ j m ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord j) := by
      rw [← tensorFrameEquiv_symm_apply]
      exact ((tensorFrameEquiv (T := T) q M.limit).symm_apply_apply (Z m)).symm
    rw [← hZ m r, hZeq, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ hp_gen (θ j m) (q.coord j) r
  refine ⟨θ, ⟨hθ_cont, hθ_sum⟩, fun θ' hθ' ↦ ?_⟩
  funext j
  ext m
  have hp_eq : p (∑ i, θ' i m ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord i)) = p (Z m) := by
    funext r
    rw [map_sum, Finset.sum_apply, hZ m r, hθ'.2 r m]
    exact Finset.sum_congr rfl fun i _ ↦ hp_gen (θ' i m) (q.coord i) r
  have hz_eq := hp_inj hp_eq
  rw [← tensorFrameEquiv_symm_apply] at hz_eq
  have := congrArg (fun x ↦ tensorFrameEquiv (T := T) q M.limit x j) hz_eq
  rw [LinearEquiv.apply_symm_apply] at this
  exact this

/-- Paper: ADI Definition A.3.2.8, p. 112. Coefficients of the completed connection. -/
@[expose] def component (q : T.Frame) : Fin q.dim → M.limit →ₗ[A] M.limit :=
  (c.existsUnique_components q).exists.choose

/-- Paper: ADI (A.3.12), p. 112. The component expansion recovers the connection. -/
theorem eval_eq_sum (q : T.Frame) (r : ℕ) (m : M.limit) :
    c.eval r m = ∑ j,
      M.proj r (c.component q j m) ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r (q.coord j)) :=
  (c.existsUnique_components q).exists.choose_spec.2 r m

/-- Paper: GB Definition 3.2.5, p. 12. In the exterior basis the covariant differential
on a coefficient array is the alternating sum of the component operators, omitting
one index at a time. Strictly increasing index lists parametrize the exterior basis. -/
@[expose] def formDifferential (q : T.Frame) (k : ℕ) :
    ((Fin k ↪o Fin q.dim) → M.limit) →ₗ[A] ((Fin (k+1) ↪o Fin q.dim) → M.limit) :=
  LinearMap.pi fun I ↦ ∑ i : Fin (k+1), ((-1 : ℤ) ^ (i : ℕ)) •
    ((c.component q (I i)).comp (LinearMap.proj (i.succAboveOrderEmb.trans I)))

/-- Paper: GB Definition 3.2.5, p. 12. The curvature in degree two vanishes. -/
@[expose] def IsIntegrable (q : T.Frame) : Prop :=
  (c.formDifferential q 1).comp (c.formDifferential q 0) = 0

/-- Paper: ADI Lemma A.3.2.9, p. 112. The coefficients of curvature are the
pairwise commutators of the component operators. -/
theorem isIntegrable_iff_commute (q : T.Frame) :
    c.IsIntegrable q ↔ ∀ i j, Function.Commute (c.component q i) (c.component q j) := by
  let e₀ : Fin 0 ↪o Fin q.dim :=
    ⟨⟨Fin.elim0, fun a _ ↦ a.elim0⟩, fun {a} _ ↦ a.elim0⟩
  have he₀ : ∀ g : Fin 0 ↪o Fin q.dim, g = e₀ := fun g ↦
    RelEmbedding.ext fun a ↦ a.elim0
  have heval : ∀ (f : (Fin 0 ↪o Fin q.dim) → M.limit) (I : Fin 2 ↪o Fin q.dim),
      ((c.formDifferential q 1).comp (c.formDifferential q 0)) f I =
        c.component q (I 0) (c.component q (I 1) (f e₀)) -
          c.component q (I 1) (c.component q (I 0) (f e₀)) := by
    intro f I
    simp only [LinearMap.comp_apply, formDifferential, LinearMap.pi_apply, LinearMap.coe_sum,
      LinearMap.smul_apply, LinearMap.proj_apply, Finset.sum_apply, RelEmbedding.coe_trans,
      Function.comp_apply, Fin.coe_succAboveOrderEmb]
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul]
    have h01 : Fin.succAbove (0 : Fin 2) (0 : Fin 1) = 1 := rfl
    have h10 : Fin.succAbove (1 : Fin 2) (0 : Fin 1) = 0 := rfl
    rw [h01, h10, he₀ ((0 : Fin 1).succAboveOrderEmb.trans ((0 : Fin 2).succAboveOrderEmb.trans I)),
      he₀ ((0 : Fin 1).succAboveOrderEmb.trans ((1 : Fin 2).succAboveOrderEmb.trans I)),
      sub_eq_add_neg]
  constructor
  · intro h i j m
    rcases lt_trichotomy i j with hij | rfl | hji
    · let I : Fin 2 ↪o Fin q.dim :=
        OrderEmbedding.ofStrictMono ![i, j] fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp_all
      have h0 : ((c.formDifferential q 1).comp (c.formDifferential q 0)) (fun _ ↦ m) I = 0 := by
        rw [h]; rfl
      rw [heval] at h0
      exact sub_eq_zero.mp h0
    · rfl
    · let I : Fin 2 ↪o Fin q.dim :=
        OrderEmbedding.ofStrictMono ![j, i] fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp_all
      have h0 : ((c.formDifferential q 1).comp (c.formDifferential q 0)) (fun _ ↦ m) I = 0 := by
        rw [h]; rfl
      rw [heval] at h0
      exact (sub_eq_zero.mp h0).symm
  · intro h
    refine LinearMap.ext fun f ↦ funext fun I ↦ ?_
    rw [heval, h (I 0) (I 1) (f e₀), sub_self]
    rfl

section

private theorem wedge_diag_eq_zero (X : Cris S) (α : X.Omega) :
    X.wedge ![α, α] = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨![α, α], ⟨0, 1, by decide, rfl⟩, rfl⟩)

private theorem wedge_swap (X : Cris S) (α β : X.Omega) :
    X.wedge ![α, β] = - X.wedge ![β, α] := by
  have h1 : PiTensorProduct.tprod X.B ![α + β, α + β] =
      PiTensorProduct.tprod X.B ![α, α + β] + PiTensorProduct.tprod X.B ![β, α + β] := by
    have heq : ![α + β, α + β] = Function.update ![α, α + β] 0 (α + β) := by
      ext i; fin_cases i <;> rfl
    have heq0 : ![α, α + β] = Function.update ![α, α + β] 0 α := by
      ext i; fin_cases i <;> rfl
    have heq1 : ![β, α + β] = Function.update ![α, α + β] 0 β := by
      ext i; fin_cases i <;> rfl
    rw [heq, (PiTensorProduct.tprod X.B).map_update_add, ← heq0, ← heq1]
  have h2 : PiTensorProduct.tprod X.B ![α, α + β] =
      PiTensorProduct.tprod X.B ![α, α] + PiTensorProduct.tprod X.B ![α, β] := by
    have heq : ![α, α + β] = Function.update ![α, α] 1 (α + β) := by
      ext i; fin_cases i <;> rfl
    have heq0 : ![α, α] = Function.update ![α, α] 1 α := by
      ext i; fin_cases i <;> rfl
    have heq1 : ![α, β] = Function.update ![α, α] 1 β := by
      ext i; fin_cases i <;> rfl
    rw [heq, (PiTensorProduct.tprod X.B).map_update_add, ← heq0, ← heq1]
  have h3 : PiTensorProduct.tprod X.B ![β, α + β] =
      PiTensorProduct.tprod X.B ![β, α] + PiTensorProduct.tprod X.B ![β, β] := by
    have heq : ![β, α + β] = Function.update ![β, α] 1 (α + β) := by
      ext i; fin_cases i <;> rfl
    have heq0 : ![β, α] = Function.update ![β, α] 1 α := by
      ext i; fin_cases i <;> rfl
    have heq1 : ![β, β] = Function.update ![β, α] 1 β := by
      ext i; fin_cases i <;> rfl
    rw [heq, (PiTensorProduct.tprod X.B).map_update_add, ← heq0, ← heq1]
  have h0 : X.wedge ![α + β, α + β] = 0 := wedge_diag_eq_zero X (α + β)
  change (X.alternatingRelations 2).mkQ (PiTensorProduct.tprod X.B ![α + β, α + β]) = 0 at h0
  rw [h1, h2, h3, map_add, map_add, map_add] at h0
  change (X.wedge ![α, α] + X.wedge ![α, β]) + (X.wedge ![β, α] + X.wedge ![β, β]) = 0 at h0
  rw [wedge_diag_eq_zero, wedge_diag_eq_zero, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

private theorem double_sum_split {d : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d → Fin d → G) :
    (∑ j : Fin d, ∑ i : Fin d, a i j) =
      (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
        (a p.1 p.2 + a p.2 p.1)) + ∑ i : Fin d, a i i := by
  rw [Finset.sum_comm]
  rw [show (∑ i : Fin d, ∑ j : Fin d, a i j) = ∑ p : Fin d × Fin d, a p.1 p.2 from
    (Fintype.sum_prod_type (fun p : Fin d × Fin d ↦ a p.1 p.2)).symm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin d × Fin d ↦ p.1 < p.2)]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun p : Fin d × Fin d ↦ ¬ p.1 < p.2) (fun p : Fin d × Fin d ↦ p.2 < p.1)]
  have hswap :
      (∑ p ∈ (Finset.univ.filter fun p : Fin d × Fin d ↦ ¬ p.1 < p.2).filter
          (fun p : Fin d × Fin d ↦ p.2 < p.1), a p.1 p.2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), a p.2 p.1 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨not_lt.mpr hp.le, hp⟩
    · intro p _; rfl
  have hdiag :
      (∑ p ∈ (Finset.univ.filter fun p : Fin d × Fin d ↦ ¬ p.1 < p.2).filter
          (fun p : Fin d × Fin d ↦ ¬ p.2 < p.1), a p.1 p.2) =
      ∑ i : Fin d, a i i := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp₁ hp₂
      exact Prod.ext h ((le_antisymm hp₁.2 hp₁.1).symm.trans (h.trans (le_antisymm hp₂.2 hp₂.1)))
    · intro i _
      refine ⟨(i, i), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, not_lt, le_refl, and_self]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
      rw [le_antisymm hp.2 hp.1]
  rw [hswap, hdiag, Finset.sum_add_distrib, add_assoc]

private theorem forms0_eq_smul_wedge (X : Cris S) (ω : X.forms 0) :
    ∃ b : X.B, ω = b • X.wedge Fin.elim0 := by
  obtain ⟨z, rfl⟩ := (X.alternatingRelations 0).mkQ_surjective ω
  refine PiTensorProduct.induction_on z (fun b f ↦ ?_) (fun x y ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ ↦ ?_)
  · have hf : f = Fin.elim0 := funext fun i ↦ i.elim0
    rw [hf, map_smul]
    exact ⟨b, rfl⟩
  · refine ⟨b₁ + b₂, ?_⟩
    rw [map_add, h₁, h₂, add_smul]
    rfl

private def omegaBackCoord (q : T.Frame) (r : ℕ) :
    letI : Module (T.fiber (r+1)).B (Fin q.dim → (T.fiber r).B) :=
      Module.compHom _ (T.ringStep r)
    (T.fiber (r+1)).Omega →ₗ[(T.fiber (r+1)).B] (Fin q.dim → (T.fiber r).B) :=
  letI : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
  letI : Module (T.fiber (r+1)).B ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (T.ringStep r)
  letI : Module (T.fiber (r+1)).B (Fin q.dim → (T.fiber r).B) :=
    Module.compHom _ (T.ringStep r)
  let e : (T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P ≃ₗ[(T.fiber r).B]
      (Fin q.dim → (T.fiber r).B) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (T.fiber r).B (T.fiber r).B)
      (frameEquiv (T := T) q)).trans
      ((TensorProduct.piRight T.P (T.fiber r).B (T.fiber r).B (fun _ : Fin q.dim ↦ T.P)).trans
        (LinearEquiv.piCongrRight fun _ ↦
          TensorProduct.AlgebraTensorModule.rid T.P (T.fiber r).B (T.fiber r).B))
  { toFun := fun ω ↦ e (CrystalPresentation.ModuleSystem.omegaBackStep (T := T) r ω)
    map_add' := fun ω₁ ω₂ ↦ by rw [map_add, map_add]
    map_smul' := fun b ω ↦ by
      simp only [RingHom.id_apply]
      rw [LinearMap.map_smul (CrystalPresentation.ModuleSystem.omegaBackStep (T := T) r) b ω]
      exact e.map_smul (T.ringStep r b) _ }

private theorem omegaBackCoord_d_coord (q : T.Frame) (r : ℕ) (k : Fin q.dim) :
    omegaBackCoord (T := T) q r ((T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord k))) =
      Pi.single k 1 := by
  let _ : Algebra T.P (T.fiber r).B := (T.parameterMap r).toAlgebra
  let _ : Module (T.fiber (r+1)).B ((T.fiber r).B ⊗[T.P] KaehlerDifferential A T.P) :=
    Module.compHom _ (T.ringStep r)
  change _ = Pi.single k 1
  dsimp only [omegaBackCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [CrystalPresentation.ModuleSystem.omegaBackStep_d_parameterMap]
  ext l
  simp only [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, frameEquiv_D_coord, TensorProduct.piRight_apply,
    TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply, Pi.single_apply]
  split_ifs with h
  · subst h
    simp only [TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]
  · rw [TensorProduct.tmul_zero, map_zero]

private def forms2Coord (q : T.Frame) (r : ℕ) (i j : Fin q.dim) :
    letI : Module (T.fiber (r+1)).B (T.fiber r).B := Module.compHom (T.fiber r).B (T.ringStep r)
    (T.fiber (r+1)).forms 2 →ₗ[(T.fiber (r+1)).B] (T.fiber r).B :=
  letI : Module (T.fiber (r+1)).B (T.fiber r).B := Module.compHom (T.fiber r).B (T.ringStep r)
  letI : Module (T.fiber (r+1)).B (Fin q.dim → (T.fiber r).B) :=
    Module.compHom _ (T.ringStep r)
  let f : (T.fiber (r+1)).Omega →ₗ[(T.fiber (r+1)).B] (Fin q.dim → (T.fiber r).B) :=
    omegaBackCoord (T := T) q r
  let ml : (∀ _ : Fin 2, (T.fiber (r+1)).Omega) →ₘₗ[(T.fiber (r+1)).B] (T.fiber r).B :=
    { toFun := fun ω ↦ f (ω 0) i * f (ω 1) j - f (ω 0) j * f (ω 1) i
      map_update_add' := fun ω k x y ↦ by
        fin_cases k
        · simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne Fin.zero_ne_one.symm, map_add, Pi.add_apply]
          ring
        · simp only [Fin.mk_one, Function.update_self,
            Function.update_of_ne Fin.zero_ne_one, map_add, Pi.add_apply]
          ring
      map_update_smul' := fun ω k b x ↦ by
        have hfb : ∀ (u : (T.fiber (r+1)).Omega) (l : Fin q.dim),
            f (b • u) l = T.ringStep r b * f u l := fun u l ↦ by
          rw [LinearMap.map_smul]; rfl
        have hsmul : ∀ (z : (T.fiber r).B), b • z = T.ringStep r b * z := fun _ ↦ rfl
        fin_cases k
        · simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne Fin.zero_ne_one.symm, RingHom.id_apply, hfb, hsmul]
          ring
        · simp only [Fin.mk_one, Function.update_self,
            Function.update_of_ne Fin.zero_ne_one, RingHom.id_apply, hfb, hsmul]
          ring }
  Submodule.liftQ ((T.fiber (r+1)).alternatingRelations 2) (PiTensorProduct.lift ml) <| by
    rw [Cris.alternatingRelations, Submodule.span_le]
    rintro _ ⟨ω, ⟨a, b, hab, hω⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, PiTensorProduct.lift.tprod]
    have h01 : ω 0 = ω 1 := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact hω | exact hω.symm
    change f (ω 0) i * f (ω 1) j - f (ω 0) j * f (ω 1) i = 0
    rw [h01, mul_comm, sub_self]

private theorem forms2Coord_wedge (q : T.Frame) (r : ℕ) {i j a b : Fin q.dim}
    (hij : i < j) (hab : a < b) :
    letI : Module (T.fiber (r+1)).B (T.fiber r).B := Module.compHom (T.fiber r).B (T.ringStep r)
    forms2Coord (T := T) q r i j
      ((T.fiber (r+1)).wedge ![(T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord a)),
        (T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord b))]) =
      if a = i ∧ b = j then 1 else 0 := by
  let _ : Module (T.fiber (r+1)).B (T.fiber r).B := Module.compHom (T.fiber r).B (T.ringStep r)
  have hval : forms2Coord (T := T) q r i j
      ((T.fiber (r+1)).wedge ![(T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord a)),
        (T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord b))]) =
      omegaBackCoord (T := T) q r ((T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord a))) i *
        omegaBackCoord (T := T) q r ((T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord b))) j -
      omegaBackCoord (T := T) q r ((T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord a))) j *
        omegaBackCoord (T := T) q r ((T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord b))) i :=
    (Submodule.liftQ_apply _ _ _).trans (PiTensorProduct.lift.tprod _)
  rw [hval, omegaBackCoord_d_coord, omegaBackCoord_d_coord]
  simp only [Pi.single_apply]
  by_cases h1 : a = i
  · subst h1
    by_cases h2 : b = j
    · subst h2
      have hne : a ≠ b := hab.ne
      simp [hne, Ne.symm hne]
    · have hne : j ≠ a := hij.ne'
      simp [h2, Ne.symm h2, hne]
  · by_cases hja : j = a
    · subst hja
      have hib : i ≠ b := fun h ↦ by omega
      simp [h1, Ne.symm h1, hib]
    · simp [h1, Ne.symm h1, hja]

private def forms2Extract (M : T.ModuleSystem) (q : T.Frame) (r : ℕ) (i j : Fin q.dim) :
    M.level (r+1) ⊗[(T.fiber (r+1)).B] (T.fiber (r+1)).forms 2 →+ M.level r :=
  letI : Module (T.fiber (r+1)).B (T.fiber r).B := Module.compHom (T.fiber r).B (T.ringStep r)
  letI : Module (T.fiber (r+1)).B (M.level r) := Module.compHom (M.level r) (T.ringStep r)
  let bil : M.level (r+1) →ₗ[(T.fiber (r+1)).B] (T.fiber (r+1)).forms 2 →ₗ[(T.fiber (r+1)).B]
      M.level r :=
    { toFun := fun v ↦
        { toFun := fun η ↦ forms2Coord (T := T) q r i j η • M.step r v
          map_add' := fun η₁ η₂ ↦ by rw [map_add, add_smul]
          map_smul' := fun b η ↦ by
            simp only [RingHom.id_apply]
            rw [LinearMap.map_smul (forms2Coord (T := T) q r i j) b η]
            change (T.ringStep r b * forms2Coord (T := T) q r i j η) • M.step r v =
              T.ringStep r b • (forms2Coord (T := T) q r i j η • M.step r v)
            rw [mul_smul] }
      map_add' := fun v₁ v₂ ↦ by
        ext η; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add]
      map_smul' := fun b v ↦ by
        ext η
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smulₛₗ]
        change forms2Coord (T := T) q r i j η • (T.ringStep r b • M.step r v) =
          T.ringStep r b • (forms2Coord (T := T) q r i j η • M.step r v)
        rw [smul_comm] }
  (TensorProduct.lift bil).toAddMonoidHom

end

/-- Paper: ADI Lemma A.3.2.9, p. 112. For a cartesian connection the curvature
on the limit vanishes precisely when it vanishes at every finite level. -/
theorem isIntegrable_iff_levels (hc : c.IsCartesian) (q : T.Frame) :
    c.IsIntegrable q ↔ ∀ r, (T.fiber r).IsIntegrable (hc r).choose := by
  have hcurv : ∀ (r : ℕ) (m : M.limit),
      ((T.fiber r).covariantDifferential (hc r).choose 0 ≫
          (T.fiber r).covariantDifferential (hc r).choose 1)
        (M.proj r m ⊗ₜ[(T.fiber r).B] (T.fiber r).wedge Fin.elim0) =
      ∑ p ∈ (Finset.univ : Finset (Fin q.dim × Fin q.dim)).filter (fun p ↦ p.1 < p.2),
        M.proj r (c.component q p.1 (c.component q p.2 m) -
          c.component q p.2 (c.component q p.1 m)) ⊗ₜ[(T.fiber r).B]
        (T.fiber r).wedge ![(T.fiber r).d (T.parameterMap r (q.coord p.1)),
          (T.fiber r).d (T.parameterMap r (q.coord p.2))] := by
    intro r m
    let X := T.fiber r
    let cₙ := (hc r).choose
    have hcₙ : ∀ x, cₙ (M.proj r x) = c.eval r x := (hc r).choose_spec
    let t : Fin q.dim → X.B := fun j ↦ T.parameterMap r (q.coord j)
    have h0 : X.covariantDifferential cₙ 0 (M.proj r m ⊗ₜ[X.B] X.wedge Fin.elim0) =
        ∑ j : Fin q.dim,
          M.proj r (c.component q j m) ⊗ₜ[X.B] X.wedge (fun _ : Fin 1 ↦ X.d (t j)) := by
      have heq0 : (Fin.elim0 : Fin 0 → X.Omega) = fun i ↦ X.d (Fin.elim0 i) :=
        funext fun i ↦ i.elim0
      have hspec0 : X.covariantDifferential cₙ 0
          (M.proj r m ⊗ₜ[X.B] X.wedge (fun i : Fin 0 ↦ X.d (Fin.elim0 i))) =
          ((X.exists_wedgeLeft (fun i : Fin 0 ↦ X.d (Fin.elim0 i))).choose.lTensor (M.level r))
            (cₙ (M.proj r m)) :=
        (X.existsUnique_covariantDifferential cₙ 0).exists.choose_spec (M.proj r m) Fin.elim0
      rw [heq0, hspec0, hcₙ m, c.eval_eq_sum q r m, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.lTensor_tmul, (X.exists_wedgeLeft _).choose_spec]
      congr 2
      ext a
      fin_cases a
      rfl
    let d1 : (M.level r ⊗[X.B] X.forms 1) →+ (M.level r ⊗[X.B] X.forms 2) :=
      (X.covariantDifferential cₙ 1).hom.toAddMonoidHom
    change d1 (X.covariantDifferential cₙ 0 (M.proj r m ⊗ₜ[X.B] X.wedge Fin.elim0)) = _
    rw [h0, map_sum]
    have h1 : ∀ j : Fin q.dim,
        d1 (M.proj r (c.component q j m) ⊗ₜ[X.B] X.wedge (fun _ : Fin 1 ↦ X.d (t j))) =
        ∑ i : Fin q.dim,
          M.proj r (c.component q i (c.component q j m)) ⊗ₜ[X.B]
            X.wedge ![X.d (t i), X.d (t j)] := by
      intro j
      have hspec1 : d1 (M.proj r (c.component q j m) ⊗ₜ[X.B]
            X.wedge (fun _ : Fin 1 ↦ X.d (t j))) =
          ((X.exists_wedgeLeft (fun _ : Fin 1 ↦ X.d (t j))).choose.lTensor (M.level r))
            (cₙ (M.proj r (c.component q j m))) :=
        (X.existsUnique_covariantDifferential cₙ 1).exists.choose_spec
          (M.proj r (c.component q j m)) (fun _ : Fin 1 ↦ t j)
      rw [hspec1, hcₙ (c.component q j m), c.eval_eq_sum q r (c.component q j m), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.lTensor_tmul, (X.exists_wedgeLeft _).choose_spec]
      congr 2
      ext a
      fin_cases a <;> rfl
    simp_rw [h1]
    rw [double_sum_split]
    have hdiag : (∑ i : Fin q.dim,
        M.proj r (c.component q i (c.component q i m)) ⊗ₜ[X.B]
          X.wedge ![X.d (t i), X.d (t i)]) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [wedge_diag_eq_zero, TensorProduct.tmul_zero]
    rw [hdiag, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [wedge_swap X (X.d (t p.2)) (X.d (t p.1)), TensorProduct.tmul_neg, map_sub,
      TensorProduct.sub_tmul, sub_eq_add_neg]
  rw [c.isIntegrable_iff_commute q]
  constructor
  · intro hcomm r
    show (T.fiber r).covariantDifferential (hc r).choose 0 ≫
      (T.fiber r).covariantDifferential (hc r).choose 1 = 0
    let d01 : (M.level r ⊗[(T.fiber r).B] (T.fiber r).forms 0) →+
        (M.level r ⊗[(T.fiber r).B] (T.fiber r).forms 2) :=
      ((T.fiber r).covariantDifferential (hc r).choose 0 ≫
        (T.fiber r).covariantDifferential (hc r).choose 1).hom.toAddMonoidHom
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change d01 z = 0
    refine TensorProduct.inductionOn z (fun v ω ↦ ?_)
      (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])
    obtain ⟨b, rfl⟩ := forms0_eq_smul_wedge (T.fiber r) ω
    obtain ⟨m, hm⟩ := M.proj_surjective r (b • v)
    rw [← TensorProduct.smul_tmul, ← hm]
    change ((T.fiber r).covariantDifferential (hc r).choose 0 ≫
        (T.fiber r).covariantDifferential (hc r).choose 1)
      (M.proj r m ⊗ₜ[(T.fiber r).B] (T.fiber r).wedge Fin.elim0) = 0
    rw [hcurv r m]
    exact Finset.sum_eq_zero fun p _ ↦ by
      rw [hcomm p.1 p.2 m, sub_self, map_zero, TensorProduct.zero_tmul]
      rfl
  · intro hlev i j m
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine sub_eq_zero.mp (M.separated _ 0 fun r ↦ ?_)
      rw [map_zero]
      have h0 : ((T.fiber (r+1)).covariantDifferential (hc (r+1)).choose 0 ≫
          (T.fiber (r+1)).covariantDifferential (hc (r+1)).choose 1)
        (M.proj (r+1) m ⊗ₜ[(T.fiber (r+1)).B] (T.fiber (r+1)).wedge Fin.elim0) = 0 := by
        rw [hlev (r+1)]; rfl
      rw [hcurv (r+1) m] at h0
      have hext : forms2Extract M q r i j
          (∑ p ∈ (Finset.univ : Finset (Fin q.dim × Fin q.dim)).filter (fun p ↦ p.1 < p.2),
            M.proj (r+1) (c.component q p.1 (c.component q p.2 m) -
              c.component q p.2 (c.component q p.1 m)) ⊗ₜ[(T.fiber (r+1)).B]
            (T.fiber (r+1)).wedge ![(T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord p.1)),
              (T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord p.2))]) = 0 :=
        (congrArg (forms2Extract M q r i j) h0).trans (map_zero (forms2Extract M q r i j))
      rw [map_sum] at hext
      have hterm : ∀ p ∈ (Finset.univ : Finset (Fin q.dim × Fin q.dim)).filter (fun p ↦ p.1 < p.2),
          forms2Extract M q r i j
            (M.proj (r+1) (c.component q p.1 (c.component q p.2 m) -
              c.component q p.2 (c.component q p.1 m)) ⊗ₜ[(T.fiber (r+1)).B]
              (T.fiber (r+1)).wedge ![(T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord p.1)),
                (T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord p.2))]) =
          if p = (i, j) then
            M.proj r (c.component q i (c.component q j m) -
              c.component q j (c.component q i m))
          else 0 := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        change forms2Coord (T := T) q r i j _ • M.step r _ = _
        rw [forms2Coord_wedge (T := T) q r hij hlt]
        by_cases hpij : p = (i, j)
        · subst hpij
          simp only [↓reduceIte, and_self, one_smul, M.compat]
        · have hne : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hpij (Prod.ext h1 h2)
          simp only [hpij, hne, ↓reduceIte, zero_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hext
      have hmem : (i, j) ∈ (Finset.univ : Finset (Fin q.dim × Fin q.dim)).filter (fun p ↦ p.1 < p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      simpa only [hmem, ↓reduceIte] using hext
    · rfl
    · refine (sub_eq_zero.mp (M.separated _ 0 fun r ↦ ?_)).symm
      rw [map_zero]
      have h0 : ((T.fiber (r+1)).covariantDifferential (hc (r+1)).choose 0 ≫
          (T.fiber (r+1)).covariantDifferential (hc (r+1)).choose 1)
        (M.proj (r+1) m ⊗ₜ[(T.fiber (r+1)).B] (T.fiber (r+1)).wedge Fin.elim0) = 0 := by
        rw [hlev (r+1)]; rfl
      rw [hcurv (r+1) m] at h0
      have hext : forms2Extract M q r j i
          (∑ p ∈ (Finset.univ : Finset (Fin q.dim × Fin q.dim)).filter (fun p ↦ p.1 < p.2),
            M.proj (r+1) (c.component q p.1 (c.component q p.2 m) -
              c.component q p.2 (c.component q p.1 m)) ⊗ₜ[(T.fiber (r+1)).B]
            (T.fiber (r+1)).wedge ![(T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord p.1)),
              (T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord p.2))]) = 0 :=
        (congrArg (forms2Extract M q r j i) h0).trans (map_zero (forms2Extract M q r j i))
      rw [map_sum] at hext
      have hterm : ∀ p ∈ (Finset.univ : Finset (Fin q.dim × Fin q.dim)).filter (fun p ↦ p.1 < p.2),
          forms2Extract M q r j i
            (M.proj (r+1) (c.component q p.1 (c.component q p.2 m) -
              c.component q p.2 (c.component q p.1 m)) ⊗ₜ[(T.fiber (r+1)).B]
              (T.fiber (r+1)).wedge ![(T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord p.1)),
                (T.fiber (r+1)).d (T.parameterMap (r+1) (q.coord p.2))]) =
          if p = (j, i) then
            M.proj r (c.component q j (c.component q i m) -
              c.component q i (c.component q j m))
          else 0 := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        change forms2Coord (T := T) q r j i _ • M.step r _ = _
        rw [forms2Coord_wedge (T := T) q r hji hlt]
        by_cases hpji : p = (j, i)
        · subst hpji
          simp only [↓reduceIte, and_self, one_smul, M.compat]
        · have hne : ¬ (p.1 = j ∧ p.2 = i) := fun ⟨h1, h2⟩ ↦ hpji (Prod.ext h1 h2)
          simp only [hpji, hne, ↓reduceIte, zero_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hext
      have hmem : (j, i) ∈ (Finset.univ : Finset (Fin q.dim × Fin q.dim)).filter (fun p ↦ p.1 < p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
      simpa only [hmem, ↓reduceIte] using hext

section

private def frameDeriv (q : T.Frame) (j : Fin q.dim) : Derivation A T.P T.P where
  toFun x := frameEquiv (T := T) q (KaehlerDifferential.D A T.P x) j
  map_add' x y := by rw [map_add, map_add, Pi.add_apply]
  map_smul' a x := by
    simp only [RingHom.id_apply]
    rw [Derivation.map_smul, ← algebraMap_smul T.P a _, map_smul, Pi.smul_apply,
      algebraMap_smul]
  map_one_eq_zero' := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Derivation.map_one_eq_zero, map_zero, Pi.zero_apply]
  leibniz' x y := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Derivation.leibniz, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply]

private theorem frameDeriv_coord (q : T.Frame) (j k : Fin q.dim) :
    frameDeriv (T := T) q j (q.coord k) = if j = k then 1 else 0 := by
  change frameEquiv (T := T) q (KaehlerDifferential.D A T.P (q.coord k)) j = _
  rw [frameEquiv_D_coord, Pi.single_apply]

private theorem kaehler_D_eq_sum_frameDeriv (q : T.Frame) (x : T.P) :
    KaehlerDifferential.D A T.P x =
      ∑ j, frameDeriv (T := T) q j x • KaehlerDifferential.D A T.P (q.coord j) :=
  kaehler_eq_sum_frame (T := T) q (KaehlerDifferential.D A T.P x)

private theorem derivation_eq_zero_of_frame (q : T.Frame) {N : Type*} [AddCommGroup N]
    [Module T.P N] [Module A N] [IsScalarTower A T.P N]
    (D : Derivation A T.P N) (h : ∀ j, D (q.coord j) = 0) : D = 0 := by
  ext x
  change D x = 0
  rw [← Derivation.liftKaehlerDifferential_comp_D D x, kaehler_D_eq_sum_frameDeriv q x, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, h j, smul_zero]

private theorem frameDeriv_commute (q : T.Frame) (i j : Fin q.dim) (x : T.P) :
    frameDeriv (T := T) q i (frameDeriv (T := T) q j x) =
      frameDeriv (T := T) q j (frameDeriv (T := T) q i x) := by
  let D : Derivation A T.P T.P :=
    { toFun := fun y ↦ frameDeriv (T := T) q i (frameDeriv (T := T) q j y) -
        frameDeriv (T := T) q j (frameDeriv (T := T) q i y)
      map_add' := fun y z ↦ by simp only [map_add]; ring
      map_smul' := fun a y ↦ by
        simp only [RingHom.id_apply, Derivation.map_smul, smul_sub]
      map_one_eq_zero' := by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Derivation.map_one_eq_zero, map_zero, sub_self]
      leibniz' := fun y z ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Derivation.leibniz, map_add, smul_eq_mul]
        ring }
  have hD : D = 0 := derivation_eq_zero_of_frame q D fun k ↦ by
    change frameDeriv (T := T) q i (frameDeriv (T := T) q j (q.coord k)) -
      frameDeriv (T := T) q j (frameDeriv (T := T) q i (q.coord k)) = 0
    rw [frameDeriv_coord, frameDeriv_coord]
    split_ifs <;> simp only [Derivation.map_one_eq_zero, map_zero, sub_self]
  exact sub_eq_zero.mp (congrArg (fun E : Derivation A T.P T.P ↦ E x) hD)

private theorem d_parameterMap_eq_sum (q : T.Frame) (r : ℕ) (x : T.P) :
    (T.fiber r).d (T.parameterMap r x) =
      ∑ j, T.parameterMap r (frameDeriv (T := T) q j x) •
        (T.fiber r).d (T.parameterMap r (q.coord j)) := by
  let _ : Module T.P (T.fiber r).Omega := Module.compHom (T.fiber r).Omega (T.parameterMap r)
  rw [← CrystalPresentation.ModuleSystem.kaehlerToOmega_D (T := T) r x,
    kaehler_D_eq_sum_frameDeriv q x, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul, CrystalPresentation.ModuleSystem.kaehlerToOmega_D]
  rfl

private theorem component_unique_at (c : Connection M) (q : T.Frame) (m : M.limit)
    (v : Fin q.dim → M.limit)
    (hv : ∀ r, c.eval r m = ∑ j,
      M.proj r (v j) ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r (q.coord j)))
    (j : Fin q.dim) :
    c.component q j m = v j := by
  let _ : Module T.P M.limit := Module.compHom M.limit T.toCompletion
  obtain ⟨p, ⟨hp_gen, hp_inj, _⟩, _⟩ := M.tensorForms_comparison
  have hp_eq : p (∑ i, c.component q i m ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord i)) =
      p (∑ i, v i ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord i)) := by
    funext r
    rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
    have h1 : (∑ i, p (c.component q i m ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord i)) r) =
        c.eval r m := by
      rw [c.eval_eq_sum q r m]
      exact Finset.sum_congr rfl fun i _ ↦ hp_gen (c.component q i m) (q.coord i) r
    have h2 : (∑ i, p (v i ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord i)) r) =
        c.eval r m := by
      rw [hv r]
      exact Finset.sum_congr rfl fun i _ ↦ hp_gen (v i) (q.coord i) r
    exact h1.trans h2.symm
  have hz := hp_inj hp_eq
  rw [← tensorFrameEquiv_symm_apply, ← tensorFrameEquiv_symm_apply] at hz
  exact congrFun ((tensorFrameEquiv (T := T) q M.limit).symm.injective hz) j

private theorem component_smul_P (c : Connection M) (q : T.Frame) (j : Fin q.dim)
    (f : T.P) (m : M.limit) :
    c.component q j (T.toCompletion f • m) =
      T.toCompletion (frameDeriv (T := T) q j f) • m +
        T.toCompletion f • c.component q j m := by
  refine component_unique_at c q (T.toCompletion f • m)
    (fun i ↦ T.toCompletion (frameDeriv (T := T) q i f) • m +
      T.toCompletion f • c.component q i m) (fun r ↦ ?_) j
  rw [c.leibniz, T.scalarProjection_toCompletion, d_parameterMap_eq_sum q r f,
    TensorProduct.tmul_sum, c.eval_eq_sum q r m, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_smulₛₗ, map_smulₛₗ, T.scalarProjection_toCompletion,
    T.scalarProjection_toCompletion, TensorProduct.add_tmul, TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul]

private theorem component_changeFrame (c : Connection M) (q q' : T.Frame)
    (j : Fin q'.dim) (m : M.limit) :
    c.component q' j m =
      ∑ i, T.toCompletion (frameDeriv (T := T) q' j (q.coord i)) • c.component q i m := by
  refine component_unique_at c q' m
    (fun k ↦ ∑ i, T.toCompletion (frameDeriv (T := T) q' k (q.coord i)) • c.component q i m)
    (fun r ↦ ?_) j
  rw [c.eval_eq_sum q r m]
  have hstep : ∀ i, M.proj r (c.component q i m) ⊗ₜ[(T.fiber r).B]
        (T.fiber r).d (T.parameterMap r (q.coord i)) =
      ∑ k : Fin q'.dim,
        (T.parameterMap r (frameDeriv (T := T) q' k (q.coord i)) • M.proj r (c.component q i m)) ⊗ₜ[(T.fiber r).B]
          (T.fiber r).d (T.parameterMap r (q'.coord k)) := by
    intro i
    rw [d_parameterMap_eq_sum q' r (q.coord i), TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ, T.scalarProjection_toCompletion]

private theorem integrable_changeFrame_mp (c : Connection M) (q q' : T.Frame)
    (h : c.IsIntegrable q) : c.IsIntegrable q' := by
  rw [c.isIntegrable_iff_commute q] at h
  rw [c.isIntegrable_iff_commute q']
  intro j k m
  have hexpand : ∀ a b : Fin q'.dim,
      c.component q' a (c.component q' b m) =
        (∑ i, T.toCompletion (frameDeriv (T := T) q' a (frameDeriv (T := T) q' b (q.coord i))) •
          c.component q i m) +
        ∑ i, ∑ l, T.toCompletion (frameDeriv (T := T) q' b (q.coord i) *
          frameDeriv (T := T) q' a (q.coord l)) • c.component q l (c.component q i m) := by
    intro a b
    rw [component_changeFrame c q q' b m, map_sum]
    simp_rw [component_smul_P, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [component_changeFrame c q q' a (c.component q i m), Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, mul_smul]
  rw [hexpand j k, hexpand k j]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frameDeriv_commute q' j k (q.coord i)]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm, h l i m]

private theorem succAbove_succAbove_of_le {k : ℕ} {i j : Fin (k + 1)} (hij : i ≤ j) (x : Fin k) :
    i.castSucc.succAbove (j.succAbove x) = j.succ.succAbove (i.succAbove x) := by
  by_cases h1 : x.castSucc < i
  · have h2 : x.castSucc < j := lt_of_lt_of_le h1 hij
    rw [Fin.succAbove_of_castSucc_lt i x h1, Fin.succAbove_of_castSucc_lt j x h2,
      Fin.succAbove_of_castSucc_lt i.castSucc x.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h1),
      Fin.succAbove_of_castSucc_lt j.succ x.castSucc
        (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr h2) Fin.castSucc_lt_succ)]
  · have h1' : i ≤ x.castSucc := not_lt.mp h1
    rw [Fin.succAbove_of_le_castSucc i x h1']
    by_cases h2 : x.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt j x h2,
        Fin.succAbove_of_le_castSucc i.castSucc x.castSucc (Fin.castSucc_le_castSucc_iff.mpr h1'),
        Fin.succAbove_of_castSucc_lt j.succ x.succ (by
          rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]
          have := Fin.lt_def.mp h2; simp only [Fin.val_castSucc] at this; omega)]
      ext; rfl
    · have h2' : j ≤ x.castSucc := not_lt.mp h2
      rw [Fin.succAbove_of_le_castSucc j x h2',
        Fin.succAbove_of_le_castSucc i.castSucc x.succ (by
          rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ]
          have := Fin.le_def.mp h1'; simp only [Fin.val_castSucc] at this; omega),
        Fin.succAbove_of_le_castSucc j.succ x.succ (by
          rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ]
          have := Fin.le_def.mp h2'; simp only [Fin.val_castSucc] at this; omega)]

end

/-- Paper: GB Remark 3.2.7, p. 13. Vanishing of the curvature can be checked
in any étale frame on the same presentation. -/
theorem integrable_changeFrame (q q' : T.Frame) :
    c.IsIntegrable q ↔ c.IsIntegrable q' :=
  ⟨integrable_changeFrame_mp c q q', integrable_changeFrame_mp c q' q⟩

/-- Paper: GB Definition 3.2.5, p. 12. Vanishing curvature makes the extended
differentials square to zero in all degrees. -/
theorem formDifferential_comp (q : T.Frame) (hc : c.IsIntegrable q) (k : ℕ) :
    (c.formDifferential q (k+1)).comp (c.formDifferential q k) = 0 := by
  rw [c.isIntegrable_iff_commute q] at hc
  refine LinearMap.ext fun f ↦ funext fun I ↦ ?_
  change ((c.formDifferential q (k+1)) (c.formDifferential q k f)) I = 0
  simp only [formDifferential, LinearMap.pi_apply, LinearMap.coe_sum, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Finset.sum_apply, map_sum, map_zsmul,
    Finset.smul_sum, smul_smul, ← pow_add]
  let F : Fin (k + 2) → Fin (k + 1) → M.limit := fun a b ↦
    ((-1 : ℤ) ^ ((a : ℕ) + (b : ℕ))) •
      c.component q (I a) (c.component q (I (a.succAbove b))
        (f (b.succAboveOrderEmb.trans (a.succAboveOrderEmb.trans I))))
  change (∑ a : Fin (k + 2), ∑ b : Fin (k + 1), F a b) = 0
  rw [show (∑ a : Fin (k + 2), ∑ b : Fin (k + 1), F a b) =
      ∑ p : Fin (k + 2) × Fin (k + 1), F p.1 p.2 from
    (Fintype.sum_prod_type (fun p : Fin (k + 2) × Fin (k + 1) ↦ F p.1 p.2)).symm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (k + 2) × Fin (k + 1) ↦ (p.1 : ℕ) ≤ (p.2 : ℕ))]
  have hneg :
      (∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 1) ↦ ¬ (p.1 : ℕ) ≤ (p.2 : ℕ)),
        F p.1 p.2) =
      - ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 1) ↦ (p.1 : ℕ) ≤ (p.2 : ℕ)),
        F p.1 p.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp ↦ (p.2.castSucc, p.1.pred (by
        have hlt : (p.2 : ℕ) < (p.1 : ℕ) := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
        intro h0; rw [h0] at hlt; exact Nat.not_lt_zero _ hlt))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.2 = p₂.2 := Fin.castSucc_injective _ (congrArg Prod.fst heq)
      have h2 : p₁.1 = p₂.1 := Fin.ext (by
        have hval := congrArg (fun x : Fin (k + 1) ↦ (x : ℕ)) (congrArg Prod.snd heq)
        simp only [Fin.val_pred] at hval
        have hlt1 : (p₁.2 : ℕ) < (p₁.1 : ℕ) := Nat.lt_of_not_le (Finset.mem_filter.mp hp₁).2
        have hlt2 : (p₂.2 : ℕ) < (p₂.1 : ℕ) := Nat.lt_of_not_le (Finset.mem_filter.mp hp₂).2
        omega)
      exact Prod.ext h2 h1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hlt : (p.1 : ℕ) < k + 1 := lt_of_le_of_lt hp p.2.isLt
      let i : Fin (k + 1) := ⟨p.1, hlt⟩
      refine ⟨(p.2.succ, i), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.val_succ, i]
        omega
      · ext
        · rfl
        · simp only [Fin.pred_succ]
    · intro p hp
      have hlt : (p.2 : ℕ) < (p.1 : ℕ) := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
      have hne : p.1 ≠ 0 := fun h0 ↦ by rw [h0] at hlt; exact Nat.not_lt_zero _ hlt
      let i : Fin (k + 1) := p.2
      let j : Fin (k + 1) := p.1.pred hne
      have hp1 : p.1 = j.succ := (Fin.succ_pred p.1 hne).symm
      have hij : i ≤ j := by
        rw [Fin.le_def]; simp only [i, j, Fin.val_pred]; omega
      dsimp only [F]
      change ((-1 : ℤ) ^ ((p.1 : ℕ) + (i : ℕ))) •
          c.component q (I p.1) (c.component q (I (p.1.succAbove i))
            (f (i.succAboveOrderEmb.trans (p.1.succAboveOrderEmb.trans I)))) =
        - (((-1 : ℤ) ^ ((i.castSucc : ℕ) + (j : ℕ))) •
          c.component q (I i.castSucc) (c.component q (I (i.castSucc.succAbove j))
            (f (j.succAboveOrderEmb.trans (i.castSucc.succAboveOrderEmb.trans I)))))
      rw [hp1]
      have ha1 : j.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt j.succ i (by
          rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]
          have := Fin.le_def.mp hij; omega)
      have ha2 : i.castSucc.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
      have hemb : i.succAboveOrderEmb.trans (j.succ.succAboveOrderEmb.trans I) =
          j.succAboveOrderEmb.trans (i.castSucc.succAboveOrderEmb.trans I) := by
        refine RelEmbedding.ext fun x ↦ ?_
        simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb]
        exact congrArg I (succAbove_succAbove_of_le hij x).symm
      rw [ha1, ha2, hemb, hc (I j.succ) (I i.castSucc)]
      have hpow : (j.succ : ℕ) + (i : ℕ) = (i.castSucc : ℕ) + (j : ℕ) + 1 := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      rw [hpow, pow_succ, mul_neg_one, neg_zsmul]
  rw [hneg, add_neg_cancel]

/-- Paper: GB Definition 3.2.5, p. 12. The de Rham complex of A-modules with
the termwise completed module-valued forms expressed in the chosen exterior basis. -/
@[expose] def deRhamComplex (q : T.Frame) (hc : c.IsIntegrable q) :
    CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of A ((Fin k ↪o Fin q.dim) → M.limit))
    (fun k ↦ ModuleCat.ofHom (c.formDifferential q k))
    (fun k ↦ congrArg ModuleCat.ofHom (c.formDifferential_comp q hc k))

/-- Paper: GB Definition 3.2.6, p. 12. For each section, positive level and
coordinate, every sufficiently high iterate on the limit projects to a factorial
multiple in that finite module. -/
@[expose] def IsPDQuasiNilpotent (q : T.Frame) : Prop :=
  c.IsCartesian ∧ ∀ (m : M.limit) (r : ℕ) (j : Fin q.dim), ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∃ y : M.level r, M.proj r ((c.component q j)^[k] m) = (r+1).factorial • y

section

private theorem proj_eq_zero_of_le (M : T.ModuleSystem) {r s : ℕ} (hrs : r ≤ s) {m : M.limit}
    (h : M.proj s m = 0) : M.proj r m = 0 := by
  induction hrs with
  | refl => exact h
  | @step k _ ih =>
    apply ih
    rw [← M.compat k m, h, map_zero]

private theorem ker_ringStep_factorial (k : ℕ) {x : (T.fiber (k+1)).B}
    (hx : x ∈ RingHom.ker (T.ringStep k)) :
    ∃ y : (T.fiber (k+1)).B, x = (k+1).factorial • y := by
  obtain ⟨z, rfl⟩ := CrystalPresentation.ModuleSystem.fiberQuot_surjective (T := T) (k+1) x
  rw [RingHom.mem_ker, CrystalPresentation.ModuleSystem.ringStep_fiberQuot] at hx
  have hz : z ∈ T.filtration.level (k+1) := (Ideal.Quotient.eq_zero_iff_mem).mp hx
  obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  refine ⟨CrystalPresentation.ModuleSystem.fiberQuot (T := T) (k+1) w, ?_⟩
  rw [← hw, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem proj_mem_factorial_of_le (M : T.ModuleSystem) {r s : ℕ} (hrs : r ≤ s)
    (m : M.limit) (hm : M.proj r m ∈ M.factorialMultiples r) :
    ∃ y : M.level s, M.proj s m = (r+1).factorial • y := by
  induction hrs with
  | refl =>
    obtain ⟨y, hy⟩ := hm
    exact ⟨y, hy.symm⟩
  | @step k hk ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨m', hm'⟩ := M.proj_surjective k y
    let z : M.level (k+1) := M.proj (k+1) m - (r+1).factorial • M.proj (k+1) m'
    have hstep : M.step k z = 0 := by
      dsimp only [z]
      rw [map_sub, map_nsmul, M.compat, M.compat, hy, hm', sub_self]
    have hz := (M.kernel k z).mp hstep
    let W : Submodule (T.fiber (k+1)).B (M.level (k+1)) :=
      LinearMap.range ((r+1).factorial •
        (LinearMap.id : M.level (k+1) →ₗ[(T.fiber (k+1)).B] M.level (k+1)))
    have hzW : z ∈ W := by
      refine Submodule.smul_induction_on hz (fun a ha v _ ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ W.add_mem hu₁ hu₂)
      obtain ⟨a', rfl⟩ := ker_ringStep_factorial (T := T) k ha
      obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (Nat.succ_le_succ hk)
      refine ⟨(d • a') • v, ?_⟩
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_assoc, hd, mul_smul]
    obtain ⟨w, hw⟩ := hzW
    refine ⟨M.proj (k+1) m' + w, ?_⟩
    rw [smul_add]
    have hw' : (r+1).factorial • w = z := hw
    rw [hw']
    dsimp only [z]
    abel

end

/-- Paper: ADI Definition A.3.2.11, p. 112. The unique additive operator on
M_n/n!M_n is induced from the component on the limit by projection. -/
theorem existsUnique_quotientComponent (q : T.Frame) (r : ℕ) (j : Fin q.dim) :
    let V := M.factorialMultiples r
    ∃! f : (M.level r ⧸ V) →+ (M.level r ⧸ V),
      ∀ m, f (V.mkQ (M.proj r m)) = V.mkQ (M.proj r (c.component q j m)) := by
  let V := M.factorialMultiples r
  have hsurj : Function.Surjective (fun m : M.limit ↦ V.mkQ (M.proj r m)) :=
    (Submodule.mkQ_surjective V).comp (M.proj_surjective r)
  have hspec : ∀ x : M.level r ⧸ V, V.mkQ (M.proj r (hsurj x).choose) = x :=
    fun x ↦ (hsurj x).choose_spec
  have hker : ∀ m : M.limit, V.mkQ (M.proj r m) = 0 →
      V.mkQ (M.proj r (c.component q j m)) = 0 := by
    intro m hm
    have hmV : M.proj r m ∈ V := (Submodule.Quotient.mk_eq_zero V).mp hm
    obtain ⟨s₀, hs₀⟩ := (c.existsUnique_components q).exists.choose_spec.1 j r
    let s := max r s₀
    obtain ⟨y, hy⟩ := proj_mem_factorial_of_le M (le_max_left r s₀) m hmV
    obtain ⟨m', hm'⟩ := M.proj_surjective s y
    have hs : M.proj s (m - (r+1).factorial • m') = 0 := by
      rw [map_sub, map_nsmul, hy, hm', sub_self]
    have hs₀' : M.proj s₀ (m - (r+1).factorial • m') = 0 :=
      proj_eq_zero_of_le M (le_max_right r s₀) hs
    have hcomp0 : M.proj r (c.component q j (m - (r+1).factorial • m')) = 0 := hs₀ _ hs₀'
    rw [map_sub, map_nsmul, map_sub, map_nsmul] at hcomp0
    have heq : M.proj r (c.component q j m) = (r+1).factorial • M.proj r (c.component q j m') :=
      sub_eq_zero.mp hcomp0
    exact (Submodule.Quotient.mk_eq_zero V).mpr ⟨M.proj r (c.component q j m'), heq.symm⟩
  have hwd : ∀ m₁ m₂ : M.limit, V.mkQ (M.proj r m₁) = V.mkQ (M.proj r m₂) →
      V.mkQ (M.proj r (c.component q j m₁)) = V.mkQ (M.proj r (c.component q j m₂)) := by
    intro m₁ m₂ heq
    have h0 : V.mkQ (M.proj r (m₁ - m₂)) = 0 := by
      rw [map_sub, map_sub, heq, sub_self]
    have h1 := hker (m₁ - m₂) h0
    rw [map_sub, map_sub, map_sub] at h1
    exact sub_eq_zero.mp h1
  let f : (M.level r ⧸ V) →+ (M.level r ⧸ V) :=
    { toFun := fun x ↦ V.mkQ (M.proj r (c.component q j (hsurj x).choose))
      map_zero' := hker _ (hspec 0)
      map_add' := fun x y ↦ by
        have hsum : V.mkQ (M.proj r ((hsurj (x + y)).choose)) =
            V.mkQ (M.proj r ((hsurj x).choose + (hsurj y).choose)) := by
          rw [hspec (x + y), map_add, map_add, hspec x, hspec y]
        exact (hwd _ _ hsum).trans (by rw [map_add, map_add, map_add]) }
  refine ⟨f, fun m ↦ hwd _ m (hspec _), fun g hg ↦ ?_⟩
  ext x
  obtain ⟨m, rfl⟩ := hsurj x
  exact (hg m).trans (hwd _ m (hspec _)).symm

/-- Paper: ADI (A.3.13), p. 112. The operator induced on the quotient by
factorial multiples at the given positive level. -/
@[expose] def quotientComponent (q : T.Frame) (r : ℕ) (j : Fin q.dim) :
    (M.level r ⧸ M.factorialMultiples r) →+ (M.level r ⧸ M.factorialMultiples r) :=
  (c.existsUnique_quotientComponent q r j).exists.choose

/-- Paper: ADI (A.3.13), p. 112. On a representative from the limit, the
quotient operator applies the component before projecting. -/
theorem quotientComponent_mk (q : T.Frame) (r : ℕ) (j : Fin q.dim) (m : M.limit) :
    let π := (M.factorialMultiples r).mkQ
    c.quotientComponent q r j (π (M.proj r m)) = π (M.proj r (c.component q j m)) :=
  (c.existsUnique_quotientComponent q r j).exists.choose_spec m

section

private theorem iterate_quotientComponent_mk (c : Connection M) (q : T.Frame) (r : ℕ)
    (j : Fin q.dim) (k : ℕ) (m : M.limit) :
    let π := (M.factorialMultiples r).mkQ
    (c.quotientComponent q r j)^[k] (π (M.proj r m)) =
      π (M.proj r ((c.component q j)^[k] m)) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [c.quotientComponent_mk, ih]

end

/-- Paper: ADI Definition A.3.2.11, p. 112. Factorial divisibility is equivalent
to pointwise nilpotence on the finite factorial quotients. -/
theorem isPDQuasiNilpotent_iff (q : T.Frame) (hc : c.IsCartesian) :
    c.IsPDQuasiNilpotent q ↔ ∀ r j (x : M.level r ⧸ M.factorialMultiples r),
      ∃ k : ℕ, (c.quotientComponent q r j)^[k] x = 0 := by
  constructor
  · intro ⟨_, hqn⟩ r j x
    obtain ⟨v, rfl⟩ := (M.factorialMultiples r).mkQ_surjective x
    obtain ⟨m, rfl⟩ := M.proj_surjective r v
    obtain ⟨k₀, hk₀⟩ := hqn m r j
    obtain ⟨y, hy⟩ := hk₀ k₀ le_rfl
    refine ⟨k₀, ?_⟩
    rw [iterate_quotientComponent_mk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, hy.symm⟩
  · intro hnil
    refine ⟨hc, fun m r j ↦ ?_⟩
    obtain ⟨k₀, hk₀⟩ := hnil r j ((M.factorialMultiples r).mkQ (M.proj r m))
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have h0 : (c.quotientComponent q r j)^[k] ((M.factorialMultiples r).mkQ (M.proj r m)) = 0 := by
      rw [show k = (k - k₀) + k₀ from (Nat.sub_add_cancel hk).symm,
        Function.iterate_add_apply, hk₀]
      clear hk₀ hk hnil
      induction k - k₀ with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [iterate_quotientComponent_mk] at h0
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    exact ⟨y, hy.symm⟩

section

private theorem addMonoidHom_iterate_nsmul {Q : Type*} [AddCommGroup Q] (f : Q →+ Q)
    (k a : ℕ) (x : Q) : f^[k] (a • x) = a • f^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [map_nsmul, ih]

private theorem iterate_nsmul_mul {Q : Type*} [AddCommGroup Q] (f : Q →+ Q) {a b : ℕ}
    (ha : ∀ x : Q, ∃ k y, f^[k] x = a • y)
    (hb : ∀ x : Q, ∃ k y, f^[k] x = b • y) :
    ∀ x : Q, ∃ k y, f^[k] x = (a * b) • y := by
  intro x
  obtain ⟨k₁, y, hy⟩ := ha x
  obtain ⟨k₂, z, hz⟩ := hb y
  refine ⟨k₂ + k₁, z, ?_⟩
  rw [Function.iterate_add_apply, hy, addMonoidHom_iterate_nsmul, hz, mul_smul]

private theorem iterate_eq_zero_of_primes {Q : Type*} [AddCommGroup Q] (f : Q →+ Q)
    {N : ℕ} (hN : 0 < N) (hann : ∀ x : Q, N • x = 0)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ N → ∀ x : Q, ∃ k y, f^[k] x = p • y) :
    ∀ x : Q, ∃ k : ℕ, f^[k] x = 0 := by
  have hdiv : ∀ n : ℕ, 0 < n → n ∣ N → ∀ x : Q, ∃ k y, f^[k] x = n • y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hdvd
      by_cases hn1 : n = 1
      · subst hn1
        intro x
        exact ⟨0, x, (one_smul ℕ x).symm⟩
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        let m := n / p
        have hpm : p * m = n := Nat.mul_div_cancel' hpn
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · rw [h0, mul_zero] at hpm; omega
          · exact hpos
        have hm_lt : m < n := by
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        have hm_dvd : m ∣ N := dvd_trans ⟨p, by rw [mul_comm, hpm]⟩ hdvd
        have hp_dvd : p ∣ N := dvd_trans hpn hdvd
        intro x
        obtain ⟨k, y, hy⟩ := iterate_nsmul_mul f (hprimes p hp hp_dvd) (ih m hm_lt hm_pos hm_dvd) x
        exact ⟨k, y, by rwa [hpm] at hy⟩
  intro x
  obtain ⟨k, y, hy⟩ := hdiv N hN dvd_rfl x
  exact ⟨k, hy.trans (hann y)⟩

private noncomputable def ncDeriv {E : Type*} [Ring E] : Polynomial E →+ Polynomial E where
  toFun f := f.sum fun n a ↦ Polynomial.monomial (n - 1) (n • a)
  map_zero' := by simp [Polynomial.sum_def]
  map_add' f g := by
    refine Polynomial.sum_add_index f g _ ?_ ?_
    · intro n; simp only [smul_zero, Polynomial.monomial_zero_right]
    · intro n a b; rw [smul_add, map_add]

private theorem ncDeriv_monomial {E : Type*} [Ring E] (n : ℕ) (a : E) :
    ncDeriv (Polynomial.monomial n a) = Polynomial.monomial (n - 1) (n • a) := by
  change (Polynomial.monomial n a).sum (fun k b ↦ Polynomial.monomial (k - 1) (k • b)) = _
  exact Polynomial.sum_monomial_index a _ (by simp only [smul_zero, Polynomial.monomial_zero_right])

private theorem ncDeriv_coeff {E : Type*} [Ring E] (f : Polynomial E) (k : ℕ) :
    (ncDeriv f).coeff k = (k + 1) • f.coeff (k + 1) := by
  let L : Polynomial E →+ E := (Polynomial.lcoeff E k).toAddMonoidHom.comp ncDeriv
  let R : Polynomial E →+ E :=
    { toFun := fun g ↦ (k + 1) • g.coeff (k + 1)
      map_zero' := by simp only [Polynomial.coeff_zero, smul_zero]
      map_add' := fun g h ↦ by simp only [Polynomial.coeff_add, smul_add] }
  have hLR : L = R := Polynomial.addHom_ext fun n a ↦ by
    change (ncDeriv (Polynomial.monomial n a)).coeff k =
      (k + 1) • (Polynomial.monomial n a).coeff (k + 1)
    rw [ncDeriv_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    cases n with
    | zero =>
      simp only [Nat.zero_sub, zero_smul, ite_self, Nat.zero_ne_add_one, ↓reduceIte, smul_zero]
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff]
      split_ifs with h
      · subst h; rfl
      · simp only [smul_zero]
  exact DFunLike.congr_fun hLR f

private theorem ncDeriv_mul {E : Type*} [Ring E] (f g : Polynomial E) :
    ncDeriv (f * g) = ncDeriv f * g + f * ncDeriv g := by
  have hmono : ∀ (m : ℕ) (a : E) (n : ℕ) (b : E),
      ncDeriv (Polynomial.monomial m a * Polynomial.monomial n b) =
        ncDeriv (Polynomial.monomial m a) * Polynomial.monomial n b +
          Polynomial.monomial m a * ncDeriv (Polynomial.monomial n b) := by
    intro m a n b
    rw [Polynomial.monomial_mul_monomial, ncDeriv_monomial, ncDeriv_monomial, ncDeriv_monomial,
      Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]
    cases m with
    | zero =>
      cases n with
      | zero => simp
      | succ n' =>
        simp only [zero_add, Nat.add_sub_cancel, Nat.zero_sub, zero_smul, zero_mul,
          Polynomial.monomial_zero_right, mul_smul_comm]
    | succ m' =>
      cases n with
      | zero =>
        simp only [add_zero, Nat.add_sub_cancel, Nat.zero_sub, zero_smul, mul_zero,
          Polynomial.monomial_zero_right, smul_mul_assoc]
      | succ n' =>
        have h1 : m' + 1 + (n' + 1) - 1 = m' + (n' + 1) := by omega
        have h2 : m' + 1 + n' = m' + (n' + 1) := by omega
        simp only [Nat.add_sub_cancel, h1, h2, smul_mul_assoc, mul_smul_comm]
        rw [← map_add, ← add_smul]
  have hfix : ∀ (m : ℕ) (a : E), ∀ h : Polynomial E,
      ncDeriv (Polynomial.monomial m a * h) =
        ncDeriv (Polynomial.monomial m a) * h + Polynomial.monomial m a * ncDeriv h := by
    intro m a
    let L : Polynomial E →+ Polynomial E :=
      { toFun := fun h ↦ ncDeriv (Polynomial.monomial m a * h)
        map_zero' := by rw [mul_zero, map_zero]
        map_add' := fun h₁ h₂ ↦ by rw [mul_add, map_add] }
    let R : Polynomial E →+ Polynomial E :=
      { toFun := fun h ↦ ncDeriv (Polynomial.monomial m a) * h + Polynomial.monomial m a * ncDeriv h
        map_zero' := by rw [mul_zero, map_zero, mul_zero, add_zero]
        map_add' := fun h₁ h₂ ↦ by rw [mul_add, map_add, mul_add]; abel }
    have hLR : L = R := Polynomial.addHom_ext fun n b ↦ hmono m a n b
    exact fun h ↦ DFunLike.congr_fun hLR h
  let L : Polynomial E →+ Polynomial E :=
    { toFun := fun h ↦ ncDeriv (h * g)
      map_zero' := by rw [zero_mul, map_zero]
      map_add' := fun h₁ h₂ ↦ by rw [add_mul, map_add] }
  let R : Polynomial E →+ Polynomial E :=
    { toFun := fun h ↦ ncDeriv h * g + h * ncDeriv g
      map_zero' := by rw [map_zero, zero_mul, zero_mul, add_zero]
      map_add' := fun h₁ h₂ ↦ by rw [map_add, add_mul, add_mul]; abel }
  have hLR : L = R := Polynomial.addHom_ext fun m a ↦ hfix m a g
  exact DFunLike.congr_fun hLR f

private theorem ncDeriv_pow {E : Type*} [Ring E] (Z : Polynomial E) (m : ℕ) :
    ncDeriv (Z ^ m) = ∑ j ∈ Finset.range m, Z ^ j * ncDeriv Z * Z ^ (m - 1 - j) := by
  induction m with
  | zero =>
    rw [pow_zero, Finset.range_zero, Finset.sum_empty]
    change ncDeriv (Polynomial.monomial 0 (1 : E)) = 0
    rw [ncDeriv_monomial, zero_smul, Polynomial.monomial_zero_right]
  | succ m ih =>
    rw [pow_succ, ncDeriv_mul, ih, Finset.sum_mul, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [mul_assoc, ← pow_succ]
      congr 2
      omega
    · simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]

private def ringAd {A : Type*} [Ring A] (Z : A) : A →+ A where
  toFun W := Z * W - W * Z
  map_zero' := by simp only [mul_zero, zero_mul, sub_self]
  map_add' W₁ W₂ := by rw [mul_add, add_mul]; abel

private theorem ringAd_iterate {A : Type*} [Ring A] (Z W : A) (n : ℕ) :
    (ringAd Z)^[n] W =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ)) • (Z ^ j * W * Z ^ (n - j)) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_zsmul, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    let F : ℕ → ℕ → A := fun k j ↦ Z ^ j * W * Z ^ (k - j)
    let c : ℕ → ℕ → ℤ := fun k j ↦ (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)
    have had : ∀ j ∈ Finset.range (n + 1),
        ringAd Z (c n j • F n j) = c n j • F (n + 1) (j + 1) - c n j • F (n + 1) j := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_zsmul, ← smul_sub]
      congr 1
      change Z * (Z ^ j * W * Z ^ (n - j)) - (Z ^ j * W * Z ^ (n - j)) * Z =
        Z ^ (j + 1) * W * Z ^ (n + 1 - (j + 1)) - Z ^ j * W * Z ^ (n + 1 - j)
      have h1 : n + 1 - (j + 1) = n - j := by omega
      have h2 : n + 1 - j = n - j + 1 := by omega
      rw [h1, h2, pow_succ', pow_succ, ← mul_assoc Z (Z ^ j * W), ← mul_assoc Z (Z ^ j),
        mul_assoc (Z ^ j * W)]
    calc
      ∑ j ∈ Finset.range (n + 1), ringAd Z (c n j • F n j)
        = ∑ j ∈ Finset.range (n + 1), (c n j • F (n + 1) (j + 1) - c n j • F (n + 1) j) :=
          Finset.sum_congr rfl had
      _ = (∑ j ∈ Finset.range (n + 1), c n j • F (n + 1) (j + 1)) -
            (∑ j ∈ Finset.range (n + 1), c n j • F (n + 1) j) := Finset.sum_sub_distrib _ _
      _ = (∑ j ∈ Finset.range n, c n j • F (n + 1) (j + 1) + c n n • F (n + 1) (n + 1)) -
            (∑ j ∈ Finset.range n, c n (j + 1) • F (n + 1) (j + 1) + c n 0 • F (n + 1) 0) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
      _ = (-(c n 0)) • F (n + 1) 0 +
            (∑ j ∈ Finset.range n, (c n j - c n (j + 1)) • F (n + 1) (j + 1)) +
            c n n • F (n + 1) (n + 1) := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, neg_zsmul]
          abel
      _ = c (n + 1) 0 • F (n + 1) 0 +
            (∑ j ∈ Finset.range n, c (n + 1) (j + 1) • F (n + 1) (j + 1)) +
            c (n + 1) (n + 1) • F (n + 1) (n + 1) := by
          congr 1
          · congr 1
            · congr 1
              dsimp only [c]
              simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ,
                mul_neg_one]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjn : j < n := Finset.mem_range.mp hj
              congr 1
              dsimp only [c]
              have hsub : n + 1 - (j + 1) = n - j := by omega
              have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
              rw [hsub, Nat.choose_succ_succ, Nat.cast_add, hsub2, pow_succ, mul_neg_one]
              ring
          · congr 1
            dsimp only [c]
            simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
      _ = ∑ j ∈ Finset.range (n + 2), c (n + 1) j • F (n + 1) j := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ', add_comm (c (n + 1) 0 • F (n + 1) 0)]

private theorem prime_dvd_signed_choose_pred_sub_one {p : ℕ} (hp : p.Prime) :
    ∀ j < p, (p : ℤ) ∣ (-1 : ℤ) ^ (p - 1 - j) * ((p - 1).choose j : ℤ) - 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact ⟨-1, by norm_num⟩
    · have heven : Even (p - 1) := by
        obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hodd
        exact ⟨k, by omega⟩
      rw [heven.neg_one_pow, sub_self]
      exact dvd_zero _
  | succ j ih =>
    intro hj1
    have hj : j < p := Nat.lt_of_succ_lt hj1
    have hpas : (p - 1).choose j + (p - 1).choose (j + 1) = p.choose (j + 1) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
      conv_rhs => rw [hp1]
      exact (Nat.choose_succ_succ (p - 1) j).symm
    have hdvd : (p : ℤ) ∣ (((p - 1).choose j : ℤ) + ((p - 1).choose (j + 1) : ℤ)) := by
      have hnat : p ∣ p.choose (j + 1) := hp.dvd_choose_self (Nat.succ_ne_zero j) hj1
      rw [← hpas] at hnat
      exact_mod_cast hnat
    have hdiff : (-1 : ℤ) ^ (p - 1 - (j + 1)) * ((p - 1).choose (j + 1) : ℤ) -
        (-1 : ℤ) ^ (p - 1 - j) * ((p - 1).choose j : ℤ) =
        (-1 : ℤ) ^ (p - 1 - (j + 1)) *
          (((p - 1).choose j : ℤ) + ((p - 1).choose (j + 1) : ℤ)) := by
      have hsub : p - 1 - j = (p - 1 - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ, mul_neg_one]
      ring
    have hstep : (p : ℤ) ∣ (-1 : ℤ) ^ (p - 1 - (j + 1)) * ((p - 1).choose (j + 1) : ℤ) -
        (-1 : ℤ) ^ (p - 1 - j) * ((p - 1).choose j : ℤ) := by
      rw [hdiff]
      exact dvd_mul_of_dvd_right hdvd _
    have hsum := dvd_add hstep (ih hj)
    convert hsum using 1
    ring

private theorem coeff_nsmul {E : Type*} [Ring E] (m : ℕ) (f : Polynomial E) (n : ℕ) :
    (m • f).coeff n = m • f.coeff n := by
  induction m with
  | zero => simp only [zero_smul, Polynomial.coeff_zero]
  | succ k ih => rw [succ_nsmul, succ_nsmul, Polynomial.coeff_add, ih]

private theorem ncDeriv_pow_prime {E : Type*} [Ring E] {p : ℕ} (hp : p.Prime)
    (hchar : ∀ e : E, p • e = 0) (Z : Polynomial E) :
    ncDeriv (Z ^ p) = (ringAd Z)^[p - 1] (ncDeriv Z) := by
  have hcharZ : ∀ f : Polynomial E, (p : ℤ) • f = 0 := fun f ↦ by
    rw [natCast_zsmul]
    ext n
    rw [Polynomial.coeff_zero, coeff_nsmul, hchar]
  rw [ncDeriv_pow, ringAd_iterate]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [hp1]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjp : j < p := Finset.mem_range.mp hj
  obtain ⟨q, hq⟩ := prime_dvd_signed_choose_pred_sub_one hp j hjp
  have hc : (-1 : ℤ) ^ (p - 1 - j) * ((p - 1).choose j : ℤ) = 1 + (p : ℤ) * q := by linarith
  rw [hc, add_zsmul, one_zsmul, mul_comm (p : ℤ) q, mul_zsmul, hcharZ, zsmul_zero, add_zero]

private theorem coeff_mul_linear {E : Type*} [Ring E] (f : Polynomial E) (X Y : E) (n : ℕ) :
    (f * (Polynomial.C X * Polynomial.X + Polynomial.C Y)).coeff n =
      f.coeff n * Y + (if n = 0 then 0 else f.coeff (n - 1) * X) := by
  let L : Polynomial E →+ E :=
    { toFun := fun g ↦ (g * (Polynomial.C X * Polynomial.X + Polynomial.C Y)).coeff n
      map_zero' := by simp only [zero_mul, Polynomial.coeff_zero]
      map_add' := fun g h ↦ by simp only [add_mul, Polynomial.coeff_add] }
  let R : Polynomial E →+ E :=
    { toFun := fun g ↦ g.coeff n * Y + (if n = 0 then 0 else g.coeff (n - 1) * X)
      map_zero' := by simp only [Polynomial.coeff_zero, zero_mul, ite_self, add_zero]
      map_add' := fun g h ↦ by
        simp only [Polynomial.coeff_add, add_mul]
        split_ifs <;> abel }
  have hLR : L = R := Polynomial.addHom_ext fun m a ↦ by
    change (Polynomial.monomial m a * (Polynomial.C X * Polynomial.X + Polynomial.C Y)).coeff n =
      (Polynomial.monomial m a).coeff n * Y +
        if n = 0 then 0 else (Polynomial.monomial m a).coeff (n - 1) * X
    rw [Polynomial.C_mul_X_eq_monomial, ← Polynomial.monomial_zero_left (a := Y), mul_add,
      Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
      Polynomial.coeff_add]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    cases n with
    | zero =>
      simp only [add_zero, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add]
      split_ifs <;> simp
    | succ k =>
      simp only [add_zero, Nat.add_right_cancel_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel]
      split_ifs <;> simp_all [add_comm]
  exact DFunLike.congr_fun hLR f

private theorem coeff_linear_mul {E : Type*} [Ring E] (f : Polynomial E) (X Y : E) (n : ℕ) :
    ((Polynomial.C X * Polynomial.X + Polynomial.C Y) * f).coeff n =
      Y * f.coeff n + (if n = 0 then 0 else X * f.coeff (n - 1)) := by
  let L : Polynomial E →+ E :=
    { toFun := fun g ↦ ((Polynomial.C X * Polynomial.X + Polynomial.C Y) * g).coeff n
      map_zero' := by simp only [mul_zero, Polynomial.coeff_zero]
      map_add' := fun g h ↦ by simp only [mul_add, Polynomial.coeff_add] }
  let R : Polynomial E →+ E :=
    { toFun := fun g ↦ Y * g.coeff n + (if n = 0 then 0 else X * g.coeff (n - 1))
      map_zero' := by simp only [Polynomial.coeff_zero, mul_zero, ite_self, add_zero]
      map_add' := fun g h ↦ by
        simp only [Polynomial.coeff_add, mul_add]
        split_ifs <;> abel }
  have hLR : L = R := Polynomial.addHom_ext fun m a ↦ by
    change ((Polynomial.C X * Polynomial.X + Polynomial.C Y) * Polynomial.monomial m a).coeff n =
      Y * (Polynomial.monomial m a).coeff n +
        if n = 0 then 0 else X * (Polynomial.monomial m a).coeff (n - 1)
    rw [Polynomial.C_mul_X_eq_monomial, ← Polynomial.monomial_zero_left (a := Y), add_mul,
      Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
      Polynomial.coeff_add]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    cases n with
    | zero =>
      simp only [zero_add, ↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, false_and]
      split_ifs <;> simp
    | succ k =>
      have h1 : (1 + m = k + 1) ↔ (m = k) := by omega
      simp only [zero_add, h1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      split_ifs <;> simp_all [add_comm]
  exact DFunLike.congr_fun hLR f

private theorem linear_pow_coeff_bounds {E : Type*} [Ring E] (X Y : E) (m : ℕ) :
    ((Polynomial.C X * Polynomial.X + Polynomial.C Y) ^ m).coeff 0 = Y ^ m ∧
    ((Polynomial.C X * Polynomial.X + Polynomial.C Y) ^ m).coeff m = X ^ m ∧
    ∀ n, m < n → ((Polynomial.C X * Polynomial.X + Polynomial.C Y) ^ m).coeff n = 0 := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_zero, pow_zero]; exact AddMonoidAlgebra.coeff_one_zero
    · rw [pow_zero, pow_zero]; exact AddMonoidAlgebra.coeff_one_zero
    · intro n hn
      rw [pow_zero, ← Polynomial.C_1, Polynomial.coeff_C]
      simp [Nat.ne_of_gt hn]
  | succ m ih =>
    rcases ih with ⟨h0, hm, hgt⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, coeff_mul_linear]
      simp only [↓reduceIte, add_zero, h0, pow_succ]
    · rw [pow_succ, coeff_mul_linear]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        hgt (m + 1) (Nat.lt_succ_self m), zero_mul, zero_add, hm, pow_succ]
    · intro n hn
      rw [pow_succ, coeff_mul_linear]
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, hgt n (by omega), hgt (n - 1) (by omega), zero_mul, add_zero]

private noncomputable def evalOne {E : Type*} [Ring E] : Polynomial E →+* E where
  toFun f := f.sum fun _ a ↦ a
  map_zero' := by simp [Polynomial.sum_def]
  map_one' := by
    change (Polynomial.monomial 0 (1 : E)).sum (fun _ a ↦ a) = 1
    exact Polynomial.sum_monomial_index 1 _ rfl
  map_add' f g := Polynomial.sum_add_index f g _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  map_mul' f g := by
    have hfix : ∀ (m : ℕ) (a : E) (h : Polynomial E),
        (Polynomial.monomial m a * h).sum (fun _ b ↦ b) = a * h.sum (fun _ b ↦ b) := by
      intro m a
      let L : Polynomial E →+ E :=
        { toFun := fun h ↦ (Polynomial.monomial m a * h).sum (fun _ b ↦ b)
          map_zero' := by simp [Polynomial.sum_def]
          map_add' := fun h₁ h₂ ↦ by
            rw [mul_add]; exact Polynomial.sum_add_index _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) }
      let R : Polynomial E →+ E :=
        { toFun := fun h ↦ a * h.sum (fun _ b ↦ b)
          map_zero' := by simp [Polynomial.sum_def]
          map_add' := fun h₁ h₂ ↦ by
            rw [Polynomial.sum_add_index h₁ h₂ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), mul_add] }
      have hLR : L = R := Polynomial.addHom_ext fun n b ↦ by
        change (Polynomial.monomial m a * Polynomial.monomial n b).sum (fun _ c ↦ c) =
          a * (Polynomial.monomial n b).sum (fun _ c ↦ c)
        rw [Polynomial.monomial_mul_monomial, Polynomial.sum_monomial_index _ _ rfl,
          Polynomial.sum_monomial_index _ _ rfl]
      exact fun h ↦ DFunLike.congr_fun hLR h
    let L : Polynomial E →+ E :=
      { toFun := fun h ↦ (h * g).sum (fun _ b ↦ b)
        map_zero' := by simp [Polynomial.sum_def]
        map_add' := fun h₁ h₂ ↦ by
          rw [add_mul]; exact Polynomial.sum_add_index _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) }
    let R : Polynomial E →+ E :=
      { toFun := fun h ↦ h.sum (fun _ b ↦ b) * g.sum (fun _ b ↦ b)
        map_zero' := by simp [Polynomial.sum_def]
        map_add' := fun h₁ h₂ ↦ by
          rw [Polynomial.sum_add_index h₁ h₂ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), add_mul] }
    have hLR : L = R := Polynomial.addHom_ext fun m a ↦ by
      change (Polynomial.monomial m a * g).sum (fun _ b ↦ b) =
        (Polynomial.monomial m a).sum (fun _ b ↦ b) * g.sum (fun _ b ↦ b)
      rw [Polynomial.sum_monomial_index _ _ rfl, hfix]
    exact DFunLike.congr_fun hLR f

private theorem evalOne_eq_sum_range {E : Type*} [Ring E] (f : Polynomial E) (N : ℕ)
    (hgt : ∀ n, N < n → f.coeff n = 0) :
    evalOne f = ∑ n ∈ Finset.range (N + 1), f.coeff n := by
  change f.sum (fun _ a ↦ a) = _
  rw [Polynomial.sum_def]
  refine Finset.sum_subset (fun n hn ↦ ?_) (fun n _ hn ↦ ?_)
  · rw [Finset.mem_range]
    by_contra h
    have hgt' : N < n := by omega
    exact (Polynomial.mem_support_iff.mp hn) (hgt n hgt')
  · exact Classical.byContradiction fun hne ↦ hn (Polynomial.mem_support_iff.mpr hne)

private def polyAd {V : Type*} [AddCommGroup V] (br : V → V → V) (x y : V) :
    (ℕ → V) → (ℕ → V) :=
  fun g n ↦ br y (g n) + (if n = 0 then 0 else br x (g (n - 1)))

private noncomputable def jacobsonSum (p : ℕ) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (br : V → V → V) (x y : V) : V :=
  ∑ k ∈ Finset.range (p - 1),
    ((k + 1 : ℕ) : ZMod p)⁻¹ • (polyAd br x y)^[p - 1] (fun n ↦ if n = 0 then x else 0) k

private theorem jacobson_add_pow {p : ℕ} (hp : p.Prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (br : V → V → V)
    {E : Type*} [Ring E] [Module (ZMod p) E]
    (ρ : V →ₗ[ZMod p] E) (hρ : ∀ u v, ρ (br u v) = ρ u * ρ v - ρ v * ρ u) (x y : V) :
    (ρ x + ρ y) ^ p = (ρ x) ^ p + (ρ y) ^ p + ρ (jacobsonSum p br x y) := by
  let Z : Polynomial E := Polynomial.C (ρ x) * Polynomial.X + Polynomial.C (ρ y)
  have hchar : ∀ e : E, p • e = 0 := fun e ↦ by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have hncZ : ncDeriv Z = Polynomial.C (ρ x) := by
    dsimp only [Z]
    rw [map_add, Polynomial.C_mul_X_eq_monomial, ← Polynomial.monomial_zero_left (a := ρ y),
      ncDeriv_monomial, ncDeriv_monomial, Nat.sub_self, one_smul, zero_smul,
      Polynomial.monomial_zero_right, add_zero, Polynomial.monomial_zero_left]
  have hnc : ncDeriv (Z ^ p) = (ringAd Z)^[p - 1] (Polynomial.C (ρ x)) := by
    rw [ncDeriv_pow_prime hp hchar Z, hncZ]
  have had_step : ∀ (g : ℕ → V) (G : Polynomial E), (∀ n, G.coeff n = ρ (g n)) →
      ∀ n, (ringAd Z G).coeff n = ρ (polyAd br x y g n) := by
    intro g G hG n
    change (Z * G - G * Z).coeff n = ρ (br y (g n) + if n = 0 then 0 else br x (g (n - 1)))
    rw [Polynomial.coeff_sub, coeff_linear_mul, coeff_mul_linear, hG n, map_add, hρ]
    cases n with
    | zero => simp only [↓reduceIte, add_zero, map_zero]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        hG k, hρ]
      abel
  have had_iter : ∀ m n, ((ringAd Z)^[m] (Polynomial.C (ρ x))).coeff n =
      ρ ((polyAd br x y)^[m] (fun k ↦ if k = 0 then x else 0) n) := by
    intro m
    induction m with
    | zero =>
      intro n
      simp only [Function.iterate_zero, id_eq, Polynomial.coeff_C]
      split_ifs <;> simp
    | succ m ih =>
      intro n
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact had_step _ _ ih n
  have hevZ : evalOne Z = ρ x + ρ y := by
    dsimp only [Z]
    rw [map_add, Polynomial.C_mul_X_eq_monomial, ← Polynomial.monomial_zero_left (a := ρ y)]
    change (Polynomial.monomial 1 (ρ x)).sum (fun _ a ↦ a) +
      (Polynomial.monomial 0 (ρ y)).sum (fun _ a ↦ a) = _
    rw [Polynomial.sum_monomial_index _ _ rfl, Polynomial.sum_monomial_index _ _ rfl]
  have hbounds := linear_pow_coeff_bounds (ρ x) (ρ y) p
  have hsum : (ρ x + ρ y) ^ p = ∑ n ∈ Finset.range (p + 1), (Z ^ p).coeff n := by
    rw [← hevZ, ← map_pow, evalOne_eq_sum_range (Z ^ p) p hbounds.2.2]
  have hsplit : ∑ n ∈ Finset.range p, (Z ^ p).coeff n =
      (Z ^ p).coeff 0 + ∑ k ∈ Finset.range (p - 1), (Z ^ p).coeff (k + 1) := by
    have h1 : Finset.range p = Finset.range ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_le]
    rw [h1, Finset.sum_range_succ', add_comm]
  rw [hsum, Finset.sum_range_succ, hbounds.2.1, hsplit, hbounds.1]
  have hmid : ∑ k ∈ Finset.range (p - 1), (Z ^ p).coeff (k + 1) = ρ (jacobsonSum p br x y) := by
    rw [jacobsonSum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k + 1 < p := by
      have := Finset.mem_range.mp hk; omega
    have hcop : Nat.Coprime (k + 1) p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hklt)).symm
    have hinv : ((k + 1 : ℕ) : ZMod p)⁻¹ * ((k + 1 : ℕ) : ZMod p) = 1 := by
      rw [mul_comm, ZMod.coe_mul_inv_eq_one _ hcop]
    rw [map_smul, ← had_iter (p - 1) k, ← hnc, ncDeriv_coeff,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ← mul_smul, hinv, one_smul]
  rw [hmid]
  abel

private def hochschildCoeff {R : Type*} [CommRing R] (δ : R →+ R) (a : R) : ℕ → ℕ → R
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => a * (δ (hochschildCoeff δ a n j) +
      if j = 0 then 0 else hochschildCoeff δ a n (j - 1))

private theorem deriv_one_eq_zero {R : Type*} [CommRing R] (δ : R →+ R)
    (hδ : ∀ r s, δ (r * s) = r * δ s + s * δ r) : δ 1 = 0 := by
  have h := hδ 1 1
  simp only [one_mul] at h
  have h' := congrArg (· - δ 1) h
  simp only [sub_self, add_sub_cancel_right] at h'
  exact h'.symm

private theorem hochschildCoeff_eq_zero_of_lt {R : Type*} [CommRing R] (δ : R →+ R) (a : R) :
    ∀ n j, n < j → hochschildCoeff δ a n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    simp only [hochschildCoeff, Nat.ne_of_gt hj, ↓reduceIte]
  | succ n ih =>
    intro j hj
    simp only [hochschildCoeff]
    rw [ih j (by omega), map_zero, zero_add]
    split_ifs with h0
    · rw [mul_zero]
    · rw [ih (j - 1) (by omega), mul_zero]

private theorem hochschildCoeff_zero {R : Type*} [CommRing R] (δ : R →+ R)
    (hδ : ∀ r s, δ (r * s) = r * δ s + s * δ r) (a : R) :
    ∀ n, 1 ≤ n → hochschildCoeff δ a n 0 = 0 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero =>
      simp only [hochschildCoeff, ↓reduceIte, add_zero, deriv_one_eq_zero δ hδ, mul_zero]
    | succ n ih =>
      rw [hochschildCoeff]
      simp only [↓reduceIte, add_zero]
      rw [ih (Nat.succ_pos n), map_zero, mul_zero]

private theorem hochschildCoeff_self {R : Type*} [CommRing R] (δ : R →+ R) (a : R) (n : ℕ) :
    hochschildCoeff δ a n n = a ^ n := by
  induction n with
  | zero => simp [hochschildCoeff]
  | succ n ih =>
    simp only [hochschildCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [hochschildCoeff_eq_zero_of_lt δ a n (n + 1) (Nat.lt_succ_self n), map_zero, zero_add,
      ih, pow_succ']

private theorem hochschildCoeff_one {R : Type*} [CommRing R] (δ : R →+ R)
    (hδ : ∀ r s, δ (r * s) = r * δ s + s * δ r) (a : R) (n : ℕ) :
    hochschildCoeff δ a (n + 1) 1 = (fun b ↦ a * δ b)^[n] a := by
  induction n with
  | zero =>
    simp only [hochschildCoeff, one_ne_zero, ↓reduceIte, Nat.sub_self, map_zero, zero_add, mul_one,
      Function.iterate_zero, id_eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, hochschildCoeff]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
    rw [hochschildCoeff_zero δ hδ a (n + 1) (Nat.succ_pos n), add_zero]

private theorem hochschild_iterate {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (δ : R →+ R) (a : R) (φ : N →+ N) (hφ : ∀ r x, φ (r • x) = δ r • x + r • φ x)
    (n : ℕ) (x : N) :
    (fun y ↦ a • φ y)^[n] x =
      ∑ j ∈ Finset.range (n + 1), hochschildCoeff δ a n j • φ^[j] x := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add, Finset.range_one, Finset.sum_singleton,
      hochschildCoeff, ↓reduceIte, one_smul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum, Finset.smul_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        a • φ (hochschildCoeff δ a n j • φ^[j] x) =
          (a * δ (hochschildCoeff δ a n j)) • φ^[j] x +
            (a * hochschildCoeff δ a n j) • φ^[j + 1] x := by
      intro j _
      rw [hφ, smul_add, smul_smul, smul_smul, ← Function.iterate_succ_apply' φ j x]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range (n + 2),
        (a * δ (hochschildCoeff δ a n j)) • φ^[j] x =
        ∑ j ∈ Finset.range (n + 1), (a * δ (hochschildCoeff δ a n j)) • φ^[j] x := by
      rw [Finset.sum_range_succ, hochschildCoeff_eq_zero_of_lt δ a n (n + 1) (Nat.lt_succ_self n),
        map_zero, mul_zero, zero_smul, add_zero]
    have h2 : ∑ j ∈ Finset.range (n + 2),
        (if j = 0 then (0 : R) else a * hochschildCoeff δ a n (j - 1)) • φ^[j] x =
        ∑ j ∈ Finset.range (n + 1), (a * hochschildCoeff δ a n j) • φ^[j + 1] x := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_smul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hochschildCoeff, mul_add, add_smul]
    split_ifs <;> simp

private theorem hochschildCoeff_prime_eq_zero {p : ℕ} (hp : p.Prime)
    {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (δ : R →ₗ[ZMod p] R) (hδ : ∀ r s, δ (r * s) = r * δ s + s * δ r)
    (a : R) {r : ℕ} (hr2 : 2 ≤ r) (hrp : r < p) :
    hochschildCoeff δ.toAddMonoidHom a p r = 0 := by
  let E := Module.End (ZMod p) (Polynomial R)
  have hcharE : ∀ e : E, p • e = 0 := fun e ↦ by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  let mulL : R → E := fun b ↦
    { toFun := fun f ↦ b • f
      map_add' := fun f g ↦ smul_add b f g
      map_smul' := fun z f ↦ by simp only [RingHom.id_apply]; rw [smul_comm] }
  have hmulL_mul : ∀ b c : R, mulL b * mulL c = mulL (b * c) := fun b c ↦
    LinearMap.ext fun f ↦ (mul_smul b c f).symm
  have hmulL_add : ∀ b c : R, mulL (b + c) = mulL b + mulL c := fun b c ↦
    LinearMap.ext fun f ↦ add_smul b c f
  let φ₀_add : Polynomial R →+ Polynomial R :=
    { toFun := fun f ↦ f.sum fun n b ↦ Polynomial.monomial n (δ b) + Polynomial.monomial (n + 1) b
      map_zero' := by simp [Polynomial.sum_def]
      map_add' := fun f g ↦ Polynomial.sum_add_index f g _
        (fun n ↦ by simp only [map_zero, add_zero])
        (fun n b₁ b₂ ↦ by simp only [map_add]; abel) }
  have hφ₀_mono : ∀ n b, φ₀_add (Polynomial.monomial n b) =
      Polynomial.monomial n (δ b) + Polynomial.monomial (n + 1) b := fun n b ↦
    Polynomial.sum_monomial_index b
      (fun k c ↦ Polynomial.monomial k (δ c) + Polynomial.monomial (k + 1) c)
      (by simp only [map_zero, add_zero])
  let φ₀ : E :=
    { toFun := φ₀_add
      map_add' := φ₀_add.map_add
      map_smul' := fun z f ↦ by
        simp only [RingHom.id_apply]
        let L : Polynomial R →+ Polynomial R :=
          { toFun := fun g ↦ φ₀_add (z • g)
            map_zero' := by rw [smul_zero, map_zero]
            map_add' := fun g₁ g₂ ↦ by rw [smul_add, map_add] }
        let R' : Polynomial R →+ Polynomial R :=
          { toFun := fun g ↦ z • φ₀_add g
            map_zero' := by rw [map_zero, smul_zero]
            map_add' := fun g₁ g₂ ↦ by rw [map_add, smul_add] }
        have hLR : L = R' := Polynomial.addHom_ext fun n b ↦ by
          change φ₀_add (z • Polynomial.monomial n b) = z • φ₀_add (Polynomial.monomial n b)
          rw [Polynomial.smul_monomial, hφ₀_mono, hφ₀_mono, map_smul, smul_add,
            Polynomial.smul_monomial, Polynomial.smul_monomial]
        exact DFunLike.congr_fun hLR f }
  have hφ₀_leib : ∀ b : R, φ₀ * mulL b = mulL (δ b) + mulL b * φ₀ := by
    intro b
    refine LinearMap.toAddMonoidHom_injective (Polynomial.addHom_ext fun n c ↦ ?_)
    change φ₀_add (b • Polynomial.monomial n c) =
      δ b • Polynomial.monomial n c + b • φ₀_add (Polynomial.monomial n c)
    rw [Polynomial.smul_monomial, hφ₀_mono, hφ₀_mono, smul_eq_mul, hδ b c,
      smul_add, Polynomial.smul_monomial, Polynomial.smul_monomial, Polynomial.smul_monomial,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, mul_comm c (δ b)]
    abel
  let Φ : Polynomial E := Polynomial.C (1 : E) * Polynomial.X + Polynomial.C φ₀
  let Z : Polynomial E := Polynomial.C (mulL a) * Polynomial.X + Polynomial.C (mulL a * φ₀)
  have hZ_eq : Z = Polynomial.C (mulL a) * Φ := by
    dsimp only [Z, Φ]
    rw [mul_add, ← mul_assoc, ← map_mul, mul_one, ← map_mul]
  have hX_comm : ∀ e : E, Polynomial.X * Polynomial.C e = Polynomial.C e * Polynomial.X := by
    intro e
    have hX1 : (Polynomial.X : Polynomial E) = Polynomial.monomial 1 1 := by
      rw [← Polynomial.C_mul_X_eq_monomial, Polynomial.C_1, one_mul]
    rw [Polynomial.C_mul_X_eq_monomial, ← Polynomial.monomial_zero_left (a := e), hX1,
      Polynomial.monomial_mul_monomial, one_mul, add_zero]
  have hΦ_comm : ∀ b : R, Φ * Polynomial.C (mulL b) =
      Polynomial.C (mulL (δ b)) + Polynomial.C (mulL b) * Φ := by
    intro b
    dsimp only [Φ]
    rw [add_mul, mul_assoc, hX_comm, ← mul_assoc, ← map_mul, one_mul, ← map_mul, hφ₀_leib b,
      map_add, map_mul, mul_add, ← mul_assoc, Polynomial.C_1, mul_one]
    abel
  have hZ_pow : ∀ n, Z ^ n = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (mulL (hochschildCoeff δ.toAddMonoidHom a n j)) * Φ ^ j := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, zero_add, Finset.range_one, Finset.sum_singleton, hochschildCoeff,
        ↓reduceIte, mul_one]
      have h1 : mulL (1 : R) = 1 := LinearMap.ext fun f ↦ one_smul R f
      rw [h1, map_one]
    | succ n ih =>
      rw [pow_succ', ih, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          Z * (Polynomial.C (mulL (hochschildCoeff δ.toAddMonoidHom a n j)) * Φ ^ j) =
            Polynomial.C (mulL (a * δ (hochschildCoeff δ.toAddMonoidHom a n j))) * Φ ^ j +
            Polynomial.C (mulL (a * hochschildCoeff δ.toAddMonoidHom a n j)) * Φ ^ (j + 1) := by
        intro j _
        rw [hZ_eq, mul_assoc, ← mul_assoc Φ, hΦ_comm, add_mul, mul_add, ← mul_assoc, ← map_mul,
          hmulL_mul, ← mul_assoc, ← mul_assoc, ← map_mul, hmulL_mul, mul_assoc, pow_succ']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have h1 : ∑ j ∈ Finset.range (n + 2),
          Polynomial.C (mulL (a * δ (hochschildCoeff δ.toAddMonoidHom a n j))) * Φ ^ j =
          ∑ j ∈ Finset.range (n + 1),
            Polynomial.C (mulL (a * δ (hochschildCoeff δ.toAddMonoidHom a n j))) * Φ ^ j := by
        rw [Finset.sum_range_succ,
          hochschildCoeff_eq_zero_of_lt δ.toAddMonoidHom a n (n + 1) (Nat.lt_succ_self n),
          map_zero, mul_zero]
        have h0 : mulL (0 : R) = 0 := LinearMap.ext fun f ↦ zero_smul R f
        rw [h0, map_zero, zero_mul, add_zero]
      have h2 : ∑ j ∈ Finset.range (n + 2),
          Polynomial.C (mulL (if j = 0 then (0 : R) else
            a * hochschildCoeff δ.toAddMonoidHom a n (j - 1))) * Φ ^ j =
          ∑ j ∈ Finset.range (n + 1),
            Polynomial.C (mulL (a * hochschildCoeff δ.toAddMonoidHom a n j)) * Φ ^ (j + 1) := by
        rw [Finset.sum_range_succ']
        have h0 : mulL (0 : R) = 0 := LinearMap.ext fun f ↦ zero_smul R f
        simp only [↓reduceIte, h0, map_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_sub_cancel]
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_mul, ← map_add, ← hmulL_add]
      congr 3
      simp only [hochschildCoeff, mul_add]
      split_ifs <;> simp
  have hΦ_pow_one : ∀ j k, ((Φ ^ j).coeff k) (1 : Polynomial R) =
      if k ≤ j then (j.choose k) • Polynomial.monomial (j - k) (1 : R) else 0 := by
    intro j
    induction j with
    | zero =>
      intro k
      rw [pow_zero, ← Polynomial.C_1, Polynomial.coeff_C]
      cases k with
      | zero => simp [Polynomial.monomial_zero_left]
      | succ k => simp; rfl
    | succ j ih =>
      intro k
      rw [pow_succ', coeff_linear_mul]
      change φ₀ (((Φ ^ j).coeff k) 1) +
        (if k = 0 then (0 : E) else (1 : E) * (Φ ^ j).coeff (k - 1)) 1 = _
      have hφ1 : ∀ m, φ₀ (Polynomial.monomial m (1 : R)) = Polynomial.monomial (m + 1) (1 : R) := by
        intro m
        have hδ1 : δ 1 = 0 := deriv_one_eq_zero δ.toAddMonoidHom hδ
        change φ₀_add (Polynomial.monomial m 1) = _
        rw [hφ₀_mono, hδ1, Polynomial.monomial_zero_right, zero_add]
      cases k with
      | zero =>
        simp only [↓reduceIte, Nat.zero_le, ih 0, Nat.choose_zero_right, one_smul, Nat.sub_zero,
          hφ1]
        rw [LinearMap.zero_apply, add_zero]
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_mul,
          Nat.add_sub_cancel]
        rw [ih (k + 1), ih k]
        by_cases hkj : k + 1 ≤ j
        · have hkj' : k ≤ j := Nat.le_of_succ_le hkj
          have hkj1 : k + 1 ≤ j + 1 := Nat.le_succ_of_le hkj
          simp only [hkj, hkj', hkj1, ↓reduceIte, map_nsmul, hφ1]
          have hsub : j - (k + 1) + 1 = j + 1 - (k + 1) := by omega
          have hsub2 : j - k = j + 1 - (k + 1) := by omega
          rw [hsub, hsub2, ← add_smul, add_comm (j.choose (k + 1)), ← Nat.choose_succ_succ]
        · by_cases hkj' : k ≤ j
          · have heq : k = j := by omega
            subst heq
            simp only [hkj, le_refl, ↓reduceIte, map_zero, zero_add, Nat.choose_self, one_smul,
              Nat.sub_self]
          · have hkj1 : ¬ k + 1 ≤ j + 1 := by omega
            simp only [hkj, hkj', hkj1, ↓reduceIte, map_zero, add_zero]
  have hΦ_c0 : ∀ j k, (((Φ ^ j).coeff k) (1 : Polynomial R)).coeff 0 =
      if j = k then 1 else 0 := by
    intro j k
    rw [hΦ_pow_one j k]
    split_ifs with hkj hjk
    · subst hjk
      simp only [Nat.choose_self, one_smul, Nat.sub_self, Polynomial.coeff_monomial,
        Finsupp.single_eq_same]
    · have hne : j - k ≠ 0 := by omega
      rw [coeff_nsmul, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · omega
    · exact Polynomial.coeff_zero 0
  have hC_mul_coeff : ∀ (e : E) (f : Polynomial E) (k : ℕ),
      (Polynomial.C e * f).coeff k = e * f.coeff k := by
    intro e f k
    have h := coeff_linear_mul f 0 e k
    simp only [map_zero, zero_mul, zero_add, ite_self, add_zero] at h
    exact h
  have hZ_coeff : ∀ n k, k ≤ n →
      (((Z ^ n).coeff k) (1 : Polynomial R)).coeff 0 = hochschildCoeff δ.toAddMonoidHom a n k := by
    intro n k hkn
    rw [hZ_pow n]
    change (((Polynomial.lcoeff E k) (∑ j ∈ Finset.range (n + 1),
      Polynomial.C (mulL (hochschildCoeff δ.toAddMonoidHom a n j)) * Φ ^ j))
      (1 : Polynomial R)).coeff 0 = _
    rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
    change (Polynomial.lcoeff R 0) (∑ j ∈ Finset.range (n + 1),
      ((Polynomial.C (mulL (hochschildCoeff δ.toAddMonoidHom a n j)) * Φ ^ j).coeff k)
        (1 : Polynomial R)) = _
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (((Polynomial.C (mulL (hochschildCoeff δ.toAddMonoidHom a n j)) * Φ ^ j).coeff k)
          (1 : Polynomial R)).coeff 0 =
        if j = k then hochschildCoeff δ.toAddMonoidHom a n k else 0 := by
      intro j _
      rw [hC_mul_coeff]
      change (hochschildCoeff δ.toAddMonoidHom a n j • ((Φ ^ j).coeff k) 1).coeff 0 = _
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hΦ_c0 j k]
      split_ifs with hjk
      · subst hjk; exact mul_one _
      · exact mul_zero _
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp [Nat.lt_succ_of_le hkn]
  have had_C : ∀ b : R, ringAd Z (Polynomial.C (mulL b)) = Polynomial.C (mulL (a * δ b)) := by
    intro b
    change Z * Polynomial.C (mulL b) - Polynomial.C (mulL b) * Z = _
    have hL : Z * Polynomial.C (mulL b) =
        Polynomial.C (mulL (a * b)) * Polynomial.X + Polynomial.C (mulL (a * δ b)) +
          Polynomial.C (mulL (a * b) * φ₀) := by
      dsimp only [Z]
      rw [add_mul, mul_assoc, hX_comm, ← mul_assoc, ← map_mul, hmulL_mul, ← map_mul,
        mul_assoc (mulL a) φ₀, hφ₀_leib b, mul_add, ← mul_assoc (mulL a), hmulL_mul,
        hmulL_mul, map_add, add_assoc]
    have hR : Polynomial.C (mulL b) * Z =
        Polynomial.C (mulL (a * b)) * Polynomial.X + Polynomial.C (mulL (a * b) * φ₀) := by
      dsimp only [Z]
      rw [mul_add, ← mul_assoc, ← map_mul, hmulL_mul, mul_comm b a, ← map_mul,
        ← mul_assoc (mulL b), hmulL_mul, mul_comm b a]
    rw [hL, hR]
    abel
  have had_iter : ∀ m, (ringAd Z)^[m] (Polynomial.C (mulL a)) =
      Polynomial.C (mulL ((fun b ↦ a * δ b)^[m] a)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, had_C]
  have hncZ : ncDeriv Z = Polynomial.C (mulL a) := by
    dsimp only [Z]
    rw [map_add, Polynomial.C_mul_X_eq_monomial, ← Polynomial.monomial_zero_left (a := mulL a * φ₀),
      ncDeriv_monomial, ncDeriv_monomial, Nat.sub_self, one_smul, zero_smul,
      Polynomial.monomial_zero_right, add_zero, Polynomial.monomial_zero_left]
  have hnc : ncDeriv (Z ^ p) = Polynomial.C (mulL ((fun b ↦ a * δ b)^[p - 1] a)) := by
    rw [ncDeriv_pow_prime hp hcharE Z, hncZ, had_iter]
  have hcoeff := congrArg (fun f : Polynomial E ↦ f.coeff (r - 1)) hnc
  rw [ncDeriv_coeff, Nat.sub_add_cancel (by omega : 1 ≤ r), Polynomial.coeff_C] at hcoeff
  have hr1 : r - 1 ≠ 0 := by omega
  simp only [hr1, ↓reduceIte] at hcoeff
  have h0 : (r • hochschildCoeff δ.toAddMonoidHom a p r) = 0 := by
    have hnsmul : ∀ (m : ℕ) (e : E) (f : Polynomial R), (m • e) f = m • e f := fun m e f ↦ by
      induction m with
      | zero => simp; rfl
      | succ k ih => rw [succ_nsmul, succ_nsmul, LinearMap.add_apply, ih]
    have h1 := congrArg (fun e : E ↦ (e (1 : Polynomial R)).coeff 0) hcoeff
    rw [hnsmul, coeff_nsmul, hZ_coeff p r (le_of_lt hrp), LinearMap.zero_apply,
      Polynomial.coeff_zero] at h1
    exact h1
  have hcop : Nat.Coprime r p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hrp)).symm
  have hinv : (r : ZMod p)⁻¹ * (r : ZMod p) = 1 := by
    rw [mul_comm, ZMod.coe_mul_inv_eq_one r hcop]
  calc
    hochschildCoeff δ.toAddMonoidHom a p r
      = ((r : ZMod p)⁻¹ * (r : ZMod p)) • hochschildCoeff δ.toAddMonoidHom a p r := by
        rw [hinv, one_smul]
    _ = (r : ZMod p)⁻¹ • (r • hochschildCoeff δ.toAddMonoidHom a p r) := by
        rw [mul_smul, Nat.cast_smul_eq_nsmul]
    _ = 0 := by rw [h0, smul_zero]

private theorem hochschild_pow_prime {p : ℕ} (hp : p.Prime)
    {R N : Type*} [CommRing R] [Algebra (ZMod p) R] [AddCommGroup N] [Module R N]
    (δ : R →ₗ[ZMod p] R) (hδ : ∀ r s, δ (r * s) = r * δ s + s * δ r)
    (a : R) (φ : N →+ N) (hφ : ∀ r x, φ (r • x) = δ r • x + r • φ x) (x : N) :
    (fun y ↦ a • φ y)^[p] x =
      a ^ p • φ^[p] x + ((fun b ↦ a * δ b)^[p - 1] a) • φ x := by
  rw [hochschild_iterate δ.toAddMonoidHom a φ hφ p x]
  have hp2 : 2 ≤ p := hp.two_le
  have hsum : ∑ j ∈ Finset.range (p + 1), hochschildCoeff δ.toAddMonoidHom a p j • φ^[j] x =
      hochschildCoeff δ.toAddMonoidHom a p 0 • φ^[0] x +
      hochschildCoeff δ.toAddMonoidHom a p 1 • φ^[1] x +
      (∑ j ∈ Finset.Ico 2 p, hochschildCoeff δ.toAddMonoidHom a p j • φ^[j] x) +
      hochschildCoeff δ.toAddMonoidHom a p p • φ^[p] x := by
    rw [Finset.sum_range_succ]
    congr 1
    rw [show Finset.range p = Finset.range 2 ∪ Finset.Ico 2 p from by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum, hochschildCoeff_zero δ.toAddMonoidHom hδ a p hp.one_le, zero_smul, zero_add]
  have h1 : hochschildCoeff δ.toAddMonoidHom a p 1 = (fun b ↦ a * δ b)^[p - 1] a := by
    have h := hochschildCoeff_one δ.toAddMonoidHom hδ a (p - 1)
    rwa [Nat.sub_add_cancel hp.one_le] at h
  have hmid : ∑ j ∈ Finset.Ico 2 p, hochschildCoeff δ.toAddMonoidHom a p j • φ^[j] x = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      rw [hochschildCoeff_prime_eq_zero hp δ hδ a hj.1 hj.2, zero_smul]
  rw [h1, hmid, add_zero, hochschildCoeff_self, Function.iterate_one, add_comm]

private theorem endPow_apply {k N : Type*} [CommRing k] [AddCommGroup N] [Module k N]
    (f : Module.End k N) (n : ℕ) (x : N) : (f ^ n) x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    rfl

private def mulOp {k R N : Type*} [CommRing k] [CommRing R] [AddCommGroup N]
    [Module R N] [Module k N] [Algebra k R] [IsScalarTower k R N] (r : R) :
    Module.End k N where
  toFun x := r • x
  map_add' x y := smul_add r x y
  map_smul' z x := by simp only [RingHom.id_apply]; rw [smul_comm]

private def vecBr {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {d : ℕ}
    (δ : Fin d → R →ₗ[k] R) (f g : Fin d → R) : Fin d → R :=
  fun l ↦ ∑ i : Fin d, (f i * δ i (g l) - g i * δ i (f l))

private def vecOp {k R N : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N] {d : ℕ}
    (φ : Fin d → Module.End k N) : (Fin d → R) →ₗ[k] Module.End k N where
  toFun f := ∑ i : Fin d, mulOp (k := k) (N := N) (f i) * φ i
  map_add' f g := by
    ext x
    simp only [Pi.add_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.add_apply,
      mul_apply_eq_comp, mulOp, LinearMap.coe_mk, AddHom.coe_mk, add_smul, Finset.sum_add_distrib]
  map_smul' z f := by
    ext x
    simp only [Pi.smul_apply, RingHom.id_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, mulOp, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.smul_sum, smul_assoc]

private theorem vecOp_apply {k R N : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N] {d : ℕ}
    (φ : Fin d → Module.End k N) (f : Fin d → R) (x : N) :
    vecOp (k := k) φ f x = ∑ i : Fin d, f i • φ i x := by
  simp only [vecOp, mulOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    mul_apply_eq_comp]

private theorem vecOp_single {k R N : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N] {d : ℕ}
    (φ : Fin d → Module.End k N) (i : Fin d) (r : R) :
    vecOp (k := k) φ (Pi.single i r) = mulOp (k := k) (N := N) r * φ i := by
  ext x
  simp only [vecOp, mulOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    mul_apply_eq_comp]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
  · intro l _ hli
    simp only [Pi.single_eq_of_ne hli, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem vecOp_br {k R N : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N] {d : ℕ}
    (δ : Fin d → R →ₗ[k] R) (φ : Fin d → Module.End k N)
    (hcomm : ∀ i l x, φ i (φ l x) = φ l (φ i x))
    (hleib : ∀ i r x, φ i (r • x) = δ i r • x + r • φ i x)
    (f g : Fin d → R) :
    vecOp (k := k) φ (vecBr δ f g) = vecOp (k := k) φ f * vecOp (k := k) φ g -
      vecOp (k := k) φ g * vecOp (k := k) φ f := by
  ext x
  have hcomp : ∀ u v : Fin d → R,
      (vecOp (k := k) φ u * vecOp (k := k) φ v) x =
        ∑ l : Fin d, (∑ i : Fin d, u i * δ i (v l)) • φ l x +
        ∑ i : Fin d, ∑ l : Fin d, (u i * v l) • φ i (φ l x) := by
    intro u v
    rw [mul_apply_eq_comp, vecOp_apply, vecOp_apply]
    have hstep : ∀ i : Fin d, u i • φ i (∑ l : Fin d, v l • φ l x) =
        ∑ l : Fin d, (u i * δ i (v l)) • φ l x + ∑ l : Fin d, (u i * v l) • φ i (φ l x) := by
      intro i
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hleib, smul_add, smul_smul, smul_smul]
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_smul]
  rw [LinearMap.sub_apply, hcomp f g, hcomp g f]
  have hcancel : (∑ i : Fin d, ∑ l : Fin d, (f i * g l) • φ i (φ l x)) =
      ∑ i : Fin d, ∑ l : Fin d, (g i * f l) • φ i (φ l x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm, hcomm]
  rw [hcancel, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, vecOp_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change (∑ i : Fin d, (f i * δ i (g l) - g i * δ i (f l))) • φ l x = _
  rw [Finset.sum_sub_distrib, sub_smul]

private noncomputable def pCurvVec (p : ℕ) {R : Type*} [CommRing R] [Algebra (ZMod p) R] {d : ℕ}
    (δ : Fin d → R →ₗ[ZMod p] R) (a : Fin d → R) : List (Fin d) → (Fin d → R)
  | [] => 0
  | i :: l =>
    Pi.single i ((fun b ↦ a i * δ i b)^[p - 1] (a i)) +
      pCurvVec p δ a l +
      jacobsonSum p (vecBr δ) (Pi.single i (a i)) ((l.map fun k ↦ Pi.single k (a k)).sum)

private theorem pCurv_list {p : ℕ} (hp : p.Prime)
    {R N : Type*} [CommRing R] [Algebra (ZMod p) R]
    [AddCommGroup N] [Module R N] [Module (ZMod p) N] [IsScalarTower (ZMod p) R N] {d : ℕ}
    (δ : Fin d → R →ₗ[ZMod p] R) (hδ : ∀ i r s, δ i (r * s) = r * δ i s + s * δ i r)
    (a : Fin d → R) (φ : Fin d → Module.End (ZMod p) N)
    (hcomm : ∀ i l x, φ i (φ l x) = φ l (φ i x))
    (hleib : ∀ i r x, φ i (r • x) = δ i r • x + r • φ i x)
    (l : List (Fin d)) :
    ((l.map fun i ↦ mulOp (k := ZMod p) (N := N) (a i) * φ i).sum) ^ p =
      (l.map fun i ↦ mulOp (k := ZMod p) (N := N) (a i ^ p) * (φ i) ^ p).sum +
        vecOp (k := ZMod p) φ (pCurvVec p δ a l) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, pCurvVec, map_zero, add_zero, zero_pow hp.ne_zero]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, pCurvVec, map_add]
    have hl_eq : (l.map fun k ↦ mulOp (k := ZMod p) (N := N) (a k) * φ k).sum =
        vecOp (k := ZMod p) φ ((l.map fun k ↦ Pi.single k (a k)).sum) := by
      rw [map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      exact (vecOp_single φ k (a k)).symm
    rw [← vecOp_single φ i (a i), hl_eq]
    rw [jacobson_add_pow hp (vecBr δ) (vecOp φ) (vecOp_br δ φ hcomm hleib)]
    rw [← hl_eq, ih]
    have hhoch : (vecOp (k := ZMod p) φ (Pi.single i (a i))) ^ p =
        mulOp (k := ZMod p) (N := N) (a i ^ p) * (φ i) ^ p +
          vecOp (k := ZMod p) φ (Pi.single i ((fun b ↦ a i * δ i b)^[p - 1] (a i))) := by
      rw [vecOp_single, vecOp_single]
      ext x
      rw [endPow_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, endPow_apply]
      change (fun y ↦ a i • φ i y)^[p] x =
        a i ^ p • (φ i)^[p] x + ((fun b ↦ a i * δ i b)^[p - 1] (a i)) • φ i x
      exact hochschild_pow_prime hp (δ i) (hδ i) (a i) (φ i).toAddMonoidHom (hleib i) x
    rw [hhoch]
    abel

private theorem list_finRange_sum {M : Type*} [AddCommMonoid M] :
    ∀ (d : ℕ) (f : Fin d → M), ((List.finRange d).map f).sum = ∑ i : Fin d, f i
  | 0, f => by simp
  | d + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (list_finRange_sum d (fun i ↦ f i.succ))

private theorem pCurvature_changeFrame {p : ℕ} (hp : p.Prime)
    {R N : Type*} [CommRing R] [Algebra (ZMod p) R]
    [AddCommGroup N] [Module R N] [Module (ZMod p) N] [IsScalarTower (ZMod p) R N] {d : ℕ}
    (δ : Fin d → R →ₗ[ZMod p] R)
    (hδ_leib : ∀ i r s, δ i (r * s) = r * δ i s + s * δ i r)
    (hδ_comm : ∀ i l r, δ i (δ l r) = δ l (δ i r))
    (hδ_p : ∀ i, (δ i) ^ p = 0)
    (t : Fin d → R) (ht : ∀ i l, δ i (t l) = if i = l then 1 else 0)
    (a : Fin d → R)
    (hDp : (∑ i : Fin d, mulOp (k := ZMod p) (N := R) (a i) * δ i) ^ p = 0)
    (θ : Fin d → Module.End (ZMod p) N)
    (hθ_comm : ∀ i l x, θ i (θ l x) = θ l (θ i x))
    (hθ_leib : ∀ i r x, θ i (r • x) = δ i r • x + r • θ i x) :
    (∑ i : Fin d, mulOp (k := ZMod p) (N := N) (a i) * θ i) ^ p =
      ∑ i : Fin d, mulOp (k := ZMod p) (N := N) (a i ^ p) * (θ i) ^ p := by
  let z := pCurvVec p δ a (List.finRange d)
  have hR := pCurv_list hp δ hδ_leib a δ hδ_comm
    (fun i r x ↦ by simp only [smul_eq_mul]; rw [hδ_leib, add_comm, mul_comm x]) (List.finRange d)
  rw [list_finRange_sum, list_finRange_sum] at hR
  have hsum0 : (∑ i : Fin d, mulOp (k := ZMod p) (N := R) (a i ^ p) * (δ i) ^ p) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hδ_p i, mul_zero]
  rw [hDp, hsum0, zero_add] at hR
  have hz : z = 0 := by
    funext l
    have h0 := congrArg (fun e : Module.End (ZMod p) R ↦ e (t l)) hR.symm
    simp only [vecOp, mulOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
      mul_apply_eq_comp, smul_eq_mul, LinearMap.zero_apply] at h0
    change (∑ i : Fin d, z i * δ i (t l)) = 0 at h0
    simp_rw [ht, mul_ite, mul_one, mul_zero] at h0
    rw [Finset.sum_ite_eq'] at h0
    simpa only [Finset.mem_univ, ↓reduceIte, Pi.zero_apply] using h0
  have hN := pCurv_list hp δ hδ_leib a θ hθ_comm hθ_leib (List.finRange d)
  rw [list_finRange_sum, list_finRange_sum] at hN
  change _ = _ + vecOp (k := ZMod p) θ z at hN
  rw [hN, hz, map_zero, add_zero]

private theorem deriv_pow_succ {R : Type*} [CommRing R] (D : R →+ R)
    (hD : ∀ r s, D (r * s) = r * D s + s * D r) (b : R) (n : ℕ) :
    D (b ^ (n + 1)) = (n + 1) • (b ^ n * D b) := by
  induction n with
  | zero => simp only [zero_add, pow_one, pow_zero, one_mul, one_smul]
  | succ n ih =>
    rw [pow_succ, hD, ih, mul_smul_comm, ← mul_assoc, ← pow_succ', add_comm, ← succ_nsmul]

private theorem commute_nilpotent_add {k N : Type*} [CommRing k] [AddCommGroup N] [Module k N]
    {f g : Module.End k N} (hfg : Commute f g)
    (hf : ∀ x : N, ∃ a : ℕ, (f ^ a) x = 0)
    (hg : ∀ x : N, ∃ b : ℕ, (g ^ b) x = 0) :
    ∀ x : N, ∃ m : ℕ, ((f + g) ^ m) x = 0 := by
  intro x
  obtain ⟨a, ha⟩ := hf x
  obtain ⟨b, hb⟩ := hg x
  refine ⟨a + b, ?_⟩
  rw [hfg.add_pow (a + b), LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  change ((f ^ j * g ^ (a + b - j) * ((a + b).choose j : Module.End k N)) x) = 0
  have hnat : ∀ (e : Module.End k N) (c : ℕ), (e * (c : Module.End k N)) x = c • e x := fun e c ↦ by
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.cast_succ, mul_add, mul_one, LinearMap.add_apply, ih, succ_nsmul]
  rw [hnat]
  by_cases hja : a ≤ j
  · have hcomm : f ^ j * g ^ (a + b - j) = g ^ (a + b - j) * f ^ (j - a) * f ^ a := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hja, (hfg.pow_pow j (a + b - j)).eq]
    rw [hcomm, mul_apply_eq_comp, ha, map_zero, smul_zero]
  · have hjb : b ≤ a + b - j := by omega
    have hsplit : g ^ (a + b - j) = g ^ (a + b - j - b) * g ^ b := by
      rw [← pow_add, Nat.sub_add_cancel hjb]
    rw [hsplit, ← mul_assoc, mul_apply_eq_comp, hb, map_zero, smul_zero]

private theorem commute_nilpotent_sum {k N ι : Type*} [CommRing k] [AddCommGroup N] [Module k N]
    (s : Finset ι) (U : ι → Module.End k N)
    (hcomm : ∀ i ∈ s, ∀ l ∈ s, Commute (U i) (U l))
    (hnil : ∀ i ∈ s, ∀ x : N, ∃ m : ℕ, (U i ^ m) x = 0) :
    ∀ x : N, ∃ m : ℕ, ((∑ i ∈ s, U i) ^ m) x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x
    exact ⟨1, by simp⟩
  | @insert i₀ s hi₀ ih =>
    have hcomm_s : ∀ i ∈ s, ∀ l ∈ s, Commute (U i) (U l) := fun i hi l hl ↦
      hcomm i (Finset.mem_insert_of_mem hi) l (Finset.mem_insert_of_mem hl)
    have hnil_s : ∀ i ∈ s, ∀ x : N, ∃ m : ℕ, (U i ^ m) x = 0 := fun i hi ↦
      hnil i (Finset.mem_insert_of_mem hi)
    have hcsum : Commute (U i₀) (∑ i ∈ s, U i) :=
      Commute.sum_right s _ _ fun i hi ↦
        hcomm i₀ (Finset.mem_insert_self i₀ s) i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hi₀]
    exact commute_nilpotent_add hcsum (hnil i₀ (Finset.mem_insert_self i₀ s)) (ih hcomm_s hnil_s)

private theorem pCurvature_nilpotent_of_changeFrame {p : ℕ} (hp : p.Prime)
    {R N : Type*} [CommRing R] [Algebra (ZMod p) R]
    [AddCommGroup N] [Module R N] [Module (ZMod p) N] [IsScalarTower (ZMod p) R N] {d : ℕ}
    (δ : Fin d → R →ₗ[ZMod p] R)
    (hδ_leib : ∀ i r s, δ i (r * s) = r * δ i s + s * δ i r)
    (hδ_comm : ∀ i l r, δ i (δ l r) = δ l (δ i r))
    (hδ_p : ∀ i, (δ i) ^ p = 0)
    (t : Fin d → R) (ht : ∀ i l, δ i (t l) = if i = l then 1 else 0)
    (a : Fin d → R)
    (hDp : (∑ i : Fin d, mulOp (k := ZMod p) (N := R) (a i) * δ i) ^ p = 0)
    (θ : Fin d → Module.End (ZMod p) N)
    (hθ_comm : ∀ i l x, θ i (θ l x) = θ l (θ i x))
    (hθ_leib : ∀ i r x, θ i (r • x) = δ i r • x + r • θ i x)
    (hθ_nil : ∀ i (x : N), ∃ m : ℕ, (θ i)^[m] x = 0) :
    ∀ x : N, ∃ m : ℕ,
      ((∑ i : Fin d, mulOp (k := ZMod p) (N := N) (a i) * θ i : Module.End (ZMod p) N))^[m] x = 0 := by
  let S : Module.End (ZMod p) N := ∑ i : Fin d, mulOp (k := ZMod p) (N := N) (a i) * θ i
  let U : Fin d → Module.End (ZMod p) N :=
    fun i ↦ mulOp (k := ZMod p) (N := N) (a i ^ p) * (θ i) ^ p
  have hSp : S ^ p = ∑ i : Fin d, U i :=
    pCurvature_changeFrame hp δ hδ_leib hδ_comm hδ_p t ht a hDp θ hθ_comm hθ_leib
  have hmul_comm_θ : ∀ (b : R) (l : Fin d),
      Commute (mulOp (k := ZMod p) (N := N) (b ^ p)) (θ l) := by
    intro b l
    ext x
    change b ^ p • θ l x = θ l (b ^ p • x)
    rw [hθ_leib]
    have hdp : δ l (b ^ p) = 0 := by
      have hd := deriv_pow_succ (δ l).toAddMonoidHom (hδ_leib l) b (p - 1)
      rw [Nat.sub_add_cancel hp.one_le] at hd
      change (δ l).toAddMonoidHom (b ^ p) = 0
      rw [hd, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
    rw [hdp, zero_smul, zero_add]
  have hU_comm : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ l ∈ (Finset.univ : Finset (Fin d)),
      Commute (U i) (U l) := by
    intro i _ l _
    have h1 : Commute (mulOp (k := ZMod p) (N := N) (a i ^ p))
        (mulOp (k := ZMod p) (N := N) (a l ^ p)) := by
      ext x
      change a i ^ p • (a l ^ p • x) = a l ^ p • (a i ^ p • x)
      rw [smul_smul, smul_smul, mul_comm]
    have h2 : Commute (mulOp (k := ZMod p) (N := N) (a i ^ p)) ((θ l) ^ p) :=
      (hmul_comm_θ (a i) l).pow_right p
    have h3 : Commute ((θ i) ^ p) (mulOp (k := ZMod p) (N := N) (a l ^ p)) :=
      (hmul_comm_θ (a l) i).symm.pow_left p
    have h4 : Commute ((θ i) ^ p) ((θ l) ^ p) :=
      (show Commute (θ i) (θ l) from LinearMap.ext fun x ↦ hθ_comm i l x).pow_pow p p
    exact (h1.mul_right h2).mul_left (h3.mul_right h4)
  have hU_nil : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ x : N, ∃ m : ℕ, (U i ^ m) x = 0 := by
    intro i _ x
    obtain ⟨m, hm⟩ := hθ_nil i x
    refine ⟨m, ?_⟩
    have hc : Commute (mulOp (k := ZMod p) (N := N) (a i ^ p)) ((θ i) ^ p) :=
      (hmul_comm_θ (a i) i).pow_right p
    rw [hc.mul_pow, ← pow_mul, mul_apply_eq_comp, endPow_apply (θ i)]
    have hge : m ≤ p * m := Nat.le_mul_of_pos_left m hp.pos
    rw [show p * m = (p * m - m) + m from (Nat.sub_add_cancel hge).symm,
      Function.iterate_add_apply, hm]
    have h0 : ∀ n, (θ i)^[n] 0 = 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [h0, map_zero]
  intro x
  obtain ⟨m, hm⟩ := commute_nilpotent_sum Finset.univ U hU_comm hU_nil x
  refine ⟨p * m, ?_⟩
  change S^[p * m] x = 0
  rw [← endPow_apply S, pow_mul, hSp]
  exact hm

private def zmodToRing {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R] (hchar : (p : R) = 0) :
    ZMod p →+* R :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hmod : ∀ n : ℕ, ((n % p : ℕ) : R) = (n : R) := fun n ↦ by
    calc
      ((n % p : ℕ) : R) = (p : R) * ((n / p : ℕ) : R) + ((n % p : ℕ) : R) := by
        rw [hchar, zero_mul, zero_add]
      _ = ((p * (n / p) + n % p : ℕ) : R) := by push_cast; rfl
      _ = (n : R) := by rw [Nat.div_add_mod]
  { toFun := fun x ↦ (x.val : R)
    map_one' := by rw [ZMod.val_one'' hp.ne_one, Nat.cast_one]
    map_mul' := fun x y ↦ by rw [ZMod.val_mul, hmod, Nat.cast_mul]
    map_zero' := by rw [ZMod.val_zero, Nat.cast_zero]
    map_add' := fun x y ↦ by rw [ZMod.val_add, hmod, Nat.cast_add] }

private theorem deriv_iterate_leibniz {R : Type*} [CommRing R] (D : R →+ R)
    (hD : ∀ x y, D (x * y) = x * D y + y * D x) (n : ℕ) (x y : R) :
    D^[n] (x * y) = ∑ k ∈ Finset.range (n + 1), (n.choose k) • (D^[k] x * D^[n - k] y) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.choose_self, one_smul, Nat.sub_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        D ((n.choose k) • (D^[k] x * D^[n - k] y)) =
          (n.choose k) • (D^[k] x * D^[n + 1 - k] y) +
          (n.choose k) • (D^[k + 1] x * D^[n - k] y) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [map_nsmul, hD, smul_add, mul_comm (D^[n - k] y), ← Function.iterate_succ_apply' D k x,
        ← Function.iterate_succ_apply' D (n - k) y, Nat.succ_eq_add_one, Nat.succ_eq_add_one,
        show n - k + 1 = n + 1 - k by omega]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun k ↦ (n.choose k) • (D^[k] x * D^[n + 1 - k] y)),
      Finset.sum_range_succ (fun k ↦ (n.choose k) • (D^[k + 1] x * D^[n - k] y))]
    have hmid : (∑ k ∈ Finset.range n, (n.choose (k + 1)) • (D^[k + 1] x * D^[n + 1 - (k + 1)] y)) +
        (∑ k ∈ Finset.range n, (n.choose k) • (D^[k + 1] x * D^[n - k] y)) =
        ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1)) • (D^[k + 1] x * D^[n + 1 - (k + 1)] y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, ← add_smul, add_comm (n.choose (k + 1)), ← Nat.choose_succ_succ]
    calc
      (∑ k ∈ Finset.range n, (n.choose (k + 1)) • (D^[k + 1] x * D^[n + 1 - (k + 1)] y) +
          (n.choose 0) • (D^[0] x * D^[n + 1 - 0] y)) +
        (∑ k ∈ Finset.range n, (n.choose k) • (D^[k + 1] x * D^[n - k] y) +
          (n.choose n) • (D^[n + 1] x * D^[n - n] y))
        = (∑ k ∈ Finset.range n, ((n + 1).choose (k + 1)) • (D^[k + 1] x * D^[n + 1 - (k + 1)] y) +
            ((n + 1).choose 0) • (D^[0] x * D^[n + 1 - 0] y)) +
          ((n + 1).choose (n + 1)) • (D^[n + 1] x * D^[n + 1 - (n + 1)] y) := by
          rw [← hmid]
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self]
          abel
      _ = ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k) • (D^[k] x * D^[n + 1 - k] y) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']

private theorem deriv_pow_prime_leibniz {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    (hchar : ∀ r : R, p • r = 0) (D : R →+ R) (hD : ∀ x y, D (x * y) = x * D y + y * D x)
    (x y : R) :
    D^[p] (x * y) = x * D^[p] y + y * D^[p] x := by
  rw [deriv_iterate_leibniz D hD p x y, Finset.sum_range_succ]
  have hsplit : ∑ k ∈ Finset.range p, (p.choose k) • (D^[k] x * D^[p - k] y) =
      (p.choose 0) • (D^[0] x * D^[p - 0] y) +
      ∑ k ∈ Finset.Ico 1 p, (p.choose k) • (D^[k] x * D^[p - k] y) := by
    have hp1 := hp.one_le
    have h1 : Finset.range p = Finset.range 1 ∪ Finset.Ico 1 p := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega), Finset.sum_range_one]
  rw [hsplit]
  have hmid : ∑ k ∈ Finset.Ico 1 p, (p.choose k) • (D^[k] x * D^[p - k] y) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega) hk.2
      rw [hm, mul_comm, mul_smul, hchar, smul_zero]
  rw [hmid, add_zero]
  simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Function.iterate_zero, id_eq,
    Nat.sub_zero, Nat.sub_self, mul_comm (D^[p] x) y]

private def quotientRingModHom {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    (p : ℕ) :
    (R ⧸ Ideal.span {(p : R)}) →+*
      Module.End ℤ (Q ⧸ LinearMap.range ((p : R) • (LinearMap.id : Q →ₗ[R] Q))) :=
  let I : Ideal R := Ideal.span {(p : R)}
  let W : Submodule R Q := LinearMap.range ((p : R) • (LinearMap.id : Q →ₗ[R] Q))
  let act : R →+* Module.End ℤ (Q ⧸ W) :=
    { toFun := fun r ↦
        { toFun := fun m ↦ r • m
          map_add' := fun m₁ m₂ ↦ smul_add r m₁ m₂
          map_smul' := fun z m ↦ by simp only [RingHom.id_apply]; rw [smul_comm] }
      map_one' := LinearMap.ext fun m ↦ one_smul R m
      map_mul' := fun r s ↦ LinearMap.ext fun m ↦ mul_smul r s m
      map_zero' := LinearMap.ext fun m ↦ zero_smul R m
      map_add' := fun r s ↦ LinearMap.ext fun m ↦ add_smul r s m }
  have hker : ∀ a ∈ I, act a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine LinearMap.ext fun m ↦ ?_
    obtain ⟨x, rfl⟩ := W.mkQ_surjective m
    change ((p : R) * b) • W.mkQ x = 0
    rw [← map_smul, mul_smul]
    exact (Submodule.Quotient.mk_eq_zero W).mpr ⟨b • x, rfl⟩
  Ideal.Quotient.lift I act hker

private theorem quotientRingModHom_mk {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    (p : ℕ) (r : R) (m : Q ⧸ LinearMap.range ((p : R) • (LinearMap.id : Q →ₗ[R] Q))) :
    quotientRingModHom (R := R) (Q := Q) p (Ideal.Quotient.mk _ r) m = r • m := by
  dsimp only [quotientRingModHom]
  rw [Ideal.Quotient.lift_mk]
  rfl

private noncomputable def descendIdealAddHom {R : Type*} [CommRing R] (I : Ideal R)
    (f : R →+ R) (hf : ∀ a ∈ I, f a ∈ I) : (R ⧸ I) →+ (R ⧸ I) :=
  let π := Ideal.Quotient.mk I
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hwd : ∀ x y : R, π x = π y → π (f x) = π (f y) := fun x y hxy ↦ by
    have hmem : x - y ∈ I := Ideal.Quotient.eq.mp hxy
    have hfmem : f x - f y ∈ I := by rw [← map_sub]; exact hf _ hmem
    exact Ideal.Quotient.eq.mpr hfmem
  { toFun := fun b ↦ π (f (hsurj b).choose)
    map_zero' := by
      have h0 : π (hsurj 0).choose = π 0 := (hsurj 0).choose_spec.trans (map_zero π).symm
      exact (hwd _ 0 h0).trans (by rw [map_zero, map_zero])
    map_add' := fun b₁ b₂ ↦ by
      have hs : π (hsurj (b₁ + b₂)).choose = π ((hsurj b₁).choose + (hsurj b₂).choose) := by
        rw [(hsurj (b₁ + b₂)).choose_spec, map_add, (hsurj b₁).choose_spec, (hsurj b₂).choose_spec]
      exact (hwd _ _ hs).trans (by rw [map_add, map_add]) }

private theorem descendIdealAddHom_mk {R : Type*} [CommRing R] (I : Ideal R)
    (f : R →+ R) (hf : ∀ a ∈ I, f a ∈ I) (x : R) :
    descendIdealAddHom I f hf (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (f x) := by
  dsimp only [descendIdealAddHom]
  have hmem : (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I x)).choose - x ∈ I :=
    Ideal.Quotient.eq.mp (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I x)).choose_spec
  have hfmem : f (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I x)).choose - f x ∈ I := by
    rw [← map_sub]; exact hf _ hmem
  exact Ideal.Quotient.eq.mpr hfmem

private noncomputable def descendSubmoduleAddHom {R Q : Type*} [CommRing R] [AddCommGroup Q]
    [Module R Q] (W : Submodule R Q) (f : Q →+ Q) (hf : ∀ x ∈ W, f x ∈ W) :
    (Q ⧸ W) →+ (Q ⧸ W) :=
  have hsurj : Function.Surjective W.mkQ := W.mkQ_surjective
  have hwd : ∀ x y : Q, W.mkQ x = W.mkQ y → W.mkQ (f x) = W.mkQ (f y) := fun x y hxy ↦ by
    have h0 : W.mkQ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hmem : x - y ∈ W := (Submodule.Quotient.mk_eq_zero W).mp h0
    have hf0 : W.mkQ (f x - f y) = 0 := by
      rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero W).mpr (hf _ hmem)
    rw [map_sub] at hf0
    exact sub_eq_zero.mp hf0
  { toFun := fun b ↦ W.mkQ (f (hsurj b).choose)
    map_zero' := by
      have h0 : W.mkQ (hsurj 0).choose = W.mkQ 0 := (hsurj 0).choose_spec.trans (map_zero _).symm
      exact (hwd _ 0 h0).trans (by rw [map_zero, map_zero])
    map_add' := fun b₁ b₂ ↦ by
      have hs : W.mkQ (hsurj (b₁ + b₂)).choose = W.mkQ ((hsurj b₁).choose + (hsurj b₂).choose) := by
        rw [(hsurj (b₁ + b₂)).choose_spec, map_add, (hsurj b₁).choose_spec, (hsurj b₂).choose_spec]
      exact (hwd _ _ hs).trans (by rw [map_add, map_add]) }

private theorem descendSubmoduleAddHom_mk {R Q : Type*} [CommRing R] [AddCommGroup Q]
    [Module R Q] (W : Submodule R Q) (f : Q →+ Q) (hf : ∀ x ∈ W, f x ∈ W) (x : Q) :
    descendSubmoduleAddHom W f hf (W.mkQ x) = W.mkQ (f x) := by
  dsimp only [descendSubmoduleAddHom]
  have h0 : W.mkQ ((W.mkQ_surjective (W.mkQ x)).choose - x) = 0 := by
    rw [map_sub, (W.mkQ_surjective (W.mkQ x)).choose_spec, sub_self]
  have hmem : (W.mkQ_surjective (W.mkQ x)).choose - x ∈ W :=
    (Submodule.Quotient.mk_eq_zero W).mp h0
  have hf0 : W.mkQ (f (W.mkQ_surjective (W.mkQ x)).choose - f x) = 0 := by
    rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero W).mpr (hf _ hmem)
  rw [map_sub] at hf0
  exact sub_eq_zero.mp hf0

private theorem frameDeriv_changeFrame (q q' : T.Frame) (j : Fin q'.dim) (x : T.P) :
    frameDeriv (T := T) q' j x =
      ∑ i : Fin q.dim, frameDeriv (T := T) q' j (q.coord i) * frameDeriv (T := T) q i x := by
  let D : Derivation A T.P T.P :=
    { toFun := fun y ↦ frameDeriv (T := T) q' j y -
        ∑ i : Fin q.dim, frameDeriv (T := T) q' j (q.coord i) * frameDeriv (T := T) q i y
      map_add' := fun y z ↦ by
        simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun a y ↦ by
        simp only [RingHom.id_apply, Derivation.map_smul, smul_sub, Finset.smul_sum, mul_smul_comm]
      map_one_eq_zero' := by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Derivation.map_one_eq_zero, mul_zero, Finset.sum_const_zero, sub_self]
      leibniz' := fun y z ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin q.dim, frameDeriv (T := T) q' j (q.coord i) *
            (y * frameDeriv (T := T) q i z) =
            y * ∑ i : Fin q.dim, frameDeriv (T := T) q' j (q.coord i) *
              frameDeriv (T := T) q i z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have h2 : ∑ i : Fin q.dim, frameDeriv (T := T) q' j (q.coord i) *
            (z * frameDeriv (T := T) q i y) =
            z * ∑ i : Fin q.dim, frameDeriv (T := T) q' j (q.coord i) *
              frameDeriv (T := T) q i y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1, h2]
        ring }
  have hD : D = 0 := derivation_eq_zero_of_frame q D fun k ↦ by
    change frameDeriv (T := T) q' j (q.coord k) -
      ∑ i : Fin q.dim, frameDeriv (T := T) q' j (q.coord i) * frameDeriv (T := T) q i (q.coord k) = 0
    simp_rw [frameDeriv_coord, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, sub_self]
  exact sub_eq_zero.mp (congrArg (fun E : Derivation A T.P T.P ↦ E x) hD)

private theorem quasiNilpotent_changeFrame_mp (c : Connection M) (q q' : T.Frame)
    (hc : c.IsCartesian) (hi : c.IsIntegrable q) (hqn : c.IsPDQuasiNilpotent q) :
    c.IsPDQuasiNilpotent q' := by
  rw [c.isPDQuasiNilpotent_iff q' hc]
  have hnil_q := (c.isPDQuasiNilpotent_iff q hc).mp hqn
  have hcomm_q := (c.isIntegrable_iff_commute q).mp hi
  intro r j
  let V := M.factorialMultiples r
  let Q := M.level r ⧸ V
  have hsurjQ : Function.Surjective (fun m : M.limit ↦ V.mkQ (M.proj r m)) :=
    (Submodule.mkQ_surjective V).comp (M.proj_surjective r)
  have hannQ : ∀ x : Q, (r + 1).factorial • x = 0 := fun x ↦ by
    obtain ⟨v, rfl⟩ := V.mkQ_surjective x
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero V).mpr ⟨v, rfl⟩
  refine iterate_eq_zero_of_primes (c.quotientComponent q' r j) (Nat.factorial_pos (r + 1)) hannQ ?_
  intro p hp _
  let I : Ideal T.P := Ideal.span {(p : T.P)}
  let Pbar := T.P ⧸ I
  let πP : T.P →+* Pbar := Ideal.Quotient.mk I
  have hcharP : (p : Pbar) = 0 := by
    rw [← map_natCast πP p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let _ : Algebra (ZMod p) Pbar := (zmodToRing hp hcharP).toAlgebra
  have hcharP_nsmul : ∀ b : Pbar, p • b = 0 := fun b ↦ by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have hzmod_P : ∀ (z : ZMod p) (b : Pbar), z • b = z.val • b := fun z b ↦ by
    rw [Algebra.smul_def]
    change (z.val : Pbar) * b = z.val • b
    exact (nsmul_eq_mul z.val b).symm
  have hfI : ∀ (q₀ : T.Frame) (i : Fin q₀.dim) (a : T.P), a ∈ I →
      frameDeriv (T := T) q₀ i a ∈ I := by
    intro q₀ i a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hdp : frameDeriv (T := T) q₀ i (p : T.P) = 0 := by
      rw [show (p : T.P) = p • (1 : T.P) by simp only [nsmul_eq_mul, mul_one],
        map_nsmul, Derivation.map_one_eq_zero, smul_zero]
    rw [hdp, mul_zero, add_zero]
    exact Ideal.mem_span_singleton.mpr ⟨frameDeriv (T := T) q₀ i b, rfl⟩
  let mkBarDeriv : ∀ (q₀ : T.Frame) (i : Fin q₀.dim), Pbar →ₗ[ZMod p] Pbar := fun q₀ i ↦
    let dAdd := descendIdealAddHom I (frameDeriv (T := T) q₀ i).toLinearMap.toAddMonoidHom (hfI q₀ i)
    { toFun := dAdd
      map_add' := dAdd.map_add
      map_smul' := fun z b ↦ by
        simp only [RingHom.id_apply, hzmod_P, map_nsmul] }
  have hbarDeriv_mk : ∀ (q₀ : T.Frame) (i : Fin q₀.dim) (x : T.P),
      mkBarDeriv q₀ i (πP x) = πP (frameDeriv (T := T) q₀ i x) := fun q₀ i x ↦
    descendIdealAddHom_mk I _ (hfI q₀ i) x
  have hbarDeriv_leib : ∀ (q₀ : T.Frame) (i : Fin q₀.dim) (b₁ b₂ : Pbar),
      mkBarDeriv q₀ i (b₁ * b₂) = b₁ * mkBarDeriv q₀ i b₂ + b₂ * mkBarDeriv q₀ i b₁ := by
    intro q₀ i b₁ b₂
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂
    change mkBarDeriv q₀ i (πP x₁ * πP x₂) = _
    rw [← map_mul, hbarDeriv_mk, hbarDeriv_mk, hbarDeriv_mk, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul]
  have hbarDeriv_pow_zero : ∀ (q₀ : T.Frame) (i : Fin q₀.dim), (mkBarDeriv q₀ i) ^ p = 0 := by
    intro q₀ i
    have hiter : ∀ n x, (mkBarDeriv q₀ i)^[n] (πP x) = πP ((frameDeriv (T := T) q₀ i)^[n] x) := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hbarDeriv_mk]
    have hiter_add : ∀ n x y, (frameDeriv (T := T) q₀ i)^[n] (x + y) =
        (frameDeriv (T := T) q₀ i)^[n] x + (frameDeriv (T := T) q₀ i)^[n] y := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    have hiter_smul : ∀ n (a : A) x, (frameDeriv (T := T) q₀ i)^[n] (a • x) =
        a • (frameDeriv (T := T) q₀ i)^[n] x := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro a x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          Derivation.map_smul]
    have hiter_zero : ∀ n, (frameDeriv (T := T) q₀ i)^[n] 0 = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
    let Dp : Derivation A T.P Pbar :=
      { toFun := fun x ↦ (mkBarDeriv q₀ i)^[p] (πP x)
        map_add' := fun x y ↦ by rw [hiter, hiter, hiter, hiter_add, map_add]
        map_smul' := fun a x ↦ by
          simp only [RingHom.id_apply]
          rw [hiter, hiter, hiter_smul, Algebra.smul_def, Algebra.smul_def, map_mul]
          rfl
        map_one_eq_zero' := by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [hiter, show p = (p - 1) + 1 from (Nat.sub_add_cancel hp.one_le).symm,
            Function.iterate_succ_apply, Derivation.map_one_eq_zero, hiter_zero, map_zero]
        leibniz' := fun x y ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [map_mul, Algebra.smul_def, Algebra.smul_def]
          exact deriv_pow_prime_leibniz hp hcharP_nsmul (mkBarDeriv q₀ i).toAddMonoidHom
            (hbarDeriv_leib q₀ i) (πP x) (πP y) }
    have hDp0 : Dp = 0 := derivation_eq_zero_of_frame q₀ Dp fun k ↦ by
      change (mkBarDeriv q₀ i)^[p] (πP (q₀.coord k)) = 0
      rw [hiter, show p = (p - 2) + 2 from (Nat.sub_add_cancel hp.two_le).symm,
        Function.iterate_add_apply]
      have h2 : (frameDeriv (T := T) q₀ i)^[2] (q₀.coord k) = 0 := by
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, frameDeriv_coord]
        split_ifs
        · exact Derivation.map_one_eq_zero _
        · exact map_zero _
      rw [h2, hiter_zero, map_zero]
    refine LinearMap.ext fun b ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [endPow_apply, LinearMap.zero_apply]
    exact congrArg (fun E : Derivation A T.P Pbar ↦ E x) hDp0
  -- Set up Q as a T.P-module and Mbar = Q / pQ as a Pbar-module and (ZMod p)-module.
  let _ : Module T.P Q := Module.compHom Q (T.parameterMap r)
  let W : Submodule T.P Q := LinearMap.range ((p : T.P) • (LinearMap.id : Q →ₗ[T.P] Q))
  let Mbar := Q ⧸ W
  let _ : Module Pbar Mbar := Module.compHom Mbar (quotientRingModHom (R := T.P) (Q := Q) p)
  let _ : Module (ZMod p) Mbar := Module.compHom Mbar (algebraMap (ZMod p) Pbar)
  let _ : IsScalarTower (ZMod p) Pbar Mbar :=
    ⟨fun z b m ↦ by
      change (algebraMap (ZMod p) Pbar z * b) • m = algebraMap (ZMod p) Pbar z • (b • m)
      exact mul_smul _ _ _⟩
  have hPbar_smul_mk : ∀ (f : T.P) (x : Q), πP f • W.mkQ x = W.mkQ (f • x) := fun f x ↦ by
    change quotientRingModHom (R := T.P) (Q := Q) p (Ideal.Quotient.mk I f) (W.mkQ x) = _
    rw [quotientRingModHom_mk, map_smul]
  have hzmod_M : ∀ (z : ZMod p) (m : Mbar), z • m = z.val • m := fun z m ↦ by
    change (algebraMap (ZMod p) Pbar z) • m = z.val • m
    change ((z.val : ℕ) : Pbar) • m = z.val • m
    exact Nat.cast_smul_eq_nsmul Pbar z.val m
  have hQ_smul_proj : ∀ (f : T.P) (m : M.limit),
      f • V.mkQ (M.proj r m) = V.mkQ (M.proj r (T.toCompletion f • m)) := fun f m ↦ by
    rw [map_smulₛₗ, T.scalarProjection_toCompletion, map_smul]
    rfl
  have hfW : ∀ (q₀ : T.Frame) (i : Fin q₀.dim) (x : Q), x ∈ W →
      c.quotientComponent q₀ r i x ∈ W := by
    rintro q₀ i _ ⟨y, rfl⟩
    refine ⟨c.quotientComponent q₀ r i y, ?_⟩
    change (p : T.P) • c.quotientComponent q₀ r i y = c.quotientComponent q₀ r i ((p : T.P) • y)
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
  let mkTheta : ∀ (q₀ : T.Frame) (i : Fin q₀.dim), Module.End (ZMod p) Mbar := fun q₀ i ↦
    let tAdd := descendSubmoduleAddHom W (c.quotientComponent q₀ r i) (hfW q₀ i)
    { toFun := tAdd
      map_add' := tAdd.map_add
      map_smul' := fun z m ↦ by
        simp only [RingHom.id_apply, hzmod_M, map_nsmul] }
  have htheta_mk : ∀ (q₀ : T.Frame) (i : Fin q₀.dim) (x : Q),
      mkTheta q₀ i (W.mkQ x) = W.mkQ (c.quotientComponent q₀ r i x) := fun q₀ i x ↦
    descendSubmoduleAddHom_mk W _ (hfW q₀ i) x
  have htheta_iter_mk : ∀ (q₀ : T.Frame) (i : Fin q₀.dim) (k : ℕ) (x : Q),
      (mkTheta q₀ i)^[k] (W.mkQ x) = W.mkQ ((c.quotientComponent q₀ r i)^[k] x) := by
    intro q₀ i k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, htheta_mk]
  let δ : Fin q.dim → Pbar →ₗ[ZMod p] Pbar := fun i ↦ mkBarDeriv q i
  let θ : Fin q.dim → Module.End (ZMod p) Mbar := fun i ↦ mkTheta q i
  let a : Fin q.dim → Pbar := fun i ↦ πP (frameDeriv (T := T) q' j (q.coord i))
  have hδ_comm : ∀ i l b, δ i (δ l b) = δ l (δ i b) := by
    intro i l b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    change mkBarDeriv q i (mkBarDeriv q l (πP x)) = mkBarDeriv q l (mkBarDeriv q i (πP x))
    rw [hbarDeriv_mk, hbarDeriv_mk, hbarDeriv_mk, hbarDeriv_mk, frameDeriv_commute]
  have ht : ∀ i l, δ i (πP (q.coord l)) = if i = l then 1 else 0 := fun i l ↦ by
    change mkBarDeriv q i (πP (q.coord l)) = _
    rw [hbarDeriv_mk, frameDeriv_coord]
    split_ifs <;> simp
  have hDp_eq : (∑ i : Fin q.dim, mulOp (k := ZMod p) (N := Pbar) (a i) * δ i) =
      mkBarDeriv q' j := by
    refine LinearMap.ext fun b ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [LinearMap.coe_sum, Finset.sum_apply, mul_apply_eq_comp, mulOp, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul]
    change (∑ i : Fin q.dim, πP (frameDeriv (T := T) q' j (q.coord i)) * mkBarDeriv q i (πP x)) =
      mkBarDeriv q' j (πP x)
    rw [hbarDeriv_mk, frameDeriv_changeFrame q q' j x, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbarDeriv_mk, map_mul]
  have hDp : (∑ i : Fin q.dim, mulOp (k := ZMod p) (N := Pbar) (a i) * δ i) ^ p = 0 := by
    rw [hDp_eq]
    exact hbarDeriv_pow_zero q' j
  have hθ_comm : ∀ i l u, θ i (θ l u) = θ l (θ i u) := by
    intro i l u
    obtain ⟨x, rfl⟩ := W.mkQ_surjective u
    obtain ⟨m, rfl⟩ := hsurjQ x
    change mkTheta q i (mkTheta q l (W.mkQ (V.mkQ (M.proj r m)))) = _
    rw [htheta_mk, htheta_mk, htheta_mk, htheta_mk, c.quotientComponent_mk, c.quotientComponent_mk,
      c.quotientComponent_mk, c.quotientComponent_mk, hcomm_q i l m]
  have hθ_leib : ∀ i b u, θ i (b • u) = δ i b • u + b • θ i u := by
    intro i b u
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨x, rfl⟩ := W.mkQ_surjective u
    obtain ⟨m, rfl⟩ := hsurjQ x
    change mkTheta q i (πP f • W.mkQ (V.mkQ (M.proj r m))) =
      mkBarDeriv q i (πP f) • W.mkQ (V.mkQ (M.proj r m)) +
        πP f • mkTheta q i (W.mkQ (V.mkQ (M.proj r m)))
    rw [hPbar_smul_mk, hQ_smul_proj, htheta_mk, c.quotientComponent_mk, component_smul_P,
      map_add, map_add, map_add, hbarDeriv_mk, hPbar_smul_mk, hQ_smul_proj, htheta_mk,
      c.quotientComponent_mk, hPbar_smul_mk, hQ_smul_proj]
  have hθ_nil : ∀ i u, ∃ k : ℕ, (θ i)^[k] u = 0 := by
    intro i u
    obtain ⟨x, rfl⟩ := W.mkQ_surjective u
    obtain ⟨k, hk⟩ := hnil_q r i x
    exact ⟨k, by rw [htheta_iter_mk, hk, map_zero]⟩
  have hS_eq : (∑ i : Fin q.dim, mulOp (k := ZMod p) (N := Mbar) (a i) * θ i) = mkTheta q' j := by
    refine LinearMap.ext fun u ↦ ?_
    obtain ⟨x, rfl⟩ := W.mkQ_surjective u
    obtain ⟨m, rfl⟩ := hsurjQ x
    simp only [LinearMap.coe_sum, Finset.sum_apply, mul_apply_eq_comp, mulOp, LinearMap.coe_mk,
      AddHom.coe_mk]
    change (∑ i : Fin q.dim, πP (frameDeriv (T := T) q' j (q.coord i)) •
      mkTheta q i (W.mkQ (V.mkQ (M.proj r m)))) = mkTheta q' j (W.mkQ (V.mkQ (M.proj r m)))
    rw [htheta_mk, c.quotientComponent_mk, component_changeFrame c q q' j m, map_sum, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [htheta_mk, c.quotientComponent_mk, hPbar_smul_mk, hQ_smul_proj]
  have hnil_bar := pCurvature_nilpotent_of_changeFrame hp δ (hbarDeriv_leib q) hδ_comm
    (hbarDeriv_pow_zero q) (fun l ↦ πP (q.coord l)) ht a hDp θ hθ_comm hθ_leib hθ_nil
  intro x
  obtain ⟨k, hk⟩ := hnil_bar (W.mkQ x)
  rw [hS_eq, htheta_iter_mk] at hk
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero W).mp hk
  refine ⟨k, y, ?_⟩
  change (c.quotientComponent q' r j)^[k] x = p • y
  have hy' : (p : T.P) • y = (c.quotientComponent q' r j)^[k] x := hy
  rw [← hy', Nat.cast_smul_eq_nsmul]

end

/-- Paper: ADI Remark A.3.2.12, p. 112. Factorial quasi-nilpotence is independent
of the chosen parameters for an integrable cartesian connection.
Forward proof: Masullo.GeneralBases.Sec3 (the framed equivalence). -/
theorem quasiNilpotent_changeFrame (q q' : T.Frame) (hc : c.IsCartesian) (hi : c.IsIntegrable q) :
    c.IsPDQuasiNilpotent q ↔ c.IsPDQuasiNilpotent q' :=
  ⟨quasiNilpotent_changeFrame_mp c q q' hc hi,
   quasiNilpotent_changeFrame_mp c q' q hc ((c.integrable_changeFrame q q').mp hi)⟩

end Connection
end Masullo
