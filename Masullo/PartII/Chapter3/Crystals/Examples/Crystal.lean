module

public import Masullo.GeneralBases.Sec3a
import Masullo.PartII.Chapter3.Crystals.Examples.Log
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Explicit rank-two crystal from divided-power logarithms. -/
noncomputable section
namespace Masullo.ADIV.Torus
open CategoryTheory Crystalline Opposite Module
open scoped TensorProduct Pointwise

section
variable {B D : Type} [CommRing B] [CommRing D]

private def act (t x y : B) : B × B →ₗ[B] B × B where
  toFun v := (v.1 + t*x*v.2, v.2 + t*y*v.1)
  map_add' v w := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' a v := Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
    (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)

private theorem act_add {t : B} (ht : t^2 = 0) (x y z w : B) (v : B × B) :
    act t x y (act t z w v) = act t (x+z) (y+w) v := by
  apply Prod.ext
  · change v.1 + t*z*v.2 + t*x*(v.2 + t*w*v.1) = v.1 + t*(x+z)*v.2
    linear_combination x*w*v.1*ht
  · change v.2 + t*w*v.1 + t*y*(v.1 + t*z*v.2) = v.2 + t*(y+w)*v.1
    linear_combination y*z*v.2*ht

private theorem act_zero (t : B) (v : B × B) : act t 0 0 v = v := by
  change (v.1 + t*0*v.2, v.2 + t*0*v.1) = v
  simp only [mul_zero, zero_mul, add_zero]

private def actEquiv {t : B} (ht : t^2 = 0) (x y : B) : (B × B) ≃ₗ[B] B × B :=
  LinearEquiv.ofLinearMap (act t x y) (act t (-x) (-y))
    (LinearMap.ext fun v => by rw [LinearMap.comp_apply, act_add ht, add_neg_cancel,
      add_neg_cancel, act_zero]; rfl)
    (LinearMap.ext fun v => by rw [LinearMap.comp_apply, act_add ht, neg_add_cancel,
      neg_add_cancel, act_zero]; rfl)

private def step (f : B →+* D) (t x y : D) :
    ModuleCat.of B (B × B) ⟶ (ModuleCat.restrictScalars f).obj (ModuleCat.of D (D × D)) :=
  (ModuleCat.homEquiv (M := ModuleCat.of B (B × B))
    (N := (ModuleCat.restrictScalars f).obj (ModuleCat.of D (D × D)))).symm (show B × B →ₗ[B] (ModuleCat.restrictScalars f).obj
      (ModuleCat.of D (D × D)) from
    { toFun := fun v => act t x y (f v.1, f v.2)
      map_add' := fun v w => by
        change act t x y _ = act t x y _ + act t x y _
        rw [← map_add, Prod.fst_add, Prod.snd_add, map_add, map_add]
        rfl
      map_smul' := fun a v => by
        change act t x y _ = f a • act t x y _
        rw [← map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
          map_mul, map_mul]
        rfl })

private theorem step_iso (f : B →+* D) {t : D} (ht : t^2 = 0) (x y : D) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj f).homEquiv (ModuleCat.of B (B × B))
      (ModuleCat.of D (D × D))).symm (step f t x y)) := by
  let := f.toAlgebra
  let e : D ⊗[B] (B × B) ≃ₗ[D] D × D :=
    ((Basis.finTwoProd B).baseChange D).equiv (Basis.finTwoProd D) (Equiv.refl _)
  let i : (ModuleCat.extendScalars f).obj (ModuleCat.of B (B × B)) ≅
      ModuleCat.of D (D × D) := (e.trans (actEquiv ht x y)).toModuleIso
  let a := (ModuleCat.extendRestrictScalarsAdj f).homEquiv (ModuleCat.of B (B × B))
    (ModuleCat.of D (D × D))
  have hi : a i.hom = step f t x y := by
    apply ModuleCat.hom_ext
    apply (Basis.finTwoProd B).ext
    intro k
    let b := Basis.finTwoProd B
    change act t x y (e (1 ⊗ₜ[B] b k)) = act t x y (f (b k).1, f (b k).2)
    rw [← Basis.baseChange_apply, Basis.equiv_apply]
    fin_cases k <;> simp only [b, Equiv.refl_apply, Fin.zero_eta, Fin.mk_one,
      Basis.finTwoProd_zero, Basis.finTwoProd_one, map_one, map_zero]
  change IsIso (a.symm _)
  rw [← hi, a.symm_apply_apply]
  infer_instance

end

variable {R : DividedPowerRing.{0}} {S : CrisBase R} {T U V : Cris S}

private theorem lift_unit (T : Cris S) (z : S.Rˣ) : ∃ b : T.Bˣ, T.augmentation b = z := by
  obtain ⟨b,hb⟩ := T.surjective z
  obtain ⟨c,hc⟩ := T.surjective (↑z⁻¹ : S.R)
  have h : 1 - b*c ∈ T.B.ideal := by
    rw [← T.ker_eq, RingHom.mem_ker]
    change T.augmentation _ = 0
    rw [map_sub, map_one, map_mul, hb, hc, Units.mul_inv, sub_self]
  obtain ⟨m,n,hmn⟩ := T.bounded
  have hn : IsNilpotent (1 - b*c) :=
    ⟨_, pow_max_eq_zero_of_smul_pdFiltration_eq_bot _ m.pos n.pos hmn _ h⟩
  have hu : IsUnit b := isUnit_of_dvd_unit (dvd_mul_right b c)
    (by simpa only [sub_sub_cancel] using hn.isUnit_one_sub)
  exact ⟨hu.unit, hb⟩

private def liftU (T : Cris S) (z : S.Rˣ) := (lift_unit T z).choose

private def offset (f : T ⟶ U) (z : S.Rˣ) : U.B :=
  f.hom (liftU T z) * ↑(liftU U z)⁻¹ - 1

private theorem offset_mem (f : T ⟶ U) (z : S.Rˣ) : offset f z ∈ U.B.ideal := by
  rw [← U.ker_eq, RingHom.mem_ker]
  change U.augmentation (offset f z) = 0
  have e : U.augmentation (f.hom (liftU T z)) = U.augmentation (liftU U z) :=
    (AlgHom.congr_fun f.over _).trans ((lift_unit T z).choose_spec.trans (lift_unit U z).choose_spec.symm)
  rw [offset, map_sub, map_one, map_mul, e]
  change U.augmentation (liftU U z) * _ - 1 = 0
  rw [← map_mul, Units.mul_inv, map_one, sub_self]

private def logStep (f : T ⟶ U) (z : S.Rˣ) := pdLog U (offset f z)

private theorem log_comp (f : T ⟶ U) (g : U ⟶ V) (z : S.Rˣ) :
    logStep (f ≫ g) z = logStep g z + g.hom (logStep f z) := by
  have h : g.hom (offset f z) ∈ V.B.ideal :=
    g.pd.ideal_comp (Ideal.mem_map_of_mem _ (offset_mem f z))
  unfold logStep
  rw [pdLog_map g (offset_mem f z), ← pdLog_add V (offset_mem g z) h]
  apply congrArg (pdLog V)
  change g.hom (f.hom (liftU T z)) * ↑(liftU V z)⁻¹ - 1 = _
  rw [offset, offset, map_sub, map_one, map_mul]
  have he := congrArg g.hom (liftU U z).mul_inv
  rw [map_mul, map_one] at he
  linear_combination -g.hom (f.hom (liftU T z)) * ↑(liftU V z)⁻¹ * he

private theorem log_id (T : Cris S) (z : S.Rˣ) : logStep (𝟙 T) z = 0 := by
  have h := log_comp (𝟙 T) (𝟙 T) z
  rw [Category.id_comp] at h
  exact (add_eq_left.mp h.symm : logStep (𝟙 T) z = 0)

private def τ (t : R) (T : Cris S) := algebraMap R T.B t

private theorem τ_sq {t : R} (ht : t^2 = 0) (T : Cris S) : τ t T ^ 2 = 0 := by
  rw [τ, ← map_pow, ht, map_zero]

private theorem step_comp {t : R} (ht : t^2 = 0) (x y : S.Rˣ)
    (f : T ⟶ U) (g : U ⟶ V) (v : T.B × T.B) :
    step (f ≫ g).hom.toRingHom (τ t V) (logStep (f ≫ g) x) (logStep (f ≫ g) y) v =
      step g.hom.toRingHom (τ t V) (logStep g x) (logStep g y)
        (step f.hom.toRingHom (τ t U) (logStep f x) (logStep f y) v) := by
  have he : g.hom (τ t U) = τ t V := g.hom.commutes t
  let w := act (τ t U) (logStep f x) (logStep f y) (f.hom v.1, f.hom v.2)
  change act (τ t V) (logStep (f ≫ g) x) (logStep (f ≫ g) y)
    (g.hom (f.hom v.1), g.hom (f.hom v.2)) =
      act (τ t V) (logStep g x) (logStep g y) (g.hom w.1, g.hom w.2)
  rw [log_comp, log_comp, ← act_add (τ_sq ht V)]
  apply congrArg (act (τ t V) (logStep g x) (logStep g y))
  change _ =
    (g.hom (f.hom v.1 + τ t U * logStep f x * f.hom v.2),
      g.hom (f.hom v.2 + τ t U * logStep f y * f.hom v.1))
  simp only [map_add, map_mul, he]
  rfl

variable [Algebra.FiniteType R S.R]

private def bundle {t : R} (ht : t^2 = 0) (x y : S.Rˣ) : Crystal S :=
  let H : PresheafOfModules.{0} (crystallineRings S) :=
    { obj T := ModuleCat.of T.unop.unop.B (T.unop.unop.B × T.unop.unop.B)
      map {T U} f := step f.unop.unop.hom.toRingHom (τ t U.unop.unop)
        (logStep f.unop.unop x) (logStep f.unop.unop y)
      map_id T := ModuleCat.hom_ext (LinearMap.ext fun v => by
        change act (τ t T.unop.unop) (logStep (𝟙 T.unop.unop) x)
          (logStep (𝟙 T.unop.unop) y) v = v
        rw [log_id, log_id]
        exact act_zero _ _)
      map_comp f g := ModuleCat.hom_ext (LinearMap.ext (step_comp ht x y f.unop.unop g.unop.unop)) }
  ⟨H, fun {T U} f => step_iso f.hom.toRingHom (τ_sq ht U) (logStep f x) (logStep f y)⟩

/-- Linear term of the ratio of two lifts of a torus coordinate. -/
@[expose] public def delta (f g : T ⟶ U) (z : T.Bˣ) : U.B :=
  (f.hom z - g.hom z) * g.hom (↑z⁻¹ : T.B)

private theorem step_difference (hinj : Function.Injective T.augmentation) (f g : T ⟶ U) (hu : U.B.dividedPowers.pdFiltration 2 = ⊥)
    (z : T.Bˣ) (hz : IsUnit (T.augmentation z)) :
    logStep f hz.unit = logStep g hz.unit + delta f g z := by
  have h : delta f g z ∈ U.B.ideal := by
    refine U.B.ideal.mul_mem_right _ ?_
    rw [← U.ker_eq, RingHom.mem_ker]
    change U.augmentation _ = _
    rw [map_sub, sub_eq_zero]
    exact (AlgHom.congr_fun f.over z).trans (AlgHom.congr_fun g.over z).symm
  have hl : pdLog U (delta f g z) = delta f g z := by
    refine pdLog_linear U h fun k => ?_
    have hm := U.B.dividedPowers.dpow_mem_pdFiltration_of_le (show 2 ≤ k+2 by omega) h
    rwa [hu, Submodule.mem_bot] at hm
  unfold logStep
  rw [← hl, ← pdLog_add U (offset_mem _ _) h]
  apply congrArg (pdLog U)
  have he := congrArg g.hom z.mul_inv
  rw [map_mul, map_one] at he
  unfold offset delta
  have hz' : (liftU T hz.unit : T.B) = z := by
    exact hinj (lift_unit T hz.unit).choose_spec
  rw [hz']
  linear_combination (g.hom z - f.hom z) * ↑(liftU U hz.unit)⁻¹ * he

/-- Evaluation of a crystal morphism of thickenings in the forward direction. -/
@[expose] public def res (E : Crystal S) (f : T ⟶ U) :
    E.value T →ₛₗ[f.hom.toRingHom] E.value U :=
  E.obj.restrictₛₗ f.op.op

/-- Transport on all thickenings with vanishing second divided powers. -/
@[expose] public def Transport (t : R) (x y : T.Bˣ) (E : Crystal S)
    (b : Basis (Fin 2) T.B (E.value T)) : Prop :=
  ∀ (U : Cris S) (f g : T ⟶ U), U.B.dividedPowers.pdFiltration 2 = ⊥ →
    res E f (b 0) - res E g (b 0) = (algebraMap R U.B t * delta f g y) • res E g (b 1) ∧
    res E f (b 1) - res E g (b 1) = (algebraMap R U.B t * delta f g x) • res E g (b 0)

/-- Paper: Complete Example II.3.4.2.4, p. 185. The rank-two logarithmic transport defines
a finite free crystal on all bounded thickenings. -/
public theorem crystal_exists {t : R} (ht : t^2 = 0) (x y : T.Bˣ)
    (hinj : Function.Injective T.augmentation) :
    ∃ (E : Crystal S) (b : Basis (Fin 2) T.B (E.value T)),
      (∀ D : Cris S, Module.Finite D.B (E.value D) ∧ Module.Projective D.B (E.value D)) ∧
      Transport t x y E b := by
  let hx := x.isUnit.map T.augmentation
  let hy := y.isUnit.map T.augmentation
  refine ⟨bundle ht hx.unit hy.unit, Basis.finTwoProd T.B,
    fun D => ⟨inferInstanceAs (Module.Finite D.B (D.B × D.B)),
      inferInstanceAs (Module.Projective D.B (D.B × D.B))⟩, ?_⟩
  intro U f g hu
  let v (f : T ⟶ U) (i : Fin 2) := act (τ t U) (logStep f hx.unit) (logStep f hy.unit)
    (f.hom ((Basis.finTwoProd T.B i).1), f.hom ((Basis.finTwoProd T.B i).2))
  change v f 0 - v g 0 = (τ t U * delta f g y) • v g 1 ∧
    v f 1 - v g 1 = (τ t U * delta f g x) • v g 0
  have hzero (f : T ⟶ U) : v f 0 = (1, τ t U * logStep f hy.unit) := by
    simp only [v, Basis.finTwoProd_zero, map_one, map_zero]
    change (1 + _ * 0, 0 + _ * 1) = _
    rw [mul_zero, add_zero, mul_one, zero_add]
  have hone (f : T ⟶ U) : v f 1 = (τ t U * logStep f hx.unit, 1) := by
    simp only [v, Basis.finTwoProd_one, map_one, map_zero]
    change (0 + _ * 1, 1 + _ * 0) = _
    rw [mul_zero, add_zero, mul_one, zero_add]
  rw [hzero, hzero, hone, hone, step_difference hinj f g hu y hy, step_difference hinj f g hu x hx]
  constructor <;> apply Prod.ext <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      sub_self, mul_add, add_sub_cancel_left]
  · linear_combination -(delta f g y * logStep g hx.unit) * τ_sq ht U
  · linear_combination -(delta f g x * logStep g hy.unit) * τ_sq ht U

/-- Paper: Complete Example II.3.4.2.4, p. 185, (II.3.4.2.1). Recover the two logarithmic
coefficients by evaluation on the first divided-power neighbourhood. -/
public theorem connection {t : R} {x y : T.Bˣ} {E : Crystal S}
    {b : Basis (Fin 2) T.B (E.value T)} (h : Transport t x y E b)
    (hinj : Function.Injective T.augmentation) :
    let dlog := fun z : T.Bˣ => (↑z⁻¹ : T.B) • T.d (z : T.B)
    E.connection T (b 0) = algebraMap R T.B t • (b 1 ⊗ₜ[T.B] dlog y) ∧
    E.connection T (b 1) = algebraMap R T.B t • (b 0 ⊗ₜ[T.B] dlog x) := by
  intro dlog
  have hI : T.B.ideal = ⊥ := T.ker_eq.symm.trans ((RingHom.injective_iff_ker_eq_bot _).mp hinj)
  have hD : T.firstOrder.B.dividedPowers.pdFiltration 2 = ⊥ := by
    have hb : (((1 : ℕ+) : ℕ) : T.B) • T.B.dividedPowers.pdFiltration (1 : ℕ+).val = ⊥ := by
      rw [PNat.one_coe, DividedPowers.pdFiltration_one, hI, Submodule.smul_bot']
    change T.principalParts.dividedPowers.pdFiltration (1+1) = ⊥
    simpa only [PNat.one_coe, Nat.cast_one, one_smul] using T.principalParts_bound 1 1 hb
  obtain ⟨_, _, hi⟩ := T.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hi .left
  obtain ⟨r, hr, _⟩ := hi .right
  obtain ⟨ι, hi, hι, hc⟩ := (E.existsUnique_connection T).exists.choose_spec l r hl hr
  have hc' (m : E.value T) : ι (E.connection T m) = res E l m - res E r m := hc m
  have hι' (m : E.value T) (z : T.Bˣ) :
      ι (algebraMap R T.B t • (m ⊗ₜ[T.B] dlog z)) =
        (algebraMap R T.firstOrder.B t * delta l r z) • res E r m := by
    obtain ⟨hz, hd⟩ := T.d_apply z
    dsimp only [dlog]
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', hd]
    refine (hι _ ⟨_, hz⟩).trans ?_
    let q : T.bOne →+* T.firstOrder.B := Ideal.Quotient.mk _
    change q (T.inclusion .left z - T.inclusion .right z) •
      res E r (algebraMap R T.B t • ((↑z⁻¹ : T.B) • m)) = _
    have hl' : q (T.inclusion .left z) = l.hom z := (RingHom.congr_fun hl _).symm
    have hr' : q (T.inclusion .right z) = r.hom z := (RingHom.congr_fun hr _).symm
    rw [map_sub, hl', hr', map_smulₛₗ, map_smulₛₗ, smul_smul, smul_smul, delta,
      show r.hom.toRingHom (algebraMap R T.B t) = _ from r.hom.commutes t]
    apply congrArg (· • res E r m)
    change (_ * _ * r.hom (↑z⁻¹ : T.B)) = _
    ring
  obtain ⟨h₀,h₁⟩ := h _ l r hD
  exact ⟨hi ((hc' _).trans (h₀.trans (hι' _ _).symm)),
    hi ((hc' _).trans (h₁.trans (hι' _ _).symm))⟩

end Masullo.ADIV.Torus
