module

public import Masullo.PartIV.Chapter1.GeometricScalarLifts
public import Mathlib.GroupTheory.Torsion
import Masullo.PartIV.Chapter1.GeometricGenericAction_Scalars_Imports

/-! The two factors of the scalar lift group in Complete IV.1.2.3.1, p. 382. -/

noncomputable section

namespace Masullo.PartIV.Chapter1.GeometricScalars

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

section Divisors

open Submodule.IsPrincipal

-- Leading coordinates, as in TauCeti.LinearAlgebra.FreeModule.PID, specialized to
-- finitely supported integral divisors. The set of finite places can be infinite.
private theorem free_divisors {ι : Type*} (M : Submodule ℤ (ι →₀ ℤ)) : Module.Free ℤ M := by
  classical
  obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  let c (i : ι) : M →ₗ[ℤ] ℤ := (Finsupp.lapply i).comp M.subtype
  let below (i : ι) : Submodule ℤ M := ⨅ j, ⨅ (_ : i < j), LinearMap.ker (c j)
  have hb (i : ι) (x : M) : x ∈ below i ↔ ∀ j, i < j → c j x = 0 := by
    simp only [below, Submodule.mem_iInf, LinearMap.mem_ker]
  let D (i) : Ideal ℤ := (below i).map (c i)
  choose v hv he using fun i ↦ Submodule.mem_map.mp (generator_mem (D i))
  let I := {i | c i (v i) ≠ 0}
  let b (i : I) := v i
  have hi : LinearIndependent ℤ b := by
    rw [linearIndependent_iff']
    intro s a h i his
    by_contra ha
    let t := s.filter (fun j ↦ a j ≠ 0)
    have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨his, ha⟩⟩
    let m := t.max' ht
    obtain ⟨hm, hm0⟩ := Finset.mem_filter.mp (t.max'_mem ht)
    have e := congrArg (c m) h
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem m hm] at e
    · rw [map_smul, smul_eq_mul] at e
      exact (mul_ne_zero hm0 m.property) e
    · intro j hj hjm
      by_cases h0 : a j = 0
      · rw [h0, zero_smul, map_zero]
      have hlt : j < m := lt_of_le_of_ne
        (Finset.le_max' t j (Finset.mem_filter.mpr ⟨hj, h0⟩)) hjm
      rw [map_smul, (hb j _).mp (hv _) m hlt, smul_zero]
  let S := Submodule.span ℤ (Set.range b)
  have span (i : ι) (x : M) (hx : x ∈ below i) : x ∈ S := by
    induction i using WellFoundedLT.induction generalizing x with
    | ind i ih =>
      have lower (y : M) (hy : y ∈ below i) (hy0 : c i y = 0) : y ∈ S := by
        by_cases h : y.val.support.Nonempty
        · let m := y.val.support.max' h
          have hm : c m y ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ h)
          have hmi : m < i := lt_of_not_ge fun hi' ↦ hm (hi'.eq_or_lt.elim
            (fun e ↦ e ▸ hy0) ((hb i _).mp hy m))
          apply ih m hmi y
          exact (hb m y).mpr fun j hj ↦ Finsupp.notMem_support_iff.mp
            fun hj' ↦ hj.not_ge (Finset.le_max' _ j hj')
        · have : y = 0 := Subtype.ext (Finsupp.support_eq_empty.mp
            (Finset.not_nonempty_iff_eq_empty.mp h))
          rw [this]
          exact S.zero_mem
      obtain ⟨n, hn⟩ := (mem_iff_eq_smul_generator (D i)).mp (Submodule.mem_map_of_mem hx)
      rw [← he] at hn
      by_cases hz : c i (v i) = 0
      · exact lower x hx (by rw [hn, hz, smul_zero])
      have hv' : v i ∈ S := Submodule.subset_span ⟨⟨i, hz⟩, rfl⟩
      have hr := lower (x - n • v i) ((below i).sub_mem hx ((below i).smul_mem n (hv i)))
        (by rw [map_sub, map_smul, hn, sub_self])
      exact (sub_add_cancel x (n • v i)) ▸ S.add_mem hr (S.smul_mem n hv')
  apply Module.Free.of_basis (Module.Basis.mk hi ?_)
  intro x _
  by_cases h : x.val.support.Nonempty
  · apply span (x.val.support.max' h)
    exact (hb _ x).mpr fun j hj ↦ Finsupp.notMem_support_iff.mp
      fun hj' ↦ hj.not_ge (Finset.le_max' _ j hj')
  have : x = 0 := Subtype.ext (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h))
  rw [this]
  exact S.zero_mem

private theorem free_of_divisor_map {ι B : Type*} [AddCommGroup B]
    (v : B →ₗ[ℤ] (ι →₀ ℤ)) [Module.Free ℤ (LinearMap.ker v)] : Module.Free ℤ B := by
  have := free_divisors (LinearMap.range v)
  obtain ⟨s, hs⟩ := v.rangeRestrict.exists_rightInverse_of_surjective v.range_rangeRestrict
  have h (x) : v.rangeRestrict (s x) = x := DFunLike.congr_fun hs x
  let e := (LinearMap.ker v).subtype.coprod s
  have he (a b) : e (a, b) = a.val + s b := rfl
  apply Module.Free.of_equiv (LinearEquiv.ofBijective e ?_)
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨a, b⟩ hab
    have ha : v.rangeRestrict a.val = 0 := Subtype.ext a.property
    rw [LinearMap.mem_ker, he] at hab
    have hb := congrArg v.rangeRestrict hab
    rw [map_add, ha, zero_add, h, map_zero] at hb
    subst b
    rw [map_zero, add_zero] at hab
    exact Prod.ext (Subtype.ext hab) rfl
  · intro x
    have hv : x - s (v.rangeRestrict x) ∈ LinearMap.ker v := by
      rw [← LinearMap.ker_rangeRestrict, LinearMap.mem_ker, map_sub, h, sub_self]
    exact ⟨(⟨_, hv⟩, v.rangeRestrict x), sub_add_cancel _ _⟩

end Divisors

section NumberField

variable (F : Type*) [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F) →₀ ℤ
local notation "q" => QuotientGroup.mk' (CommGroup.torsion Fˣ)
local notation "Q" => Fˣ ⧸ CommGroup.torsion Fˣ
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap (𝓞 F) F))

private def divisor : Fˣ →* Multiplicative (V) where
  toFun a := Multiplicative.ofAdd <| Finsupp.ofSupportFinite
    (fun v ↦ FractionalIdeal.count F v (toPrincipalIdeal (𝓞 F) F a))
    (FractionalIdeal.finite_factors _)
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext v
    change FractionalIdeal.count F v (toPrincipalIdeal (𝓞 F) F 1) = 0
    rw [map_one, Units.val_one, FractionalIdeal.count_one]
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    ext v
    change FractionalIdeal.count F v (toPrincipalIdeal (𝓞 F) F (a * b)) =
      FractionalIdeal.count F v (toPrincipalIdeal (𝓞 F) F a) +
      FractionalIdeal.count F v (toPrincipalIdeal (𝓞 F) F b)
    rw [map_mul, Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _)]

private theorem divisor_eq_one (a : Fˣ) :
    divisor F a = 1 ↔ ∃ u : (𝓞 F)ˣ, j u = a := by
  let I := toPrincipalIdeal (𝓞 F) F a
  have h : divisor F a = 1 ↔ (I : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    constructor
    · intro ha
      have hz (v : HeightOneSpectrum (𝓞 F)) : FractionalIdeal.count F v I = 0 :=
        congrArg (fun d : Multiplicative (V) ↦ d.toAdd v) ha
      rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F I.ne_zero]
      simp only [hz, zpow_zero, finprod_one]
    · intro ha
      apply Multiplicative.toAdd.injective
      ext v
      change FractionalIdeal.count F v I = 0
      rw [ha, FractionalIdeal.count_one]
  rw [h, eq_comm, ← map_one (FractionalIdeal.spanSingleton (𝓞 F)⁰ (P := F)), coe_toPrincipalIdeal,
    FractionalIdeal.spanSingleton_eq_spanSingleton]
  exact exists_congr fun u ↦ by rw [Units.ext_iff, Units.smul_def, Algebra.smul_def, mul_one]; rfl

private theorem kills_torsion : CommGroup.torsion Fˣ ≤ (divisor F).ker := by
  intro a ha
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion a).mp ha)
  rw [MonoidHom.mem_ker, ← pow_eq_one_iff_left hn.ne', ← map_pow, h, map_one]

private theorem finite_torsion : Finite (CommGroup.torsion Fˣ) := by
  have hi : Function.Injective (j) := Units.map_injective (IsFractionRing.injective (𝓞 F) F)
  have h : CommGroup.torsion Fˣ ≤ (NumberField.Units.torsion F).map (j) := by
    intro a ha
    obtain ⟨u, rfl⟩ := (divisor_eq_one F a).mp (kills_torsion F ha)
    refine ⟨u, ?_, rfl⟩
    change u ∈ CommGroup.torsion (𝓞 F)ˣ
    rw [← CommGroup.comap_torsion_of_injective hi]
    exact ha
  have : Finite ((NumberField.Units.torsion F).map (j)) :=
    Finite.of_equiv _ ((NumberField.Units.torsion F).equivMapOfInjective (j) hi).toEquiv
  exact Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

-- The kernel is a quotient of the finitely generated unit group (Dirichlet)
-- and is torsion-free inside the quotient of scalars by torsion.
private theorem free_scalars : Module.Free ℤ (Additive (Q)) := by
  let d := QuotientGroup.lift _ (divisor F) (kills_torsion F)
  let v : Additive (Q) →ₗ[ℤ] (V) := d.toAdditive.toIntLinearMap
  let g := ((q).comp (j)).toAdditive.toIntLinearMap
  have he (u) : g u ∈ LinearMap.ker v :=
    show divisor F (j u.toMul) = 1 from (divisor_eq_one F _).mpr ⟨_, rfl⟩
  have hf : Module.Finite ℤ (LinearMap.ker v) := by
    apply Module.Finite.of_surjective (g.codRestrict _ he)
    rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (CommGroup.torsion Fˣ) x.toMul
    have hx' : x = Additive.ofMul (q a) := congrArg Additive.ofMul ha.symm
    subst x
    obtain ⟨u, hu⟩ := (divisor_eq_one F a).mp hx
    exact ⟨Additive.ofMul u, Subtype.ext (congrArg (fun t ↦ Additive.ofMul (q t)) hu)⟩
  exact free_of_divisor_map v

end NumberField

universe u

section

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

local notation "k" => AlgebraicClosure H
local notation "B" => Subgroup.comap (ScalarLift.proj F H) (CommGroup.torsion Fˣ)

-- Read the cofinal coordinates at nm in one direction, and take m-th powers
-- in the other direction. The m-th coordinate recovers the scalar in F.
private def torsionLiftEquiv (m : ℕ+)
    (hpow : ∀ a ∈ CommGroup.torsion Fˣ, a ^ (m : ℕ) = 1)
    (lift : rootsOfUnity (m : ℕ) k → Fˣ)
    (hlift : ∀ a, Units.map (groundToAlgClosure F H).toMonoidHom (lift a) = a) :
    B ≃ₜ* ParameterInertia H := by
  let embed := Units.map (groundToAlgClosure F H).toMonoidHom
  have hinj : Function.Injective embed := Units.map_injective (groundToAlgClosure F H).injective
  let toInertia (γ : B) : ParameterInertia H :=
    { coord := fun n ↦ ⟨γ.1.coord n ^ (m : ℕ), (mem_rootsOfUnity _ _).mpr (by
        have h := γ.1.coord_pow 1 n
        rw [one_mul, γ.1.coord_one] at h
        have hγ : γ.1.scalar ^ (m : ℕ) = 1 := hpow _ γ.2
        change (γ.1.coord n ^ (m : ℕ)) ^ (n : ℕ) = 1
        rw [← pow_mul, mul_comm (m : ℕ) (n : ℕ), pow_mul, h, ← map_pow, hγ, map_one])⟩
      compat := fun n d ↦ by
        change (γ.1.coord (n * d) ^ (m : ℕ)) ^ (d : ℕ) = γ.1.coord n ^ (m : ℕ)
        rw [← pow_mul, mul_comm (m : ℕ) (d : ℕ), pow_mul, γ.1.coord_pow] }
  let toLifts (i : ParameterInertia H) : B :=
    ⟨{ scalar := lift (i.coord m)
       coord := fun n ↦ i.coord (n * m)
       coord_one := by rw [one_mul]; exact (hlift _).symm
       coord_pow := fun n d ↦ by
         change (i.coord (n * d * m) : kˣ) ^ (d : ℕ) = i.coord (n * m)
         rw [mul_right_comm n d m, i.compat] },
     by
       change lift (i.coord m) ∈ CommGroup.torsion Fˣ
       apply (CommGroup.mem_torsion _).mpr
       refine isOfFinOrder_iff_pow_eq_one.mpr ⟨(m : ℕ), m.pos, ?_⟩
       apply hinj
       rw [map_pow, map_one, hlift]
       exact (mem_rootsOfUnity _ _).mp (i.coord m).property⟩
  refine
    { toFun := toInertia
      invFun := toLifts
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro γ
    apply Subtype.ext
    apply ScalarLift.ext
    · apply hinj
      change embed (lift ((toInertia γ).coord m)) = embed γ.1.scalar
      rw [hlift]
      have h := γ.1.coord_pow 1 m
      rwa [one_mul, γ.1.coord_one] at h
    · funext n
      exact γ.1.coord_pow n m
  · intro i
    apply ParameterInertia.ext
    funext n
    apply Subtype.ext
    exact i.compat n m
  · intro γ δ
    apply ParameterInertia.ext
    funext n
    apply Subtype.ext
    exact mul_pow (γ.1.coord n) (δ.1.coord n) (m : ℕ)
  · let _ : TopologicalSpace kˣ := ⊥
    let _ : DiscreteTopology kˣ := ⟨rfl⟩
    rw [continuous_induced_rng, continuous_pi_iff]
    intro n
    have hcoord : Continuous (fun γ : ScalarLift F H ↦ γ.coord n) :=
      (continuous_apply n).comp continuous_induced_dom
    exact (hcoord.comp continuous_subtypeVal).pow _
  · let _ : TopologicalSpace kˣ := ⊥
    let _ : DiscreteTopology kˣ := ⟨rfl⟩
    apply Continuous.subtype_mk
    rw [continuous_induced_rng, continuous_pi_iff]
    intro n
    change Continuous (fun i : ParameterInertia H ↦ (i.coord (n * m) : kˣ))
    have hdom : Continuous (fun i : ParameterInertia H ↦ fun j : ℕ+ ↦ (i.coord j : kˣ)) :=
      continuous_induced_dom
    exact (continuous_apply (n * m)).comp hdom

private theorem torsionLiftEquiv_inertia (m : ℕ+)
    (hpow : ∀ a ∈ CommGroup.torsion Fˣ, a ^ (m : ℕ) = 1)
    (lift : rootsOfUnity (m : ℕ) k → Fˣ)
    (hlift : ∀ a, Units.map (groundToAlgClosure F H).toMonoidHom (lift a) = a)
    (i : ParameterInertia H) :
    torsionLiftEquiv F H m hpow lift hlift
      ⟨ParameterInertia.toScalarLift F H i, by
        change (1 : Fˣ) ∈ CommGroup.torsion Fˣ
        exact Subgroup.one_mem _⟩ = i ^ (m : ℕ) := by
  apply ParameterInertia.ext
  funext n
  have h : (fun x : ParameterInertia H ↦ x.coord n) (i ^ (m : ℕ)) = i.coord n ^ (m : ℕ) :=
    map_pow (show ParameterInertia H →* rootsOfUnity (n : ℕ) k from
      { toFun := fun x ↦ x.coord n, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }) i (m : ℕ)
  exact h.symm

local notation "G" => ScalarLift F H
local notation "D" => Fˣ ⧸ CommGroup.torsion Fˣ
local notation "q" => QuotientGroup.mk' (CommGroup.torsion Fˣ)
local notation "p" => ScalarLift.proj F H
local notation "J" => ParameterInertia.toScalarLift F H

private theorem lift_equiv :
    ∃ e : B ≃ₜ* ParameterInertia H, ∀ i : ParameterInertia H,
      e ⟨J i, show (1 : Fˣ) ∈ CommGroup.torsion Fˣ from Subgroup.one_mem _⟩ =
        i ^ Nat.card (CommGroup.torsion Fˣ) := by
  have := finite_torsion F
  let m : ℕ+ := ⟨Nat.card (CommGroup.torsion Fˣ), Nat.card_pos⟩
  let emb := Units.map (groundToAlgClosure F H).toMonoidHom
  have hinj := Units.map_injective (groundToAlgClosure F H).injective
  have hp (a) (ha : a ∈ CommGroup.torsion Fˣ) : a ^ (m : ℕ) = 1 :=
    Subtype.ext_iff.mp (@pow_card_eq_one' (CommGroup.torsion Fˣ) _ (⟨a, ha⟩ : CommGroup.torsion Fˣ))
  have he : (CommGroup.torsion Fˣ).map emb = rootsOfUnity (m : ℕ) k := by
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨a, ha, rfl⟩
      rw [mem_rootsOfUnity, ← map_pow, hp a ha, map_one]
    · rw [← Nat.card_congr ((CommGroup.torsion Fˣ).equivMapOfInjective emb hinj).toEquiv]
      exact card_rootsOfUnity k (m : ℕ)
  have hl (a : rootsOfUnity (m : ℕ) k) : ∃ t, emb t = a := by
    obtain ⟨t, _, ht⟩ := show a.val ∈ (CommGroup.torsion Fˣ).map emb from he.symm ▸ a.property
    exact ⟨_, ht⟩
  choose l hl using hl
  exact ⟨torsionLiftEquiv F H m hp l hl, torsionLiftEquiv_inertia F H m hp l hl⟩

private theorem section_exists :
    ∃ s : D →* G, ∀ a, q (p (s a)) = a := by
  have := free_scalars F
  let f := ((q).comp (p)).toAdditive.toIntLinearMap
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp (ScalarLift.proj_surjective F H)
  obtain ⟨l, hl⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  exact ⟨MonoidHom.toAdditive.symm l.toAddMonoidHom,
    fun a ↦ congrArg Additive.toMul (DFunLike.congr_fun hl (Additive.ofMul a))⟩

private theorem continuous_section_proj (s : D →* G) :
    Continuous (fun γ : G ↦ s (q (p γ))) := by
  let _ : TopologicalSpace Fˣ := ⊥
  have _ : DiscreteTopology Fˣ := ⟨rfl⟩
  have hc : Continuous (p) := by
    apply continuous_of_continuousAt_one
    rw [ContinuousAt, map_one, nhds_discrete Fˣ, Filter.tendsto_pure]
    have h := (ParameterInertia.toScalarLift_spec F H).2
    rw [h.1] at h
    exact h.2.mem_nhds (Subgroup.one_mem _)
  exact (continuous_of_discreteTopology (f := fun a : Fˣ ↦ s (q a))).comp hc

/-- Paper: Complete Theorem IV.1.2.3.1, p. 382.
The scalar section, the compact first factor and its continuous retraction.
The parameter inclusion is multiplication by the order of the scalar torsion. -/
public theorem decomposition :
    ∃ (s : D →* G) (i : ParameterInertia H →ₜ* G) (t : G →ₜ* ParameterInertia H),
      (∀ a, q (p (s a)) = a) ∧
      (∀ x, t (i x) = x) ∧
      (∀ x, q (p (i x)) = 1) ∧
      (∀ γ, i (t γ) * s (q (p γ)) = γ) ∧
      (∀ x, i (x ^ Nat.card (CommGroup.torsion Fˣ)) = J x) ∧
      Finite (CommGroup.torsion Fˣ) := by
  obtain ⟨s, hs⟩ := section_exists F H
  obtain ⟨e, he⟩ := lift_equiv F H
  let i : ParameterInertia H →ₜ* G :=
    { toFun x := (e.symm x).val
      map_one' := by rw [map_one]; rfl
      map_mul' x y := by rw [map_mul]; rfl
      continuous_toFun := continuous_subtypeVal.comp e.symm.continuous }
  have hi (x) : q (p (i x)) = 1 := (QuotientGroup.eq_one_iff _).mpr (e.symm x).property
  let g := (MonoidHom.id G) / s.comp ((q).comp (p))
  have hg (γ : G) : g γ ∈ B := by
    change p (γ / s (q (p γ))) ∈ CommGroup.torsion Fˣ
    rw [← QuotientGroup.eq_one_iff]
    change q (p _) = 1
    rw [map_div, map_div, hs, div_self']
  let t : G →ₜ* ParameterInertia H :=
    { toMonoidHom := e.toMulEquiv.toMonoidHom.comp (g.codRestrict (B) hg)
      continuous_toFun := e.continuous.comp
        ((continuous_id.div' (continuous_section_proj F H s)).subtype_mk hg) }
  refine ⟨s, i, t, hs, ?_, hi, ?_, ?_, finite_torsion F⟩
  · intro x
    apply e.symm.injective
    change e.symm (e _) = _
    rw [e.symm_apply_apply]
    apply Subtype.ext
    change i x / s (q (p (i x))) = i x
    rw [hi, map_one, div_one]
  · intro γ
    change (e.symm (e _)).val * _ = _
    rw [e.symm_apply_apply]
    exact div_mul_cancel _ _
  · intro x
    rw [← he]
    change (e.symm (e _)).val = _
    rw [e.symm_apply_apply]

end

end Masullo.PartIV.Chapter1.GeometricScalars
