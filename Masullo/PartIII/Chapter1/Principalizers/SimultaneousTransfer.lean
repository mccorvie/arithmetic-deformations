module

public import Masullo.PartIII.Chapter1.Principalizers.FramedComplex
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Masullo.PartIII.Chapter1.Principalizers.SimultaneousTransfer_Imports

/-! Complete, Part III, Chapter 1.

ADIII v1, §2.2.2–2.3. The auxiliary transfer module, universal cofactors,
cancellation in the integral group ring and the common conjugation in the ordinary Hilbert field. -/

public section

noncomputable section

namespace Masullo.ADIII

section TransferTotals

open scoped IsMulCommutative

variable {P : Type*} [Group P] [Finite P] {d : ℕ}

local notation "Ab" => Group.Abelianization
local notation "pr" => Group.Abelianization.of
local notation "G" => Group.Abelianization P
local notation "A" => commutator P
local notation "R" => MonoidAlgebra ℤ (Group.Abelianization P)
local notation "M" => Additive (commutator P) × ({g : Group.Abelianization P // g ≠ 1} →₀ ℤ)

/-- Paper: Complete Definition III.1.3.2.6, p. 248. Representatives of the abelian quotient can be
chosen jointly with the representative of the identity fixed to one. -/
theorem transferSection_nonempty (P : Type*) [Group P] [Finite P] : Nonempty (TransferSection P) :=
  by
    classical
    let r := Function.surjInv (Group.Abelianization.surjective_of P)
    refine ⟨⟨fun g ↦ if g = 1 then 1 else r g, ?_, ite_eq_left rfl⟩⟩
    intro g
    split
    · next h => rw [map_one, h]
    · exact Function.rightInverse_surjInv (Group.Abelianization.surjective_of P) g

section DerivativeAction

private theorem abelianization_derived (a : A) : pr a.val = 1 :=
  MonoidHom.mem_ker.mp ((Group.Abelianization.ker_of P).symm ▸ a.property)

private theorem derivative_snd_congr (s : TransferSection P) {x y : P}
    (h : pr x = pr y) : (s.derivative x).2 = (s.derivative y).2 := by
  classical
  let e (g : G) : {g : G // g ≠ 1} →₀ ℤ :=
    if hg : g = 1 then 0 else Finsupp.single ⟨g, hg⟩ 1
  exact congrArg e h

private theorem derivative_left_derived [IsMulCommutative A] (s : TransferSection P)
    (a : A) (x : P) :
    s.derivative (a.val * x) = (Additive.ofMul a, 0) + s.derivative x := by
  have h : pr (a.val * x) = pr x := by rw [map_mul, abelianization_derived, one_mul]
  apply Prod.ext
  · apply Subtype.ext
    show (a.val * x) * (s.rep (pr (a.val * x)))⁻¹ =
      a.val * (x * (s.rep (pr x))⁻¹)
    rw [h, mul_assoc]
  · rw [Prod.snd_add, zero_add, derivative_snd_congr s h]

private theorem derivative_rep (s : TransferSection P) (g : {g : G // g ≠ 1}) :
    s.derivative (s.rep g.val) = (0, Finsupp.single g 1) := by
  apply Prod.ext
  · apply Subtype.ext
    show s.rep g.val * (s.rep (pr (s.rep g.val)))⁻¹ = 1
    rw [s.projects, mul_inv_cancel]
  · classical
    let e (q : G) : {g : G // g ≠ 1} →₀ ℤ :=
      if hq : q = 1 then 0 else Finsupp.single ⟨q, hq⟩ 1
    change e (pr (s.rep g.val)) = Finsupp.single g 1
    rw [s.projects]
    exact dite_eq_right g.property

private theorem derivative_one (s : TransferSection P) : s.derivative 1 = 0 := by
  apply Prod.ext
  · apply Subtype.ext
    show (1 : P) * (s.rep (pr 1))⁻¹ = 1
    rw [map_one, s.rep_one, inv_one, mul_one]
  · classical
    let e (q : G) : {g : G // g ≠ 1} →₀ ℤ :=
      if hq : q = 1 then 0 else Finsupp.single ⟨q, hq⟩ 1
    change e (pr (1 : P)) = 0
    rw [map_one]
    exact dite_eq_left rfl

private theorem derivative_hom_ext [IsMulCommutative A] (s : TransferSection P)
    {f g : M →+ M} (h : ∀ x, f (s.derivative x) = g (s.derivative x)) :
    f = g := by
  apply AddMonoidHom.ext
  intro ⟨a, v⟩
  have ha : f (a, 0) = g (a, 0) := by
    have he : s.derivative a.toMul.val = (a, 0) := by
      have he := derivative_left_derived s a.toMul (1 : P)
      rw [mul_one, derivative_one, add_zero] at he
      exact he
    rw [← he, h]
  have hv : f (0, v) = g (0, v) := by
    induction v using Finsupp.induction_linear with
    | zero => exact (map_zero f).trans (map_zero g).symm
    | add v w hv hw =>
      rw [show (0, v + w) = ((0, v) : M) + (0, w) by rw [Prod.mk_add_mk, zero_add],
        map_add, map_add, hv, hw]
    | single j n =>
      have he : (0, Finsupp.single j n) = n • s.derivative (s.rep j.val) := by
        rw [derivative_rep]
        apply Prod.ext
        · exact (smul_zero n).symm
        · exact (Finsupp.smul_single_one j n).symm
      rw [he, map_zsmul, map_zsmul, h]
  rw [show (a, v) = ((a, 0) : M) + (0, v) by rw [Prod.mk_add_mk, add_zero, zero_add],
    map_add, map_add, ha, hv]

private def derivativeAction [IsMulCommutative A] (s : TransferSection P) (p : P) :
    M →+ M :=
  ((AddMonoidHom.inl _ _).comp
    (MonoidHom.toAdditive (MulAut.conjNormal (H := A) p).toMonoidHom)).coprod
      (Finsupp.liftAddHom fun g ↦
        (LinearMap.toSpanSingleton ℤ M (s.derivative (p * s.rep g.val) -
          s.derivative p)).toAddMonoidHom)

private theorem derivativeAction_apply [IsMulCommutative A] (s : TransferSection P)
    (p x : P) : derivativeAction s p (s.derivative x) =
      s.derivative (p * x) - s.derivative p := by
  let a : A := ⟨x * (s.rep (pr x))⁻¹, s.coefficient_mem x⟩
  have hx : a.val * s.rep (pr x) = x := inv_mul_cancel_right _ _
  have hpx : (MulAut.conjNormal (H := A) p a).val * (p * s.rep (pr x)) = p * x := by
    rw [MulAut.conjNormal_apply, mul_assoc (p * a.val), inv_mul_cancel_left, mul_assoc, hx]
  have hfirst : derivativeAction s p (Additive.ofMul a, 0) =
      (Additive.ofMul (MulAut.conjNormal (H := A) p a), 0) := by
    simp only [derivativeAction, AddMonoidHom.coprod_apply, AddMonoidHom.comp_apply, map_zero,
      add_zero]
    rfl
  have hrep : derivativeAction s p (s.derivative (s.rep (pr x))) =
      s.derivative (p * s.rep (pr x)) - s.derivative p := by
    by_cases h : pr x = 1
    · rw [h, s.rep_one, derivative_one, map_zero, mul_one, sub_self]
    · rw [derivative_rep s ⟨pr x, h⟩]
      simp only [derivativeAction, AddMonoidHom.coprod_apply, map_zero,
        zero_add, Finsupp.liftAddHom_apply_single]
      exact LinearMap.toSpanSingleton_apply_one _ _ _
  calc
    derivativeAction s p (s.derivative x) =
        derivativeAction s p ((Additive.ofMul a, 0) + s.derivative (s.rep (pr x))) := by
          rw [← derivative_left_derived, hx]
    _ = _ := by
      rw [map_add, hfirst, hrep, ← add_sub_assoc, ← derivative_left_derived, hpx]

end DerivativeAction

/-- Paper: Complete Lemma III.1.3.2.7, p. 248. The group-ring action is determined on all generators by
the crossed product identity for D. On A this gives conjugation, and on eₕ it gives
e_{gh} − e_g + c(g,h). -/
theorem TransferSection.exists_module [IsMulCommutative A] (s : TransferSection P) :
    ∃ μ : Module R M, letI := μ
      ∀ x y : P, s.derivative (x * y) = s.derivative x +
        MonoidAlgebra.of ℤ G (pr x) • s.derivative y := by
  let ρ : P →* AddMonoid.End M :=
    { toFun := derivativeAction s
      map_one' := derivative_hom_ext s fun x ↦ by
        rw [derivativeAction_apply, one_mul, derivative_one, sub_zero]
        rfl
      map_mul' := fun p q ↦ derivative_hom_ext s fun x ↦ by
        change derivativeAction s (p * q) (s.derivative x) =
          derivativeAction s p (derivativeAction s q (s.derivative x))
        rw [derivativeAction_apply s q, map_sub, derivativeAction_apply,
          derivativeAction_apply, derivativeAction_apply, mul_assoc]
        abel }
  have hker : A ≤ ρ.ker := by
    intro a ha
    apply MonoidHom.mem_ker.mpr
    apply derivative_hom_ext s
    intro x
    change derivativeAction s a (s.derivative x) = s.derivative x
    rw [derivativeAction_apply, derivative_left_derived s ⟨a, ha⟩ x]
    have h : s.derivative a = (Additive.ofMul (⟨a, ha⟩ : A), 0) := by
      simpa only [mul_one, derivative_one, add_zero] using
        derivative_left_derived s ⟨a, ha⟩ (1 : P)
    rw [h, add_comm, add_sub_cancel_right]
  let ρG : G →* AddMonoid.End M := QuotientGroup.lift A ρ hker
  let f := MonoidAlgebra.lift ℤ (AddMonoid.End M) G ρG
  refine ⟨Module.compHom M f.toRingHom, fun x y ↦ ?_⟩
  change s.derivative (x * y) =
    s.derivative x + (f (MonoidAlgebra.of ℤ G (pr x))) (s.derivative y)
  rw [MonoidAlgebra.lift_of]
  change s.derivative (x * y) = s.derivative x + derivativeAction s x (s.derivative y)
  rw [derivativeAction_apply, add_comm, sub_add_cancel]

/-- Paper: Complete Lemma III.1.3.2.7, p. 248. On A the crossed derivative is the inclusion as the
first summand, with zero free coordinate. -/
theorem TransferSection.derivative_derived (s : TransferSection P) (a : A) :
    s.derivative a.val = (Additive.ofMul a, 0) := by
  apply Prod.ext
  · apply Subtype.ext
    show a.val * (s.rep (pr a.val))⁻¹ = a.val
    rw [abelianization_derived, s.rep_one, inv_one, mul_one]
  · change (s.derivative a.val).2 = 0
    exact (derivative_snd_congr s ((abelianization_derived a).trans (map_one pr).symm)).trans
      (congrArg (fun v : M ↦ v.2) (derivative_one s))

section TransferCosetFormula

private theorem section_mem_of_mem_map (s : TransferSection P) (U : Subgroup P) (h : A ≤ U)
    (g : U.map pr) : s.rep g.val ∈ U := by
  obtain ⟨u, hu, he⟩ := g.property
  have hm : s.rep g.val * u⁻¹ ∈ A := by
    rw [← Group.Abelianization.ker_of P, MonoidHom.mem_ker, map_mul, map_inv, s.projects,
      he, mul_inv_cancel]
  simpa only [inv_mul_cancel_right] using U.mul_mem (h hm) hu

private theorem transfer_derived_first [IsMulCommutative A] (s : TransferSection P)
    (U : Subgroup P) (h : A ≤ U) (z : U) [Fintype (U.map pr)] :
    Additive.ofMul (transferToDerived U h (pr z)) =
      ∑ g : U.map pr, (s.derivative (s.rep g.val * z.val)).1 := by
  classical
  let W := (commutator P).subgroupOf U
  let f : U →* U.map pr := (Group.Abelianization.of.comp U.subtype).codRestrict _ fun u ↦ ⟨u.val, u.property, rfl⟩
  have hker : W = f.ker := by
    ext u
    change u.val ∈ A ↔ f u = 1
    rw [← Group.Abelianization.ker_of P, MonoidHom.mem_ker, ← Subtype.coe_inj]
    rfl
  let r (g : U.map pr) : U := ⟨s.rep g.val, section_mem_of_mem_map s U h g⟩
  have hr (g : U.map pr) : f (r g) = g := Subtype.ext (s.projects g.val)
  let e : U ⧸ W ≃* U.map pr := (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfRightInverse f r hr)
  have he (u : U) : e (QuotientGroup.mk u) = f u := rfl
  let v (q : U ⧸ W) := (r (e q)⁻¹)⁻¹
  have hv (q : U ⧸ W) : (v q : U ⧸ W) = q := by
    apply e.injective
    rw [he]
    dsimp only [v]
    rw [map_inv, hr, inv_inv]
  let T : W.LeftTransversal := ⟨Set.range v, Subgroup.isComplement_range_left hv⟩
  change Additive.ofMul (MonoidHom.transfer
    (Subgroup.subgroupOfEquivOfLe h).toMonoidHom z) = _
  rw [MonoidHom.transfer_def _ T]
  let _ := W.fintypeQuotientOfFiniteIndex
  rw [Subgroup.leftTransversals.diff, ofMul_prod]
  refine Fintype.sum_equiv (e.toEquiv.trans (Equiv.inv _)) _ _ fun q ↦ ?_
  have hs : e (z⁻¹ • q) = (f z)⁻¹ * e q := by
    change e (QuotientGroup.mk z⁻¹ * q) = _
    rw [map_mul, he, map_inv]
  apply Subtype.ext
  simp only [MulEquiv.coe_toMonoidHom,
    Subgroup.coe_inv, Subgroup.IsComplement.leftQuotientEquiv_apply hv,
    T, Subgroup.smul_apply_eq_smul_apply_inv_smul, smul_eq_mul, v, hs, inv_inv, mul_inv_rev,
    Equiv.trans_apply, Equiv.inv_apply]
  show s.rep ((e q)⁻¹ : U.map pr).val * (z.val *
      (s.rep (((e q)⁻¹ * f z : U.map pr)).val)⁻¹) =
    (s.rep ((e q)⁻¹ : U.map pr).val * z.val) *
      (s.rep (pr (s.rep ((e q)⁻¹ : U.map pr).val * z.val)))⁻¹
  rw [map_mul, s.projects, mul_assoc]
  rfl

end TransferCosetFormula

/-- Paper: Complete Lemma III.1.3.2.7, p. 248. In the auxiliary module transfer to A is the sum of
g D(z) over U/A, embedded in the first summand. -/
theorem TransferSection.transfer_eq_sum [IsMulCommutative A] (s : TransferSection P)
    [Module R M] (hD : ∀ x y : P, s.derivative (x * y) =
      s.derivative x + MonoidAlgebra.of ℤ G (pr x) • s.derivative y)
    (U : Subgroup P) (h : A ≤ U) (z : U) :
    letI := Fintype.ofFinite (U.map pr)
    let v := Additive.ofMul (transferToDerived U h (pr z))
    (v = ∑ g : U.map pr, (s.derivative (s.rep g.val * z.val)).1) ∧
      (v, (0 : {g : G // g ≠ 1} →₀ ℤ)) = ∑ g : U.map pr, MonoidAlgebra.of ℤ G g.val • s.derivative z.val := by
  let _ := Fintype.ofFinite (U.map pr)
  dsimp only
  refine ⟨transfer_derived_first s U h z, ?_⟩
  have he (g : U.map pr) :
      MonoidAlgebra.of ℤ G g.val • s.derivative z.val =
        s.derivative (s.rep g.val * z.val) - s.derivative (s.rep g.val) := by
    rw [hD, s.projects, add_comm, add_sub_cancel_right]
  simp_rw [he, Finset.sum_sub_distrib]
  apply Prod.ext
  · simp only [Prod.fst_sub, Prod.fst_sum]
    change _ = (∑ g : U.map pr, (s.derivative (s.rep g.val * z.val)).1) -
      ∑ g : U.map pr, (s.derivative (s.rep g.val)).1
    have hr (g : G) : (s.derivative (s.rep g)).1 = 0 := by
      apply Subtype.ext
      show s.rep g * (s.rep (pr (s.rep g)))⁻¹ = 1
      rw [s.projects, mul_inv_cancel]
    rw [transfer_derived_first s U h z]
    simp only [hr, Finset.sum_const_zero, sub_zero]
  · simp only [Prod.snd_sub, Prod.snd_sum]
    change 0 = (∑ g : U.map pr, (s.derivative (s.rep g.val * z.val)).2) -
      ∑ g : U.map pr, (s.derivative (s.rep g.val)).2
    let u : U.map pr := ⟨pr z.val, z.val, z.property, rfl⟩
    have hs : (∑ g : U.map pr, (s.derivative (s.rep g.val * z.val)).2) =
        ∑ g : U.map pr, (s.derivative (s.rep g.val)).2 := by
      refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun g ↦ derivative_snd_congr s ?_
      rw [map_mul, s.projects, s.projects]
      rfl
    rw [hs, sub_self]

/-- Paper: Complete Definition III.1.3.2.8, p. 248. Skew coefficients with zero diagonal satisfying
all the commutator relations (2.2.10), including the additional generators. -/
structure CommutatorCoefficients {Q : Type*} [CommGroup Q] {V : Type*} [AddCommGroup V]
    [Module (MonoidAlgebra ℤ Q) V] (g : Fin d → Q) (n : Fin d → ℕ) (C : Fin d → V) where
  a : Fin d → Fin d → Fin d → MonoidAlgebra ℤ Q
  skew (i j k) : a i k j = -a i j k
  diagonal (i j) : a i j j = 0
  relation (i) : transferNorm (g i) (n i) • C i =
    ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), a i j k •
      (transferDelta (g j) • C k - transferDelta (g k) • C j)

section DerivativeRelations

open scoped commutatorElement

private theorem generator_pow_order {Q : Type*} [Group Q] (q : CyclicFactors Q d) (i : Fin d) :
    q.generator i ^ q.order i = 1 := by
  rw [CyclicFactors.generator, ← map_pow, ← Pi.mulSingle_pow, ← map_one q.coord.symm]
  congr 1
  have h : (Multiplicative.ofAdd (1 : ZMod (q.order i))) ^ q.order i = 1 := by
    apply Multiplicative.toAdd.injective
    change q.order i • (1 : ZMod (q.order i)) = 0
    rw [nsmul_one, ZMod.natCast_self]
  rw [h, Pi.mulSingle_one]

variable [IsMulCommutative (commutator P)] (s : TransferSection P)
variable [Module (MonoidAlgebra ℤ (Group.Abelianization P))
  (Additive (commutator P) × ({g : Group.Abelianization P // g ≠ 1} →₀ ℤ))]

private theorem derivative_pow
    (hD : ∀ x y : P, s.derivative (x * y) =
      s.derivative x + MonoidAlgebra.of ℤ G (pr x) • s.derivative y) (x : P) (n : ℕ) :
    s.derivative (x ^ n) = transferNorm (pr x) n • s.derivative x := by
  induction n with
  | zero => rw [pow_zero, derivative_one, transferNorm, Finset.sum_range_zero, zero_smul]
  | succ n ih =>
    rw [pow_succ, hD, ih, map_pow, ← add_smul]
    exact congrArg (· • s.derivative x) (Finset.sum_range_succ _ _).symm

private theorem derivative_conj_derived
    (hD : ∀ x y : P, s.derivative (x * y) =
      s.derivative x + MonoidAlgebra.of ℤ G (pr x) • s.derivative y) (p a : P) (ha : a ∈ A) :
    s.derivative (p * a * p⁻¹) = MonoidAlgebra.of ℤ G (pr p) • s.derivative a := by
  have ha' : pr a = 1 := abelianization_derived ⟨a, ha⟩
  have hz : s.derivative p + MonoidAlgebra.of ℤ G (pr p) • s.derivative p⁻¹ = 0 := by
    rw [← hD, mul_inv_cancel, derivative_one]
  rw [hD, hD p a, map_mul, ha', mul_one, add_assoc, add_comm (_ • s.derivative a), ← add_assoc,
    hz, zero_add]

private theorem derivative_commutator
    (hD : ∀ x y : P, s.derivative (x * y) =
      s.derivative x + MonoidAlgebra.of ℤ G (pr x) • s.derivative y) (x y : P) :
    s.derivative ⁅x, y⁆ =
      transferDelta (pr x) • s.derivative y - transferDelta (pr y) • s.derivative x := by
  have hc : ⁅x, y⁆ * (y * x) = x * y := by rw [commutatorElement_def]; group
  have hm : ⁅x, y⁆ ∈ A := (commutator_eq_closure P).symm ▸
    Subgroup.subset_closure (commutator_mem_commutatorSet x y)
  have hd := hD ⁅x, y⁆ (y * x)
  rw [hc, abelianization_derived (⟨_, hm⟩ : A), map_one, one_smul] at hd
  rw [eq_sub_iff_add_eq.mpr hd.symm, hD x y, hD y x]
  simp only [transferDelta, sub_smul, one_smul]
  abel

private theorem derived_mem_span_of_lifts
    (hD : ∀ x y : P, s.derivative (x * y) =
      s.derivative x + MonoidAlgebra.of ℤ G (pr x) • s.derivative y) (x : Fin d → P)
    (hgen : Subgroup.closure (Set.range x) = ⊤) (a : A) :
    s.derivative a.val ∈ Submodule.span R
      (Set.range fun jk : (j : Fin d) × {k : Fin d // j < k} ↦ s.derivative ⁅x jk.1, x jk.2.val⁆) := by
  let L := Submodule.span R
    (Set.range fun jk : (j : Fin d) × {k : Fin d // j < k} ↦ s.derivative ⁅x jk.1, x jk.2.val⁆)
  let N : Subgroup P :=
    { carrier := {u | u ∈ A ∧ s.derivative u ∈ L}
      one_mem' := ⟨Subgroup.one_mem _, derivative_one s ▸ L.zero_mem⟩
      mul_mem' := by
        rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
        refine ⟨Subgroup.mul_mem _ hu hv, ?_⟩
        rw [hD, abelianization_derived (⟨_, hu⟩ : A), map_one, one_smul]
        exact L.add_mem hu' hv'
      inv_mem' := by
        rintro u ⟨hu, hu'⟩
        refine ⟨Subgroup.inv_mem _ hu, ?_⟩
        have he := hD u u⁻¹
        rw [mul_inv_cancel, derivative_one, abelianization_derived (⟨_, hu⟩ : A),
          map_one, one_smul] at he
        exact (eq_neg_of_add_eq_zero_right he.symm) ▸ L.neg_mem hu' }
  let _ : N.Normal := ⟨fun u hu p ↦ by
    obtain ⟨hu, hu'⟩ := hu
    refine ⟨(inferInstance : (commutator P).Normal).conj_mem u hu p, ?_⟩
    rw [derivative_conj_derived s hD p u hu]
    exact L.smul_mem _ hu'⟩
  have hcomm (j k : Fin d) : ⁅x j, x k⁆ ∈ N := by
    have hlt (j k : Fin d) (hjk : j < k) : ⁅x j, x k⁆ ∈ N :=
      ⟨(commutator_eq_closure P).symm ▸ Subgroup.subset_closure
        (commutator_mem_commutatorSet _ _), Submodule.subset_span ⟨⟨j, k, hjk⟩, rfl⟩⟩
    rcases lt_trichotomy j k with h | rfl | h
    · exact hlt j k h
    · rw [commutatorElement_self]
      exact N.one_mem
    · rw [← commutatorElement_inv]
      exact N.inv_mem (hlt k j h)
  let f := QuotientGroup.mk' N
  have ht : Subgroup.closure (f '' Set.range x) = ⊤ := by
    rw [← MonoidHom.map_closure, hgen, Subgroup.map_top,
      MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
  have hC : IsMulCommutative (Subgroup.closure (f '' Set.range x)) := by
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩ _ ⟨_, ⟨k, rfl⟩, rfl⟩ _
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hcomm j k)
  have hN : A ≤ N := by
    apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
    have htop : IsMulCommutative (⊤ : Subgroup (P ⧸ N)) := ht ▸ hC
    constructor
    constructor
    intro u v
    exact congrArg Subtype.val (htop.is_comm.comm ⟨u, trivial⟩ ⟨v, trivial⟩)
  exact (hN a.property).2

private theorem exists_coefficients_of_pow
    (hD : ∀ z y : P, s.derivative (z * y) =
      s.derivative z + MonoidAlgebra.of ℤ G (pr z) • s.derivative y)
    (x : Fin d → P) (n : Fin d → ℕ) (hpow : ∀ i, pr (x i) ^ n i = 1)
    (hgen : Subgroup.closure (Set.range x) = ⊤) :
    Nonempty (CommutatorCoefficients (fun i ↦ pr (x i)) n (s.derivative ∘ x)) := by
  classical
  have hi (i : Fin d) : x i ^ n i ∈ A := by
    rw [← Group.Abelianization.ker_of P, MonoidHom.mem_ker, map_pow, hpow]
  have hc (i : Fin d) := (Submodule.mem_span_range_iff_exists_fun R).mp
    (derived_mem_span_of_lifts s hD x hgen ⟨_, hi i⟩)
  choose c hc using hc
  let b (i j k : Fin d) := if h : j < k then c i ⟨j, k, h⟩
    else if h' : k < j then -c i ⟨k, j, h'⟩ else 0
  refine ⟨⟨b, ?_, ?_, ?_⟩⟩
  · intro i j k
    rcases lt_trichotomy j k with h | rfl | h
    · simp only [b, dite_eq_left h, dite_eq_right h.not_gt]
    · simp only [b, dite_eq_right (lt_irrefl j), neg_zero]
    · simp only [b, dite_eq_left h, dite_eq_right h.not_gt, neg_neg]
  · intro i j
    simp only [b, dite_eq_right (lt_irrefl j)]
  · intro i
    have he := (hc i).symm
    rw [derivative_pow s hD] at he
    simp only [Function.comp_apply]
    rw [he, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    apply Finset.sum_congr rfl
    intro k _
    rw [derivative_commutator s hD]
    simp only [b, dite_eq_left k.property]

end DerivativeRelations

/-- Paper: Complete Lemma III.1.3.2.9, p. 248. When the lifted generators (including those projecting
to trivial cyclic factors) generate P, the required coefficients exist. -/
theorem exists_commutatorCoefficients [IsMulCommutative A] (q : CyclicFactors G d)
    (x : Fin d → P) (hx : ∀ i, pr (x i) = q.generator i)
    (hgen : Subgroup.closure (Set.range x) = ⊤) (s : TransferSection P)
    [Module R M] (hD : ∀ z y : P, s.derivative (z * y) =
      s.derivative z + MonoidAlgebra.of ℤ G (pr z) • s.derivative y) :
    Nonempty (CommutatorCoefficients q.generator q.order (s.derivative ∘ x)) := by
  simpa only [hx] using
    exists_coefficients_of_pow s hD x q.order (fun i ↦ by rw [hx, generator_pow_order]) hgen

/-- Paper: Complete Definition III.1.3.2.8, p. 248. Every other lift belongs to Pᵢ. -/
theorem CyclicFactors.other_mem (q : CyclicFactors G d) (x : Fin d → P)
    (hx : ∀ i, pr (x i) = q.generator i) {i j : Fin d} (h : j ≠ i) :
    x j ∈ q.transferSubgroup i := by
  change q.coord (pr (x j)) i = 1
  rw [hx, CyclicFactors.generator, MulEquiv.apply_symm_apply, Pi.mulSingle_eq_of_ne h.symm]

/-- Paper: Complete Definition III.1.3.2.8, p. 248. The element dᵢ of (III.1.3.2.11). The integral group ring
acts on Pᵢᵃᵇ by linear combinations of conjugations through lifts of group elements. -/
@[expose] def transferClass (q : CyclicFactors G d) (x : Fin d → P)
    (hx : ∀ i, pr (x i) = q.generator i) (s : TransferSection P)
    (a : Fin d → Fin d → Fin d → R) (i : Fin d) : Ab (q.transferSubgroup i) := by
  classical
  letI := Fintype.ofFinite G
  exact ∏ j, if h : j ≠ i then ∏ g : G,
    pr ((MulAut.conjNormal (H := q.transferSubgroup i) (s.rep g))
      ⟨x j, q.other_mem x hx h⟩) ^ ((a i i j).coeff g) else 1

section CyclicTransfer

private theorem coord_generator_self_pow (q : CyclicFactors G d) (i : Fin d) (l : ℕ) :
    (q.coord (q.generator i ^ l) i).toAdd = (l : ZMod (q.order i)) := by
  rw [map_pow, CyclicFactors.generator, MulEquiv.apply_symm_apply, ← Pi.mulSingle_pow,
    Pi.mulSingle_eq_same, toAdd_pow]
  exact nsmul_one _

private theorem val_neg_one_succ (n : ℕ) [NeZero n] : (-1 : ZMod n).val + 1 = n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => rw [ZMod.val_neg_one]

private theorem transfer_generator_power (q : CyclicFactors G d) (i : Fin d) (x : P)
    (hx : pr x = q.generator i) :
    ∃ h : x ^ q.order i ∈ q.transferSubgroup i,
      transferAlong (q.transferSubgroup i).subtype (q.transferSubgroup i).subtype_injective
        (pr x) = pr (⟨x ^ q.order i, h⟩ : q.transferSubgroup i) := by
  classical
  let n := q.order i
  let : NeZero n := ⟨(q.positive i).ne'⟩
  let U := q.transferSubgroup i
  let f : P →* Multiplicative (ZMod n) :=
    ((Pi.evalMonoidHom _ i).comp q.coord.toMonoidHom).comp pr
  let r (z : ZMod n) := x ^ z.val
  have hpow (k : ℕ) : (f (x ^ k)).toAdd = (k : ZMod n) := by
    change (q.coord (pr (x ^ k)) i).toAdd = _
    rw [map_pow, hx, coord_generator_self_pow]
  have hr (z : ZMod n) : (f (r z)).toAdd = z := (hpow _).trans (ZMod.natCast_zmod_val z)
  have hm (u v : P) : u * v⁻¹ ∈ U ↔ (f u).toAdd = (f v).toAdd := by
    change f (u * v⁻¹) = 1 ↔ _
    rw [map_mul, map_inv, mul_inv_eq_one]
    rfl
  have hrep (u : P) (t : Set.range r) (ht : u * t.val⁻¹ ∈ U) :
      t.val = r (f u).toAdd := by
    obtain ⟨z, hz⟩ := t.property
    rw [← hz] at ht ⊢
    rw [(hm _ _).mp ht, hr]
  let T : U.RightTransversal :=
    ⟨Set.range r, Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mpr
      fun u ↦ ⟨⟨_, (f u).toAdd, rfl⟩, (hm _ _).mpr (hr _).symm,
        fun t ht ↦ Subtype.ext (hrep u t ht)⟩⟩
  let e : ZMod n ≃ T.val := Equiv.ofBijective (fun z ↦ ⟨_, z, rfl⟩)
    ⟨fun a b h ↦ (hr a).symm.trans ((congrArg (fun t : T.val ↦ (f t.val).toAdd) h).trans (hr b)),
      fun t ↦ ⟨t.property.choose, Subtype.ext t.property.choose_spec⟩⟩
  have hnext (z : ZMod n) :
      (T.property.toRightFun ((e z).val * x) : P) = r (z + 1) := by
    rw [hrep _ _ (T.property.mul_inv_toRightFun_mem _)]
    congr 1
    change (f (x ^ z.val * x)).toAdd = z + 1
    rw [← pow_succ, hpow, Nat.cast_succ, ZMod.natCast_zmod_val]
  have hxn : x ^ n ∈ U := by
    change f _ = 1
    apply Multiplicative.toAdd.injective
    rw [hpow, ZMod.natCast_self]
    rfl
  refine ⟨hxn, ?_⟩
  rw [transfer_rightCosets]
  let := Fintype.ofFinite T.val
  rw [← e.prod_comp]
  rw [Finset.prod_eq_single (-1 : ZMod n)]
  · congr 1
    apply Subtype.ext
    dsimp only [Subtype.coe_mk]
    rw [hnext, neg_add_cancel, show r 0 = 1 by simp [r], inv_one, mul_one]
    change x ^ (-1 : ZMod n).val * x = _
    rw [← pow_succ]
    change x ^ ((-1 : ZMod n).val + 1) = x ^ n
    rw [val_neg_one_succ]
  · intro z _ hz
    rw [← map_one (pr : U →* Ab U)]
    apply congrArg (pr : U →* Ab U)
    apply Subtype.ext
    dsimp only [Subtype.coe_mk, OneMemClass.coe_one]
    rw [hnext]
    change x ^ z.val * x * (x ^ (z + 1).val)⁻¹ = 1
    have hlt := ZMod.val_lt z
    have hlt' : z.val + 1 < n := by
      by_contra! h
      have he : z.val + 1 = n := by omega
      apply hz
      apply eq_neg_of_add_eq_zero_left
      rw [← ZMod.natCast_zmod_val z, ← Nat.cast_succ, show z.val.succ = n from he, ZMod.natCast_self]
    have hv : (z + 1).val = z.val + 1 := by
      nth_rw 1 [← ZMod.natCast_zmod_val z]
      rw [← Nat.cast_succ, ZMod.val_cast_of_lt hlt']
    rw [← pow_succ, hv, mul_inv_cancel]
  · simp

end CyclicTransfer

section CommutatorProjection

open scoped commutatorElement

private theorem comm_mem_derived (p z : P) : ⁅p, z⁆ ∈ A :=
  (commutator_eq_closure P).symm ▸ Subgroup.subset_closure (commutator_mem_commutatorSet p z)

private def conjugationDifference (U : Subgroup P) [U.Normal] (p : P) : Ab U →* Ab U :=
  (Group.Abelianization.map (MulAut.conjNormal (H := U) p).toMonoidHom) / MonoidHom.id _

private theorem conjugationDifference_apply (U : Subgroup P) [U.Normal] (p : P) (z : U) :
    conjugationDifference U p (pr z) =
      pr (MulAut.conjNormal (H := U) p z * z⁻¹) := by
  change Group.Abelianization.map _ (pr z) / pr z = _
  rw [Group.Abelianization.map_of, map_mul, map_inv, div_eq_mul_inv]
  rfl

private theorem conjugated_comm_class (U : Subgroup P) [U.Normal] (hU : A ≤ U)
    (p r : P) (z : U) :
    pr (MulAut.conjNormal (H := U) r (⟨⁅p, (z : P)⁆, hU (comm_mem_derived _ _)⟩ : U)) =
      conjugationDifference U p (pr (MulAut.conjNormal (H := U) r z)) := by
  let e : U := ⟨⁅r,p⁆, hU (comm_mem_derived _ _)⟩
  let w : U := MulAut.conjNormal r z
  have he : MulAut.conjNormal (H := U) r ⟨⁅p, (z : P)⁆, hU (comm_mem_derived _ _)⟩ =
      e * MulAut.conjNormal p w * e⁻¹ * w⁻¹ := by
    apply Subtype.ext
    simp only [e, w, MulAut.conjNormal_apply, commutatorElement_def, Subgroup.coe_mul,
      Subgroup.coe_inv]
    group
  rw [he, conjugationDifference_apply]
  simp only [map_mul, map_inv, w]
  rw [mul_right_comm (pr e) _ (pr e)⁻¹, mul_inv_cancel, one_mul]

private theorem internal_comm_class (U : Subgroup P) [U.Normal] (r : P) (y z : U) :
    pr (MulAut.conjNormal (H := U) r ⁅y,z⁆) = 1 := by
  rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

end CommutatorProjection

section ProjectedRelations

open scoped commutatorElement

private theorem group_ring_smul_by_coeff [IsMulCommutative A] [Module R M] [Fintype G]
    (a : R) (m : M) : (∑ g : G, a.coeff g • (MonoidAlgebra.of ℤ G g • m)) = a • m := by
  have he : (∑ g : G, MonoidAlgebra.single g (a.coeff g)) = a := by
    rw [← Finsupp.sum_fintype _ _ (fun g ↦ MonoidAlgebra.single_zero g), MonoidAlgebra.sum_coeff_single]
  calc
    _ = (∑ g : G, MonoidAlgebra.single g (a.coeff g)) • m := by
      rw [Finset.sum_smul]
      simp only [← MonoidAlgebra.smul_of, smul_assoc]
    _ = _ := congrArg (· • m) he

private def derivedProjection [IsMulCommutative A] (U : Subgroup P) (h : A ≤ U) :
    M →+ Additive (Ab U) :=
  (MonoidHom.toAdditive (Group.Abelianization.of.comp (Subgroup.inclusion h))).comp (AddMonoidHom.fst _ _)

private theorem derivedProjection_apply [IsMulCommutative A] (U : Subgroup P) (h : A ≤ U)
    (a : A) : derivedProjection U h (Additive.ofMul a, 0) =
      Additive.ofMul (pr (⟨a.val, h a.property⟩ : U)) := rfl

private theorem project_coeff_comm [IsMulCommutative A] (U : Subgroup P) [U.Normal]
    (hU : A ≤ U) (s : TransferSection P) [Module R M] [Fintype G]
    (hD : ∀ z y : P, s.derivative (z * y) = s.derivative z +
      MonoidAlgebra.of ℤ G (pr z) • s.derivative y) (a : R) (p z : P) :
    derivedProjection U hU (a • s.derivative ⁅p,z⁆) =
      ∑ g : G, a.coeff g • Additive.ofMul (pr (MulAut.conjNormal (H := U) (s.rep g)
        ⟨⁅p,z⁆, hU (comm_mem_derived _ _)⟩)) := by
  rw [← group_ring_smul_by_coeff, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_zsmul, ← s.projects g, ← derivative_conj_derived s hD _ _ (comm_mem_derived _ _)]
  let c := MulAut.conjNormal (H := A) (s.rep g) ⟨⁅p,z⁆, comm_mem_derived _ _⟩
  rw [show s.rep g * ⁅p,z⁆ * (s.rep g)⁻¹ = (c : P) from rfl, s.derivative_derived]
  rw [s.projects, derivedProjection_apply]
  rfl

private theorem sum_incident_edges {W : Type*} [AddCommGroup W] (i : Fin d)
    (f : Fin d → W) (h : f i = 0) :
    (∑ j, ∑ k ∈ Finset.univ.filter (j < ·),
      ((if j = i then f k else 0) + (if k = i then f j else 0))) = ∑ j, f j := by
  simp only [Finset.sum_add_distrib]
  have hl : (∑ j, ∑ k ∈ Finset.univ.filter (j < ·), if j = i then f k else 0) =
      ∑ k, if i < k then f k else 0 := by
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, Finset.sum_filter]
    · intro j _ hj
      simp only [ite_eq_right hj, Finset.sum_const_zero]
    · simp
  rw [hl]
  simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hj | rfl | hj
  · simp only [ite_eq_left hj, ite_eq_right hj.not_gt, add_zero]
  · simp only [lt_irrefl, ite_false, zero_add, h]
  · simp only [ite_eq_left hj, ite_eq_right hj.not_gt, zero_add]

end ProjectedRelations

open scoped commutatorElement in
/-- Paper: Complete Lemma III.1.3.2.9, p. 248. Every solution gives the first transfer identity. -/
theorem transferClass_difference [IsMulCommutative A] (q : CyclicFactors G d)
    (x : Fin d → P) (hx : ∀ i, pr (x i) = q.generator i)
    (s : TransferSection P) [Module R M] (hD : ∀ z y : P, s.derivative (z * y) =
      s.derivative z + MonoidAlgebra.of ℤ G (pr z) • s.derivative y)
    (b : CommutatorCoefficients q.generator q.order (s.derivative ∘ x)) (i : Fin d) :
    let t := transferClass q x hx s b.a i
    Group.Abelianization.map (MulAut.conjNormal (H := q.transferSubgroup i) (x i)).toMonoidHom t /
      t = transferAlong (q.transferSubgroup i).subtype (q.transferSubgroup i).subtype_injective
        (pr (x i)) := by
  classical
  let _ := Fintype.ofFinite G
  let U := q.transferSubgroup i
  let D := conjugationDifference U (x i)
  let ψ := derivedProjection U (q.commutator_le i)
  let v (j : Fin d) (g : G) : Additive (Ab U) :=
    if h : j ≠ i then Additive.ofMul (D (pr (MulAut.conjNormal (H := U) (s.rep g)
      ⟨x j, q.other_mem x hx h⟩))) else 0
  let row (j : Fin d) := ∑ g : G, (b.a i i j).coeff g • v j g
  have hrow : Additive.ofMul (D (transferClass q x hx s b.a i)) = ∑ j, row j := by
    rw [transferClass, map_prod, ofMul_prod]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j ≠ i
    · simp only [row, v, dite_eq_left h, map_prod, ofMul_prod, map_zpow, ofMul_zpow]
    · simp only [row, v, dite_eq_right h, map_one, ofMul_one, smul_zero, Finset.sum_const_zero]
  -- Only edges incident to i survive projection to the abelianization of U.
  have hedge (j k : Fin d) (hjk : j < k) :
      ψ (b.a i j k • s.derivative ⁅x j,x k⁆) =
        (if j = i then row k else 0) + (if k = i then row j else 0) := by
    dsimp only [ψ]
    rw [project_coeff_comm U _ s hD]
    by_cases hj : j = i
    · subst j
      have hk := hjk.ne'
      simp only [ite_true, ite_eq_right hk, add_zero, row, v, dite_eq_left hk]
      exact Finset.sum_congr rfl fun g _ ↦ congrArg ((b.a i i k).coeff g • ·)
        (congrArg Additive.ofMul (conjugated_comm_class U (q.commutator_le i)
          (x i) (s.rep g) ⟨x k, q.other_mem x hx hk⟩))
    · by_cases hk : k = i
      · subst k
        simp only [ite_eq_right hj, ite_true, zero_add, row, v, dite_eq_left hj, b.skew i i j,
          MonoidAlgebra.coeff_neg, Finsupp.neg_apply]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        let z : U := ⟨x j, q.other_mem x hx hj⟩
        let u : U := ⟨⁅x i,x j⁆, q.commutator_le i (comm_mem_derived _ _)⟩
        have hinv : (⟨⁅x j,x i⁆, q.commutator_le i (comm_mem_derived _ _)⟩ : U) = u⁻¹ :=
          Subtype.ext (commutatorElement_inv _ _).symm
        rw [hinv, map_inv, map_inv, ofMul_inv, neg_smul, smul_neg, neg_neg]
        exact congrArg ((b.a i i j).coeff g • ·) (congrArg Additive.ofMul
          (conjugated_comm_class U (q.commutator_le i) (x i) (s.rep g) z))
      · simp only [ite_eq_right hj, ite_eq_right hk, add_zero]
        apply Finset.sum_eq_zero
        intro g _
        have h := internal_comm_class U (s.rep g)
          ⟨x j, q.other_mem x hx hj⟩ ⟨x k, q.other_mem x hx hk⟩
        change pr (MulAut.conjNormal (H := U) (s.rep g)
          ⟨⁅x j,x k⁆, q.commutator_le i (comm_mem_derived _ _)⟩) = 1 at h
        rw [h, ofMul_one, smul_zero]
  have hrel := congrArg ψ (b.relation i)
  have hpow : x i ^ q.order i ∈ A := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_pow, hx, generator_pow_order]
  -- Project (2.2.10) and gather the two possible orientations at i.
  have he : ψ (s.derivative (x i ^ q.order i)) = ∑ j, row j := by
    rw [derivative_pow s hD, hx]
    refine hrel.trans ?_
    simp only [map_sum, Function.comp_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_)
      (sum_incident_edges i row (by simp [row, v]))
    rw [← hx j, ← hx k, ← derivative_commutator s hD]
    exact hedge j k (Finset.mem_filter.mp hk).2
  obtain ⟨hp, ht⟩ := transfer_generator_power q i (x i) (hx i)
  change D _ = _
  rw [ht]
  apply Additive.ofMul.injective
  rw [hrow, ← he, s.derivative_derived (⟨_, hpow⟩ : A)]
  exact derivedProjection_apply U _ _

section TransferClassSums

open scoped Pointwise

private theorem transferSubgroup_image_mem (q : CyclicFactors G d) (i : Fin d) (g : G) :
    g ∈ (q.transferSubgroup i).map pr ↔ q.coord g i = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hg
    obtain ⟨x, rfl⟩ := Group.Abelianization.surjective_of P g
    exact ⟨x, hg, rfl⟩

private theorem transferNorm_complement (q : CyclicFactors G d) (i : Fin d)
    [Fintype G] [Fintype ((q.transferSubgroup i).map pr)] :
    ∏ k ∈ Finset.univ.erase i, transferNorm (q.generator k) (q.order k) =
      ∑ g : (q.transferSubgroup i).map pr, MonoidAlgebra.of ℤ G g.val := by
  classical
  let V := (q.transferSubgroup i).map pr
  let N : R := ∏ k ∈ Finset.univ.erase i, transferNorm (q.generator k) (q.order k)
  have hN (g : G) (hg : g ∉ V) : N.coeff g = 0 := by
    have hs : ∀ g ∈ N.coeff.support, g ∈ V := by
      apply Finset.prod_induction _
        (fun f : R ↦ ∀ g ∈ f.coeff.support, g ∈ V)
      · intro a b ha hb g hg
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp
          (MonoidAlgebra.support_coeff_mul_subset a b hg)
        exact V.mul_mem (ha x hx) (hb y hy)
      · intro g hg
        change g ∈ (Finsupp.single (1 : G) (1 : ℤ)).support at hg
        rw [Finsupp.support_single_ne_zero _ one_ne_zero,
          Finset.mem_singleton] at hg
        exact hg ▸ V.one_mem
      · intro k hk g hg
        have hgen : q.generator k ∈ V := by
          apply (transferSubgroup_image_mem q i _).mpr
          rw [CyclicFactors.generator, MulEquiv.apply_symm_apply,
            Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hk).symm]
        have ht := Finsupp.mem_support_iff.mp hg
        simp only [transferNorm, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single] at ht
        obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
        have he : q.generator k ^ l = g := by
          by_contra h
          exact hl (Finsupp.single_eq_of_ne (Ne.symm h))
        exact he ▸ V.pow_mem hgen l
    exact Finsupp.notMem_support_iff.mp (fun h ↦ hg (hs g h))
  have hfull : N * transferNorm (q.generator i) (q.order i) =
      ∑ g : G, MonoidAlgebra.of ℤ G g := by
    rw [show N * transferNorm (q.generator i) (q.order i) = ∏ k, transferNorm (q.generator k) (q.order k)
        from Finset.prod_erase_mul _ _ (Finset.mem_univ i), product_transferNorm]
  change N = ∑ g : V, MonoidAlgebra.of ℤ G g.val
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single]
  by_cases hg : g ∈ V
  · rw [Finset.sum_eq_single (⟨g, hg⟩ : V)]
    · rw [Finsupp.single_eq_same]
      have he := congrArg (fun a : R ↦ a.coeff g) hfull
      simp only [transferNorm, Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, MonoidAlgebra.coeff_mul_single_apply,
        mul_one] at he
      rw [Finset.sum_eq_single 0] at he
      · simpa only [pow_zero, inv_one, mul_one] using he
      · intro l hl hl₀
        apply hN
        intro hgl
        have h₁ := (transferSubgroup_image_mem q i _).mp hgl
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply,
          (transferSubgroup_image_mem q i _).mp hg, one_mul, inv_eq_one] at h₁
        have hcast : (l : ZMod (q.order i)) = 0 := (coord_generator_self_pow q i l).symm.trans
          (congrArg Multiplicative.toAdd h₁)
        have hdvd : q.order i ∣ l := (ZMod.natCast_eq_zero_iff l _).mp hcast
        exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hl₀) (Finset.mem_range.mp hl)) hdvd
      · intro he₀
        exact (he₀ (Finset.mem_range.mpr (q.positive i))).elim
    · intro k _ hk
      exact Finsupp.single_eq_of_ne (fun e ↦ hk (Subtype.ext e.symm))
    · exact fun he₀ ↦ (he₀ (Finset.mem_univ _)).elim
  · rw [hN g hg, Finset.sum_eq_zero]
    exact fun k _ ↦ Finsupp.single_eq_of_ne (fun he ↦ hg (he ▸ k.property))

private theorem subgroup_norm_mul_of (V : Subgroup G) [Fintype V] (v : V) :
    (∑ g : V, MonoidAlgebra.of ℤ G g.val) * MonoidAlgebra.of ℤ G v.val =
      ∑ g : V, MonoidAlgebra.of ℤ G g.val := by
  rw [Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulRight v) _ _ fun g ↦ (map_mul (MonoidAlgebra.of ℤ G) _ _).symm

private theorem norm_smul_conj [IsMulCommutative A] (s : TransferSection P)
    [Module R M] (hD : ∀ z y : P, s.derivative (z * y) =
      s.derivative z + MonoidAlgebra.of ℤ G (pr z) • s.derivative y)
    (V : Subgroup G) [Fintype V] (p z : P) (hz : pr z ∈ V) :
    (∑ g : V, MonoidAlgebra.of ℤ G g.val) • s.derivative (p * z * p⁻¹) =
      MonoidAlgebra.of ℤ G (pr p) •
        ((∑ g : V, MonoidAlgebra.of ℤ G g.val) • s.derivative z) := by
  let N : R := ∑ g : V, MonoidAlgebra.of ℤ G g.val
  let φ := (MonoidAlgebra.of ℤ G).comp (pr : P →* G)
  change N • s.derivative (p * z * p⁻¹) = φ p • (N • s.derivative z)
  have hN : N * φ z = N := subgroup_norm_mul_of V ⟨pr z, hz⟩
  have h₁ : s.derivative p + φ p • s.derivative p⁻¹ = 0 := by
    have h := hD p p⁻¹
    rw [mul_inv_cancel] at h
    exact h.symm.trans (derivative_one s)
  have he : s.derivative (p * z * p⁻¹) = s.derivative p +
      φ p • s.derivative z + φ z • (φ p • s.derivative p⁻¹) := by
    rw [hD (p * z) p⁻¹, hD p z]
    change s.derivative p + φ p • s.derivative z + φ (p * z) • s.derivative p⁻¹ = _
    rw [map_mul, mul_comm (φ p), mul_smul]
  rw [he, smul_add, smul_add, ← mul_smul N (φ z), hN, smul_comm N (φ p),
    add_right_comm, ← smul_add, h₁, smul_zero, zero_add]

end TransferClassSums

/-- Paper: Complete Lemma III.1.3.2.9, p. 248. Summing the transfers of these dᵢ gives (III.1.3.2.12)
in the auxiliary module, including the indices of order one. -/
theorem transferClass_sum [IsMulCommutative A] (q : CyclicFactors G d)
    (x : Fin d → P) (hx : ∀ i, pr (x i) = q.generator i)
    (s : TransferSection P) [Module R M] (hD : ∀ z y : P, s.derivative (z * y) =
      s.derivative z + MonoidAlgebra.of ℤ G (pr z) • s.derivative y)
    (b : CommutatorCoefficients q.generator q.order (s.derivative ∘ x)) :
    (Additive.ofMul (∏ i, transferToDerived _ (q.commutator_le i) (transferClass q x hx s b.a i)),
      (0 : {g : G // g ≠ 1} →₀ ℤ)) =
      ∑ i, (∏ k ∈ Finset.univ.erase i, transferNorm (q.generator k) (q.order k)) •
        ∑ j ∈ Finset.univ.erase i, b.a i i j • s.derivative (x j) := by
  classical
  let _ := Fintype.ofFinite G
  let U := q.transferSubgroup
  let tr (i : Fin d) := transferToDerived (U i) (q.commutator_le i)
  have hrow (i : Fin d) :
      (Additive.ofMul (tr i (transferClass q x hx s b.a i)), (0 : {g : G // g ≠ 1} →₀ ℤ)) =
        (∏ k ∈ Finset.univ.erase i, transferNorm (q.generator k) (q.order k)) •
        ∑ j ∈ Finset.univ.erase i, b.a i i j • s.derivative (x j) := by
    let V := (U i).map pr
    let _ := Fintype.ofFinite V
    let N : R := ∑ g : V, MonoidAlgebra.of ℤ G g.val
    have hN : (∏ k ∈ Finset.univ.erase i, transferNorm (q.generator k) (q.order k)) = N :=
      transferNorm_complement q i
    let ψ : Additive (Group.Abelianization (U i)) →+ M :=
      (AddMonoidHom.inl _ _).comp (MonoidHom.toAdditive (tr i))
    change ψ (Additive.ofMul (transferClass q x hx s b.a i)) = _
    rw [transferClass, ofMul_prod, map_sum, hN, Finset.smul_sum]
    refine (Finset.sum_subset (Finset.erase_subset i Finset.univ) (fun j _ hj ↦ ?_)).symm.trans ?_
    · have he : j = i := by simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using hj
      subst j
      rw [dite_eq_right (not_not_intro rfl)]
      exact map_zero ψ
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji := Finset.ne_of_mem_erase hj
      rw [dite_eq_left hji, ofMul_prod, map_sum]
      rw [← group_ring_smul_by_coeff (b.a i i j) (s.derivative (x j))]
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [ofMul_zpow, map_zsmul, smul_comm N, smul_comm N]
      let u : U i := ⟨x j, q.other_mem x hx hji⟩
      let v : U i := MulAut.conjNormal (s.rep g) u
      have hV : pr (u : P) ∈ V := ⟨u.val, u.property, rfl⟩
      have htr : ψ (Additive.ofMul (pr v)) = MonoidAlgebra.of ℤ G g • (N • s.derivative (x j)) := by
        have h :=
          (s.transfer_eq_sum hD (U i) (q.commutator_le i) v).2
        rw [← Finset.sum_smul] at h
        have hh : ψ (Additive.ofMul (pr v)) = N • s.derivative (v : P) := h
        rw [hh]
        change N • s.derivative ((MulAut.conjNormal (s.rep g) u : U i) : P) = _
        rw [MulAut.conjNormal_apply]
        exact (norm_smul_conj s hD V (s.rep g) u.val hV).trans
          (congrArg (fun t ↦ MonoidAlgebra.of ℤ G t • (N • s.derivative (x j))) (s.projects g))
      rw [htr]
  rw [ofMul_prod]
  calc
    _ = ∑ i, (Additive.ofMul (tr i (transferClass q x hx s b.a i)),
        (0 : {g : G // g ≠ 1} →₀ ℤ)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
      · rw [Prod.snd_sum, Finset.sum_const_zero]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ hrow i


section DihedralTransfer

open scoped commutatorElement

local notation "D₈" => DihedralGroup 4

private def dihedralParity : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private def dihedralCoordinates : D₈ →* (Fin 2 → Multiplicative (ZMod 2)) where
  toFun
    | .r k => ![Multiplicative.ofAdd (dihedralParity k), 1]
    | .sr k => ![Multiplicative.ofAdd (dihedralParity k), Multiplicative.ofAdd 1]
  map_one' := by
    funext i
    fin_cases i <;> rfl
  map_mul' := by
    have hd (a b : ZMod 4) :
        dihedralParity (b - a) = dihedralParity a + dihedralParity b := by
      rw [map_sub, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
    intro a b
    funext i
    have hi : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
    rcases hi with rfl | rfl <;> cases a <;> cases b <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.mul_apply,
        map_add, hd, mul_one, one_mul] <;> rfl

private theorem dihedralCoordinates_surjective : Function.Surjective dihedralCoordinates := by
  intro a
  have h (k : ZMod 2) : dihedralParity (k.val : ZMod 4) = k := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have h₁ : (a 1).toAdd = 0 ∨ (a 1).toAdd = 1 :=
    (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) _
  rcases h₁ with h₁ | h₁
  · refine ⟨DihedralGroup.r ((a 0).toAdd.val : ZMod 4), ?_⟩
    ext i
    apply Multiplicative.toAdd.injective
    fin_cases i
    · exact h _
    · exact h₁.symm
  · refine ⟨DihedralGroup.sr ((a 0).toAdd.val : ZMod 4), ?_⟩
    ext i
    apply Multiplicative.toAdd.injective
    fin_cases i
    · exact h _
    · exact h₁.symm

private theorem dihedralCoordinates_ker {z : D₈} (hz : z ∈ dihedralCoordinates.ker) :
    z = 1 ∨ z = DihedralGroup.r 2 := by
  have h := MonoidHom.mem_ker.mp hz
  cases z with
  | r k =>
    have h₀ : dihedralParity k = 0 :=
      congrArg (fun a : Fin 2 → Multiplicative (ZMod 2) ↦ (a 0).toAdd) h
    have hk : k = 0 ∨ k = 2 :=
      (by decide : ∀ k : ZMod 4, dihedralParity k = 0 → k = 0 ∨ k = 2) k h₀
    rcases hk with rfl | rfl
    · exact Or.inl DihedralGroup.r_zero
    · exact Or.inr rfl
  | sr k =>
    have h₁ : (1 : ZMod 2) = 0 :=
      congrArg (fun a : Fin 2 → Multiplicative (ZMod 2) ↦ (a 1).toAdd) h
    exact (one_ne_zero h₁).elim

private theorem dihedral_commutator_element : DihedralGroup.r (2 : ZMod 4) ∈ commutator D₈ := by
  have h : ⁅(DihedralGroup.r (1 : ZMod 4)), (DihedralGroup.sr (0 : ZMod 4))⁆ = DihedralGroup.r 2 := by decide
  rw [← h, commutator_eq_closure]
  exact Subgroup.subset_closure (commutator_mem_commutatorSet _ _)

private theorem dihedral_isAbelianization : Group.IsAbelianization dihedralCoordinates :=
  Group.IsAbelianization.of_ker_le dihedralCoordinates_surjective (by
    intro z hz
    rcases dihedralCoordinates_ker hz with rfl | rfl
    · exact Subgroup.one_mem _
    · exact dihedral_commutator_element)

private theorem dihedral_derived_isMulCommutative : IsMulCommutative (commutator D₈) := by
  constructor
  constructor
  intro a b
  apply Subtype.ext
  have hker : commutator D₈ ≤ dihedralCoordinates.ker := dihedral_isAbelianization.ker_eq.symm.le
  have ha := dihedralCoordinates_ker (hker a.property)
  have hb := dihedralCoordinates_ker (hker b.property)
  change a.val * b.val = b.val * a.val
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp only [ha, hb, one_mul, mul_one]

private theorem dihedral_lifts_generate :
    Subgroup.closure (Set.range (![DihedralGroup.r 1, DihedralGroup.sr 0] : Fin 2 → D₈)) = ⊤ := by
  let L := Subgroup.closure (Set.range (![DihedralGroup.r 1, DihedralGroup.sr 0] : Fin 2 → D₈))
  have hr : DihedralGroup.r 1 ∈ L := Subgroup.subset_closure ⟨0, rfl⟩
  have hs : DihedralGroup.sr 0 ∈ L := Subgroup.subset_closure ⟨1, rfl⟩
  have hh (k : ZMod 4) : DihedralGroup.r k ∈ L := by
    simpa only [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] using L.pow_mem hr k.val
  apply top_unique
  intro g _
  cases g with
  | r k => exact hh k
  | sr k =>
    simpa only [DihedralGroup.sr_mul_r, zero_add] using L.mul_mem hs (hh k)

end DihedralTransfer

/-- Paper: Complete Lemma III.1.3.2.4 and Definition III.1.3.2.6, pp. 247, 248. The dihedral group of order eight
realizes two nontrivial cyclic factors and a nonidentity commutator, with generating
lifts and a normalized section. In particular D has a nonzero free coordinate. -/
theorem dihedralTransferWitness :
    let P₈ := DihedralGroup 4
    ∃ hab : IsMulCommutative (commutator P₈), letI := hab
      ∃ (q : CyclicFactors (Group.Abelianization P₈) 2) (x : Fin 2 → P₈)
        (s : TransferSection P₈) (a : commutator P₈), a ≠ 1 ∧
        (∀ i, q.order i = 2 ∧ pr (x i) = q.generator i) ∧
        Subgroup.closure (Set.range x) = ⊤ ∧ (s.derivative (x 0)).2 ≠ 0 ∧
        let Q := Group.Abelianization P₈
        let V := Additive (commutator P₈) × ({g : Q // g ≠ 1} →₀ ℤ)
        ∃ μ : Module (MonoidAlgebra ℤ Q) V, letI := μ
          (∀ y z, s.derivative (y*z) = s.derivative y +
            MonoidAlgebra.of ℤ Q (pr y) • s.derivative z) ∧
          Nonempty (CommutatorCoefficients q.generator q.order (s.derivative ∘ x)) := by
  let hab := dihedral_derived_isMulCommutative
  let _ := hab
  let q : CyclicFactors (Group.Abelianization (DihedralGroup 4)) 2 :=
    ⟨fun _ ↦ 2, fun _ ↦ by decide, dihedral_isAbelianization.mulEquiv⟩
  let x : Fin 2 → DihedralGroup 4 := ![DihedralGroup.r 1, DihedralGroup.sr 0]
  have hx (i : Fin 2) : pr (x i) = q.generator i := by
    apply q.coord.injective
    rw [CyclicFactors.generator, MulEquiv.apply_symm_apply]
    change dihedralCoordinates (x i) = _
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have hx₀ : pr (x 0) ≠ 1 := by
    intro he
    have h := congrArg (fun y ↦ ((q.coord y) 0).toAdd) he
    exact one_ne_zero (show (1 : ZMod 2) = 0 from h)
  obtain ⟨s⟩ := transferSection_nonempty (DihedralGroup 4)
  have hfree : (s.derivative (x 0)).2 ≠ 0 := by
    intro hz
    have h := congrArg (fun c : {g : Group.Abelianization (DihedralGroup 4) // g ≠ 1} →₀ ℤ ↦
      c ⟨_, hx₀⟩) hz
    simp only [TransferSection.derivative, dite_eq_right hx₀, Finsupp.single_eq_same,
      Finsupp.zero_apply] at h
    exact one_ne_zero h
  let a : commutator (DihedralGroup 4) := ⟨DihedralGroup.r 2, dihedral_commutator_element⟩
  have hne : a ≠ 1 := fun h ↦ (by decide : DihedralGroup.r (2 : ZMod 4) ≠ 1) (congrArg Subtype.val h)
  obtain ⟨μ, hD⟩ := s.exists_module
  let _ := μ
  exact ⟨hab, q, x, s, a, hne, fun i ↦ ⟨rfl, hx i⟩, dihedral_lifts_generate,
    hfree, μ, hD, exists_commutatorCoefficients q x hx dihedral_lifts_generate s hD⟩

end TransferTotals

section Cofactors

variable {d : ℕ}

local notation "Idx" => Fin d
local notation "Vars" => Fin d ⊕ (Fin d × {p : Fin d × Fin d // Prod.fst p < Prod.snd p})
local notation "Pol" => MvPolynomial Vars ℤ

/-- Paper: Complete Definition III.1.3.2.10, p. 249. Independent coefficient variables indexed by j < k,
extended by skew symmetry and a zero diagonal. The other variables are the Xᵢ. -/
@[expose] def cofactorVariable (i j k : Idx) : Pol :=
  if h : j < k then MvPolynomial.X (.inr (i, ⟨(j, k), h⟩))
  else if h' : k < j then -MvPolynomial.X (.inr (i, ⟨(k, j), h'⟩)) else 0

/-- Paper: Complete Definition III.1.3.2.10, p. 249. Row i and column b of B(X_S), including exterior columns. -/
@[expose] def cofactorEntry (S : Finset Idx) (i b : Idx) : Pol :=
  ∑ j ∈ S, cofactorVariable i j b * MvPolynomial.X (.inl j)

open scoped Matrix

section CofactorKernel

private theorem cofactorVariable_skew (i j k : Idx) :
    cofactorVariable i j k = -cofactorVariable i k j := by
  rcases lt_trichotomy j k with h | rfl | h
  · simp only [cofactorVariable, dite_eq_left h, dite_eq_right h.not_gt, neg_neg]
  · simp only [cofactorVariable, dite_eq_right (lt_irrefl j), neg_zero]
  · simp only [cofactorVariable, dite_eq_left h, dite_eq_right h.not_gt]

private theorem cofactor_mulVec (S : Finset Idx) :
    (fun i b : S ↦ cofactorEntry S i b) *ᵥ (fun b : S ↦ MvPolynomial.X (.inl b.val)) = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  let t (b j : S) : Pol :=
    cofactorVariable i j b * MvPolynomial.X (.inl j.val) * MvPolynomial.X (.inl b.val)
  have hrow (b : S) : cofactorEntry S i b * MvPolynomial.X (.inl b.val) =
      ∑ j : S, t b j := by
    simp only [cofactorEntry, Finset.sum_mul, t]
    exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) _
  simp only [hrow]
  have hs (b j : S) : t b j = -t j b := by
    dsimp only [t]
    rw [cofactorVariable_skew (i : Idx) j b, neg_mul, neg_mul, mul_right_comm]
  have hn : (∑ b : S, ∑ j : S, t b j) = -(∑ b : S, ∑ j : S, t b j) := by
    calc
      _ = ∑ j : S, ∑ b : S, t b j := Finset.sum_comm
      _ = _ := by
        simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ hs b j
  have hz : (2 : Pol) * (∑ b : S, ∑ j : S, t b j) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hn
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

private theorem adjugate_kernel_coordinates {I K : Type*} [Fintype I] [DecidableEq I]
    [CommRing K] (B : Matrix I I K) (v : I → K) (h : B *ᵥ v = 0) (i k j : I) :
    v i * B.adjugate k j = v k * B.adjugate i j := by
  let D := B.updateRow j (Pi.single i 1)
  have hd : D *ᵥ v = v i • Pi.single j (1 : K) := by
    rw [Matrix.updateRow_mulVec, h]
    have hdot : Pi.single i 1 ⬝ᵥ v = v i := by
      simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [hdot]
    ext b
    by_cases hb : b = j
    · subst b
      simp only [Function.update_self, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · simp only [Function.update_of_ne hb, Pi.zero_apply, Pi.smul_apply,
        Pi.single_eq_of_ne hb, smul_zero]
  have he := congrArg (D.adjugate *ᵥ ·) hd
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_single] at he
  have hk := congrFun he k
  simp only [MulOpposite.op_one, one_smul, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
    mul_comm D.det] at hk
  have hA : D.adjugate k j = B.adjugate k j := by
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.updateRow_idem]
  rw [hA] at hk
  rw [Matrix.adjugate_apply B i j]
  exact hk.symm

end CofactorKernel

/-- Paper: Complete Lemma III.1.3.2.11, p. 249. The adjugate of the square part gives a unique integral
polynomial column with adj(B) = X Lᵗ. -/
theorem existsUnique_cofactorColumn (S : Finset Idx) (hS : 2 ≤ S.card) :
    ∃! L : S → Pol, ∀ i j : S,
      (Matrix.adjugate (fun a b : S ↦ cofactorEntry S a b)) i j =
        MvPolynomial.X (.inl i.val) * L j := by
  classical
  let B : Matrix S S Pol := fun i j ↦ cofactorEntry S i j
  let X (i : S) : Pol := MvPolynomial.X (.inl i.val)
  have hx (i : S) : X i ≠ 0 := MvPolynomial.X_ne_zero _
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hS
  let i₀ : S := ⟨u, hu⟩
  let i₁ : S := ⟨v, hv⟩
  have hcross (i k j : S) : X i * B.adjugate k j = X k * B.adjugate i j :=
    adjugate_kernel_coordinates B X (cofactor_mulVec S) i k j
  have hdiv (j : S) : X i₀ ∣ B.adjugate i₀ j := by
    have hp : Prime (X i₀) := MvPolynomial.prime_X
    have hm : X i₀ ∣ X i₁ * B.adjugate i₀ j := by
      rw [← hcross]
      exact dvd_mul_right _ _
    exact (hp.dvd_mul.mp hm).resolve_left fun h ↦
      huv (Sum.inl.inj (MvPolynomial.X_dvd_X.mp h))
  choose L hL using hdiv
  have hfac (i j : S) : B.adjugate i j = X i * L j := by
    apply mul_left_cancel₀ (hx i₀)
    rw [hcross, hL, mul_left_comm]
  refine ⟨L, hfac, fun L' h' ↦ ?_⟩
  funext j
  apply mul_left_cancel₀ (hx i₀)
  exact (h' i₀ j).symm.trans (hL j)

/-- Paper: Complete Lemma III.1.3.2.11, p. 249. The column determined by the adjugate identity. -/
def cofactorColumn (S : Finset Idx) (hS : 2 ≤ S.card) : S → Pol :=
  (existsUnique_cofactorColumn S hS).exists.choose

/-- Paper: Complete Lemma III.1.3.2.11, p. 249. The defining identity (III.1.3.2.15) over the polynomial ring. -/
theorem cofactorColumn_adjugate (S : Finset Idx) (hS : 2 ≤ S.card) (i j : S) :
    (Matrix.adjugate (fun a b : S ↦ cofactorEntry S a b)) i j =
      MvPolynomial.X (.inl i.val) * cofactorColumn S hS j :=
  (existsUnique_cofactorColumn S hS).exists.choose_spec i j

/-- Paper: Complete Lemma III.1.3.2.11, p. 249. The polynomial column annihilates every interior column on the left. -/
theorem cofactorColumn_annihilates (S : Finset Idx) (hS : 2 ≤ S.card) (b : S) :
    ∑ i : S, cofactorColumn S hS i * cofactorEntry S i b = 0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let i₀ : S := ⟨i, hi⟩
  let B : Matrix S S Pol := fun i j ↦ cofactorEntry S i j
  let X (i : S) : Pol := MvPolynomial.X (.inl i.val)
  have hx : X i₀ ≠ 0 := MvPolynomial.X_ne_zero _
  have hd : B.det = 0 := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (cofactor_mulVec S) (i := i₀) (mem_nonZeroDivisors_iff_ne_zero.mpr hx)
  have h := congrArg (fun D : Matrix S S Pol ↦ D i₀ b) (Matrix.adjugate_mul B)
  rw [hd, zero_smul, Matrix.zero_apply, Matrix.mul_apply] at h
  apply (mul_eq_zero.mp ?_).resolve_left hx
  rw [Finset.mul_sum]
  have hfac (j : S) : B.adjugate i₀ j = X i₀ * cofactorColumn S hS j :=
    cofactorColumn_adjugate S hS i₀ j
  simpa only [hfac, mul_assoc] using h

/-- Paper: Complete Lemma III.1.3.2.11, p. 249. An exterior coefficient η uses LᵗB for two or more
indices, and A_{i,ij} for a singleton. The empty sum extends the formula at ∅. -/
@[expose] def cofactorEta (S : Finset Idx) (j : Idx) : Pol :=
  if h : 2 ≤ S.card then ∑ i : S, cofactorColumn S h i * cofactorEntry S i j
  else ∑ i ∈ S, cofactorVariable i i j

section CofactorInsertion

private theorem adjugate_fromBlocks_exterior {I K : Type*} [Fintype I] [DecidableEq I]
    [CommRing K] (C : Matrix I I K) (b : I → K) (r : Matrix PUnit.{1} I K)
    (s : Matrix PUnit.{1} PUnit.{1} K) (i : I) :
    (Matrix.fromBlocks C (Matrix.of fun k _ ↦ b k) r s).adjugate (Sum.inl i) (Sum.inr PUnit.unit) =
      -(C.adjugate *ᵥ b) i := by
  let j : I ⊕ PUnit.{1} := Sum.inr PUnit.unit
  let A := Matrix.fromBlocks C (Matrix.of fun k _ ↦ b k) r s
  let D := A.updateRow j (Pi.single (Sum.inl i) 1)
  let π := Equiv.swap (Sum.inl i) j
  have hij : Sum.inl i ≠ j := Sum.inl_ne_inr
  have hrow (a : I) : D (Sum.inl a) = A (Sum.inl a) :=
    Matrix.updateRow_ne Sum.inl_ne_inr
  have hrowj : D j = Pi.single (Sum.inl i) (1 : K) := Matrix.updateRow_self
  have hblock : D.submatrix id π =
      Matrix.fromBlocks (C.updateCol i b) (Matrix.of fun k _ ↦ C k i) 0 1 := by
    ext a c
    rcases a with a | ⟨⟩ <;> rcases c with c | ⟨⟩
    · by_cases h : c = i
      · subst c
        rw [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, Matrix.updateCol_self]
        change D (Sum.inl a) (Equiv.swap (Sum.inl i) j (Sum.inl i)) = b a
        rw [Equiv.swap_apply_left, hrow]
        rfl
      · rw [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁,
          Matrix.updateCol_ne h]
        change D (Sum.inl a) (Equiv.swap (Sum.inl i) j (Sum.inl c)) = C a c
        rw [Equiv.swap_apply_of_ne_of_ne (fun he ↦ h (Sum.inl.inj he)) Sum.inl_ne_inr,
          hrow]
        rfl
    · change D (Sum.inl a) (Equiv.swap (Sum.inl i) j j) = C a i
      rw [Equiv.swap_apply_right, hrow]
      rfl
    · change D j (Equiv.swap (Sum.inl i) j (Sum.inl c)) = 0
      rw [hrowj, Pi.single_eq_of_ne]
      intro hc
      exact Sum.inl_ne_inr ((Equiv.swap (Sum.inl i) j).injective
        (hc.trans (Equiv.swap_apply_right (Sum.inl i) j).symm))
    · change D j (Equiv.swap (Sum.inl i) j j) = (1 : Matrix PUnit.{1} PUnit.{1} K) PUnit.unit PUnit.unit
      rw [Equiv.swap_apply_right, hrowj, Pi.single_eq_same, Matrix.one_apply_eq]
  have hd := Matrix.det_permute' π D
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hd
  change (C.updateCol i b).det = ((Equiv.Perm.sign (Equiv.swap (Sum.inl i) j) : ℤ) : K) * D.det at hd
  rw [Equiv.Perm.sign_swap hij] at hd
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hd
  rw [Matrix.adjugate_apply, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  exact neg_eq_iff_eq_neg.mp hd.symm

private def zeroCofactorVariable (j : Idx) : Pol →+* Pol :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun v : Vars ↦ if v = Sum.inl j then 0 else MvPolynomial.X v)

private theorem zeroCofactorVariable_X (j k : Idx) (hk : k ≠ j) :
    zeroCofactorVariable j (MvPolynomial.X (.inl k)) = MvPolynomial.X (.inl k) := by
  rw [zeroCofactorVariable, MvPolynomial.eval₂Hom_X', ite_eq_right (fun h ↦ hk (Sum.inl.inj h))]

private theorem zeroCofactorVariable_entry (S : Finset Idx) (j : Idx) (hj : j ∉ S)
    (a b : Idx) : zeroCofactorVariable j (cofactorEntry (insert j S) a b) = cofactorEntry S a b := by
  have he (k : Idx) : zeroCofactorVariable j (cofactorVariable a k b) =
      cofactorVariable a k b := by
    by_cases hkb : k < b
    · simp only [cofactorVariable, dite_eq_left hkb, zeroCofactorVariable,
        MvPolynomial.eval₂Hom_X', Sum.inr_ne_inl, ite_false]
    · by_cases hbk : b < k
      · simp only [cofactorVariable, dite_eq_right hkb, dite_eq_left hbk, map_neg,
          zeroCofactorVariable, MvPolynomial.eval₂Hom_X', Sum.inr_ne_inl, ite_false]
      · simp only [cofactorVariable, dite_eq_right hkb, dite_eq_right hbk, map_zero]
  have hz : zeroCofactorVariable j (MvPolynomial.X (.inl j)) = 0 := by
    rw [zeroCofactorVariable, MvPolynomial.eval₂Hom_X', ite_eq_left rfl]
  simp only [cofactorEntry, Finset.sum_insert hj, map_add, map_sum, map_mul, he, hz,
    mul_zero, zero_add]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [zeroCofactorVariable_X j k (fun h ↦ hj (h ▸ hk))]

private theorem cofactorExterior (S : Finset Idx) (hS : S.Nonempty) (i : S) (j : Idx) :
    ((Matrix.adjugate (Matrix.of fun a b : S ↦ cofactorEntry S a b)) *ᵥ
      (fun a : S ↦ cofactorEntry S a j)) i =
      MvPolynomial.X (.inl i.val) * cofactorEta S j := by
  classical
  by_cases h : 2 ≤ S.card
  · rw [cofactorEta, dite_eq_left h, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hfac : (Matrix.of fun a b : S ↦ cofactorEntry S a b).adjugate i b =
        MvPolynomial.X (.inl i.val) * cofactorColumn S h b :=
      cofactorColumn_adjugate S h i b
    rw [hfac, mul_assoc]
  · have hcard : S.card = 1 := by
      have := Finset.card_pos.mpr hS
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have hi : i.val = a := Finset.mem_singleton.mp i.property
    have : Subsingleton ↥({a} : Finset Idx) :=
      ⟨fun u v ↦ Subtype.ext ((Finset.mem_singleton.mp u.property).trans
        (Finset.mem_singleton.mp v.property).symm)⟩
    rw [Matrix.adjugate_subsingleton, Matrix.one_mulVec, cofactorEta, dite_eq_right h]
    simp only [cofactorEntry, Finset.sum_singleton, hi, mul_comm]

end CofactorInsertion

/-- Paper: Complete Lemma III.1.3.2.11, p. 249. Setting just Xⱼ to zero gives the negative exterior
coefficient of S, also for a singleton S. -/
theorem cofactorColumn_insert (S : Finset Idx) (hS : S.Nonempty) (j : Idx) (hj : j ∉ S) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun v : Vars ↦ if v = Sum.inl j then 0 else MvPolynomial.X v))
      (cofactorColumn (insert j S)
        (by simpa only [Finset.card_insert_of_notMem hj] using Nat.succ_le_succ (Finset.card_pos.mpr hS))
        ⟨j, Finset.mem_insert_self _ _⟩) = -cofactorEta S j := by
  classical
  let J := insert j S
  let u : J := ⟨j, Finset.mem_insert_self _ _⟩
  let hJ : 2 ≤ J.card := by
    simpa only [J, Finset.card_insert_of_notMem hj] using
      Nat.succ_le_succ (Finset.card_pos.mpr hS)
  let e : S ⊕ PUnit.{1} ≃ J :=
    (Equiv.optionEquivSumPUnit _).symm.trans (Finset.subtypeInsertEquivOption hj).symm
  have he (v : S) : (e (Sum.inl v)).val = v.val := rfl
  have heu : e (Sum.inr PUnit.unit) = u := rfl
  let f := zeroCofactorVariable j
  let B : Matrix J J Pol := Matrix.of fun a b ↦ cofactorEntry J a b
  let C : Matrix S S Pol := Matrix.of fun a b ↦ cofactorEntry S a b
  let y (a : S) := cofactorEntry S a j
  have hB : (f.mapMatrix B).submatrix e e =
      Matrix.fromBlocks C (Matrix.of fun a _ ↦ y a)
        (Matrix.of fun _ b ↦ cofactorEntry S j b)
        (Matrix.of fun _ _ ↦ cofactorEntry S j j) := by
    apply Matrix.ext
    have he' (p : PUnit) : (e (Sum.inr p)).val = j := by cases p; exact congrArg Subtype.val heu
    intro a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        B, Matrix.of_apply, J, f, zeroCofactorVariable_entry S j hj, he, he', C, y,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  let i : S := ⟨hS.choose, hS.choose_spec⟩
  have hi : i.val ≠ j := fun h ↦ hj (h ▸ i.property)
  have hfac := congrArg f (cofactorColumn_adjugate J hJ (e (Sum.inl i)) u)
  have hmap : f (B.adjugate (e (Sum.inl i)) u) =
      ((f.mapMatrix B).submatrix e e).adjugate (Sum.inl i) (Sum.inr PUnit.unit) := by
    rw [Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply, heu,
      ← RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply]
  change f (B.adjugate (e (Sum.inl i)) u) = _ at hfac
  have hx : f (MvPolynomial.X (.inl i.val)) = MvPolynomial.X (.inl i.val) :=
    zeroCofactorVariable_X j i.val hi
  have hy : (C.adjugate *ᵥ y) i = MvPolynomial.X (.inl i.val) * cofactorEta S j :=
    cofactorExterior S hS i j
  rw [hmap, hB, adjugate_fromBlocks_exterior, hy, map_mul, he, hx, ← mul_neg] at hfac
  exact (mul_left_cancel₀ (MvPolynomial.X_ne_zero (Sum.inl i.val : Vars)) hfac).symm

variable {Q V : Type*} [CommGroup Q] [AddCommGroup V] [Module (MonoidAlgebra ℤ Q) V]
variable {g : Fin d → Q} {n : Fin d → ℕ} {C : Fin d → V}

/-- Paper: Complete Definition III.1.3.2.12, p. 250. Substitute Δᵢ for Xᵢ and the chosen commutator
coefficients for the independent upper triangular variables. -/
@[expose] def CommutatorCoefficients.specialize (a : CommutatorCoefficients g n C) :
    Pol →+* MonoidAlgebra ℤ Q :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (Sum.elim (fun i ↦ transferDelta (g i))
    (fun p ↦ a.a p.1 p.2.val.1 p.2.val.2))

/-- Paper: Complete Definition III.1.3.2.12, p. 250. Sum over k-element subsets with complementary norms,
using the same specialized coefficients for every k. -/
@[expose] def CommutatorCoefficients.partialSum (a : CommutatorCoefficients g n C) (k : ℕ) : V :=
  ∑ S ∈ Finset.univ.powersetCard k, (∏ i ∈ Sᶜ, transferNorm (g i) (n i)) •
    ∑ j ∈ Sᶜ, a.specialize (cofactorEta S j) • C j

section PartialTransferSums

local notation "RG" => MonoidAlgebra ℤ Q
local notation "N" => fun i ↦ transferNorm (g i) (n i)

private theorem coefficient_relation_full (a : CommutatorCoefficients g n C) (i : Idx) :
    N i • C i = ∑ j : Idx, ∑ b : Idx, (a.a i j b * transferDelta (g j)) • C b := by
  let t (j b : Idx) := a.a i j b • (transferDelta (g j) • C b)
  have hsum : (∑ j : Idx, ∑ b ∈ Finset.univ.filter (j < ·), t b j) =
      ∑ j : Idx, ∑ b ∈ Finset.univ.filter (· < j), t j b := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  calc
    N i • C i = ∑ j : Idx, ∑ b ∈ Finset.univ.filter (j < ·), (t j b + t b j) := by
      rw [a.relation i]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [t, a.skew i j b, sub_eq_add_neg, smul_add, smul_neg, neg_smul]
    _ = ∑ j : Idx, ∑ b : Idx, t j b := by
      simp only [Finset.sum_add_distrib]
      rw [hsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rcases lt_trichotomy j b with h | rfl | h
      · simp only [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
      · simp only [ite_eq_right (lt_irrefl j), zero_add, t, a.diagonal, zero_smul]
      · simp only [ite_eq_left h, ite_eq_right h.not_gt, zero_add]
    _ = _ := by simp only [t, mul_smul]

private theorem specialize_variable (a : CommutatorCoefficients g n C) (i j b : Idx) :
    a.specialize (cofactorVariable i j b) = a.a i j b := by
  rcases lt_trichotomy j b with h | rfl | h
  · simp only [cofactorVariable, dite_eq_left h, CommutatorCoefficients.specialize,
      MvPolynomial.eval₂Hom_X', Sum.elim_inr]
  · simp only [cofactorVariable, dite_eq_right (lt_irrefl j), map_zero, a.diagonal]
  · simp only [cofactorVariable, dite_eq_right h.not_gt, dite_eq_left h, map_neg,
      CommutatorCoefficients.specialize, MvPolynomial.eval₂Hom_X', Sum.elim_inr,
      a.skew i b j]

private theorem specialize_X (a : CommutatorCoefficients g n C) (j : Idx) :
    a.specialize (MvPolynomial.X (.inl j)) = transferDelta (g j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem specialize_entry (a : CommutatorCoefficients g n C) (S : Finset Idx)
    (i b : Idx) : a.specialize (cofactorEntry S i b) = ∑ j ∈ S, a.a i j b * transferDelta (g j) := by
  simp only [cofactorEntry, map_sum, map_mul, specialize_variable, specialize_X]

private theorem norm_complement_delta (h : ∀ i, g i ^ n i = 1) (S : Finset Idx)
    (j : Idx) (hj : j ∉ S) :
    (∏ i ∈ Sᶜ, N i) * transferDelta (g j) = 0 := by
  have hj' : j ∈ Sᶜ := Finset.mem_compl.mpr hj
  rw [← Finset.prod_erase_mul _ _ hj', mul_assoc, transferNorm_mul_delta _ (h j), mul_zero]

private theorem norm_specialize_zero (a : CommutatorCoefficients g n C) (j : Idx)
    (h : g j ^ n j = 1) (p : Pol) :
    N j * a.specialize p = N j * a.specialize (zeroCofactorVariable j p) := by
  induction p using MvPolynomial.induction_on with
  | C a₀ => simp only [zeroCofactorVariable, MvPolynomial.eval₂Hom_C]
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | mul_X p v hp =>
    by_cases hv : v = Sum.inl j
    · subst v
      have hz : zeroCofactorVariable j (MvPolynomial.X (.inl j)) = 0 := by
        rw [zeroCofactorVariable, MvPolynomial.eval₂Hom_X', ite_eq_left rfl]
      rw [map_mul, map_mul, map_mul, hz, map_zero, mul_zero, mul_zero,
        mul_left_comm, specialize_X, transferNorm_mul_delta _ h, mul_zero]
    · have hX : zeroCofactorVariable j (MvPolynomial.X v) = MvPolynomial.X v := by
        rw [zeroCofactorVariable, MvPolynomial.eval₂Hom_X', ite_eq_right hv]
      simp only [map_mul, hX, ← mul_assoc, hp]

private theorem weighted_relation (a : CommutatorCoefficients g n C)
    (h : ∀ i, g i ^ n i = 1) (S : Finset Idx) (i : Idx) :
    ((∏ j ∈ Sᶜ, N j) * N i) • C i =
      ∑ b : Idx, ((∏ j ∈ Sᶜ, N j) * a.specialize (cofactorEntry S i b)) • C b := by
  let m : RG := ∏ j ∈ Sᶜ, N j
  change (m * N i) • C i = ∑ b : Idx, (m * a.specialize (cofactorEntry S i b)) • C b
  rw [mul_smul, coefficient_relation_full a i]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [specialize_entry, Finset.mul_sum, Finset.sum_smul, smul_smul]
  refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
  change (m * (a.a i j b * transferDelta (g j))) • C b = 0
  rw [mul_left_comm, norm_complement_delta h S j hj, mul_zero, zero_smul]

private theorem weighted_exterior (a : CommutatorCoefficients g n C)
    (h : ∀ i, g i ^ n i = 1) (S : Finset Idx) (hS : 2 ≤ S.card) :
    (∑ j : S, ((∏ k ∈ Sᶜ, N k) * (N j * a.specialize (cofactorColumn S hS j))) • C j) =
      (∏ k ∈ Sᶜ, N k) • ∑ b ∈ Sᶜ, a.specialize (cofactorEta S b) • C b := by
  let m : RG := ∏ k ∈ Sᶜ, N k
  let L (j : S) := a.specialize (cofactorColumn S hS j)
  have hf (b : Idx) : (∑ j : S, L j * a.specialize (cofactorEntry S j b)) =
      if b ∈ S then 0 else a.specialize (cofactorEta S b) := by
    simp only [L, ← map_mul, ← map_sum]
    by_cases hb : b ∈ S
    · rw [ite_eq_left hb, cofactorColumn_annihilates S hS ⟨b, hb⟩, map_zero]
    · rw [ite_eq_right hb, cofactorEta, dite_eq_left hS]
  calc
    _ = ∑ j : S, ∑ b : Idx, (L j * (m * a.specialize (cofactorEntry S j b))) • C b := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (m * (N j * L j)) • C j = _
      have he : ∑ b : Idx, (L j * (m * a.specialize (cofactorEntry S j b))) • C b =
          L j • ((m * N j) • C j) := by
        rw [weighted_relation a h S j, Finset.smul_sum]
        simp only [mul_smul, m]
      rw [he, ← mul_smul, mul_comm (L j), mul_assoc]
    _ = ∑ b : Idx, (m * (∑ j : S, L j * a.specialize (cofactorEntry S j b))) • C b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.mul_sum, Finset.sum_smul]; simp only [mul_left_comm]
    _ = _ := by
      simp only [hf, Finset.smul_sum, smul_smul]
      refine (Finset.sum_subset (Finset.subset_univ Sᶜ) (fun b _ hb ↦ ?_)).symm.trans ?_
      · have hb' : b ∈ S := by simpa only [Finset.mem_compl, not_not] using hb
        rw [ite_eq_left hb', mul_zero, zero_smul]
      · exact Finset.sum_congr rfl fun b hb ↦ by rw [ite_eq_right (Finset.mem_compl.mp hb)]

private theorem sum_insert_exterior {I W : Type*} [DecidableEq I] [Fintype I] [AddCommMonoid W]
    (k : ℕ) (f : Finset I → I → W) :
    (∑ S ∈ Finset.univ.powersetCard k, ∑ j ∈ Sᶜ, f (insert j S) j) =
      ∑ J ∈ Finset.univ.powersetCard (k + 1), ∑ j ∈ J, f J j := by
  classical
  rw [Finset.sum_sigma' (σ := fun _ ↦ I) _ _ (fun S j ↦ f (insert j S) j),
    Finset.sum_sigma' (σ := fun _ ↦ I) _ _ f]
  refine Finset.sum_nbij' (fun p ↦ ⟨insert p.2 p.1, p.2⟩)
    (fun p ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨S, j⟩ hp
    obtain ⟨hS, hj⟩ := Finset.mem_sigma.mp hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    exact ⟨(Finset.card_insert_of_notMem (Finset.mem_compl.mp hj)).trans (congrArg (· + 1) hS),
      Finset.mem_insert_self _ _⟩
  · rintro ⟨J, j⟩ hp
    obtain ⟨hJ, hj⟩ := Finset.mem_sigma.mp hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hJ ⊢
    exact ⟨by rw [Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel],
      Finset.mem_compl.mpr (Finset.notMem_erase _ _)⟩
  · rintro ⟨S, j⟩ hp
    exact congrArg (fun T : Finset I ↦ (⟨T, j⟩ : Σ _ : Finset I, I))
      (Finset.erase_insert (Finset.mem_compl.mp (Finset.mem_sigma.mp hp).2))
  · rintro ⟨J, j⟩ hp
    exact congrArg (fun T : Finset I ↦ (⟨T, j⟩ : Σ _ : Finset I, I))
      (Finset.insert_erase (Finset.mem_sigma.mp hp).2)

private def weighted_cofactor (a : CommutatorCoefficients g n C) (S : Finset Idx) (j : Idx) : V :=
  if hS : 2 ≤ S.card then
    if hj : j ∈ S then ((∏ k ∈ Sᶜ, N k) * (N j * a.specialize (cofactorColumn S hS ⟨j, hj⟩))) • C j
    else 0
  else 0

private theorem weighted_cofactor_insert (a : CommutatorCoefficients g n C)
    (h : ∀ i, g i ^ n i = 1) (S : Finset Idx) (hS : S.Nonempty) (j : Idx) (hj : j ∉ S) :
    ((∏ k ∈ Sᶜ, N k) * a.specialize (cofactorEta S j)) • C j =
      -weighted_cofactor a (insert j S) j := by
  have hcard : 2 ≤ (insert j S).card := by
    simpa only [Finset.card_insert_of_notMem hj] using Nat.succ_le_succ (Finset.card_pos.mpr hS)
  have hc : (insert j S)ᶜ = Sᶜ.erase j := by ext k; simp only [Finset.mem_compl,
    Finset.mem_insert, not_or, Finset.mem_erase]
  have he := norm_specialize_zero a j (h j) (cofactorColumn (insert j S) hcard
    ⟨j, Finset.mem_insert_self _ _⟩)
  have hL := cofactorColumn_insert S hS j hj
  change zeroCofactorVariable j
    (cofactorColumn (insert j S) hcard ⟨j, Finset.mem_insert_self _ _⟩) = _ at hL
  rw [hL, map_neg, mul_neg] at he
  simp only [weighted_cofactor, dite_eq_left hcard, dite_eq_left (Finset.mem_insert_self j S),
    hc, he, mul_neg, neg_smul, neg_neg]
  rw [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_compl.mpr hj)]

end PartialTransferSums

/-- Paper: Complete Lemma III.1.3.2.13, p. 250. Successive partial sums cancel for 1 ≤ k < d. -/
theorem CommutatorCoefficients.partialSum_succ (a : CommutatorCoefficients g n C)
    (h : ∀ i, g i ^ n i = 1) (k : ℕ) (hk : 1 ≤ k) (hkd : k < d) :
    a.partialSum k = -a.partialSum (k + 1) := by
  classical
  calc
    a.partialSum k =
        ∑ S ∈ Finset.univ.powersetCard k, ∑ j ∈ Sᶜ, -weighted_cofactor a (insert j S) j := by
      simp only [CommutatorCoefficients.partialSum, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      exact weighted_cofactor_insert a h S
        (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; omega)) j
        (Finset.mem_compl.mp hj)
    _ = -∑ J ∈ Finset.univ.powersetCard (k + 1), ∑ j ∈ J, weighted_cofactor a J j := by
      simp only [Finset.sum_neg_distrib, sum_insert_exterior]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro J hJ
      have hcard : 2 ≤ J.card := by rw [(Finset.mem_powersetCard.mp hJ).2]; omega
      rw [Finset.sum_subtype J (fun _ ↦ Iff.rfl)]
      simpa only [weighted_cofactor, dite_eq_left hcard, dite_eq_left (Subtype.property _)] using
        weighted_exterior a h J hcard

/-- Paper: Complete Lemma III.1.3.2.13, p. 250. With at least one index the singleton sum vanishes. -/
theorem CommutatorCoefficients.partialSum_one (a : CommutatorCoefficients g n C)
    (h : ∀ i, g i ^ n i = 1) (hd : 0 < d) : a.partialSum 1 = 0 := by
  have htop : a.partialSum d = 0 := by
    have ht : Finset.univ.powersetCard d = {(Finset.univ : Finset Idx)} := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.powersetCard_self (Finset.univ : Finset Idx)
    simp only [CommutatorCoefficients.partialSum, ht, Finset.sum_singleton,
      Finset.compl_univ, Finset.sum_empty, smul_zero]
  refine Nat.decreasingInduction' (motive := fun k ↦ a.partialSum k = 0) ?_ hd htop
  intro k hkd hk ih
  rw [a.partialSum_succ h k hk hkd, ih, neg_zero]

/-- Paper: Complete Lemma III.1.3.2.11, p. 249. At two indices the singleton exterior coefficient is
a genuine indeterminate. Specialization of the larger column gives its negative. -/
theorem cofactorTwoWitness :
    ∃ (h : 2 ≤ (Finset.univ : Finset (Fin 2)).card),
      cofactorEta {(0 : Fin 2)} 1 ≠ 0 ∧
      cofactorColumn Finset.univ h ⟨1, Finset.mem_univ _⟩ =
        -cofactorVariable 0 0 (1 : Fin 2) := by
  let S : Finset (Fin 2) := Finset.univ
  have hS : 2 ≤ S.card := by
    change 2 ≤ (Finset.univ : Finset (Fin 2)).card
    rw [Finset.card_univ, Fintype.card_fin]
  refine ⟨hS, ?_, ?_⟩
  · have hlt : (0 : Fin 2) < 1 := by decide
    have hcard : ¬2 ≤ ({(0 : Fin 2)} : Finset (Fin 2)).card := by
      rw [Finset.card_singleton]
      decide
    simp only [cofactorEta, dite_eq_right hcard, Finset.sum_singleton, cofactorVariable,
      dite_eq_left hlt]
    exact MvPolynomial.X_ne_zero _
  · let e : Fin 2 ≃ S :=
      ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let B : Matrix S S (MvPolynomial
        (Fin 2 ⊕ (Fin 2 × {p : Fin 2 × Fin 2 // p.1 < p.2})) ℤ) :=
      Matrix.of fun i j ↦ cofactorEntry S i j
    have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) _ ↦ M 0 1)
      (Matrix.adjugate_fin_two (B.submatrix e e))
    have hb' : (B.submatrix e e).adjugate 0 1 = -B (e 0) (e 1) := hb
    rw [Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply] at hb'
    have hc : B.adjugate (e 0) (e 1) =
        MvPolynomial.X (.inl (0 : Fin 2)) * cofactorColumn S hS (e 1) :=
      cofactorColumn_adjugate S hS (e 0) (e 1)
    have hd : B (e 0) (e 1) = cofactorVariable 0 0 (1 : Fin 2) * MvPolynomial.X (.inl 0) := by
      change cofactorEntry (Finset.univ : Finset (Fin 2)) 0 1 = _
      have hz : cofactorVariable 0 1 (1 : Fin 2) = 0 := by
        simp only [cofactorVariable, dite_eq_right (lt_irrefl (1 : Fin 2))]
      rw [cofactorEntry, Fin.sum_univ_two, hz, zero_mul, add_zero]
    rw [hc, hd, mul_comm (cofactorVariable _ _ _), ← mul_neg] at hb'
    exact mul_left_cancel₀ (MvPolynomial.X_ne_zero _) hb'

section NormDeterminant

private theorem det_diagonal_add_minors {I K : Type*} [Fintype I] [DecidableEq I]
    [CommRing K] (n : I → K) (B : Matrix I I K) :
    (B + Matrix.diagonal n).det =
      ∑ S : Finset I, (∏ j ∈ Sᶜ, n j) * (B.submatrix (Subtype.val : S → I) Subtype.val).det := by
  classical
  let D := (Matrix.detRowAlternating : (I → K) [⋀^I]→ₗ[K] K)
  change D ((fun i ↦ B.row i) + (fun i ↦ (Matrix.diagonal n).row i)) = _
  rw [D.map_add_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfun : S.piecewise B.row (Matrix.diagonal n).row =
      fun i ↦ (if i ∈ Sᶜ then n i else 1) • S.piecewise B.row (1 : Matrix I I K).row i := by
    funext i j
    by_cases hi : i ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hi, Finset.mem_compl, hi, not_true_eq_false,
        ite_false, one_smul]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi, Finset.mem_compl, hi, not_false_eq_true,
        ite_true, Matrix.row_apply, Matrix.diagonal_apply, Pi.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [hfun, D.map_smul_univ, Finset.prod_ite_mem, Finset.univ_inter, smul_eq_mul]
  exact congrArg ((∏ j ∈ Sᶜ, n j) * ·) (Matrix.det_piecewise_one_eq_submatrix_det B S)

private theorem weighted_minor_zero (a : CommutatorCoefficients g n C)
    (h : ∀ i, g i ^ n i = 1) (S : Finset Idx) (hS : S.Nonempty) :
    (∏ i ∈ Sᶜ, transferNorm (g i) (n i)) *
      (Matrix.of fun (i b : S) ↦
        ∑ j : Idx, a.a i j b * transferDelta (g j)).det = 0 := by
  classical
  let R := MonoidAlgebra ℤ Q
  let m : R := ∏ i ∈ Sᶜ, transferNorm (g i) (n i)
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R m)
  have hm (x : R) : x ∈ I ↔ m * x = 0 := by
    rw [show x ∈ I ↔ x ∈ LinearMap.ker (LinearMap.toSpanSingleton R R m) from Iff.rfl,
      LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  let f := Ideal.Quotient.mk I
  let B : Matrix S S R := Matrix.of fun i b ↦ ∑ j : Idx, a.a i j b * transferDelta (g j)
  let A : Matrix S S Pol := Matrix.of fun i b ↦ cofactorEntry S i b
  have hab : f.mapMatrix B = (f.comp a.specialize).mapMatrix A := by
    apply Matrix.ext
    intro i b
    change f (∑ j : Idx, a.a i j b * transferDelta (g j)) =
      f (a.specialize (cofactorEntry S i b))
    rw [specialize_entry, map_sum, map_sum]
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
    have hz : f (transferDelta (g j)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr ((hm _).mpr (norm_complement_delta h S j hj))
    rw [map_mul, hz, mul_zero]
  obtain ⟨i, hi⟩ := hS
  have hdet : A.det = 0 := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (cofactor_mulVec S) (i := ⟨i, hi⟩) (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero _))
  apply (hm B.det).mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f B.det = 0
  rw [RingHom.map_det, hab, ← RingHom.map_det, hdet, map_zero]

private theorem det_norm_sub (a : CommutatorCoefficients g n C)
    (h : ∀ i, g i ^ n i = 1) :
    (Matrix.diagonal (fun i ↦ transferNorm (g i) (n i)) -
      Matrix.of (fun i b ↦ ∑ j : Idx, a.a i j b * transferDelta (g j))).det =
      ∏ i, transferNorm (g i) (n i) := by
  classical
  rw [sub_eq_add_neg, add_comm, det_diagonal_add_minors]
  rw [Finset.sum_eq_single ∅]
  · simp only [Finset.compl_empty, Matrix.det_isEmpty, mul_one]
  · intro S _ hS
    let B : Matrix S S (MonoidAlgebra ℤ Q) :=
      Matrix.of fun i b ↦ ∑ j : Idx, a.a i j b * transferDelta (g j)
    change (∏ j ∈ Sᶜ, transferNorm (g j) (n j)) * (-B).det = 0
    rw [Matrix.det_neg, mul_left_comm]
    have hz := weighted_minor_zero a h S (Finset.ne_empty_iff_nonempty.mp hS)
    exact (congrArg (((-1 : MonoidAlgebra ℤ Q) ^ Fintype.card S) * ·) hz).trans (mul_zero _)
  · intro he
    exact (he (Finset.mem_univ _)).elim

private theorem determinant_smul_eq_zero {I K W : Type*} [Fintype I] [DecidableEq I]
    [CommRing K] [AddCommGroup W] [Module K W] (B : Matrix I I K) (v : I → W)
    (h : ∀ i, ∑ j, B i j • v j = 0) (i : I) : B.det • v i = 0 := by
  have he : (∑ j, (B.adjugate * B) i j • v j) = 0 := by
    simp only [Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_smul, ← Finset.smul_sum, h, smul_zero, Finset.sum_const_zero]
  rw [Matrix.adjugate_mul] at he
  simpa only [Matrix.smul_apply, Matrix.one_apply, smul_ite, ite_smul, smul_eq_mul, mul_ite, mul_one, mul_zero, smul_zero,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using he

end NormDeterminant

/-- Paper: Complete Proof of Lemma III.1.3.2.4, p. 247. The specialized determinant in (ADIII 2.2.23)
is the full product of the cyclic norms. It annihilates each Cᵢ. -/
theorem CommutatorCoefficients.normDeterminant (a : CommutatorCoefficients g n C)
    (h : ∀ i, g i ^ n i = 1) :
    let N := fun i ↦ transferNorm (g i) (n i)
    let B : Matrix (Fin d) (Fin d) (MonoidAlgebra ℤ Q) :=
      fun i b ↦ ∑ j, a.a i j b * transferDelta (g j)
    (Matrix.diagonal N - B).det = ∏ i, N i ∧ ∀ i, (∏ j, N j) • C i = 0 := by
  dsimp only
  refine ⟨det_norm_sub a h, fun i ↦ ?_⟩
  rw [← det_norm_sub a h]
  apply determinant_smul_eq_zero
  intro k
  simp only [Matrix.sub_apply, Matrix.of_apply, sub_smul, Finset.sum_sub_distrib,
    Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  exact sub_eq_zero.mpr (coefficient_relation_full a k)

section TotalTransfer

open scoped IsMulCommutative

private theorem finite_cyclicFactors (G : Type*) [CommGroup G] [Finite G] :
    ∃ d, Nonempty (CyclicFactors G d) := by
  obtain ⟨ι, hι, n, hn, ⟨c⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let e := Fintype.equivFin ι
  let e' : ((i : ι) → Multiplicative (ZMod (n i))) ≃*
      ((i : Fin (Fintype.card ι)) → Multiplicative (ZMod (n (e.symm i)))) :=
    { toEquiv := Equiv.piCongrLeft' (fun i ↦ Multiplicative (ZMod (n i))) e
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨_, ⟨⟨fun i ↦ n (e.symm i), fun i ↦ (hn (e.symm i)).pos, c.trans e'⟩⟩⟩

variable {P : Type*} [Group P] [Finite P]

private theorem transfer_along_section (s : TransferSection P) (z : P)
    [Fintype (Group.Abelianization P)] [IsMulCommutative (commutator P)] :
    transferAlong (commutator P).subtype (commutator P).subtype_injective
      (Group.Abelianization.of z) =
      Group.Abelianization.of
        ((∑ g : Group.Abelianization P, (s.derivative (s.rep g * z)).1).toMul) := by
  classical
  let A := commutator P
  let pr : P →* Group.Abelianization P := Group.Abelianization.of
  let r (g : Group.Abelianization P) : Set.range s.rep := ⟨s.rep g, g, rfl⟩
  have hr (g) : pr (r g).val = g := s.projects g
  have hmem (x : P) (t : Set.range s.rep) (ht : x * t.val⁻¹ ∈ A) : t = r (pr x) := by
    obtain ⟨g, hg⟩ := t.property
    have he : pr x = pr t.val := by
      have h := abelianization_derived (⟨_, ht⟩ : commutator P)
      change pr (x * t.val⁻¹) = 1 at h
      rwa [map_mul, map_inv, mul_inv_eq_one] at h
    apply Subtype.ext
    rw [he, ← hg, s.projects]
  let T : A.RightTransversal :=
    ⟨Set.range s.rep, Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mpr
      fun x ↦ ⟨r (pr x), s.coefficient_mem x, hmem x⟩⟩
  have hrep (x : P) : (T.property.toRightFun x : P) = s.rep (pr x) :=
    congrArg Subtype.val (hmem x _ (T.property.mul_inv_toRightFun_mem x))
  let e : Group.Abelianization P ≃ T.val := Equiv.ofBijective r
    ⟨fun _ _ h ↦ (hr _).symm.trans ((congrArg (pr ∘ Subtype.val) h).trans (hr _)),
      fun t ↦ ⟨t.property.choose, Subtype.ext t.property.choose_spec⟩⟩
  rw [transfer_rightCosets A T z, toMul_sum, map_prod]
  let _ := Fintype.ofFinite T.val
  refine Fintype.prod_equiv e.symm _ _ fun t ↦ ?_
  have ht : s.rep (e.symm t) = t.val := congrArg Subtype.val (e.apply_symm_apply t)
  congr 1
  apply Subtype.ext
  change t.val * z * (T.property.toRightFun (t.val * z) : P)⁻¹ =
    s.rep (e.symm t) * z * (s.rep (pr (s.rep (e.symm t) * z)))⁻¹
  rw [hrep, ht]

private theorem full_norm_annihilates_derivative [IsMulCommutative (commutator P)]
    [Fintype (Group.Abelianization P)] (s : TransferSection P)
    [Module (MonoidAlgebra ℤ (Group.Abelianization P))
      (Additive (commutator P) × ({g : Group.Abelianization P // g ≠ 1} →₀ ℤ))]
    (hD : ∀ x y : P, s.derivative (x * y) = s.derivative x +
      MonoidAlgebra.of ℤ _ (Group.Abelianization.of x) • s.derivative y) :
    ∃ (m : ℕ) (y : Fin m → P), Subgroup.closure (Set.range y) = ⊤ ∧
      ∀ i, (∑ g : Group.Abelianization P, MonoidAlgebra.of ℤ _ g) • s.derivative (y i) = 0 := by
  classical
  obtain ⟨d, ⟨q⟩⟩ := finite_cyclicFactors (Group.Abelianization P)
  have hsurj := Group.Abelianization.surjective_of P
  let x (i : Fin d) := Function.surjInv hsurj (q.generator i)
  have hx (i) : Group.Abelianization.of (x i) = q.generator i :=
    Function.rightInverse_surjInv hsurj (q.generator i)
  obtain ⟨m, y, hgen⟩ := exists_additionalGenerators q x hx
  let z : Fin (d + m) → P := Fin.addCases x (fun j ↦ (y j).val)
  let n : Fin (d + m) → ℕ := Fin.addCases q.order (fun _ ↦ 1)
  have hr : Set.range z = Set.range x ∪ Set.range (fun j ↦ (y j : P)) := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (motive := fun i ↦ z i ∈ _) (fun j ↦ ?_) (fun j ↦ ?_) i
      · exact Or.inl ⟨j, by simp only [z, Fin.addCases_left]⟩
      · exact Or.inr ⟨j, by simp only [z, Fin.addCases_right]⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd m i, Fin.addCases_left i⟩
      · exact ⟨Fin.natAdd d i, Fin.addCases_right i⟩
  have hz : Subgroup.closure (Set.range z) = ⊤ := hr ▸ hgen
  have hn (i) : Group.Abelianization.of (z i) ^ n i = 1 := by
    refine Fin.addCases (motive := fun i ↦ Group.Abelianization.of (z i) ^ n i = 1) ?_ ?_ i
    · intro j
      simp only [z, n, Fin.addCases_left, hx, generator_pow_order]
    · intro j
      simp only [z, n, Fin.addCases_right, pow_one, abelianization_derived]
  obtain ⟨a⟩ := exists_coefficients_of_pow s hD z n hn hz
  have hp : ∏ i, transferNorm (Group.Abelianization.of (z i)) (n i) =
      ∑ g : Group.Abelianization P, MonoidAlgebra.of ℤ _ g := by
    rw [Fin.prod_univ_add]
    simp only [z, n, Fin.addCases_left, Fin.addCases_right, hx, abelianization_derived,
      transferNorm, Finset.sum_range_one, pow_zero, map_one, Finset.prod_const_one, mul_one]
    exact product_transferNorm q
  exact ⟨_, z, hz, fun i ↦ by rw [← hp]; exact (a.normDeterminant hn).2 i⟩

end TotalTransfer

open scoped IsMulCommutative in
/-- Paper: Complete Proof of Lemma III.1.3.2.4, p. 247. Transfer to the abelian derived subgroup
vanishes on the entire group, removing the contributions of the additional indices. -/
theorem transfer_to_commutator_trivial (P : Type*) [Group P] [Finite P]
    [IsMulCommutative (commutator P)] :
    transferAlong (commutator P).subtype (commutator P).subtype_injective = 1 := by
  classical
  let G := Group.Abelianization P
  let _ := Fintype.ofFinite G
  let pr : P →* G := Group.Abelianization.of
  let f := transferAlong (commutator P).subtype (commutator P).subtype_injective
  obtain ⟨s⟩ := transferSection_nonempty P
  obtain ⟨μ, hD⟩ := s.exists_module
  let _ := μ
  obtain ⟨m, y, hy, hnorm⟩ := full_norm_annihilates_derivative s hD
  have hker : Subgroup.closure (Set.range y) ≤ (f.comp pr).ker := by
    apply (Subgroup.closure_le _).2
    rintro z ⟨i, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change f (pr (y i)) = 1
    have hsum : (∑ g : G, (s.derivative (s.rep g * y i)).1) = 0 := by
      calc
        _ = ∑ g : G, (MonoidAlgebra.of ℤ G g • s.derivative (y i)).1 := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hrep : (s.derivative (s.rep g)).1 = 0 := by
            apply Subtype.ext
            show s.rep g * (s.rep (pr (s.rep g)))⁻¹ = 1
            rw [s.projects, mul_inv_cancel]
          rw [hD, s.projects, Prod.fst_add, hrep, zero_add]
        _ = 0 := by rw [← Prod.fst_sum, ← Finset.sum_smul, hnorm]; rfl
    rw [show f (pr (y i)) = _ from transfer_along_section s (y i), hsum]
    exact map_one _
  apply MonoidHom.ext
  intro g
  obtain ⟨z, rfl⟩ := Group.Abelianization.surjective_of P g
  have hz : z ∈ Subgroup.closure (Set.range y) := by rw [hy]; exact Subgroup.mem_top z
  exact MonoidHom.mem_ker.mp (hker hz)

end Cofactors

section SimultaneousTransfer

open scoped IsMulCommutative

variable {P : Type*} [Group P] [Finite P] {d : ℕ}

local notation "Ab" => Group.Abelianization
local notation "pr" => Group.Abelianization.of
local notation "G" => Group.Abelianization P
local notation "A" => commutator P

section AdjoinGenerator

private def prependFactor {Q : Type*} [CommGroup Q] (q : CyclicFactors Q d) :
    CyclicFactors Q (d + 1) where
  order := Fin.cons 1 q.order
  positive := Fin.cases Nat.zero_lt_one q.positive
  coord := q.coord.trans
    { toFun := fun y ↦ Fin.cases (1 : Multiplicative (ZMod 1)) y
      invFun := fun y i ↦ y i.succ
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ funext (Fin.cases (Subsingleton.elim (α := Multiplicative (ZMod 1)) _ _)
        (fun _ ↦ rfl))
      map_mul' := fun _ _ ↦ funext (Fin.cases (by exact (one_mul _).symm) (fun _ ↦ rfl)) }

private theorem prependFactor_succ {Q : Type*} [CommGroup Q] (q : CyclicFactors Q d) (i : Fin d) :
    (prependFactor q).generator i.succ = q.generator i := by
  apply q.coord.injective
  change q.coord (q.coord.symm _) = q.coord (q.coord.symm _)
  rw [q.coord.apply_symm_apply, q.coord.apply_symm_apply]
  funext j
  change @Pi.mulSingle _ (fun k ↦ Multiplicative (ZMod ((prependFactor q).order k))) _ _ i.succ
    (Multiplicative.ofAdd 1) j.succ =
      @Pi.mulSingle _ (fun k ↦ Multiplicative (ZMod (q.order k))) _ _ i (Multiplicative.ofAdd 1) j
  by_cases hj : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    rfl
  · rw [Pi.mulSingle_eq_of_ne ((Fin.succ_injective _).ne hj), Pi.mulSingle_eq_of_ne hj]
    rfl

private theorem prependFactor_zero {Q : Type*} [CommGroup Q] (q : CyclicFactors Q d) :
    (prependFactor q).generator 0 = 1 := by
  apply q.coord.injective
  change q.coord (q.coord.symm _) = q.coord 1
  rw [q.coord.apply_symm_apply, q.coord.map_one]
  funext j
  change @Pi.mulSingle _ (fun k ↦ Multiplicative (ZMod ((prependFactor q).order k))) _ _ 0
    (Multiplicative.ofAdd 1) j.succ = 1
  exact Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero j) _

private theorem prependSubgroup_zero (q : CyclicFactors G d) :
    (prependFactor q).transferSubgroup 0 = ⊤ := by
  apply top_unique
  intro p _
  exact Subsingleton.elim (α := Multiplicative (ZMod 1)) _ _

end AdjoinGenerator

section FullNorm

local notation "R" => MonoidAlgebra ℤ G
local notation "M" => Additive A × ({g : G // g ≠ 1} →₀ ℤ)

private theorem transferToDerived_top [IsMulCommutative A] (t : Ab (⊤ : Subgroup P)) :
    transferToDerived ⊤ le_top t = 1 := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨s⟩ := transferSection_nonempty P
  obtain ⟨μ, hD⟩ := s.exists_module
  let _ := μ
  obtain ⟨m, y, hgen, hy⟩ := full_norm_annihilates_derivative s hD
  let N : R := ∑ g : G, MonoidAlgebra.of ℤ G g
  have hmul (g : G) : N * MonoidAlgebra.of ℤ G g = N := by
    simp only [N, Finset.sum_mul, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ ↦ rfl)
  have hcross (p z : P) : N • s.derivative (p * z) =
      N • s.derivative p + N • s.derivative z := by rw [hD, smul_add, smul_smul, hmul]
  have hall (p : P) : N • s.derivative p = 0 := by
    have h : p ∈ Subgroup.closure (Set.range y) := hgen ▸ Subgroup.mem_top p
    induction h using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hy i
    | one => rw [derivative_one, smul_zero]
    | mul a b _ _ ha hb => rw [hcross, ha, hb, add_zero]
    | inv a _ ha =>
      have he := hcross a a⁻¹
      rwa [mul_inv_cancel, derivative_one, smul_zero, ha, zero_add, eq_comm] at he
  obtain ⟨p, rfl⟩ := Group.Abelianization.surjective_of _ t
  have h := (s.transfer_eq_sum hD ⊤ le_top p).2
  let V := (⊤ : Subgroup P).map pr
  have hv : V = ⊤ := Subgroup.map_top_of_surjective _ (Group.Abelianization.surjective_of P)
  let e : V ≃ G := (MulEquiv.subgroupCongr hv).toEquiv.trans Subgroup.topEquiv.toEquiv
  let _ := Fintype.ofFinite V
  have hsum : (∑ g : V, MonoidAlgebra.of ℤ G g.val • s.derivative (p : P)) =
      N • s.derivative (p : P) := by
    rw [Finset.sum_smul]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum, hall] at h
  exact congrArg (fun z : M ↦ z.1.toMul) h

end FullNorm

section SimultaneousGenerators

local notation "M" => Additive A × ({g : G // g ≠ 1} →₀ ℤ)

private theorem simultaneous_generating [IsMulCommutative A] (q : CyclicFactors G d)
    (x : Fin d → P) (hx : ∀ i, pr (x i) = q.generator i) (hgen : Subgroup.closure (Set.range x) = ⊤) :
    ∃ t : (i : Fin d) → Ab (q.transferSubgroup i),
      (∀ i, Group.Abelianization.map (MulAut.conjNormal (H := q.transferSubgroup i) (x i)).toMonoidHom
        (t i) / t i = transferAlong (q.transferSubgroup i).subtype
          (q.transferSubgroup i).subtype_injective (pr (x i))) ∧
      ∏ i, transferToDerived _ (q.commutator_le i) (t i) = 1 := by
  classical
  obtain ⟨s⟩ := transferSection_nonempty P
  obtain ⟨μ, hD⟩ := s.exists_module
  let _ := μ
  obtain ⟨b⟩ := exists_commutatorCoefficients q x hx hgen s hD
  refine ⟨transferClass q x hx s b.a, transferClass_difference q x hx s hD b, ?_⟩
  by_cases hd : d = 0
  · subst d
    exact Finset.prod_empty
  have h := b.partialSum_one (generator_pow_order q) (Nat.pos_of_ne_zero hd)
  have hη (i j : Fin d) : b.specialize (cofactorEta {i} j) = b.a i i j := by
    simp only [cofactorEta, Finset.card_singleton, Nat.not_ofNat_le_one, dite_false,
      Finset.sum_singleton, specialize_variable]
  simp only [CommutatorCoefficients.partialSum, Finset.powersetCard_one, Finset.sum_map,
    Function.Embedding.coeFn_mk, Finset.compl_singleton, hη, Function.comp_apply] at h
  exact congrArg (fun z : M ↦ z.1.toMul) ((transferClass_sum q x hx s hD b).trans h)

private theorem transferToDerived_of_eq_top [IsMulCommutative A] {U : Subgroup P}
    (he : U = ⊤) (hU : A ≤ U) (t : Ab U) : transferToDerived U hU t = 1 := by
  subst U
  exact transferToDerived_top t

private theorem simultaneous_with_additional [IsMulCommutative A] (m : ℕ) (q : CyclicFactors G d)
    (x : Fin d → P) (hx : ∀ i, pr (x i) = q.generator i) (y : Fin m → A)
    (hgen : Subgroup.closure (Set.range x ∪ Set.range (fun j ↦ (y j : P))) = ⊤) :
    ∃ t : (i : Fin d) → Ab (q.transferSubgroup i),
      (∀ i, Group.Abelianization.map (MulAut.conjNormal (H := q.transferSubgroup i) (x i)).toMonoidHom
        (t i) / t i = transferAlong (q.transferSubgroup i).subtype
          (q.transferSubgroup i).subtype_injective (pr (x i))) ∧
      ∏ i, transferToDerived _ (q.commutator_le i) (t i) = 1 := by
  induction m generalizing d with
  | zero =>
    rw [Set.range_eq_empty (f := fun j ↦ (y j : P)), Set.union_empty] at hgen
    exact simultaneous_generating q x hx hgen
  | succ m ih =>
    let q' := prependFactor q
    let x' : Fin (d + 1) → P := Fin.cons (y 0 : P) x
    have hx' : ∀ i, pr (x' i) = q'.generator i := Fin.cases
      ((abelianization_derived (y 0)).trans (prependFactor_zero q).symm)
      (fun i ↦ (hx i).trans (prependFactor_succ q i).symm)
    have hset : (Set.range x' ∪ Set.range (fun j : Fin m ↦ (y j.succ : P))) =
        Set.range x ∪ Set.range (fun j ↦ (y j : P)) := by
      rw [show (fun j ↦ (y j : P)) = Fin.cons (y 0 : P) (fun j ↦ (y j.succ : P)) from
        (Fin.cons_self_tail _).symm, Fin.range_cons, Fin.range_cons]
      ext z
      simp only [Set.mem_union, Set.mem_insert_iff]
      tauto
    obtain ⟨t, ht, htot⟩ := ih q' x' hx' (fun j ↦ y j.succ) (hset ▸ hgen)
    refine ⟨fun i ↦ t i.succ, fun i ↦ ht i.succ, ?_⟩
    rw [Fin.prod_univ_succ, transferToDerived_of_eq_top (prependSubgroup_zero q), one_mul] at htot
    exact htot

end SimultaneousGenerators

/-- Paper: Complete Lemma III.1.3.2.4, p. 247. One family satisfies both transfer identities. Conjugation
by xᵢ acts on the abelianization of Pᵢ, and the product of the second transfers is
taken in the common commutator subgroup. This includes the empty decomposition. -/
theorem simultaneousTransfer [IsMulCommutative A] (q : CyclicFactors G d) (x : Fin d → P)
    (hx : ∀ i, pr (x i) = q.generator i) :
    ∃ t : (i : Fin d) → Ab (q.transferSubgroup i),
      (∀ i, Group.Abelianization.map (MulAut.conjNormal (H := q.transferSubgroup i) (x i)).toMonoidHom
        (t i) / t i = transferAlong (q.transferSubgroup i).subtype
          (q.transferSubgroup i).subtype_injective (pr (x i))) ∧
      ∏ i, transferToDerived _ (q.commutator_le i) (t i) = 1 := by
  obtain ⟨m, y, hgen⟩ := exists_additionalGenerators q x hx
  exact simultaneous_with_additional m q x hx y hgen

end SimultaneousTransfer

section Arithmetic

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {r : ℕ}

/-- Paper: Complete Definition III.1.3.1.4, p. 240. The fixed field Kᵢ for a cyclic coordinate. -/
@[expose] def CyclicFactors.coordinateField (q : CyclicFactors (Gal(H/F)) r) (i : Fin r) :
    IntermediateField F H := IntermediateField.fixedField (q.complement i)

local notation "FI" K => (FractionalIdeal (𝓞 K)⁰ K)ˣ

section HilbertTransfer

private def mapFractionalUnits {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) : (FI K) →* (FI L) :=
  Units.map (FractionalIdeal.extendedHom' L
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (RingOfIntegers.mapRingHom f)
      (fun _ _ he ↦ RingOfIntegers.ext (f.injective (congrArg (fun z : 𝓞 L ↦ (z : L)) he))))).toMonoidHom

private theorem exists_principal_factor (I J : FI F) (h : ClassGroup.mk F I = ClassGroup.mk F J) :
    ∃ t : Fˣ, toPrincipalIdeal (𝓞 F) F t * I = J := by
  have he := congrArg (ClassGroup.equiv F) h
  simp only [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self] at he
  let N := (toPrincipalIdeal (𝓞 F) F).range
  change QuotientGroup.mk' N I = QuotientGroup.mk' N J at he
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (QuotientGroup.mk'_eq_mk' N).mp he
  exact ⟨t, (mul_comm _ _).trans ht⟩

universe u

/-- Paper: Complete Definition III.1.2.1.1, p. 234. Existence of the ordinary Hilbert class field
with its arithmetic Artin isomorphism, before choosing principalizers. -/
private theorem exists_ordinaryGround (K : Type u) [Field K] [NumberField K] :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), Nonempty (Ground K L) := by
  obtain ⟨L, hL, g⟩ := exists_hilbertLayer K (AlgebraicClosure K)
  exact ⟨L, inferInstance, hL, inferInstance, g⟩

open scoped IsMulCommutative

variable {L : Type*} [Field L] [NumberField L] [Algebra H L] [Algebra F L] [IsScalarTower F H L]

private def towerDerivedEquiv (g : Ground F H) (h : Ground H L) :
    Gal(L/H) ≃* commutator (Gal(L/F)) :=
  (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective F)).trans
    (MulEquiv.subgroupCongr (secondHilbert_commutator g h))

private def towerCyclicFactors (q : CyclicFactors (Gal(H/F)) r)
    (e : Group.Abelianization (Gal(L/F)) ≃* Gal(H/F)) :
    CyclicFactors (Group.Abelianization (Gal(L/F))) r :=
  ⟨q.order, q.positive, e.trans q.coord⟩

section CoordinateTransfer

local notation "Ab" => Group.Abelianization
local notation "pr" => Group.Abelianization.of

-- Transport both the source of transfer and its commutative target.
private theorem transfer_transport {G V P D : Type*} [Group G] [Finite G] [Group V]
    [Group P] [Finite P] [CommGroup D] (f : V →* G) (hf : Function.Injective f)
    (e : G ≃* P) (W : Subgroup P) (φ : W →* D) (ψ : Ab V →* D)
    (hr : f.range.map e.toMonoidHom = W)
    (hc : ∀ (v : V) (w : W), e (f v) = w.val → φ w = ψ (pr v)) (a : Ab G) :
    Group.Abelianization.lift (MonoidHom.transfer φ) (e.abelianizationCongr a) =
      ψ (transferAlong f hf a) := by
  obtain ⟨s, rfl⟩ := Group.Abelianization.surjective_of G a
  rw [Group.abelianizationCongr_of, Group.Abelianization.lift_apply_of, transferAlong,
    Group.Abelianization.lift_apply_of, ← MonoidHom.comp_apply ψ, ← MonoidHom.transfer_comp]
  refine MonoidHom.transfer_apply_of_mulEquiv _ e hr φ (fun v ↦ ?_) s
  refine hc ((MonoidHom.ofInjective hf).symm v) _ ?_
  exact congrArg e (congrArg Subtype.val ((MonoidHom.ofInjective hf).apply_symm_apply v))

private theorem transfer_lower {G V : Type*} [Group G] [Finite G] [Group V]
    (f : V →* G) (hf : Function.Injective f) (U : Subgroup G) (d : V ≃* U)
    (hd : ∀ v, (d v).val = f v) (a : Ab G) :
    transferAlong U.subtype U.subtype_injective a =
      d.abelianizationCongr (transferAlong f hf a) := by
  have hr : f.range.map (MulEquiv.refl G).toMonoidHom = U := by
    ext x
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact hd v ▸ (d v).property
    · intro hx
      obtain ⟨v, hv⟩ := d.surjective ⟨x, hx⟩
      exact ⟨f v, ⟨v, rfl⟩, (hd v).symm.trans (congrArg Subtype.val hv)⟩
  have ht := transfer_transport f hf (MulEquiv.refl G) U pr d.abelianizationCongr.toMonoidHom
    hr (fun v w h ↦ congrArg pr (Subtype.ext (h.symm.trans (hd v).symm))) a
  rw [Group.abelianizationCongr_refl, MulEquiv.refl_apply] at ht
  refine Eq.trans ?_ ht
  obtain ⟨s, rfl⟩ := Group.Abelianization.surjective_of G a
  rw [transferAlong, Group.Abelianization.lift_apply_of, Group.Abelianization.lift_apply_of,
    ← Group.Abelianization.transferOfInjective_of, Group.Abelianization.transferOfInjective_subtype,
    Group.Abelianization.transfer_of]

private theorem transfer_upper {P V B : Type*} [Group P] [Finite P] [Group V] [Finite V]
    [Group B] [IsMulCommutative (commutator P)] (U : Subgroup P) (hU : commutator P ≤ U)
    (d : V ≃* U) (b : B ≃* commutator P) (f : B →* V) (hf : Function.Injective f)
    (hd : ∀ y, (d (f y)).val = (b y).val)
    (a : Ab V) (z : B) (hz : pr z = transferAlong f hf a) :
    b z = transferToDerived U hU (d.abelianizationCongr a) := by
  let W := (commutator P).subgroupOf U
  have hr : f.range.map d.toMonoidHom = W := by
    ext w
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      change (d (f y)).val ∈ commutator P
      rw [hd]
      exact (b y).property
    · intro hw
      obtain ⟨y, hy⟩ := b.surjective ⟨w.val, hw⟩
      exact ⟨f y, ⟨y, rfl⟩, Subtype.ext ((hd y).trans (congrArg Subtype.val hy))⟩
  have ht := transfer_transport f hf d W (Subgroup.subgroupOfEquivOfLe hU).toMonoidHom
    (Group.Abelianization.lift b.toMonoidHom) hr
    (fun y w hw ↦ Subtype.ext ((congrArg Subtype.val hw.symm).trans (hd y))) a
  rw [← hz, Group.Abelianization.lift_apply_of] at ht
  exact ht.symm

private theorem extended_class (I : FI F) :
    ClassGroup.mk H (mapFractionalUnits (algebraMap F H) I) =
      ClassGroup.extendedHom (𝓞 F) (𝓞 H) (ClassGroup.mk F I) :=
  (ClassGroup.extendedHom_mk_of_isFractionRing (B := 𝓞 H) (L := H) I).symm

private theorem conjugate_class (σ : F ≃+* F) (I : FI F) :
    ClassGroup.mk F (mapFractionalUnits σ.toRingHom I) =
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ) (ClassGroup.mk F I) := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective (ClassGroup.mk F I)
  obtain ⟨t, ht⟩ := exists_principal_factor (FractionalIdeal.mk0 F J) I
    ((ClassGroup.mk_mk0 F J).trans hJ)
  let f := RingOfIntegers.mapRingHom σ.toRingHom
  have hf : Function.Injective f := (RingOfIntegers.mapRingEquiv σ).injective
  let m := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hf
  have hp : ClassGroup.mk F (mapFractionalUnits σ.toRingHom (toPrincipalIdeal (𝓞 F) F t)) = 1 := by
    apply ClassGroup.mk_eq_one_iff_exists.mpr
    refine ⟨Units.map (IsLocalization.map F f m).toMonoidHom t, Units.ext ?_⟩
    change _ = FractionalIdeal.extended F m (toPrincipalIdeal (𝓞 F) F t).val
    rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, FractionalIdeal.extended_spanSingleton]
    rfl
  rw [← hJ, ← ht, map_mul, map_mul, hp, one_mul, ClassGroup.mulEquiv_mk0,
    ← ClassGroup.mk_mk0 F]
  apply congrArg (ClassGroup.mk F)
  apply Units.ext
  change FractionalIdeal.extended F m (FractionalIdeal.mk0 F J).val = _
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.extended_coeIdeal_eq_map, FractionalIdeal.coe_mk0]
  rfl

private theorem artin_conjugate {K : Type*} [Field K] [NumberField K] [Algebra K L]
    (a : ClassGroup (𝓞 K) ≃* Ab (Gal(L/K)))
    (ha : ∀ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)),
      w.asIdeal.LiesOver v.asIdeal →
      (∃ s : Gal(L/K), IsArithFrobAt (𝓞 K) s w.asIdeal) ∧
      ∀ s : Gal(L/K), IsArithFrobAt (𝓞 K) s w.asIdeal → a (ClassGroup.mk0 (primeIdeal v)) = pr s)
    (σ : K ≃+* K) (τ : L ≃+* L) (hτ : ∀ z, τ (algebraMap K L z) = algebraMap K L (σ z))
    (c : ClassGroup (𝓞 K)) :
    a (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ) c) =
      (RingEquiv.algAutCongr σ τ hτ).abelianizationCongr (a c) := by
  obtain ⟨T, -, hT⟩ := ClassGroup.exists_finite_closure_classGroupMk_image_eq_top (R := 𝓞 K)
  refine DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense hT
    (f := a.toMonoidHom.comp (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ)).toMonoidHom)
    (g := (RingEquiv.algAutCongr σ τ hτ).abelianizationCongr.toMonoidHom.comp a.toMonoidHom)
    ?_) c
  rintro _ ⟨v, -, rfl⟩
  have := v.isMaximal
  obtain ⟨Q, hQ, hQv⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  obtain ⟨s, hs⟩ := (ha v w hQv).1
  let v' : HeightOneSpectrum (𝓞 K) := ⟨v.asIdeal.map (RingOfIntegers.mapRingEquiv σ),
    Ideal.map_isPrime_of_equiv (I := v.asIdeal) (RingOfIntegers.mapRingEquiv σ),
    (Ideal.map_eq_bot_iff_of_injective (RingEquiv.injective _)).not.mpr v.ne_bot⟩
  let w' := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) w
  have h' : w'.asIdeal.LiesOver v'.asIdeal := by
    refine ⟨?_⟩
    exact (congrArg (Ideal.map (RingOfIntegers.mapRingEquiv σ)) hQv.over).trans
      (RingEquiv.under_comap_mapRingEquiv_symm σ τ hτ Q).symm
  have he : ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ) v.classGroupMk =
      ClassGroup.mk0 (primeIdeal v') := by
    rw [v.classGroupMk_eq_mk0, ClassGroup.mulEquiv_mk0]
    rfl
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hv : v.classGroupMk = ClassGroup.mk0 (primeIdeal v) := v.classGroupMk_eq_mk0
  rw [he, hv, (ha v w hQv).2 s hs, Group.abelianizationCongr_of]
  exact (ha v' w' h').2 _ (RingEquiv.isArithFrobAt_algAutCongr σ τ hτ hs)

private theorem coordinate_range (q : CyclicFactors (Gal(H/F)) r)
    (e : Group.Abelianization (Gal(L/F)) ≃* Gal(H/F))
    (he : ∀ (s : Gal(L/F)) (z : H),
      algebraMap H L (e (Group.Abelianization.of s) z) = s (algebraMap H L z))
    (i : Fin r) :
    (AlgEquiv.restrictScalarsHom F : Gal(L/q.coordinateField i) →* Gal(L/F)).range =
      (towerCyclicFactors q e).transferSubgroup i := by
  let K := q.coordinateField i
  let Q := towerCyclicFactors q e
  let U := Q.transferSubgroup i
  ext s
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.mem_embeddingSubgroup_iff]
  have hmem : s ∈ U ↔ e (Group.Abelianization.of s) ∈ K.fixingSubgroup := by
    rw [show K.fixingSubgroup = q.complement i from
      IntermediateField.fixingSubgroup_fixedField (q.complement i)]
    rfl
  rw [hmem, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hs z hz
    exact (algebraMap H L).injective ((he s z).trans (hs ⟨z, hz⟩))
  · intro hs z
    exact (he s z.val).symm.trans (congrArg (algebraMap H L) (hs _ z.property))

end CoordinateTransfer

/-- Paper: Complete Lemma III.1.3.1.5, p. 240. At a single cyclic coordinate, the arithmetic Artin
identification carries both extension maps to transfer and intertwines conjugation
by a lift with the action on fractional ideals. The upper identification is fixed
by the ordinary Artin map of H. -/
private theorem coordinateArtin_transfer (g : Ground F H) (h : Ground H L)
    (q : CyclicFactors (Gal(H/F)) r) (e : Group.Abelianization (Gal(L/F)) ≃* Gal(H/F))
    (he : ∀ (s : Gal(L/F)) (z : H),
      algebraMap H L (e (Group.Abelianization.of s) z) = s (algebraMap H L z))
    [IsMulCommutative (commutator (Gal(L/F)))] (i : Fin r) (x : Gal(L/F))
    (hx : e (Group.Abelianization.of x) = q.generator i) (γ : Gal(q.coordinateField i/F))
    (hγ : ∀ z : q.coordinateField i, (γ z : H) = q.generator i z) :
    let K := q.coordinateField i
    let Q := towerCyclicFactors q e
    let U := Q.transferSubgroup i
    ∃ θ : Group.Abelianization U ≃* ClassGroup (𝓞 K),
      (∀ I : FI F, θ (transferAlong U.subtype U.subtype_injective
        (e.symm (g.artin (ClassGroup.mk F I)))) =
        ClassGroup.mk K (mapFractionalUnits (algebraMap F K) I)) ∧
      (∀ I : FI K, θ (Group.Abelianization.map
        (MulAut.conjNormal (H := U) x).toMonoidHom (θ.symm (ClassGroup.mk K I))) =
        ClassGroup.mk K (mapFractionalUnits γ.toRingHom I)) ∧
      (∀ I : FI K, (towerDerivedEquiv g h) (h.artin (ClassGroup.mk H
        (mapFractionalUnits (algebraMap K H) I))) =
        transferToDerived U (Q.commutator_le i) (θ.symm (ClassGroup.mk K I))) := by
  let K := q.coordinateField i
  let Q := towerCyclicFactors q e
  let U := Q.transferSubgroup i
  obtain ⟨aF, aK, hF, hK, hlo, hup⟩ := classGroup_transferDiagram g h K
  let f : Gal(L/K) →* Gal(L/F) := AlgEquiv.restrictScalarsHom F
  have hr : f.range = U := coordinate_range q e he i
  let d : Gal(L/K) ≃* U := (MonoidHom.ofInjective
    (show Function.Injective f from AlgEquiv.restrictScalarsHom_injective F)).trans
      (MulEquiv.subgroupCongr hr)
  let θ := aK.trans d.abelianizationCongr
  refine ⟨θ.symm, ?_, ?_, ?_⟩
  · intro I
    let c := ClassGroup.mk F I
    obtain ⟨s, hs⟩ := Group.Abelianization.surjective_of (Gal(L/F)) (e.symm (g.artin c))
    have hc := hF s (g.artin c) (fun z ↦ by
      rw [← he, hs, e.apply_symm_apply])
    rw [g.artin.symm_apply_apply, hs] at hc
    rw [extended_class, θ.symm_apply_eq]
    dsimp only [θ, MulEquiv.trans_apply]
    rw [hlo, hc]
    exact transfer_lower f (AlgEquiv.restrictScalarsHom_injective F) U d (fun _ ↦ rfl) _
  · intro I
    have hτ (z : K) : x.toRingEquiv (algebraMap K L z) =
        algebraMap K L (γ.toRingEquiv z) := by
      have h' := he x z.val
      rw [hx, ← hγ z] at h'
      exact h'.symm
    rw [MulEquiv.symm_symm, θ.symm_apply_eq]
    dsimp only [θ, MulEquiv.trans_apply]
    rw [conjugate_class γ.toRingEquiv, artin_conjugate aK hK γ.toRingEquiv x.toRingEquiv hτ]
    obtain ⟨s, hs⟩ := Group.Abelianization.surjective_of (Gal(L/K)) (aK (ClassGroup.mk K I))
    rw [← hs, Group.abelianizationCongr_of, Group.Abelianization.map_of,
      Group.abelianizationCongr_of, Group.abelianizationCongr_of]
    refine congrArg Group.Abelianization.of (Subtype.ext (AlgEquiv.ext fun y ↦ ?_))
    exact (RingEquiv.algAutCongr_apply γ.toRingEquiv x.toRingEquiv hτ s y).symm
  · intro I
    rw [MulEquiv.symm_symm, extended_class]
    dsimp only [θ, MulEquiv.trans_apply]
    exact transfer_upper U (Q.commutator_le i) d (towerDerivedEquiv g h)
      (AlgEquiv.restrictScalarsHom K) (AlgEquiv.restrictScalarsHom_injective K)
      (fun _ ↦ rfl) _ _ (hup _)

end HilbertTransfer

open scoped IsMulCommutative in
/-- Paper: Complete Proof of Proposition III.1.3.1.2, p. 239. Equations (ADIII 2.3.1)–(ADIII 2.3.3) for the
same intermediate fractional ideals, generators cᵢ and a single nonzero b. The
first ideal identity is written after clearing the conjugate denominator. -/
theorem simultaneousFractionalIdeals (g : Ground F H) (q : CyclicFactors (Gal(H/F)) r)
    (a : Fin r → FI F) (ha : ∀ i, g.artin (ClassGroup.mk F (a i)) = q.generator i) :
    let K := q.coordinateField
    ∃ (δ : (i : Fin r) → FI (K i)) (c : (i : Fin r) → (K i)ˣ) (b : Hˣ)
      (γ : (i : Fin r) → Gal(K i/F)),
      (∀ i (z : K i), ((γ i z : K i) : H) = q.generator i z) ∧
      (∀ i, let f := RingOfIntegers.mapRingHom (γ i).toRingHom
            let σ := FractionalIdeal.extendedHom' (K i) (K := K i)
              (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f
                (RingOfIntegers.mapRingEquiv (γ i).toRingEquiv).injective)
            toPrincipalIdeal (𝓞 (K i)) (K i) (c i) * Units.map σ.toMonoidHom (δ i) =
              Units.map (FractionalIdeal.extendedHom (K i) (𝓞 (K i))).toMonoidHom (a i) * δ i) ∧
      toPrincipalIdeal (𝓞 H) H b =
        ∏ i, Units.map (FractionalIdeal.extendedHom H (𝓞 H)).toMonoidHom (δ i) := by
  classical
  let _ : IsAbelianGalois F H := g.abelian
  obtain ⟨L, _, _, _, ⟨h⟩⟩ := exists_ordinaryGround H
  let _ : Algebra F L := ((algebraMap H L).comp (algebraMap F H)).toAlgebra
  let _ : IsScalarTower F H L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsAbelianGalois H L := h.abelian
  obtain ⟨aF, _, hF, _⟩ := classGroup_transferDiagram g h H
  let e := aF.symm.trans g.artin
  have he (s : Gal(L/F)) : e (Group.Abelianization.of s) = s.restrictNormal H := by
    have he' := hF s (s.restrictNormal H) (fun z ↦ (s.restrictNormal_commutes H z).symm)
    change g.artin (aF.symm _) = _
    rw [← he', aF.symm_apply_apply, g.artin.apply_symm_apply]
  let Q := towerCyclicFactors q e
  let _ : IsMulCommutative (commutator (Gal(L/F))) := (towerDerivedEquiv g h).surjective.isMulCommutative
  choose x hx using fun i ↦ Group.Abelianization.surjective_of (Gal(L/F)) (Q.generator i)
  have hx' (i) : e (Group.Abelianization.of (x i)) = q.generator i := by
    rw [hx]
    exact e.apply_symm_apply _
  obtain ⟨t, ht, htot⟩ := simultaneousTransfer Q x hx
  let K := q.coordinateField
  let _ (i : Fin r) : IsAbelianGalois F (K i) := IsAbelianGalois.tower_bot F (K i) H
  let γ (i : Fin r) := (q.generator i).restrictNormal (K i)
  have hγ (i) (z : K i) : (γ i z : H) = q.generator i z :=
    (q.generator i).restrictNormal_commutes (K i) z
  choose θ hlow hconj hupp using fun i ↦ coordinateArtin_transfer g h q e
    (fun s z ↦ by rw [he]; exact s.restrictNormal_commutes H z) i (x i) (hx' i) (γ i) (hγ i)
  choose I hI using fun i ↦ ClassGroup.mk0_surjective (θ i (t i))
  let δ (i) := FractionalIdeal.mk0 (K i) (I i)
  have hδ (i) : ClassGroup.mk (K i) (δ i) = θ i (t i) :=
    (ClassGroup.mk_mk0 (K i) _).trans (hI i)
  have hθ (i) : (θ i).symm (ClassGroup.mk (K i) (δ i)) = t i := by
    rw [hδ, MulEquiv.symm_apply_apply]
  have hc (i) : ClassGroup.mk (K i) (mapFractionalUnits (γ i).toRingHom (δ i)) =
      ClassGroup.mk (K i) (mapFractionalUnits (algebraMap F (K i)) (a i) * δ i) := by
    rw [map_mul, ← hlow, ha, ← hx' i, e.symm_apply_apply, ← ht, map_div, hδ,
      div_mul_cancel, ← hconj, hθ]
  choose c hc' using fun i ↦ exists_principal_factor _ _ (hc i)
  let E (i) := mapFractionalUnits (algebraMap (K i) H) (δ i)
  have hb : ClassGroup.mk H (∏ i, E i) = 1 := by
    apply ((h.artin.trans (towerDerivedEquiv g h))).injective
    rw [map_one, map_prod, map_prod]
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans htot
    exact (hupp i (δ i)).trans (congrArg _ (hθ i))
  obtain ⟨b, hb'⟩ := exists_principal_factor (1 : FI H) (∏ i, E i) ((map_one _).trans hb.symm)
  exact ⟨δ, c, b, γ, hγ, hc', (mul_one _).symm.trans hb'⟩

local notation "Pairs" => Hˣ ⋊[MulDistribMulAction.toMulAut (Gal(H/F)) Hˣ] Gal(H/F)

section FractionalIdealMaps

private theorem mapFractionalUnits_comp {K L E : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Field E] [NumberField E] (f : K →+* L) (e : L →+* E) (J : FI K) :
    mapFractionalUnits e (mapFractionalUnits f J) = mapFractionalUnits (e.comp f) J := by
  apply Units.ext
  exact FractionalIdeal.extended_extended L _ _ _

private theorem mapFractionalUnits_principal {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (f : K →+* L) (x : Kˣ) :
    mapFractionalUnits f (toPrincipalIdeal (𝓞 K) K x) =
      toPrincipalIdeal (𝓞 L) L (Units.map f.toMonoidHom x) := by
  apply Units.ext
  let f₀ := RingOfIntegers.mapRingHom f
  have hinj : Function.Injective f₀ := fun x y he ↦
    RingOfIntegers.ext (f.injective (congrArg (fun z : 𝓞 L ↦ (z : L)) he))
  let hf := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f₀ hinj
  have hm : IsLocalization.map L f₀ hf = f := by
    apply IsLocalization.ringHom_ext ((𝓞 K)⁰)
    apply RingHom.ext
    intro y
    change IsLocalization.map L f₀ hf (algebraMap (𝓞 K) K y) =
      f (algebraMap (𝓞 K) K y)
    rw [IsLocalization.map_eq hf]
    rfl
  change FractionalIdeal.extended L hf (toPrincipalIdeal (𝓞 K) K x).val = _
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, FractionalIdeal.extended_spanSingleton, hm]
  rfl

end FractionalIdealMaps

section CommonConjugation

private theorem coordinate_fixed (q : CyclicFactors (Gal(H/F)) r) {i j : Fin r} (h : i ≠ j)
    (z : q.coordinateField j) : q.generator i (z : H) = (z : H) := by
  have hm : q.generator i ∈ q.complement j := by
    change q.coord (q.generator i) j = 1
    rw [CyclicFactors.generator, MulEquiv.apply_symm_apply, Pi.mulSingle_eq_of_ne h.symm]
  exact (IntermediateField.mem_fixedField_iff _ _).mp z.property _ hm

private theorem principal_conjugated_pair (q : CyclicFactors (Gal(H/F)) r) (a : Fin r → FI F)
    (δ : (i : Fin r) → FI (q.coordinateField i)) (c : (i : Fin r) → (q.coordinateField i)ˣ)
    (b : Hˣ) (γ : (i : Fin r) → Gal(q.coordinateField i/F))
    (hγ : ∀ i (z : q.coordinateField i), ((γ i z : q.coordinateField i) : H) = q.generator i z)
    (hc : ∀ i, toPrincipalIdeal (𝓞 (q.coordinateField i)) (q.coordinateField i) (c i) *
          mapFractionalUnits (γ i).toRingHom (δ i) =
        mapFractionalUnits (algebraMap F (q.coordinateField i)) (a i) * δ i)
    (hb : toPrincipalIdeal (𝓞 H) H b =
      ∏ i, mapFractionalUnits (algebraMap (q.coordinateField i) H) (δ i))
    (i : Fin r) :
    toPrincipalIdeal (𝓞 H) H
      (b⁻¹ * Units.map (algebraMap (q.coordinateField i) H).toMonoidHom (c i) *
        (q.generator i • b)) = mapFractionalUnits (algebraMap F H) (a i) := by
  classical
  let K := q.coordinateField
  let e (j : Fin r) := mapFractionalUnits (algebraMap (K j) H)
  let E (j : Fin r) := e j (δ j)
  let σ := mapFractionalUnits (q.generator i).toRingHom
  let P₀ := toPrincipalIdeal (𝓞 H) H
  have he (j : Fin r) (hj : j ≠ i) : σ (E j) = E j := by
    have hcomp : (q.generator i).toRingHom.comp (algebraMap (K j) H) = algebraMap (K j) H :=
      RingHom.ext (coordinate_fixed q hj.symm)
    change mapFractionalUnits (q.generator i).toRingHom
      (mapFractionalUnits (algebraMap (K j) H) (δ j)) = _
    rw [mapFractionalUnits_comp, hcomp]
  have hei : σ (E i) = e i (mapFractionalUnits (γ i).toRingHom (δ i)) := by
    have hcomp : (q.generator i).toRingHom.comp (algebraMap (K i) H) =
        (algebraMap (K i) H).comp (γ i).toRingHom :=
      RingHom.ext fun z ↦ (hγ i z).symm
    exact (mapFractionalUnits_comp ..).trans
      ((congrArg (fun f ↦ mapFractionalUnits f (δ i)) hcomp).trans
        (mapFractionalUnits_comp ..).symm)
  have hE : σ (P₀ b) = σ (E i) * ∏ j ∈ Finset.univ.erase i, E j := by
    rw [show P₀ b = ∏ j, E j from hb, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      map_mul, map_prod]
    exact congrArg (σ (E i) * ·) (Finset.prod_congr rfl fun j hj ↦
      he j (Finset.ne_of_mem_erase hj))
  have hci := congrArg (e i) (hc i)
  rw [map_mul, map_mul] at hci
  have hbase : (algebraMap (K i) H).comp (algebraMap F (K i)) = algebraMap F H :=
    (IsScalarTower.algebraMap_eq F (K i) H).symm
  have hci' : P₀ (Units.map (algebraMap (K i) H).toMonoidHom (c i)) * σ (E i) =
      mapFractionalUnits (algebraMap F H) (a i) * E i := by
    rw [hei]
    change mapFractionalUnits (algebraMap (K i) H) (toPrincipalIdeal (𝓞 (K i)) (K i) (c i)) *
      e i (mapFractionalUnits (γ i).toRingHom (δ i)) =
      e i (mapFractionalUnits (algebraMap F (K i)) (a i)) * E i at hci
    have hebase : e i (mapFractionalUnits (algebraMap F (K i)) (a i)) =
        mapFractionalUnits (algebraMap F H) (a i) :=
      (mapFractionalUnits_comp ..).trans (congrArg (fun f ↦ mapFractionalUnits f (a i)) hbase)
    rw [mapFractionalUnits_principal, hebase] at hci
    exact hci
  have hσb : P₀ (Units.map (q.generator i).toRingHom.toMonoidHom b) = σ (P₀ b) :=
    (mapFractionalUnits_principal (q.generator i).toRingHom b).symm
  change P₀ (b⁻¹ * _ * Units.map (q.generator i).toRingHom.toMonoidHom b) = _
  rw [map_mul, map_mul, map_inv, hσb]
  rw [hE, ← mul_assoc, mul_assoc (P₀ b)⁻¹, hci', show P₀ b = ∏ j, E j from hb,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [mul_assoc, mul_assoc (mapFractionalUnits (algebraMap F H) (a i)), inv_mul_cancel_comm_assoc]

end CommonConjugation

open scoped IsMulCommutative in
/-- Paper: Complete Proof of Proposition III.1.3.1.2, p. 239. The pairs built by a common conjugation
commute and the fractional ideal generated by each first coordinate is the extended aᵢ. -/
theorem simultaneousGeneratorPairs (g : Ground F H) (q : CyclicFactors (Gal(H/F)) r)
    (a : Fin r → FI F) (ha : ∀ i, g.artin (ClassGroup.mk F (a i)) = q.generator i) :
    ∃ (b : Hˣ) (c : (i : Fin r) → (q.coordinateField i)ˣ) (p : Fin r → Pairs),
      (∀ i, p i = (SemidirectProduct.inl b)⁻¹ *
          ⟨Units.map (algebraMap (q.coordinateField i) H).toMonoidHom (c i), q.generator i⟩ *
          SemidirectProduct.inl b) ∧
      (∀ i j, Commute (p i) (p j)) ∧
      ∀ i, toPrincipalIdeal (𝓞 H) H (p i).left =
        Units.map (FractionalIdeal.extendedHom H (𝓞 H)).toMonoidHom (a i) := by
  let _ : IsAbelianGalois F H := g.abelian
  obtain ⟨δ, c, b, γ, hγ, hc, hb⟩ := simultaneousFractionalIdeals g q a ha
  let b₀ : Pairs := SemidirectProduct.inl b
  let x (i : Fin r) : Pairs :=
    ⟨Units.map (algebraMap (q.coordinateField i) H).toMonoidHom (c i), q.generator i⟩
  let p (i : Fin r) := b₀⁻¹ * x i * b₀
  have hcomm (i j : Fin r) : Commute (x i) (x j) := by
    by_cases h : i = j
    · subst j
      exact Commute.refl _
    · apply SemidirectProduct.ext
      · have he (i j : Fin r) (h : i ≠ j) : (q.generator i) • (x j).left = (x j).left :=
          Units.ext (coordinate_fixed q h (c j : q.coordinateField j))
        change (x i).left * (q.generator i • (x j).left) =
          (x j).left * (q.generator j • (x i).left)
        rw [he i j h, he j i (Ne.symm h), mul_comm]
      · exact mul_comm _ _
  refine ⟨b, c, p, fun _ ↦ rfl, fun i j ↦ ?_, fun i ↦ ?_⟩
  · simpa only [p, inv_inv] using (hcomm i j).conj b₀⁻¹
  · have hleft : (p i).left =
        b⁻¹ * Units.map (algebraMap (q.coordinateField i) H).toMonoidHom (c i) *
          (q.generator i • b) := by
      simp only [p, x, b₀, ← map_inv, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply, one_mul]
      rfl
    rw [hleft]
    exact principal_conjugated_pair q a δ c b γ hγ hc hb i

section CyclicPrimeFactors

private theorem CyclicFactors.exists_zpow_product {Q : Type*} [CommGroup Q]
    (q : CyclicFactors Q r) (z : Q) :
    ∃ k : Fin r → ℤ, (∏ i, q.generator i ^ k i) = z := by
  classical
  have he (i : Fin r) : ∃ k : ℤ, (k : ZMod (q.order i)) = (q.coord z i).toAdd :=
    ZMod.intCast_surjective _
  choose k hk using he
  refine ⟨k, q.coord.injective ?_⟩
  ext i
  simp only [map_prod, map_zpow, CyclicFactors.generator, MulEquiv.apply_symm_apply,
    ← Pi.mulSingle_zpow, Finset.prod_apply]
  rw [Finset.prod_eq_single i (fun j _ hj ↦ Pi.mulSingle_eq_of_ne hj.symm _)
    (fun h ↦ (h (Finset.mem_univ i)).elim), Pi.mulSingle_eq_same]
  apply Multiplicative.toAdd.injective
  exact (zsmul_one (k i)).trans (hk i)

end CyclicPrimeFactors

open scoped IsMulCommutative in
/-- Paper: Complete Proof of Proposition III.1.3.1.2, p. 239. Every prime admits a factorization
by the chosen class representatives, integer exponents, and a principal fractional ideal of F. -/
theorem exists_primeFactorizations (g : Ground F H) (q : CyclicFactors (Gal(H/F)) r)
    (a : Fin r → FI F) (ha : ∀ i, g.artin (ClassGroup.mk F (a i)) = q.generator i) :
    ∃ (t : HeightOneSpectrum (𝓞 F) → Fˣ) (k : HeightOneSpectrum (𝓞 F) → Fin r → ℤ),
      ∀ v, FractionalIdeal.mk0 F (primeIdeal v) =
        toPrincipalIdeal (𝓞 F) F (t v) * ∏ i, a i ^ k v i := by
  let _ : IsAbelianGalois F H := g.abelian
  have hz (v : HeightOneSpectrum (𝓞 F)) :=
    q.exists_zpow_product (g.sigma (primeIdeal v))
  choose k hk using hz
  have hclass (v : HeightOneSpectrum (𝓞 F)) :
      ClassGroup.mk F (∏ i, a i ^ k v i) = ClassGroup.mk F (FractionalIdeal.mk0 F (primeIdeal v)) := by
    apply g.artin.injective
    rw [ClassGroup.mk_mk0, ← Ground.sigma]
    simp only [map_prod, map_zpow, ha, hk]
  choose t ht using fun v ↦ exists_principal_factor _ _ (hclass v)
  exact ⟨t, k, fun v ↦ (ht v).symm⟩

section FractionalPairs

private theorem principal_smul_extended (σ : Gal(H/F)) (x : Hˣ) (J : FI F)
    (hx : toPrincipalIdeal (𝓞 H) H x = mapFractionalUnits (algebraMap F H) J) :
    toPrincipalIdeal (𝓞 H) H (σ • x) = mapFractionalUnits (algebraMap F H) J := by
  have he : σ.toRingHom.comp (algebraMap F H) = algebraMap F H :=
    RingHom.ext σ.commutes
  change toPrincipalIdeal (𝓞 H) H (Units.map σ.toRingHom.toMonoidHom x) = _
  rw [← mapFractionalUnits_principal, hx, mapFractionalUnits_comp, he]

private def extendedPairSubgroup : Subgroup (Pairs × FI F) where
  carrier := {u | toPrincipalIdeal (𝓞 H) H u.1.left = mapFractionalUnits (algebraMap F H) u.2}
  one_mem' := by
    change toPrincipalIdeal (𝓞 H) H 1 = mapFractionalUnits (algebraMap F H) 1
    rw [map_one, map_one]
  mul_mem' := by
    rintro ⟨p, I⟩ ⟨q, J⟩ hp hq
    change toPrincipalIdeal (𝓞 H) H (p.left * p.right • q.left) =
      mapFractionalUnits (algebraMap F H) (I * J)
    rw [map_mul, map_mul, hp, principal_smul_extended _ _ _ hq]
  inv_mem' := by
    rintro ⟨p, I⟩ hp
    change toPrincipalIdeal (𝓞 H) H (p.right⁻¹ • p.left⁻¹) =
      mapFractionalUnits (algebraMap F H) I⁻¹
    apply principal_smul_extended
    rw [map_inv, map_inv, hp]

private theorem integral_pair_left (z : Pairs) (v : HeightOneSpectrum (𝓞 F))
    (hz : toPrincipalIdeal (𝓞 H) H z.left =
      mapFractionalUnits (algebraMap F H) (FractionalIdeal.mk0 F (primeIdeal v))) :
    ∃ b : 𝓞 H, (b : H) = (z.left : H) ∧
      Ideal.span {b} = v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) := by
  have he := congrArg Units.val hz
  change (toPrincipalIdeal (𝓞 H) H z.left : FractionalIdeal (𝓞 H)⁰ H) =
    FractionalIdeal.extendedHom H (𝓞 H) (FractionalIdeal.mk0 F (primeIdeal v)).val at he
  rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, FractionalIdeal.extendedHom_coeIdeal_eq_map] at he
  change _ = ((v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) : Ideal (𝓞 H)) :
    FractionalIdeal (𝓞 H)⁰ H) at he
  have hm : (z.left : H) ∈
      ((v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) : Ideal (𝓞 H)) : FractionalIdeal (𝓞 H)⁰ H) := by
    rw [← he]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨b, _, hb⟩ := (FractionalIdeal.mem_coeIdeal _).mp hm
  refine ⟨b, hb, ?_⟩
  rw [← FractionalIdeal.coeIdeal_inj (K := H),
    FractionalIdeal.coeIdeal_span_singleton, hb]
  exact he

open scoped IsMulCommutative in
private theorem prime_pair_data (g : Ground F H)
    (a : Fin r → FI F) (p : Fin r → Pairs)
    (ha : ∀ i, g.artin (ClassGroup.mk F (a i)) = (p i).right)
    (hp : ∀ i, toPrincipalIdeal (𝓞 H) H (p i).left = mapFractionalUnits (algebraMap F H) (a i))
    (t : HeightOneSpectrum (𝓞 F) → Fˣ) (k : HeightOneSpectrum (𝓞 F) → Fin r → ℤ)
    (ht : ∀ v, FractionalIdeal.mk0 F (primeIdeal v) =
      toPrincipalIdeal (𝓞 F) F (t v) * ∏ i, a i ^ k v i)
    (v : HeightOneSpectrum (𝓞 F)) :
    let z : Pairs := SemidirectProduct.inl (Units.map (algebraMap F H).toMonoidHom (t v)) *
      (List.ofFn (fun i ↦ (p i) ^ k v i)).prod
    (∃ b : 𝓞 H, (b : H) = (z.left : H) ∧
      Ideal.span {b} = v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))) ∧
      z.right = g.sigma (primeIdeal v) := by
  let _ : IsAbelianGalois F H := g.abelian
  let N := extendedPairSubgroup (F := F) (H := H)
  let f (i : Fin r) : N := ⟨(p i, a i), hp i⟩
  let t₀ : N :=
    ⟨(SemidirectProduct.inl (Units.map (algebraMap F H).toMonoidHom (t v)),
        toPrincipalIdeal (𝓞 F) F (t v)),
      (mapFractionalUnits_principal (algebraMap F H) (t v)).symm⟩
  let u := t₀ * (List.ofFn (fun i ↦ f i ^ k v i)).prod
  have hf : u.val.1 = SemidirectProduct.inl (Units.map (algebraMap F H).toMonoidHom (t v)) *
      (List.ofFn (fun i ↦ (p i) ^ k v i)).prod := by
    let f₁ := (MonoidHom.fst Pairs (FI F)).comp N.subtype
    change f₁ u = _
    rw [map_mul, map_list_prod, List.map_ofFn]
    rfl
  have hs : u.val.2 = FractionalIdeal.mk0 F (primeIdeal v) := by
    let f₂ := (MonoidHom.snd Pairs (FI F)).comp N.subtype
    change f₂ u = _
    rw [map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn, ht]
    simp only [Function.comp_apply, map_zpow]
    rfl
  have he : toPrincipalIdeal (𝓞 H) H u.val.1.left =
      mapFractionalUnits (algebraMap F H) (FractionalIdeal.mk0 F (primeIdeal v)) := by
    have he := u.property
    change toPrincipalIdeal (𝓞 H) H u.val.1.left = _ at he
    exact he.trans (congrArg _ hs)
  refine ⟨by rw [← hf]; exact integral_pair_left u.val.1 v he, ?_⟩
  let ψ := g.artin.toMonoidHom.comp (ClassGroup.mk F)
  have hσ : (SemidirectProduct.rightHom : Pairs →* Gal(H/F))
      ((List.ofFn (fun i ↦ (p i) ^ k v i)).prod) = ψ (∏ i, a i ^ k v i) := by
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn, map_prod]
    simp only [Function.comp_apply, map_zpow, ψ, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, ha, SemidirectProduct.rightHom_eq_right]
    exact Finset.prod_congr rfl fun i _ ↦
      map_zpow (SemidirectProduct.rightHom : Pairs →* Gal(H/F)) (p i) (k v i)
  change (SemidirectProduct.rightHom : Pairs →* Gal(H/F)) (_ * _) =
    g.artin (ClassGroup.mk0 (primeIdeal v))
  rw [map_mul, SemidirectProduct.rightHom_inl, one_mul, hσ, ← ClassGroup.mk_mk0 (K := F), ht, map_mul]
  have ht₀ : ClassGroup.mk F (toPrincipalIdeal (𝓞 F) F (t v)) = 1 :=
    (ClassGroup.mk_eq_one_iff).mpr ⟨⟨(t v : F), by
      have he := coe_toPrincipalIdeal (R := 𝓞 F) (K := F) (t v)
      exact (congrArg (fun I : FractionalIdeal (𝓞 F)⁰ F ↦ (I : Submodule (𝓞 F) F)) he).trans
        (FractionalIdeal.coeToSubmodule_spanSingleton (𝓞 F)⁰ (t v : F))⟩⟩
  rw [ht₀, one_mul]
  rfl

end FractionalPairs

open scoped IsMulCommutative in
/-- Paper: Complete Proof of Proposition III.1.3.1.2, p. 239. For any prime representatives (III.1.3.3.6)
uses integer powers in the semidirect product. One coherent family realizes all the
resulting pairs for the chosen factorizations. -/
theorem primePairs_of_factorizations (g : Ground F H) (q : CyclicFactors (Gal(H/F)) r)
    (a : Fin r → FI F) (p : Fin r → Pairs)
    (ha : ∀ i, g.artin (ClassGroup.mk F (a i)) = q.generator i)
    (hp : ∀ i, (p i).right = q.generator i ∧ toPrincipalIdeal (𝓞 H) H (p i).left =
      Units.map (FractionalIdeal.extendedHom H (𝓞 H)).toMonoidHom (a i))
    (hc : ∀ i j, Commute (p i) (p j))
    (t : HeightOneSpectrum (𝓞 F) → Fˣ) (k : HeightOneSpectrum (𝓞 F) → Fin r → ℤ)
    (ht : ∀ v, FractionalIdeal.mk0 F (primeIdeal v) =
      toPrincipalIdeal (𝓞 F) F (t v) * ∏ i, a i ^ k v i) :
    ∃ c : CoherentGenerators g, ∀ v,
      let z : Pairs := SemidirectProduct.inl (Units.map (algebraMap F H).toMonoidHom (t v)) *
        (List.ofFn (fun i ↦ (p i) ^ k v i)).prod
      (z.left : H) = (c.pi v : H) ∧ z.right = g.sigma (primeIdeal v) := by
  classical
  let z (v : HeightOneSpectrum (𝓞 F)) : Pairs :=
    SemidirectProduct.inl (Units.map (algebraMap F H).toMonoidHom (t v)) *
      (List.ofFn (fun i ↦ (p i) ^ k v i)).prod
  have h (v) := prime_pair_data g a p (fun i ↦ (ha i).trans (hp i).1.symm)
    (fun i ↦ (hp i).2) t k ht v
  choose b hb using fun v ↦ (h v).1
  have hcomm (v w) : Commute (z v) (z w) := by
    have ht' (v) (q : Pairs) :
        Commute (SemidirectProduct.inl (Units.map (algebraMap F H).toMonoidHom (t v)) : Pairs) q := by
      apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, map_one, MulAut.one_apply]
        have he : q.right • Units.map (algebraMap F H).toMonoidHom (t v) =
            Units.map (algebraMap F H).toMonoidHom (t v) :=
          Units.ext (q.right.commutes (t v : F))
        change _ = q.left * (q.right • Units.map (algebraMap F H).toMonoidHom (t v))
        rw [he, mul_comm]
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, mul_one]
    refine (ht' v _).mul_left ?_
    refine (Commute.list_prod_left _ _ fun q hq ↦ ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    refine ((ht' w _).symm).mul_right (Commute.list_prod_right _ _ fun q hq ↦ ?_)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact ((hc i j).zpow_left _).zpow_right _
  refine ⟨{ pi := b, generates := fun v ↦ (hb v).2, commute := fun v w ↦ ?_ }, ?_⟩
  · apply RingOfIntegers.ext
    have hm := congrArg (fun a : Pairs ↦ (a.left : H)) (hcomm v w).eq
    have hv : (z v).right = g.sigma (primeIdeal v) := (h v).2
    have hw : (z w).right = g.sigma (primeIdeal w) := (h w).2
    change ((z v).left : H) * (z v).right ((z w).left : H) =
      ((z w).left : H) * (z w).right ((z v).left : H) at hm
    rw [hv, hw, ← (hb v).1, ← (hb w).1] at hm
    exact hm
  · exact fun v ↦ ⟨(hb v).1.symm, (h v).2⟩

-- Preserve the original named instance and its position before the algebra instance.
omit [NumberField H] [Algebra F H] in
variable [baseNumberField : NumberField H] [Algebra F H] in
/-- Paper: Complete Proposition III.1.3.1.2, p. 239; proof pp. 15–16. Every ordinary Hilbert ground admits one
simultaneous family of generators. -/
theorem coherentGenerators_nonempty (g : Ground F H) : Nonempty (CoherentGenerators g) := by
  obtain ⟨r, q, A, hA⟩ := exists_cyclicIdealRepresentatives g
  let a (i : Fin r) := FractionalIdeal.mk0 F (A i)
  have ha (i : Fin r) : g.artin (ClassGroup.mk F (a i)) = q.generator i := by
    simpa only [a, ClassGroup.mk_mk0, Ground.sigma] using hA i
  obtain ⟨b, c, p, hp, hcomm, hI⟩ := simultaneousGeneratorPairs g q a ha
  have hp' (i : Fin r) : (p i).right = q.generator i ∧
      toPrincipalIdeal (𝓞 H) H (p i).left =
        Units.map (FractionalIdeal.extendedHom H (𝓞 H)).toMonoidHom (a i) := by
    refine ⟨?_, hI i⟩
    have h := congrArg (SemidirectProduct.rightHom : Pairs →* Gal(H/F)) (hp i)
    simpa only [map_mul, map_inv, SemidirectProduct.rightHom_inl, inv_one, one_mul,
      mul_one, SemidirectProduct.rightHom_eq_right] using h
  obtain ⟨t, k, ht⟩ := exists_primeFactorizations g q a ha
  obtain ⟨c', _⟩ := primePairs_of_factorizations g q a p ha hp' hcomm t k ht
  exact ⟨c'⟩

section DescendedNorm

private theorem normParameter_span {g : Ground F H} (c : CoherentGenerators g)
    (v : HeightOneSpectrum (𝓞 F)) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    Ideal.span {ξ} = v.asIdeal ^ orderOf (g.sigma (primeIdeal v)) := by
  obtain ⟨η, hη, hs⟩ := normParameter_descends c v
  exact (congrArg (fun z : 𝓞 F ↦ Ideal.span {z})
    (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H) (hξ.trans hη.symm))).trans hs

private theorem frobenius_order_eq_inertiaDeg (g : Ground F H)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    orderOf (g.sigma (primeIdeal v)) = w.asIdeal.inertiaDeg (𝓞 F) := by
  let _ := hw
  let _ := v.isMaximal
  let _ := w.isMaximal
  let _ := g.unramified w
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let _ : Field (𝓞 H ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Finite (𝓞 H ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 H ⧸ w.asIdeal)
  let σ := g.sigma (primeIdeal v)
  let f := RingOfIntegers.mapAlgEquiv σ
  let π := Ideal.Quotient.mk w.asIdeal
  have hf : f.toAlgHom.IsArithFrobAt w.asIdeal := g.arithmetic v w hw
  have he (x : 𝓞 H) : π (f x) = τ (π x) := by
    have h := hf.mk_apply x
    rw [← Ideal.over_def w.asIdeal v.asIdeal, Nat.card_eq_fintype_card] at h
    exact h
  have hpow (n : ℕ) (x : 𝓞 H) : π (RingOfIntegers.mapAlgEquiv (σ ^ n) x) = (τ ^ n) (π x) := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, pow_zero]
      rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply]
      change π (f (RingOfIntegers.mapAlgEquiv (σ ^ n) x)) = _
      rw [he, ih]
  have hσ (n : ℕ) (h : σ ^ n = 1) : τ ^ n = 1 := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← hpow, h]
    rfl
  have hτ (n : ℕ) (h : τ ^ n = 1) : σ ^ n = 1 := by
    let f' := RingOfIntegers.mapAlgEquiv (σ ^ n * σ)
    have hf' : f'.toAlgHom.IsArithFrobAt w.asIdeal := by
      intro x
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_pow]
      change π (RingOfIntegers.mapAlgEquiv (σ ^ n) (f x)) = _
      rw [hpow, h]
      exact hf.mk_apply x
    have hcompl : w.asIdeal.primeCompl ≤ (𝓞 H)⁰ := by
      intro y hy
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun hy₀ ↦ hy (hy₀ ▸ w.asIdeal.zero_mem))
    have hf'' := hf'.eq_of_isUnramifiedAt hf hcompl
    have hff : (σ ^ n * σ).toRingHom = σ.toRingHom := by
      apply IsLocalization.ringHom_ext ((𝓞 H)⁰)
      exact RingHom.ext fun y ↦ congrArg (fun u : (𝓞 H) →ₐ[𝓞 F] (𝓞 H) ↦ (u y : H)) hf''
    have hmul : σ ^ n * σ = σ := AlgEquiv.ext fun x ↦ DFunLike.congr_fun hff x
    exact mul_right_cancel (hmul.trans (one_mul σ).symm)
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal,
    ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  exact Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.mpr (hτ _ (pow_orderOf_eq_one τ)))
    (orderOf_dvd_iff_pow_eq_one.mpr (hσ _ (pow_orderOf_eq_one σ)))

end DescendedNorm

/-- Paper: Complete §III.1.3.3. At every prime above v the relative ideal norm is generated
by the same descended norm parameter. -/
theorem relNorm_prime_of_coherent {g : Ground F H} (c : CoherentGenerators g)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    Ideal.relNorm (𝓞 F) w.asIdeal = Ideal.span {ξ} := by
  let _ := hw
  let _ := v.isMaximal
  let _ := w.isMaximal
  rw [Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal v.asIdeal, normParameter_span c v ξ hξ,
    frobenius_order_eq_inertiaDeg g v w hw]

/-- Paper: Complete §III.1.3.3. A unit change of generator acts on both the invertible residue
and each selected real sign through the same base unit. -/
theorem normParameter_residue_signs {g : Ground F H} (c : CoherentGenerators g)
    (v : HeightOneSpectrum (𝓞 F)) (I : (Ideal (𝓞 F))⁰) (hv : ¬ v.asIdeal ∣ I.val)
    (S : Set {w : InfinitePlace F // w.IsReal}) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) (ε : (𝓞 F)ˣ) :
    IsUnit (Ideal.Quotient.mk I.val ξ) ∧
      Ideal.Quotient.mk I.val (ε * ξ) = Ideal.Quotient.mk I.val ε * Ideal.Quotient.mk I.val ξ ∧
      ∀ w ∈ S, let e := InfinitePlace.embedding_of_isReal w.property
               SignType.sign (e (((ε : 𝓞 F) * ξ : 𝓞 F) : F)) =
                 SignType.sign (e (ε : 𝓞 F)) * SignType.sign (e ξ) := by
  refine ⟨?_, (Ideal.Quotient.mk I.val).map_mul _ _, ?_⟩
  · have htop : Ideal.span {ξ} ⊔ I.val = ⊤ := by
      by_contra h
      obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ h
      let _ := hJ
      have hpow : v.asIdeal ^ orderOf (g.sigma (primeIdeal v)) ≤ J := by
        rw [← normParameter_span c v ξ hξ]
        exact le_sup_left.trans hle
      have he := v.isMaximal.eq_of_le hJ.ne_top (Ideal.IsPrime.le_of_pow_le hpow)
      exact hv (Ideal.dvd_iff_le.mpr (he ▸ le_sup_right.trans hle))
    have hmem : (1 : 𝓞 F) ∈ Ideal.span {ξ} ⊔ I.val := htop ▸ Submodule.mem_top
    obtain ⟨a, b, hb, he⟩ := Ideal.mem_span_singleton_sup.mp hmem
    have h := congrArg (Ideal.Quotient.mk I.val) he
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero, map_one, mul_comm] at h
    exact IsUnit.of_mul_eq_one _ h
  · intro w _
    dsimp only
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, sign_mul]

/-- Paper: Complete Definitions III.1.3.1.1 and III.1.3.1.4, pp. 239, 240. The ordinary rational tower and a prime of norm two
jointly realize the ground, coherence unit, cyclic product and descended norm hypotheses. -/
theorem rationalPrincipalizerTower :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (_ : CyclicFactors (Gal(ℚ/ℚ)) 0), v.asIdeal.absNorm = 2 ∧ c.pi v = 2 ∧
      (∀ t, c.toPrimeGenerators.commutationUnit g v t = 1) ∧
      normParameter g v ⟨c.pi v, c.generates v⟩ = 2 := by
  obtain ⟨g, c, hgen, hnorm, _⟩ := rationalExample
  let J : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let _ : J.IsPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  let e := Rat.ringOfIntegersEquiv.symm
  let I : Ideal (𝓞 ℚ) := Ideal.map e J
  have hI : I = Ideal.span {(2 : 𝓞 ℚ)} := by
    change Ideal.map e (Ideal.span {(2 : ℤ)}) = _
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨I, Ideal.map_isPrime_of_equiv (I := J) e, by
    rw [hI]
    exact fun h ↦ two_ne_zero (Ideal.span_singleton_eq_bot.mp h)⟩
  have hrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
    let e' : 𝓞 ℚ ≃ₗ[ℤ] ℤ := AddEquiv.toIntLinearEquiv Rat.ringOfIntegersEquiv.toAddEquiv
    rw [LinearEquiv.finrank_eq e', Module.finrank_self]
  have htwo : v.asIdeal.absNorm = 2 := by
    change I.absNorm = 2
    rw [hI, show (2 : 𝓞 ℚ) = ((2 : ℕ) : 𝓞 ℚ) from rfl, Ideal.absNorm_span_natCast,
      hrank, pow_one]
  have hpi : c.pi v = 2 := by rw [hgen, htwo]; rfl
  let _ : Subsingleton Gal(ℚ/ℚ) := ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    have hs := σ.commutes x
    have ht := τ.commutes x
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hs ht
    rw [hs, ht]⟩
  let _ : Unique Gal(ℚ/ℚ) := uniqueOfSubsingleton 1
  let q : CyclicFactors (Gal(ℚ/ℚ)) 0 := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, MulEquiv.ofUnique⟩
  have hc := (PrimeGenerators.coherent_iff c.toPrimeGenerators g).mp ⟨c, rfl⟩
  exact ⟨g, c, v, q, htwo, hpi, hc v, (hnorm v).trans hpi⟩

section QuadraticExample

section FortyArithmetic

open Polynomial TauCeti.Multiquadratic TauCeti.ClassFieldTheory

private theorem forty_squarefree : Squarefree (10 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr
    ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 5).squarefree⟩

-- The prime discriminants 8 and 5 give a real square root of 2 in the genus field.
open scoped ComplexOrder in
private theorem forty_real_root (hd : Squarefree (10 : ℤ)) :
    ∃ b : candidateGenusFieldReal hd, b ^ 2 = 2 := by
  have hset : genusPrimeDiscriminants hd = {8, 5} := by
    apply genusPrimeDiscriminants_eq
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact isPrimeDiscriminant_eight
      · rw [Finset.mem_singleton.mp hp]
        simpa [oddPrimeDiscriminant_of_mod_four_eq_one (by decide : 5 % 4 = 1)] using
          isPrimeDiscriminant_oddPrimeDiscriminant (p := 5) (by decide) (by decide)
    · rw [Finset.prod_pair (by decide : (8 : ℤ) ≠ 5),
        fundamentalDiscriminant_of_mod_four_ne_one (by decide : (10 : ℤ) % 4 ≠ 1)]
      norm_num
  let p : {p // p ∈ genusPrimeDiscriminants hd} := ⟨8, hset.symm ▸ Finset.mem_insert_self _ _⟩
  let b := candidateGenusFieldGen hd p
  have hb : b ^ 2 = 2 := by
    rw [candidateGenusFieldGen_sq, show p.val = 8 from rfl, primeDiscriminantRadicand_eight]
    norm_num
  have hm : b ∈ candidateGenusFieldReal hd := by
    rw [mem_candidateGenusFieldReal_iff]
    intro φ
    apply Complex.conj_eq_iff_im.mpr
    apply Complex.sq_nonneg_iff.mp
    rw [← map_pow, hb, map_ofNat]
    exact zero_le_two
  exact ⟨⟨b, hm⟩, Subtype.ext hb⟩

private theorem forty_model :
    ∃ (K E : Type) (_ : Field K) (_ : NumberField K) (_ : Field E) (_ : NumberField E)
      (_ : Algebra K E) (_ : IsAbelianGalois K E) (z : 𝓞 K) (b : E),
      minpoly ℤ z = X ^ 2 - C 10 ∧ Algebra.adjoin ℚ {(z : K)} = ⊤ ∧ b ^ 2 = 2 ∧
      (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ∧
      IsUnramifiedAtInfinitePlaces K E := by
  let E := candidateGenusFieldReal forty_squarefree
  let x := candidateGenusFieldRealBaseRoot forty_squarefree (by decide)
  let K := IntermediateField.adjoin ℚ ({x} : Set E)
  have hns := not_isSquare_intCast_of_squarefree_of_ne_one forty_squarefree (by decide)
  have : Algebra.IsQuadraticExtension ℚ K :=
    ⟨finrank_adjoin_candidateGenusFieldRealBaseRoot forty_squarefree hns (by decide)⟩
  let y : K := ⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x)⟩
  have hy : y ^ 2 = algebraMap ℚ K ((10 : ℤ) : ℚ) :=
    Subtype.ext (candidateGenusFieldRealBaseRoot_sq forty_squarefree (by decide))
  have hirr : y ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨r, hr⟩
    apply hns
    refine ⟨r, (algebraMap ℚ K).injective ?_⟩
    rw [map_mul, hr, ← pow_two, hy]
  obtain ⟨z, hz, hgen⟩ := exists_gen_of_sq_eq_intCast (n := 10) (z := y)
    (by rw [hy]; norm_num) hirr
  obtain ⟨b, hb⟩ := forty_real_root forty_squarefree
  refine ⟨K, E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsAbelianGalois.tower_top ℚ K E, z, b, hz, hgen, hb,
    fun w ↦ ?_, IsTotallyReal.isUnramifiedAtInfinitePlaces⟩
  exact isUnramifiedIn_candidateGenusFieldReal forty_squarefree (by decide)
    (w.asIdeal.under (𝓞 K)) w.asIdeal w.isPrime ⟨rfl⟩

private theorem forty_integral_root {K : Type} [Field K] (x : K) (hx : x ^ 2 = 2) :
    ∃ t : 𝓞 K, t ^ 2 = 2 := by
  have he : x ^ 2 = algebraMap ℤ K (2 : ℤ) := by rw [hx, map_ofNat]
  exact ⟨integralSqrt he, by rw [integralSqrt_sq, map_ofNat]⟩

-- The universal property of the ordinary Hilbert field places the root in that field.
private theorem forty_hilbert {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E] (b : E) (hb : b ^ 2 = 2)
    (hu : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hi : IsUnramifiedAtInfinitePlaces K E) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Ground K L)
      (t : 𝓞 L), t ^ 2 = 2 := by
  let j : E →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have hj := (fieldRange_le_hilbertClassField_iff j).mpr ⟨hu, hi⟩
  let t : hilbertClassField K := ⟨j b, hj ⟨b, rfl⟩⟩
  have ht : t ^ 2 = 2 := by
    apply (hilbertClassField K).val.injective
    rw [map_pow, map_ofNat]
    exact (map_pow j b 2).symm.trans ((congrArg j hb).trans (by rw [map_ofNat]))
  obtain ⟨u, hu'⟩ := forty_integral_root t ht
  refine ⟨hilbertClassField K, inferInstance, inferInstance, inferInstance,
    ⟨inferInstance, isUnramifiedAt_hilbertClassField K, inferInstance,
      hilbertClassArtinEquiv K, ?_⟩, u, hu'⟩
  intro v w hw
  have : w.asIdeal.LiesOver (primeIdeal v).val := hw
  exact isArithFrobAt_hilbertClassArtinEquiv_mk0 (primeIdeal v) w.asIdeal

private theorem forty_nonprincipal {z : 𝓞 F} (hz : minpoly ℤ z = X ^ 2 - C 10)
    (hgen : Algebra.adjoin ℚ {(z : F)} = ⊤) (P : Ideal (𝓞 F)) (hp : P.absNorm = 2) :
    ¬ P.IsPrincipal := by
  intro h
  let y := Submodule.IsPrincipal.generator P
  have hy : (Algebra.norm ℤ y).natAbs = 2 := by
    have hy : Ideal.span {y} = P := Submodule.IsPrincipal.span_singleton_generator P
    rw [← Ideal.absNorm_span_singleton, hy, hp]
  obtain ⟨r, s, he⟩ := exists_sq_sub_mul_sq_eq_norm_of_mod_four_ne_one hz hgen
    forty_squarefree (by decide) y
  have hn : ∀ t : ZMod 5, t ^ 2 ≠ 2 ∧ t ^ 2 ≠ -2 := by decide
  rw [← he, Int.natAbs_eq_iff] at hy
  rcases hy with h | h
  · have hm := congrArg (fun n : ℤ ↦ (n : ZMod 5)) h
    norm_num at hm
    rw [show (10 : ZMod 5) = 0 by decide, zero_mul, sub_zero] at hm
    exact (hn r).1 hm
  · have hm := congrArg (fun n : ℤ ↦ (n : ZMod 5)) h
    norm_num at hm
    rw [show (10 : ZMod 5) = 0 by decide, zero_mul, sub_zero] at hm
    exact (hn r).2 hm

-- A norm-three ideal divides one of the two conjugates of norm minus six.
private theorem forty_three {z : 𝓞 F} (hz : minpoly ℤ z = X ^ 2 - C 10)
    (hgen : Algebra.adjoin ℚ {(z : F)} = ⊤) (I : Ideal (𝓞 F)) (hi : I.absNorm = 3) :
    ∃ J : Ideal (𝓞 F), J.absNorm = 2 ∧ (I * J).IsPrincipal := by
  have hpr := Ideal.isPrime_of_irreducible_absNorm (I := I) (by rw [hi]; exact Nat.prime_three)
  have h3 : (3 : 𝓞 F) ∈ I := by simpa only [hi, Nat.cast_ofNat] using I.absNorm_mem
  have hprod : (2 + z) * (2 - z) ∈ I := by
    rw [← sq_sub_sq, gen_sq hz, map_ofNat]
    convert I.mul_mem_left (-2) h3 using 1
    ring
  obtain ⟨a, ha, hn⟩ : ∃ a : 𝓞 F, a ∈ I ∧ Algebra.norm ℤ a = -6 := by
    rcases hpr.mem_or_mem hprod with h | h
    · refine ⟨_, h, ?_⟩
      simpa using TauCeti.NumberField.norm_int_add_mul_gen hz hgen 1 2
    · refine ⟨_, h, ?_⟩
      simpa [sub_eq_add_neg] using TauCeti.NumberField.norm_int_add_mul_gen hz hgen (-1) 2
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr (I.span_singleton_le_iff_mem.mpr ha)
  refine ⟨J, ?_, ⟨a, hJ.symm⟩⟩
  have he := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_singleton, hn, map_mul, hi] at he
  change 6 = 3 * J.absNorm at he
  omega

private theorem forty_classes {z : 𝓞 F} (hz : minpoly ℤ z = X ^ 2 - C 10)
    (hgen : Algebra.adjoin ℚ {(z : F)} = ⊤) (hd : discr F = 40)
    (hr : 2 ∈ ramifiedPrimes F) (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(2 : ℤ)})] (c : ClassGroup (𝓞 F)) :
    c = 1 ∨ c = ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_prime_of_liesOver Nat.prime_two P⟩ := by
  have hf := finrank_rat_eq_two hz hgen
  have hc := InfinitePlace.nrComplexPlaces_eq_zero_of_zero_lt_discr
    (K := F) (by omega) (by omega)
  obtain ⟨I, rfl, hI⟩ := exists_ideal_in_class_of_norm_le c
  have hlt : (I.val.absNorm : ℝ) < 4 := by
    refine hI.trans_lt ?_
    rw [minkowskiNormBound, hc, hf, hd]
    have hs : Real.sqrt 40 < 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    norm_num
    linarith
  have hlt' : I.val.absNorm < 4 := by exact_mod_cast hlt
  have hpos := Ideal.absNorm_pos_of_nonZeroDivisors I
  rcases (by omega : I.val.absNorm = 1 ∨ I.val.absNorm = 2 ∨ I.val.absNorm = 3) with h | h | h
  · left
    apply (ClassGroup.mk0_eq_one_iff I.property).mpr
    rw [Ideal.absNorm_eq_one_iff.mp h]
    infer_instance
  · exact Or.inr (congrArg ClassGroup.mk0 (Subtype.ext
      (TauCeti.NumberField.eq_of_absNorm_eq_of_mem_ramifiedPrimes hf hr P I.val h)))
  · obtain ⟨J, hJ, hIJ⟩ := forty_three hz hgen I.val h
    rw [TauCeti.NumberField.eq_of_absNorm_eq_of_mem_ramifiedPrimes hf hr P J hJ] at hIJ
    right
    let p := (⟨P, mem_nonZeroDivisors_of_prime_of_liesOver Nat.prime_two P⟩ : (Ideal (𝓞 F))⁰)
    have hp : ClassGroup.mk0 p ^ 2 = 1 := classGroupMk0_sq_eq_one_of_mem_ramifiedPrimes hf hr P
    have hm : ClassGroup.mk0 I * ClassGroup.mk0 p = 1 := by
      rw [← map_mul]
      exact (ClassGroup.mk0_eq_one_iff (I * p).property).mpr hIJ
    exact mul_right_cancel (hm.trans ((pow_two _).symm.trans hp).symm)

private theorem forty_frobenius (g : Ground F H) (v : HeightOneSpectrum (𝓞 F))
    (hn : ¬ v.asIdeal.IsPrincipal)
    (hc : ∀ c : ClassGroup (𝓞 F), c = 1 ∨ c = ClassGroup.mk0 (primeIdeal v))
    (b : 𝓞 H) (hb : b ^ 2 = 2)
    (hs : Ideal.span {b} = v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))) :
    ∃ e : Gal(H/F) ≃* Multiplicative (ZMod 2),
      e (g.sigma (primeIdeal v)) = Multiplicative.ofAdd 1 ∧
      RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) b = -b := by
  let := g.abelian
  let σ := g.sigma (primeIdeal v)
  have hσ : σ ≠ 1 := fun h ↦ hn ((ClassGroup.mk0_eq_one_iff (primeIdeal v).property).mp
    (g.artin.injective (h.trans g.artin.map_one.symm)))
  have hcases (τ : Gal(H/F)) : τ = 1 ∨ τ = σ := by
    obtain ⟨c, rfl⟩ := g.artin.surjective τ
    rcases hc c with rfl | rfl
    · exact Or.inl g.artin.map_one
    · exact Or.inr rfl
  have hcard : Nat.card Gal(H/F) = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨1, σ, hσ.symm, Set.eq_univ_of_forall fun τ ↦ ?_⟩
    exact hcases τ
  let e : Gal(H/F) ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq hcard (by rw [Nat.card_eq_fintype_card]; decide)
  refine ⟨e, ?_, ?_⟩
  · have he : e σ ≠ 1 := fun h ↦ hσ (e.injective (h.trans e.map_one.symm))
    exact (by decide : ∀ t : Multiplicative (ZMod 2), t ≠ 1 → t = Multiplicative.ofAdd 1) _ he
  · have he : RingOfIntegers.mapAlgEquiv σ b ^ 2 = b ^ 2 := by
      rw [← map_pow, hb, map_ofNat]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left fun h ↦ ?_
    have hfix (τ : Gal(H/F)) : τ (b : H) = b := by
      rcases hcases τ with rfl | rfl
      · rfl
      · exact congrArg (algebraMap (𝓞 H) H) h
    obtain ⟨t, ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
    let u : 𝓞 F := ⟨t, (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := H)).mp
      (ht.symm ▸ b.property)⟩
    have hu : algebraMap (𝓞 F) (𝓞 H) u = b := RingOfIntegers.coe_injective ht
    apply hn
    refine ⟨u, Ideal.map_injective_of_faithfullyFlat (B := 𝓞 H) ?_⟩
    rw [Ideal.map_span, Set.image_singleton, hu, hs]

end FortyArithmetic

/-- Paper: ADIII Lemma B.34 and the dyadic calculation, p. 65. In the discriminant-forty
field the prime above two represents the nontrivial class. Its extension has the
single generator √2, on which arithmetic Frobenius acts by negation. -/
private theorem discriminantForty_ground :
    ∃ (F H : Type) (_ : Field F) (_ : NumberField F) (_ : Field H) (_ : NumberField H)
      (_ : Algebra F H) (g : Ground F H) (v : HeightOneSpectrum (𝓞 F))
      (e : Gal(H/F) ≃* Multiplicative (ZMod 2)) (z : F) (b : 𝓞 H),
      z ^ 2 = 10 ∧ Algebra.adjoin ℚ {z} = ⊤ ∧ v.asIdeal.absNorm = 2 ∧
      e (g.sigma (primeIdeal v)) = Multiplicative.ofAdd 1 ∧
      Ideal.span {b} = v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ∧ b ^ 2 = 2 ∧
      RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) b = -b := by
  obtain ⟨K, E, _, _, _, _, _, _, z, b, hz, hgen, hb, hu, hi⟩ := forty_model
  obtain ⟨L, _, _, _, g, t, ht⟩ := forty_hilbert b hb hu hi
  have hf := finrank_rat_eq_two hz hgen
  have hd : discr K = 40 := by
    rw [discr_eq_four_mul_of_mod_four_ne_one hz hgen forty_squarefree (by decide)]
    norm_num
  have hr : 2 ∈ ramifiedPrimes K := by
    rw [mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two, hd]
    norm_num
  let _ : (Ideal.span {(2 : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  obtain ⟨P, hP, hp⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(2 : ℤ)} : Ideal ℤ).primesOver (𝓞 K)))
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(2 : ℤ)}) (by norm_num) P⟩
  have hv := absNorm_eq_of_mem_ramifiedPrimes hf hr P
  have hs : Ideal.span {t} = v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) :=
    (TauCeti.NumberField.map_eq_span_singleton_of_mem_ramifiedPrimes hf hr P _
      (b := t) (by rw [ht, Nat.cast_ofNat])).symm
  obtain ⟨e, he, hσ⟩ := forty_frobenius g v (forty_nonprincipal hz hgen P hv)
    (forty_classes hz hgen hd hr P) t ht hs
  exact ⟨K, L, _, _, _, _, _, g, v, e, z, t, (coe_gen_sq hz).trans (by norm_num), hgen,
    hv, he, hs, ht, hσ⟩

open scoped IsMulCommutative in
private theorem coherent_with_cyclic_generator (g : Ground F H) (q : CyclicFactors (Gal(H/F)) 1)
    (v : HeightOneSpectrum (𝓞 F)) (hv : g.sigma (primeIdeal v) = q.generator 0)
    (b : 𝓞 H) (hspan : Ideal.span {b} = v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))) :
    ∃ c : CoherentGenerators g, c.pi v = b := by
  classical
  let _ : IsAbelianGalois F H := g.abelian
  let a : Fin 1 → FI F := fun _ ↦ FractionalIdeal.mk0 F (primeIdeal v)
  have ha (i) : g.artin (ClassGroup.mk F (a i)) = q.generator i := by
    rw [Subsingleton.elim i 0]
    exact (congrArg g.artin (ClassGroup.mk_mk0 F _)).trans hv
  have hne : (b : H) ≠ 0 := by
    intro hz
    have hb : b = 0 := RingOfIntegers.ext hz
    rw [hb, Ideal.span_singleton_zero] at hspan
    exact v.ne_bot ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H))).mp hspan.symm)
  let B := Units.mk0 (b : H) hne
  let p : Fin 1 → Pairs := fun _ ↦ ⟨B, q.generator 0⟩
  have hp (i) : (p i).right = q.generator i ∧ toPrincipalIdeal (𝓞 H) H (p i).left =
      Units.map (FractionalIdeal.extendedHom H (𝓞 H)).toMonoidHom (a i) := by
    refine ⟨congrArg q.generator (Subsingleton.elim 0 i), Units.ext ?_⟩
    change (toPrincipalIdeal (𝓞 H) H B).val = FractionalIdeal.extendedHom H (𝓞 H) (a i).val
    rw [coe_toPrincipalIdeal, show (a i).val = _ from FractionalIdeal.coe_mk0 F (primeIdeal v),
      FractionalIdeal.extendedHom_coeIdeal_eq_map]
    exact (FractionalIdeal.coeIdeal_span_singleton (P := H) b).symm.trans
      (congrArg (fun I : Ideal (𝓞 H) ↦ (I : FractionalIdeal (𝓞 H)⁰ H)) hspan)
  obtain ⟨t, k, ht⟩ := exists_primeFactorizations g q a ha
  -- At the prescribed prime use its own representative to the first power.
  let t' := Function.update t v 1
  let k' := Function.update k v (fun _ ↦ (1 : ℤ))
  have ht' (w) : FractionalIdeal.mk0 F (primeIdeal w) =
      toPrincipalIdeal (𝓞 F) F (t' w) * ∏ i, a i ^ k' w i := by
    by_cases hw : w = v
    · subst w
      simp only [t', k', Function.update_self, map_one, Fin.prod_univ_one, zpow_one, one_mul, a]
    · simpa only [t', k', Function.update_of_ne hw] using ht w
  obtain ⟨c, hc⟩ := primePairs_of_factorizations g q a p ha hp (fun _ _ ↦ Commute.refl _) t' k' ht'
  refine ⟨c, RingOfIntegers.ext ?_⟩
  have h := (hc v).1
  simpa only [t', k', Function.update_self, map_one, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, zpow_one, one_mul, p, B, Units.val_mk0] using h.symm

end QuadraticExample

/-- Paper: Complete §III.1.3.3 and the example on p. 7. A nontrivial arithmetic test
of the common hypotheses uses F = ℚ(√10), its prime of norm two, and its ordinary
quadratic Hilbert class field. A coherent choice gives the norm parameter −2. -/
theorem quadraticPrincipalizerWitness :
    ∃ (F H L : Type) (_ : Field F) (_ : NumberField F) (_ : Field H) (_ : NumberField H)
      (_ : Field L) (_ : NumberField L) (_ : Algebra F H) (_ : Algebra H L)
      (_ : Algebra F L) (_ : IsScalarTower F H L) (g : Ground F H) (_ : Ground H L)
      (q : CyclicFactors (Gal(H/F)) 1) (v : HeightOneSpectrum (𝓞 F)) (c : CoherentGenerators g)
      (z : F), z^2 = 10 ∧ Algebra.adjoin ℚ {z} = ⊤ ∧
      v.asIdeal.absNorm = 2 ∧ q.order 0 = 2 ∧ g.sigma (primeIdeal v) = q.generator 0 ∧
      q.coordinateField 0 = ⊤ ∧ c.pi v ^ 2 = 2 ∧ normParameter g v ⟨c.pi v, c.generates v⟩ = -2 := by
  classical
  obtain ⟨F, H, _, _, _, _, _, g, v, e, z, b, hz, hF, hv, he, hspan, hb, hσ⟩ :=
    discriminantForty_ground
  let q : CyclicFactors (Gal(H/F)) 1 := ⟨fun _ ↦ 2, fun _ ↦ by decide,
    e.trans (MulEquiv.piUnique (fun _ : Fin 1 ↦ Multiplicative (ZMod 2))).symm⟩
  have hg : g.sigma (primeIdeal v) = q.generator 0 := by
    apply e.injective
    change e _ = e (e.symm _)
    rw [he, e.apply_symm_apply]
    exact (Pi.mulSingle_eq_same (M := fun _ : Fin 1 ↦ Multiplicative (ZMod 2)) 0 _).symm
  obtain ⟨c, hc⟩ := coherent_with_cyclic_generator g q v hg b hspan
  obtain ⟨L, _, _, _, ⟨h⟩⟩ := exists_ordinaryGround H
  let algFL : Algebra F L := ((algebraMap H L).comp (algebraMap F H)).toAlgebra
  let tower : IsScalarTower F H L := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨F, H, L, _, _, _, _, _, _, _, _, algFL, tower, g, h, q, v, c, z, hz, hF, hv, rfl, hg, ?_,
    by rw [hc, hb], ?_⟩
  · have hcomp : q.complement 0 = ⊥ := by
      apply le_antisymm _ bot_le
      intro s hs
      apply Subgroup.mem_bot.mpr
      apply q.coord.injective
      rw [q.coord.map_one]
      funext i
      rw [Subsingleton.elim i 0]
      exact hs
    rw [CyclicFactors.coordinateField, hcomp, IntermediateField.fixedField_bot]
  · have hord : orderOf (g.sigma (primeIdeal v)) = 2 := by
      rw [← e.orderOf_eq, he, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    simp only [normParameter, hord, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      pow_zero, pow_one, hc]
    change b * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) b = -2
    rw [hσ, mul_neg, ← pow_two, hb]

end Arithmetic

section GroundExistence

universe u

/-- Paper: Complete Proposition III.1.3.1.2, p. 239. For each number field there is an ordinary Hilbert
class field equipped with a coherent family. -/
theorem exists_ground_coherent (K : Type u) [Field K] [NumberField K] :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : Ground K L),
      Nonempty (CoherentGenerators g) := by
  obtain ⟨L, _, _, _, ⟨g⟩⟩ := exists_ordinaryGround K
  exact ⟨L, _, _, _, g, coherentGenerators_nonempty g⟩

end GroundExistence

end Masullo.ADIII
