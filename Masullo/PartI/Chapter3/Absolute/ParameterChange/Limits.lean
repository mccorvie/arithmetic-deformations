module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Orders
public import Masullo.PartI.Chapter3.QDeRham.LabelledThickenings
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Proposition I.3.5.2.2. Substitution on completed stages. -/

noncomputable section
namespace Masullo.ADII.Scholze.Parameter
open Masullo.ADII.Affine
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

section
variable {e : ℕ} {D : Type} [CommRing D] [Algebra S D] (U : ToricPresentation e D)
local notation "P₀" => P[e]
local notation "c" => algebraMap S P₀
local notation "B" => U.toAmbient.Bf U.J
local notation "iB" => algebraMap P₀ B
local notation "X" => OrderRing.localB U.toPresentation poly
local notation "Y" => OrderRing.localD U.toPresentation poly
local notation "pair" => CompletionPair.localPolynomial U.toPresentation poly
local notation "C₀" => U.coeff

public theorem scalar_poly (s : S) :
    algebraMap Sh (coefficient U) (algebraMap S Sh s) = U.polynomial (c s) := by
  let g := ((iB).comp c).toIntAlgHom
  have hg : Ideal.span {h} ≤ (Ideal.span {parameter B}).comap g :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))
  exact (congrArg (Y).HSystem.of (AdicCompletion.mapₐ_of g hg s)).trans
    (congrArg (Y).HSystem.of ((toCompletion B).commutes (c s)))

public theorem complete :
    IsAdicComplete (Ideal.span {parameter (Y).HLimit}) (Y).HLimit := by
  let I := Ideal.span {parameter (X).HLimit}
  let T := AdicCompletion I (X).HLimit
  let φ : (Y).HLimit ≃ₐ[P₀] T := (pair).mixedEquiv.trans (X).iteratedEquiv
  have ht : IsAdicComplete I T := AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have ht' := (IsAdicComplete.map_algebraMap_iff («S» := T) I T).2 ht
  have hφ : φ (parameter (Y).HLimit) = algebraMap (X).HLimit T (parameter (X).HLimit) :=
    (φ.commutes (c h)).trans ((IsScalarTower.algebraMap_apply P₀ (X).HLimit T (c h)).symm)
  let J := Ideal.span {parameter (Y).HLimit}
  have hmap : Ideal.map φ.toRingHom J = I.map (algebraMap (X).HLimit T) := by
    dsimp only [J, I]
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    exact congrArg (fun x : T => Ideal.span {x}) hφ
  apply (IsAdicComplete.congr_ringEquiv J φ.toRingEquiv).1
  change IsAdicComplete (Ideal.map φ.toRingHom J) T
  rwa [hmap]

/-- The actual mixed quotient evaluation in both indices, including zero levels. -/
@[expose] public def proj (i : ℕ × ℕ) : C₀ →+* B ⧸ (X).mixedIdeal i :=
  (Pi.evalRingHom _ i).comp ((X).mixedLimit.val.toRingHom.comp (pair).mixedEquiv.toRingHom)

private def inc : B →+* C₀ := (Y).HSystem.of.comp (toCompletion B).toRingHom

private theorem inc_polynomial (x : P₀) : inc U (iB x) = U.polynomial x :=
  congrArg (Y).HSystem.of ((toCompletion B).commutes x)

private theorem proj_inc (i : ℕ × ℕ) (z : B) :
    proj U i (inc U z) = Ideal.Quotient.mk _ z :=
  ((pair).exists_mixedEquiv.choose_spec _ i z).mpr rfl

public theorem proj_polynomial (i : ℕ × ℕ) (x : P₀) :
    proj U i (U.polynomial x) = Ideal.Quotient.mk _ (iB x) := by
  rw [← inc_polynomial, proj_inc]

private theorem proj_ext {x y : C₀} (he : ∀ i, proj U i x = proj U i y) : x = y :=
  (pair).mixedEquiv.injective (Subtype.ext (funext he))

private theorem proj_h_zero (n : ℕ) : proj U (1,n) (U.polynomial (c h)) = 0 := by
  rw [proj_polynomial, Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.mem_sup_left
  change parameter B ∈ Ideal.span {parameter B} ^ 1
  rw [pow_one]
  exact Ideal.mem_span_singleton_self _

private theorem mem_h (x : C₀) (hx : ∀ n, proj U (1,n) x = 0) :
    x ∈ Ideal.span {parameter (Y).HLimit} := by
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let : Algebra P₀ F.limit := (F.of.comp (algebraMap P₀ U.C)).toAlgebra
  let z : (Y).HLimit := x
  change z ∈ Ideal.span {parameter (Y).HLimit}
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (Y).specialFiberEquiv.injective
  refine Eq.trans ?_ (map_zero (Y).specialFiberEquiv).symm
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val n)
  have h0 := ((pair).exists_mixedEquiv.choose_spec z (1,n) 0).mp
    (by rw [map_zero]; exact hx n)
  change Ideal.Quotient.factor _ (z.val n) = _ at h0
  rw [← ha, map_zero, map_zero] at h0
  have ha0 : a ∈ (Y).mixedIdeal (1,n) := Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hρ : (Y).rho (parameter (completed B)) = 0 := by
    obtain ⟨e₁, he⟩ := U.localRho_factors poly
    change U.localRho poly (parameter (completed B)) = 0
    rw [he, RingHom.comp_apply]
    apply (map_eq_zero_iff _ e₁.injective).mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [level, pow_one]
    exact Ideal.mem_span_singleton_self _
  have hle : (Y).mixedIdeal (1,n) ≤ (F.level n).comap (Y).rho := by
    apply sup_le
    · change Ideal.span {parameter (completed B)} ^ 1 ≤ _
      rw [pow_one]
      apply Ideal.span_singleton_le_iff_mem _ |>.mpr
      exact (congrArg (fun a => a ∈ F.level n) hρ).mpr (Ideal.zero_mem _)
    · intro b hb
      exact (congrArg (fun K : Set U.C => (Y).rho b ∈ K) ((Y).rho_image_H n)).mp ⟨b,hb,rfl⟩
  exact ((Y).exists_specialFiberEquiv.choose_spec z n a ha.symm).trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha0))



private theorem lift_unit (z : C₀) (hu : ∀ i, IsUnit (proj U i z)) : IsUnit z := by
  let w : (X).mixedLimit := ⟨fun i => ↑(hu i).unit⁻¹, by
    intro i k hik
    let g := Ideal.Quotient.factorₐ P₀ ((X).mixedIdeal_antitone hik)
    have he : g (proj U k z) = proj U i z := ((pair).mixedEquiv z).property i k hik
    apply (hu i).mul_right_inj.mp
    change proj U i z * g _ = proj U i z * _
    rw [show proj U i z * ↑(hu i).unit⁻¹ = 1 from Units.mul_inv _, ← he, ← map_mul]
    exact (congrArg g (Units.mul_inv (hu k).unit)).trans (map_one g)⟩
  let y : C₀ := (pair).mixedEquiv.symm w
  refine isUnit_of_dvd_one ⟨y, Eq.symm ?_⟩
  apply proj_ext U
  intro i
  have he : proj U i y = ↑(hu i).unit⁻¹ :=
    congrArg (fun a : (X).mixedLimit => a.val i) ((pair).mixedEquiv.apply_symm_apply w)
  rw [map_mul, he, map_one]
  exact Units.mul_inv _

/-- The ring map respects the kernels of all finite mixed evaluations. -/
public def Filtered {k : ℕ} {T : Type} [CommRing T] [Algebra S T] (V : ToricPresentation k T)
    (f : C₀ →+* V.coeff) : Prop :=
  ∀ i x, proj U i x = 0 → proj V i (f x) = 0

private theorem extend (f : B →+* C₀)
    (hf : ∀ i, (X).mixedIdeal i ≤ RingHom.ker ((proj U i).comp f)) :
    ∃ g : C₀ →+* C₀, Filtered U U g ∧ ∀ x, g (inc U x) = f x := by
  let l i := Ideal.Quotient.lift ((X).mixedIdeal i) ((proj U i).comp f)
    (fun _ hx => hf i hx)
  let a := RingHom.pi (fun i => (l i).comp (proj U i))
  have ha (x) : a x ∈ (X).mixedLimit := by
    intro i k hik
    let q := Ideal.Quotient.factorₐ P₀ ((X).mixedIdeal_antitone hik)
    have he : q (proj U k x) = proj U i x := ((pair).mixedEquiv x).property i k hik
    change q (l k (proj U k x)) = l i (proj U i x)
    rw [← he]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (proj U k x)
    rw [← hy]
    exact ((pair).mixedEquiv (f y)).property i k hik
  let g : C₀ →+* C₀ := (pair).mixedEquiv.symm.toRingHom.comp (a.codRestrict (X).mixedLimit.toSubring ha)
  have hg (i x) : proj U i (g x) = l i (proj U i x) :=
    congrArg (fun a : (X).mixedLimit => a.val i) ((pair).mixedEquiv.apply_symm_apply ⟨a x, ha x⟩)
  refine ⟨g, fun i x hx => by rw [hg, hx, map_zero], fun x => proj_ext U fun i => ?_⟩
  rw [hg, proj_inc]
  rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. Extend substitution through the mixed
quotients when the scalar denominators become units on the completed stage. -/
public theorem extend_loc (A : Type) [CommRing A]
    (hu : ∀ s ∈ scalars A, IsUnit (U.polynomial (c s)))
    (b : ℤ) (hb : b ≠ 0) (ha : IsUnit (b : A)) :
    ∃ f : C₀ →+* C₀, Filtered U U f ∧
      (∀ z, U.polynomial (c h) ∣ f z - z) ∧
      (∃ u : (C₀)ˣ, f (U.polynomial (c h)) = U.polynomial (c h) * u) ∧
      (∀ t, f (U.polynomial (MvPolynomial.X t)) = U.polynomial (MvPolynomial.X t)) ∧
      ∃ q : (C₀)ˣ, (q : C₀) = U.polynomial (c Polynomial.X) ∧
        f (U.polynomial (c Polynomial.X)) = ↑(q ^ b) := by
  let N := (invert A c).map iB
  let L := Localization N
  let j := algebraMap B L
  have hs (s : N) : IsUnit (inc U s) := by
    obtain ⟨_, x, ⟨s, hs, rfl⟩, rfl⟩ := s
    change IsUnit (inc U (iB (c s)))
    rw [inc_polynomial]
    exact hu s hs
  let l : L →+* C₀ := IsLocalization.lift hs
  have hl (x) : l (j x) = inc U x := IsLocalization.lift_eq _ _
  obtain ⟨v, hv, hv₀, ⟨w, hw⟩, hvx, q, hq, hvq⟩ := filtered U A b hb ha
  have hf (i) : (X).mixedIdeal i ≤ RingHom.ker ((proj U i).comp (l.comp v)) := by
    have hle : ((X).mixedIdeal i).map j ≤ RingHom.ker ((proj U i).comp l) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change proj U i (l (j x)) = 0
      rw [hl, proj_inc, Ideal.Quotient.eq_zero_iff_mem]
      exact hx
    exact fun _ hx => hle (hv i hx)
  obtain ⟨f, hc, hinc⟩ := extend U _ hf
  have hp (x) : f (U.polynomial x) = l (v (iB x)) :=
    (congrArg f (inc_polynomial U x).symm).trans (hinc _)
  have hlp (x) : l (j (iB x)) = U.polynomial x := (hl _).trans (inc_polynomial U x)
  refine ⟨f, hc, fun z => ?_, ⟨Units.map l.toMonoidHom w, ?_⟩, fun t => ?_,
    Units.map l.toMonoidHom q, ?_, ?_⟩
  · apply Ideal.mem_span_singleton.mp
    apply mem_h U
    intro n
    let i := (1,n)
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (proj U i z)
    have hd : proj U i (z - inc U x) = 0 := by rw [map_sub, proj_inc, hx, sub_self]
    have he := hc i _ hd
    rw [map_sub, map_sub, sub_eq_zero, hinc] at he
    obtain ⟨t, ht⟩ := hv₀ x
    have hlt := congrArg l ht
    change l (v x - j x) = l (j (iB (c h)) * t) at hlt
    rw [map_sub, map_mul, hlp, hl] at hlt
    change proj U i (f z - z) = 0
    rw [map_sub, he, RingHom.comp_apply, ← hx, ← proj_inc, ← map_sub, hlt,
      map_mul, proj_h_zero, zero_mul]
  · rw [hp]
    exact (congrArg l hw).trans ((map_mul l _ _).trans (congrArg (· * l w) (hlp _)))
  · rw [hp, hvx, hlp]
  · exact (congrArg l hq).trans (hlp _)
  · rw [hp, hvq, ← map_zpow]
    rfl
end

section Stages

private theorem unit_integer (t : Site.Stage) (n : ℤ) (hu : IsUnit (n : t.A.obj)) :
    IsUnit (n : t.ring) := by
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  obtain ⟨x, rfl⟩ := t.augmentation_surjective a
  have hnil : IsNilpotent ((n : t.ring) * x - 1) := by
    refine ⟨_, t.ker_pow _ (RingHom.mem_ker.mpr ?_)⟩
    rw [map_sub, map_mul, map_intCast, map_one, ha, sub_self]
  exact isUnit_of_mul_isUnit_left (by simpa only [sub_add_cancel] using hnil.isUnit_add_one :
    IsUnit ((n : t.ring) * x))

/-- Paper: Proposition I.3.5.2.2, p. 101. The scalar localization has no effect
on a completed stage, by the nil kernel of each finite augmentation. -/
public theorem stage_units (A : smoothRings.FullSubcategory) (V : generatingSets A.obj)
    (a : SimplexCategory) (s : S) (hs : s ∈ scalars A.obj) :
    let U := (stage A V).blocks a.len
    IsUnit (U.polynomial (algebraMap S _ s)) := by
  intro U
  apply lift_unit U
  intro i
  let t : Site.Stage := ⟨A, V, a, ⟨i.1+1, Nat.succ_pos _⟩, ⟨i.2+1, Nat.succ_pos _⟩⟩
  let X := OrderRing.localB U.toPresentation poly
  let B := U.toAmbient.Bf U.J
  let r :=
    Ideal.Quotient.factor (X.mixedIdeal_antitone (show i ≤ (t.m.val,t.n.val) from
      ⟨Nat.le_succ _, Nat.le_succ _⟩))
  have hunit := (unit_integer t _ hs.2).map (show t.ring →+* B ⧸ X.mixedIdeal i from r)
  rw [map_intCast] at hunit
  let g := (proj U i).comp (U.polynomial.comp (algebraMap S _))
  have hnil : IsNilpotent (g h) := by
    refine ⟨i.1, ?_⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, proj_polynomial, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.mem_sup_left
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  exact scalar_unit g hnil s hunit

end Stages

section Regular
private theorem lift_regular {T K : Type} [CommRing T] [CommRing K] (t a : T)
    [IsAdicComplete (Ideal.span {t}) T] (ht : Function.Injective (t * ·))
    (π : T →+* K) (hker : RingHom.ker π = Ideal.span {t})
    (ha : Function.Injective (π a * ·)) : Function.Injective (a * ·) := by
  suffices hzero : ∀ x, a * x = 0 → x = 0 from
    fun x y hxy => sub_eq_zero.mp (hzero _ (by rw [mul_sub, show a*x = a*y from hxy, sub_self]))
  intro x hx
  apply IsHausdorff.haus' (I := Ideal.span {t})
  intro n
  have hpow : ∃ y, x = t ^ n * y ∧ a * y = 0 := by
    induction n with
    | zero => exact ⟨x, by rw [pow_zero, one_mul], hx⟩
    | succ n ih =>
      obtain ⟨y, rfl, hy⟩ := ih
      have hπ : π y = 0 := ha (by dsimp only; rw [← map_mul, hy, map_zero, mul_zero])
      have hym : y ∈ Ideal.span {t} := hker ▸ hπ
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hym
      exact ⟨w, by rw [pow_succ, mul_assoc], ht (by
        dsimp only
        rw [mul_left_comm, hy, mul_zero])⟩
  obtain ⟨y, hy, _⟩ := hpow
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton.mpr ⟨y, hy⟩

variable {e : ℕ} {D : Type} [CommRing D] [Algebra S D] (U : ToricPresentation e D)
local notation "Y" => OrderRing.localD U.toPresentation poly
local notation "t₀" => U.polynomial (algebraMap S P[e] h)

private theorem scalar_regular (f : S →+* U.coeff) (hf : t₀ ∣ f h)
    (s : S) (hs : s ∈ scalars ℚ) : Function.Injective (f s * ·) := by
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let : Algebra P[e] F.limit := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  let π : (Y).HLimit →+* F.limit := (Y).specialFiberEquiv.toRingHom.comp (Ideal.Quotient.mk _)
  have hker : RingHom.ker π = Ideal.span {parameter (Y).HLimit} := by
    ext x
    exact (map_eq_zero_iff (Y).specialFiberEquiv (Y).specialFiberEquiv.injective).trans
      Ideal.Quotient.eq_zero_iff_mem
  have : IsAdicComplete (Ideal.span {t₀}) U.coeff := complete U
  let π₀ : U.coeff →+* F.limit := π
  have hk : RingHom.ker π₀ = Ideal.span {t₀} := hker
  refine lift_regular t₀ (f s) (Y).H_limit_regular π₀ hk ?_
  have hzero : π₀ (f h) = 0 :=
    RingHom.mem_ker.mp (by rw [hk]; exact Ideal.mem_span_singleton.mpr hf)
  have hval : π₀.comp f = (Int.castRingHom F.limit).comp (Polynomial.evalRingHom (1 : ℤ)) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    have hx : f Polynomial.X = f h + 1 := by
      rw [show h = Polynomial.X - 1 from rfl, map_sub, map_one, sub_add_cancel]
    simp only [RingHom.comp_apply, hx, map_add, map_one, hzero, zero_add,
      Polynomial.coe_evalRingHom, Polynomial.eval_X]
  have hap := RingHom.congr_fun hval s
  change π₀ (f s) = ((Polynomial.eval 1 s : ℤ) : F.limit) at hap
  have hr (n : ℕ) (hn : n ≠ 0) : Function.Injective ((n : F.limit) * ·) := by
    rw [← map_natCast F.of]
    refine System.regular _ _ ?_ (System.factorial_shrinks _ _ (Nat.pos_of_ne_zero hn))
    obtain ⟨ι, hi, _⟩ := local_integral_fiber_embedding U.toPresentation poly
    intro x y he
    apply hi
    apply smul_right_injective _ (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)
    simpa only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, map_mul, map_natCast] using congrArg ι he
  rw [hap]
  have hn := hr (Polynomial.eval 1 s).natAbs (Int.natAbs_ne_zero.mpr hs.1)
  rw [← Int.cast_natCast, Int.natCast_natAbs] at hn
  cases le_total 0 (Polynomial.eval 1 s) with
  | inl h => rwa [abs_of_nonneg h] at hn
  | inr h =>
    rw [abs_of_nonpos h, Int.cast_neg] at hn
    exact fun _ _ he => hn (by dsimp only at he ⊢; rw [neg_mul, neg_mul, he])

variable {k : ℕ} {T : Type} [CommRing T] [Algebra S T] (V : ToricPresentation k T)

/-- Continuity at every mixed quotient reduces equality to the algebraic tensor
product. Scalar regularity then allows testing on the polynomial generators. -/
private theorem filtered_ext (f g : U.coeff →+* V.coeff) (hf : Filtered U V f)
    (hg : Filtered U V g) (he : ∀ x, f (U.polynomial x) = g (U.polynomial x))
    (hh : V.polynomial (algebraMap S _ h) ∣ g t₀) : f = g := by
  have hfg : f.comp (inc U) = g.comp (inc U) := by
    apply ext_B U
    · intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, inc_polynomial, he]
    · intro s hs
      rw [RingHom.comp_apply, inc_polynomial]
      exact scalar_regular V (g.comp (U.polynomial.comp (algebraMap S _))) hh s hs
  ext x
  apply proj_ext V
  intro i
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (proj U i x)
  have hz : proj U i (x - inc U y) = 0 := by rw [map_sub, proj_inc, hy, sub_self]
  have h₁ := hf i _ hz
  have h₂ := hg i _ hz
  rw [map_sub, map_sub, sub_eq_zero] at h₁ h₂
  exact h₁.trans ((congrArg (proj V i) (RingHom.congr_fun hfg y)).trans h₂.symm)
end Regular

section Maps
variable {e k : ℕ} {D T : Type} [CommRing D] [Algebra S D] [CommRing T] [Algebra S T]
    (U : ToricPresentation e D) (V : ToricPresentation k T)
local notation "c" => algebraMap S P[e]

-- Compare scalar actions on q, then use uniqueness on the h-adic completion.
public theorem semilinear (f : U.coeff →+* U.coeff) (σ : Sh →+* Sh) (b : ℤ)
    (hσ : ∃ u : IsUnit (algebraMap S Sh Polynomial.X),
      σ (algebraMap S Sh Polynomial.X) = ↑(u.unit ^ b))
    (hq : ∃ q : U.coeffˣ, (q : U.coeff) = U.polynomial (c Polynomial.X) ∧
      f (U.polynomial (c Polynomial.X)) = ↑(q ^ b))
    (hf : U.polynomial (c h) ∣ f (U.polynomial (c h))) :
    ∀ s, f (algebraMap Sh (coefficient U) s) = algebraMap Sh (coefficient U) (σ s) := by
  let i : Sh →+* U.coeff := algebraMap Sh (coefficient U)
  have hi (s) : i (algebraMap S Sh s) = U.polynomial (c s) := scalar_poly U s
  let I := Ideal.span {U.polynomial (c h)}
  have : IsAdicComplete I U.coeff := complete U
  have he : (f.comp i).comp (algebraMap S Sh) = (i.comp σ).comp (algebraMap S Sh) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    obtain ⟨u, hu⟩ := hσ
    obtain ⟨q, hq, hq'⟩ := hq
    have heq : Units.map i.toMonoidHom u.unit = q := Units.ext ((hi _).trans hq.symm)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      hi, hu, hq', ← heq, ← map_zpow]
    rfl
  have hle : (Ideal.span {h}).map ((f.comp i).comp (algebraMap S Sh)) ≤ I := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
      RingHom.comp_apply, RingHom.comp_apply, hi]
    exact Ideal.mem_span_singleton.mpr hf
  apply RingHom.congr_fun (show f.comp i = i.comp σ from ?_)
  apply AdicCompletion.ringHom_ext (J := I) (Submodule.fg_span_singleton _) _ _ he
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact hle
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    rw [he] at hle
    exact hle

private theorem filtered_map (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    Filtered U V (U.localCompletedMap V.toPresentation poly poly g) := by
  intro i z hz
  let c₁ := CompletionPair.localPolynomial U.toPresentation poly
  let c₂ := CompletionPair.localPolynomial V.toPresentation poly
  let z' := U.localCompletedMap V.toPresentation poly poly g z
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (proj V i z')
  have he := c₁.mixedEquiv_natural c₂ g.completedMap
    (U.local_map_H V.toPresentation poly poly g) (g.completedMap_parameter _ _)
    z i 0 y (by rw [map_zero]; exact hz) hy.symm
  have h0 := (c₂.exists_mixedEquiv.choose_spec z' i y).mp hy.symm
  rw [← he, map_zero, map_zero] at h0
  have hzero := (c₂.exists_mixedEquiv.choose_spec z' i 0).mpr (by rw [map_zero]; exact h0)
  exact hzero.trans (map_zero _)

private theorem completedMap_polynomial (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : P[e]) :
    g.completedMap (algebraMap P[e] (completed (U.toAmbient.Bf U.J)) x) =
      algebraMap P[k] (completed (V.toAmbient.Bf V.J)) (g.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hx : algebraMap P[e] (completed (U.toAmbient.Bf U.J)) x =
      toCompletion _ (U.toAmbient.includeFraction U.J p (algebraMap P[e] (U.toAmbient.Ef U.J p) x)) := by
    rw [AlgHom.commutes, AlgHom.commutes]
  have hg : (⟨g.localized p (algebraMap P[e] (U.toAmbient.Ef U.J p) x),
      g.maps_fraction p (algebraMap P[e] (U.toAmbient.Ef U.J p) x)⟩ : V.toAmbient.Ef V.J p) =
      algebraMap P[k] (V.toAmbient.Ef V.J p) (g.toRingHom x) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
      (g.maps_denoms p) x
  rw [hx, g.completedMap_apply p, hg, AlgHom.commutes, AlgHom.commutes]

private theorem localCompletedMap_polynomial (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : P[e]) :
    U.localCompletedMap V.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩ ⟨k, ⟨AlgEquiv.refl⟩⟩ g
      (U.polynomial x) = V.polynomial (g.toRingHom x) := by
  let X := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let Y := OrderRing.localD V.toPresentation ⟨k, ⟨AlgEquiv.refl⟩⟩
  exact (X.HSystem.map_of Y.HSystem g.completedMap id monotone_id
    (U.local_map_H V.toPresentation _ _ g) _).trans
      (congrArg Y.HSystem.of (completedMap_polynomial U V g x))


/-- A semilinear operation at a single toric presentation, with continuity
in both indices and the prescribed effect on coordinates. -/
public structure Operation (σ : Sh →+* Sh) where
  s : U.coeff ≃+* U.coeff
  continuous : Filtered U U s.toRingHom
  fix (x : Fin e) : s (U.polynomial (MvPolynomial.X x)) = U.polynomial (MvPolynomial.X x)
  scalar (z : Sh) : s (algebraMap Sh (coefficient U) z) = algebraMap Sh (coefficient U) (σ z)
  mod_h (x : U.coeff) : U.polynomial (c h) ∣ s x - x

/-- Substitutions commute with any completed relabelling of the toric variables. -/
public theorem natural {σ : Sh →+* Sh} (u : Operation U σ) (v : Operation V σ)
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (r : Fin e → Fin k) (hr : g.toRingHom = (MvPolynomial.rename r (R := S)).toRingHom)
    (x : U.coeff) :
    let m := U.localCompletedMap V.toPresentation poly poly g
    v.s (m x) = m (u.s x) := by
  let m : U.coeff →+* V.coeff := U.localCompletedMap V.toPresentation poly poly g
  have hm : Filtered U V m := filtered_map U V g
  have hs (z) : m (algebraMap Sh (coefficient U) z) = algebraMap Sh (coefficient V) z :=
    RingHom.congr_fun (U.localCompletedMap_overBase V.toPresentation poly poly g) z
  have hx (t) : m (U.polynomial (MvPolynomial.X t)) = V.polynomial (MvPolynomial.X (r t)) := by
    refine (localCompletedMap_polynomial U V g _).trans (congrArg V.polynomial ?_)
    rw [hr]
    exact MvPolynomial.rename_X _ _
  have hh : m (U.polynomial (c h)) = V.polynomial (algebraMap S _ h) :=
    (localCompletedMap_polynomial U V g _).trans (congrArg _ (g.over h))
  suffices he : v.s.toRingHom.comp m = m.comp u.s.toRingHom from RingHom.congr_fun he x
  refine filtered_ext U V _ _ (fun i z hz => v.continuous i _ (hm i z hz))
    (fun i z hz => hm i _ (u.continuous i z hz)) ?_ ?_
  · apply RingHom.congr_fun (show (v.s.toRingHom.comp m).comp U.polynomial =
        (m.comp u.s.toRingHom).comp U.polynomial from ?_)
    apply toric_ext
    · let q := algebraMap S Sh Polynomial.X
      have hq : v.s (m (algebraMap Sh (coefficient U) q)) =
          m (u.s (algebraMap Sh (coefficient U) q)) :=
        (congrArg v.s (hs q)).trans ((v.scalar q).trans
          ((hs _).symm.trans (congrArg m (u.scalar q).symm)))
      exact (congrArg (fun z => v.s (m z)) (scalar_poly U Polynomial.X).symm).trans
        (hq.trans (congrArg (fun z => m (u.s z)) (scalar_poly U Polynomial.X)))
    · intro t
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        hx, Operation.fix]
  · have hd := map_dvd m (u.mod_h (U.polynomial (c h)))
    rw [map_sub, hh] at hd
    exact (dvd_sub_left (dvd_refl _)).mp hd

end Maps
end Masullo.ADII.Scholze.Parameter
