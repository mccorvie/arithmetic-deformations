module

public import Masullo.PartI.Chapter3.CompletedCrystals.CartesianModules
import Masullo.PartI.Chapter3.CompletedCrystals.FramedEquivalence_Imports

/-! Finite projective modules with integrable q-connection in an étale frame over ℤ. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory AlgebraicGeometry Opposite Descent Masullo.ADII.Affine MonoidalCategory
open scoped TensorProduct

section Sec8fHelpers
open PowerSeries

private theorem sec8f_mem_span_X {S : Type*} [CommRing S] {f : PowerSeries S} :
    f ∈ Ideal.span {(X : PowerSeries S)} ↔ constantCoeff f = 0 := by
  rw [Ideal.mem_span_singleton, X_dvd_iff]

private theorem sec8f_iInf_span_X (S : Type*) [CommRing S] :
    ⨅ i, (Ideal.span {(X : PowerSeries S)}) ^ i = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_iInf] at hf
  rw [Ideal.mem_bot]
  ext n
  have h := hf (n + 1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  rw [h n (Nat.lt_succ_self n), map_zero]

/-- Ring maps of power series fixing `X` are determined by the constants. -/
private theorem sec8f_hom_ext {R S : Type*} [CommRing R] [CommRing S]
    (g₁ g₂ : PowerSeries R →+* PowerSeries S) (h₁ : g₁ X = X) (h₂ : g₂ X = X)
    (hC : ∀ r, g₁ (C r) = g₂ (C r)) : g₁ = g₂ := by
  have hpoly : g₁.comp (Polynomial.coeToPowerSeries.ringHom) =
      g₂.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, hC]
    · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, h₁, h₂]
  ext f n
  have key : (X : PowerSeries S) ^ (n + 1) ∣ g₁ f - g₂ f := by
    obtain ⟨b, hb⟩ : (X : PowerSeries R) ^ (n + 1) ∣ f - (PowerSeries.trunc (n + 1) f : PowerSeries R) := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp only [hm, ↓reduceIte, sub_self]
    have hf : f = (PowerSeries.trunc (n + 1) f : PowerSeries R) + X ^ (n + 1) * b := by
      rw [← hb]; ring
    have ht := RingHom.congr_fun hpoly (PowerSeries.trunc (n + 1) f)
    simp only [RingHom.coe_comp, Function.comp_apply,
      Polynomial.coeToPowerSeries.ringHom_apply] at ht
    rw [hf, map_add, map_add, map_mul, map_mul, map_pow, map_pow, h₁, h₂, ht]
    exact ⟨g₁ b - g₂ b, by ring⟩
  rw [X_pow_dvd_iff] at key
  have := key n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

/-- Uniqueness of étale lifts into an `X`-adically complete power series ring. -/
private theorem sec8f_etale_unique {B R S : Type*} [CommRing B] [CommRing R] [CommRing S]
    (c : B →+* R) (hc : c.Etale) (u₁ u₂ : R →+* PowerSeries S)
    (hB : u₁.comp c = u₂.comp c) (h0 : ∀ r, constantCoeff (u₁ r) = constantCoeff (u₂ r)) :
    u₁ = u₂ := by
  algebraize [c]
  let _ : Algebra B (PowerSeries S) := (u₁.comp c).toAlgebra
  let v₁ : R →ₐ[B] PowerSeries S := { u₁ with commutes' := fun _ => rfl }
  let v₂ : R →ₐ[B] PowerSeries S :=
    { u₂ with commutes' := fun b => (RingHom.congr_fun hB b).symm }
  have hv : v₁ = v₂ := Algebra.FormallyUnramified.ext_of_iInf _ (sec8f_iInf_span_X S)
    (fun r => by
      rw [Ideal.Quotient.eq, sec8f_mem_span_X, map_sub, sub_eq_zero]
      exact h0 r)
  exact RingHom.ext fun r => AlgHom.congr_fun hv r

/-- Ring maps of power series fixing `X` agreeing on an étale chart and on constant terms. -/
private theorem sec8f_ext_of_etale {B R S : Type*} [CommRing B] [CommRing R] [CommRing S]
    (c : B →+* R) (hc : c.Etale) (g₁ g₂ : PowerSeries R →+* PowerSeries S)
    (h₁ : g₁ X = X) (h₂ : g₂ X = X)
    (hB : ∀ b, g₁ (C (c b)) = g₂ (C (c b)))
    (h0 : ∀ r, constantCoeff (g₁ (C r)) = constantCoeff (g₂ (C r))) : g₁ = g₂ := by
  have hu := sec8f_etale_unique c hc (g₁.comp C) (g₂.comp C) (RingHom.ext hB) h0
  exact sec8f_hom_ext g₁ g₂ h₁ h₂ (RingHom.congr_fun hu)

/-- Existence of an étale lift into `R⟦X⟧` reducing to the identity. -/
private theorem sec8f_etale_lift {B R : Type*} [CommRing B] [CommRing R] (c : B →+* R)
    (hc : c.Etale) (φ : B →+* PowerSeries R) (hφ : ∀ b, constantCoeff (φ b) = c b) :
    ∃ u : R →+* PowerSeries R, u.comp c = φ ∧ ∀ r, constantCoeff (u r) = r := by
  algebraize [c]
  let _ : Algebra B (PowerSeries R) := φ.toAlgebra
  let f : R →ₐ[B] PowerSeries R ⧸ Ideal.span {(X : PowerSeries R)} :=
    { (Ideal.Quotient.mk _).comp C with
      commutes' := fun b => by
        change Ideal.Quotient.mk _ (C (c b)) = Ideal.Quotient.mk _ (φ b)
        rw [Ideal.Quotient.eq, sec8f_mem_span_X, map_sub, constantCoeff_C, hφ, sub_self] }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g, RingHom.ext fun b => g.commutes b, fun r => ?_⟩
  have h := AlgHom.congr_fun hg r
  change Ideal.Quotient.mk _ (g r) = Ideal.Quotient.mk _ (C r) at h
  rw [Ideal.Quotient.eq, sec8f_mem_span_X, map_sub, constantCoeff_C, sub_eq_zero] at h
  exact h

open scoped PowerSeries.WithPiTopology in
/-- Extend a ring map `R → R⟦X⟧` reducing to the identity to `R⟦X⟧` with `X ↦ X`. -/
private theorem sec8f_extend {R : Type*} [CommRing R] (u : R →+* PowerSeries R)
    (hu : ∀ r, constantCoeff (u r) = r) :
    ∃ g : PowerSeries R →+* PowerSeries R, g X = X ∧ (∀ r, g (C r) = u r) ∧
      ∀ a, constantCoeff (g a) = constantCoeff a := by
  let _ : UniformSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let g := PowerSeries.eval₂Hom (φ := u) continuous_of_discreteTopology PowerSeries.HasEval.X
  have gX : g X = X := by
    rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]
  have gC : ∀ r, g (C r) = u r := fun r => by
    rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  refine ⟨g, gX, gC, fun a => ?_⟩
  conv_lhs => rw [eq_X_mul_shift_add_const a]
  rw [map_add, map_mul, gX, gC, map_add, map_mul, constantCoeff_X, zero_mul, zero_add, hu]

private theorem sec8f_cancel {R : Type*} [CommRing R] {r : R} (hr : IsSMulRegular R r)
    {y z : PowerSeries R} (h : X * C r * y = X * C r * z) : y = z := by
  rw [mul_assoc, mul_assoc] at h
  have h' := X_mul_cancel h
  ext n
  have := congrArg (coeff n) h'
  rw [coeff_C_mul, coeff_C_mul] at this
  exact hr this

private theorem sec8f_dvd {R : Type*} [CommRing R] {r : R} {f : PowerSeries R}
    (h0 : constantCoeff f = 0) (hr : ∀ n, r ∣ coeff n f) : X * C r ∣ f := by
  obtain ⟨c, rfl⟩ := X_dvd_iff.mpr h0
  have hc : ∀ n, r ∣ coeff n c := fun n => by
    have := hr (n + 1)
    rwa [coeff_succ_X_mul] at this
  choose d hd using hc
  refine ⟨PowerSeries.mk d, ?_⟩
  rw [mul_assoc]
  congr 1
  ext n
  rw [coeff_C_mul, coeff_mk, hd]

private theorem sec8f_ringHom_ext_mvPolynomial {σ S : Type*} [CommRing S]
    {f g : MvPolynomial σ ℤ →+* S} (hX : ∀ j, f (MvPolynomial.X j) = g (MvPolynomial.X j)) :
    f = g := by
  apply MvPolynomial.ringHom_ext _ hX
  intro n
  rw [show (MvPolynomial.C n : MvPolynomial σ ℤ) = (n : MvPolynomial σ ℤ) from
    eq_intCast MvPolynomial.C n, map_intCast, map_intCast]

end Sec8fHelpers

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. A smooth affine ring with a chosen étale
coordinate map from the integral polynomial ring, including dimension zero. -/
structure Frame where
  R : smoothRings.FullSubcategory
  dim : ℕ
  coord : MvPolynomial (Fin dim) ℤ →+* R.obj
  etale : coord.Etale

namespace Frame
variable (F : Frame)
local notation "A" => PowerSeries F.R.obj
local notation "hh" => (PowerSeries.X : A)

/-- Paper: Complete §I.3.4.2. The parameters of the given étale chart as constant series. -/
def x (i : Fin F.dim) : A := PowerSeries.C (F.coord (MvPolynomial.X i))

/-- Paper: Complete §I.3.4.2. Characterizing lemma: the ith framed parameter is the
constant series of the ith chart coordinate. -/
theorem x_def (i : Fin F.dim) : F.x i = PowerSeries.C (F.coord (MvPolynomial.X i)) := by
  rw [x]

/-- Paper: Complete §I.3.4.2. The coordinate dilation fixes the formal parameter,
reduces to the identity, and sends precisely the chosen coordinate to q times itself. -/
theorem exists_shift (i : Fin F.dim) : ∃! g : A →+* A,
    g hh = hh ∧ (∀ a, PowerSeries.constantCoeff (g a) = PowerSeries.constantCoeff a) ∧
    ∀ j, g (F.x j) = if i = j then (1 + hh) * F.x j else F.x j := by
  let φ : MvPolynomial (Fin F.dim) ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A)
    fun j => if i = j then (1 + hh) * F.x j else F.x j
  have hφ : PowerSeries.constantCoeff.comp φ = F.coord := by
    refine sec8f_ringHom_ext_mvPolynomial fun j => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, φ, MvPolynomial.eval₂Hom_X']
    split_ifs
    · rw [map_mul, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_mul, Frame.x,
        PowerSeries.constantCoeff_C]
    · rw [Frame.x, PowerSeries.constantCoeff_C]
  obtain ⟨u, hu, hu0⟩ := sec8f_etale_lift F.coord F.etale φ (RingHom.congr_fun hφ)
  obtain ⟨g, gX, gC, g0⟩ := sec8f_extend u hu0
  have gx : ∀ j, g (F.x j) = if i = j then (1 + hh) * F.x j else F.x j := fun j => by
    rw [Frame.x, gC, ← RingHom.comp_apply, hu, MvPolynomial.eval₂Hom_X']
    rfl
  refine ⟨g, ⟨gX, g0, gx⟩, fun g' ⟨g'X, g'0, g'x⟩ => ?_⟩
  refine sec8f_ext_of_etale F.coord F.etale g' g g'X gX (fun b => ?_) (fun r => by rw [g'0, g0])
  have h : ((g'.comp PowerSeries.C).comp F.coord) = ((g.comp PowerSeries.C).comp F.coord) :=
    sec8f_ringHom_ext_mvPolynomial fun j => by
      simp only [RingHom.coe_comp, Function.comp_apply]
      exact (g'x j).trans (gx j).symm
  exact RingHom.congr_fun h b

/-- Paper: Complete §I.3.4.2. The étale lift of the ith coordinate dilation. -/
def shift (i : Fin F.dim) := (F.exists_shift i).exists.choose

/-- Paper: Complete §I.3.4.2. The chosen lift fixes h, reduces to the identity
and acts on the framed coordinates by the prescribed dilation. -/
theorem shift_spec (i : Fin F.dim) : F.shift i hh = hh ∧
    (∀ a, PowerSeries.constantCoeff (F.shift i a) = PowerSeries.constantCoeff a) ∧
    ∀ j, F.shift i (F.x j) = if i = j then (1 + hh) * F.x j else F.x j :=
  (F.exists_shift i).exists.choose_spec

section Sec8fRegular

/-- The framed coordinates are nonzerodivisors (étale maps are flat). -/
private theorem sec8f_x_regular (i : Fin F.dim) :
    IsSMulRegular F.R.obj (F.coord (MvPolynomial.X i)) := by
  have hc := F.etale
  algebraize [F.coord]
  have hX : IsSMulRegular (MvPolynomial (Fin F.dim) ℤ)
      (MvPolynomial.X i : MvPolynomial (Fin F.dim) ℤ) :=
    fun a b h => mul_left_cancel₀ (MvPolynomial.X_ne_zero i) h
  exact hX.of_flat

end Sec8fRegular

/-- Paper: Complete §I.3.4.2. The Jackson scalar derivative is characterized integrally
by the difference equation, before passage to any finite precision. -/
theorem exists_partial (i : Fin F.dim) : ∃! D : A →+ A,
    ∀ a, hh * F.x i * D a = F.shift i a - a := by
  obtain ⟨sX, s0, sx⟩ := F.shift_spec i
  have hxreg := sec8f_x_regular F i
  have hreg : ∀ y z : A, hh * F.x i * y = hh * F.x i * z → y = z :=
    fun y z h => sec8f_cancel hxreg h
  let π : A →+* PowerSeries (F.R.obj ⧸ Ideal.span {F.coord (MvPolynomial.X i)}) :=
    PowerSeries.map (Ideal.Quotient.mk _)
  have hπx : π (F.x i) = 0 := by
    rw [Frame.x, PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _), map_zero]
  have hπ0 : ∀ y, PowerSeries.constantCoeff (π y) =
      Ideal.Quotient.mk _ (PowerSeries.constantCoeff y) := fun y => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hπσ : π.comp (F.shift i) = π := by
    have hX : (π.comp (F.shift i)) PowerSeries.X = PowerSeries.X := by
      rw [RingHom.comp_apply, sX]
      exact PowerSeries.map_X _
    refine sec8f_ext_of_etale F.coord F.etale _ _ hX (PowerSeries.map_X _) (fun b => ?_)
      (fun r => by rw [RingHom.comp_apply, hπ0, hπ0, s0])
    have h : ((π.comp (F.shift i)).comp PowerSeries.C).comp F.coord =
        (π.comp PowerSeries.C).comp F.coord :=
      sec8f_ringHom_ext_mvPolynomial fun j => by
        simp only [RingHom.coe_comp, Function.comp_apply]
        change π (F.shift i (F.x j)) = π (F.x j)
        rw [sx j]
        split_ifs with hij
        · subst hij
          rw [map_mul, hπx, mul_zero]
        · rfl
    exact RingHom.congr_fun h b
  have hdiv : ∀ a, hh * F.x i ∣ F.shift i a - a := fun a => by
    refine sec8f_dvd (by rw [map_sub, s0, sub_self]) fun n => ?_
    have h := congrArg (PowerSeries.coeff n) (RingHom.congr_fun hπσ a)
    rw [RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_map, ← sub_eq_zero,
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← map_sub] at h
    exact h
  choose D hD using hdiv
  refine ⟨AddMonoidHom.mk' D fun a b => hreg _ _ ?_, fun a => (hD a).symm,
    fun D' hD' => AddMonoidHom.ext fun a => hreg _ _ ((hD' a).trans (hD a))⟩
  rw [mul_add, ← hD, ← hD, ← hD, map_add]
  ring

/-- Paper: Complete §I.3.4.2. The scalar Jackson operator in the chosen direction. -/
def partialOp (i : Fin F.dim) := (F.exists_partial i).exists.choose

/-- Paper: Complete §I.3.4.2. Multiplication by h xᵢ recovers the scalar difference. -/
theorem partial_spec (i : Fin F.dim) (a : A) : hh * F.x i * F.partialOp i a = F.shift i a - a :=
  (F.exists_partial i).exists.choose_spec a

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Formula (I.3.4.1.2) on the special fibre,
written using representatives. For each section and each factorial, all
sufficiently high iterates are divisible by that factorial modulo h. -/
@[expose] def FactorialQN (M : ModuleCat.{0} A) (D : Fin F.dim → M →+ M) : Prop :=
  ∀ (v : M) (i : Fin F.dim) (n : ℕ+), ∃ k₀, ∀ k : ℕ, k₀ ≤ k →
    ∃ w z : M, (D i)^[k] v = n.val.factorial • w + hh • z

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. An object of the framed category with the
twisted Leibniz rule, integrability and special-fibre factorial condition. -/
structure Connection where
  M : ModuleCat.{0} A
  finite : Module.Finite A M
  projective : Module.Projective A M
  D : Fin F.dim → M →+ M
  scalar (i) (c : PowerSeries ℤ) (v : M) :
    D i (PowerSeries.map (Int.castRingHom F.R.obj) c • v) =
      PowerSeries.map (Int.castRingHom F.R.obj) c • D i v
  leibniz (i) (a : A) (v : M) : D i (a • v) = F.partialOp i a • v + F.shift i a • D i v
  commute (i j) : Function.Commute (D i) (D j)
  quasiNilpotent : F.FactorialQN M D

variable {F}

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Morphisms are the A-linear horizontal maps. -/
@[ext] structure Connection.Hom (M N : F.Connection) where
  linear : M.M ⟶ N.M
  horizontal (i) (v : M.M) : linear (M.D i v) = N.D i (linear v)

instance instCategoryConnectionSec8 : Category F.Connection where
  Hom := Connection.Hom
  id _ := ⟨𝟙 _, fun _ _ => rfl⟩
  comp f g := ⟨f.linear ≫ g.linear, fun i x => (congrArg g.linear (f.horizontal i x)).trans
    (g.horizontal i _)⟩

/-- Paper: Complete §I.3.4.2. The dilation of a coefficient module is 1 + h xᵢ Dᵢ. -/
@[expose] def Connection.dilate (M : F.Connection) (i : Fin F.dim) (v : M.M) : M.M :=
  v + (hh * F.x i) • M.D i v

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Forget the operators, retaining each
horizontal map as the same module map. -/
@[expose] def forgetConnection (F : Frame) : F.Connection ⥤ ModuleCat.{0} (PowerSeries F.R.obj) where
  obj M := M.M
  map f := f.linear

/-- Paper: Complete Lemma I.3.4.2.3, p. 94 (the tensor rule `Gᵢ ⊗ Gᵢ` appears at the
end of its proof on p. 21). The framed tensor is the ordinary tensor of
modules, with dilation given on pure tensors by the two dilations. The
forgetful functor preserves the associativity, unit and symmetry constraints. -/
structure TensorStructure (F : Frame) where
  monoidal : MonoidalCategory F.Connection
  symmetric : @SymmetricCategory _ _ monoidal
  braided : letI := monoidal; letI := symmetric; (forgetConnection F).Braided
  on_tensors : letI := monoidal; letI := symmetric; letI := braided
    ∀ (M N : F.Connection) (i : Fin F.dim) (v : M.M) (w : N.M),
      let μ := Functor.LaxMonoidal.μ (forgetConnection F) M N
      (M ⊗ N).dilate i (μ (v ⊗ₜ[PowerSeries F.R.obj] w)) = μ (M.dilate i v ⊗ₜ[PowerSeries F.R.obj] N.dilate i w)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The framed category admits the specified
tensor structure and a symmetric monoidal equivalence with the site crystals.
This asserts only that some braided equivalence exists. The Taylor-pinned
equivalence, which also reduces classically, is stated in
`FramedOpen.comparison_on_lists` (Sec8m). -/
theorem crystal_equivalence (F : Frame) (Y : smoothSchemes.FullSubcategory) (_ : Y.obj ≅ Spec F.R.obj) :
    ∃ T : TensorStructure F, letI := T.monoidal; letI := T.symmetric
    ∃ e : (finiteCartesian (chartRings Y)).FullSubcategory ≌ F.Connection,
      Nonempty e.functor.Braided := by sorry

section Sec8fOperatorHelpers

private theorem sec8f_partial_eq (i : Fin F.dim) {a y : A}
    (h : hh * F.x i * y = F.shift i a - a) : F.partialOp i a = y :=
  sec8f_cancel (sec8f_x_regular F i) ((F.partial_spec i a).trans h.symm)

private theorem sec8f_partial_mul (i : Fin F.dim) (a b : A) :
    F.partialOp i (a * b) = F.partialOp i a * b + F.shift i a * F.partialOp i b := by
  refine sec8f_partial_eq i ?_
  rw [map_mul]
  linear_combination b * F.partial_spec i a + F.shift i a * F.partial_spec i b

private theorem sec8f_shift_map (i : Fin F.dim) (c : PowerSeries ℤ) :
    F.shift i (PowerSeries.map (Int.castRingHom F.R.obj) c) =
      PowerSeries.map (Int.castRingHom F.R.obj) c := by
  have hX : ((F.shift i).comp (PowerSeries.map (Int.castRingHom F.R.obj))) PowerSeries.X =
      PowerSeries.X := by
    rw [RingHom.comp_apply, PowerSeries.map_X]
    exact (F.shift_spec i).1
  have h := sec8f_hom_ext ((F.shift i).comp (PowerSeries.map (Int.castRingHom F.R.obj)))
    (PowerSeries.map (Int.castRingHom F.R.obj)) hX (PowerSeries.map_X _) (fun n => by
      rw [RingHom.comp_apply, PowerSeries.map_C, eq_intCast, map_intCast, map_intCast])
  exact RingHom.congr_fun h c

private theorem sec8f_partial_map (i : Fin F.dim) (c : PowerSeries ℤ) :
    F.partialOp i (PowerSeries.map (Int.castRingHom F.R.obj) c) = 0 :=
  sec8f_partial_eq i (by rw [mul_zero, sec8f_shift_map i c, sub_self])

private theorem sec8f_partial_one (i : Fin F.dim) : F.partialOp i 1 = 0 := by
  have h := sec8f_partial_map i 1
  rwa [map_one] at h

private theorem sec8f_partial_h (i : Fin F.dim) : F.partialOp i hh = 0 := by
  have h := sec8f_partial_map i PowerSeries.X
  rwa [PowerSeries.map_X] at h

private theorem sec8f_partial_x (i : Fin F.dim) : F.partialOp i (F.x i) = 1 :=
  sec8f_partial_eq i (by
    rw [(F.shift_spec i).2.2 i]
    split_ifs with h
    · ring
    · exact absurd rfl h)

/-- The two-step operator `(a, b) ↦ (∂a + σ b, ∂b)` on `A²`. -/
private def sec8f_twoStep (i : Fin F.dim) : (Fin 2 → A) →+ (Fin 2 → A) where
  toFun v := ![F.partialOp i (v 0) + F.shift i (v 1), F.partialOp i (v 1)]
  map_zero' := by
    funext j
    revert j
    rw [Fin.forall_fin_two]
    simp only [Pi.zero_apply, map_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, and_self]
  map_add' v w := by
    funext j
    revert j
    rw [Fin.forall_fin_two]
    simp only [Pi.add_apply, map_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨by ring, trivial⟩

private theorem sec8f_twoStep_zero (i : Fin F.dim) (v : Fin 2 → A) :
    sec8f_twoStep i v 0 = F.partialOp i (v 0) + F.shift i (v 1) := rfl

private theorem sec8f_twoStep_one (i : Fin F.dim) (v : Fin 2 → A) :
    sec8f_twoStep i v 1 = F.partialOp i (v 1) := rfl

private theorem sec8f_twoStep_leibniz (i : Fin F.dim) (a : A) (v : Fin 2 → A) :
    sec8f_twoStep i (a • v) = F.partialOp i a • v + F.shift i a • sec8f_twoStep i v := by
  funext j
  revert j
  rw [Fin.forall_fin_two]
  simp only [sec8f_twoStep_zero, sec8f_twoStep_one, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, sec8f_partial_mul, map_mul]
  exact ⟨by ring, trivial⟩

private theorem sec8f_twoStep_scalar (i : Fin F.dim) (c : PowerSeries ℤ) (v : Fin 2 → A) :
    sec8f_twoStep i (PowerSeries.map (Int.castRingHom F.R.obj) c • v) =
      PowerSeries.map (Int.castRingHom F.R.obj) c • sec8f_twoStep i v := by
  rw [sec8f_twoStep_leibniz, sec8f_partial_map, sec8f_shift_map, zero_smul, zero_add]

end Sec8fOperatorHelpers

section Sec8fLine

/-- `Spec` of a framed ring is a smooth scheme. -/
private theorem sec8f_spec_smooth (F : Frame) : smoothSchemes (Spec F.R.obj) := by
  have hR : Algebra.Smooth ℤ F.R.obj := F.R.property
  change Smooth (specZIsTerminal.from (Spec F.R.obj))
  rw [show specZIsTerminal.from (Spec F.R.obj) =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ F.R.obj)) from specZIsTerminal.hom_ext _ _,
    HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr hR

private theorem sec8f_line_smooth : smoothRings (CommRingCat.of (Polynomial ℤ)) := by
  change Algebra.Smooth ℤ (Polynomial ℤ)
  exact { formallySmooth := inferInstance, finitePresentation := inferInstance }

/-- The integral line `ℤ[x]` with its identity coordinate. -/
@[reducible] private noncomputable def sec8f_line : Frame where
  R := ⟨CommRingCat.of (Polynomial ℤ), sec8f_line_smooth⟩
  dim := 1
  coord := (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv.toRingHom
  etale := RingHom.Etale.of_bijective (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).bijective

private theorem sec8f_line_x (i : Fin sec8f_line.dim) :
    sec8f_line.x i = PowerSeries.C (Polynomial.X : Polynomial ℤ) := by
  change PowerSeries.C ((MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)) (MvPolynomial.X i)) = _
  rw [MvPolynomial.uniqueAlgEquiv_apply]
  exact congrArg PowerSeries.C (MvPolynomial.eval₂_X _ _ _)

/-- On the line, the special fibre of the Jackson operator is the ordinary derivative. -/
private theorem sec8f_line_rho (i : Fin sec8f_line.dim) (a : PowerSeries (Polynomial ℤ)) :
    PowerSeries.constantCoeff (sec8f_line.partialOp i a) =
      Polynomial.derivative (PowerSeries.constantCoeff a) := by
  let δ : Derivation ℤ (Polynomial ℤ) (Polynomial ℤ) :=
    { toFun := fun p => PowerSeries.constantCoeff (sec8f_line.partialOp i (PowerSeries.C p))
      map_add' := fun p q => by
        simp only
        rw [map_add, map_add, map_add]
      map_smul' := fun n p => by
        simp only [RingHom.id_apply]
        rw [map_zsmul, map_zsmul, map_zsmul]
      map_one_eq_zero' := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_one, sec8f_partial_one, map_zero]
      leibniz' := fun p q => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
        rw [map_mul, sec8f_partial_mul, map_add, map_mul, map_mul,
          (sec8f_line.shift_spec i).2.1, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_C]
        ring }
  have hδ : δ = Polynomial.derivative' := Polynomial.derivation_ext (by
    change PowerSeries.constantCoeff (sec8f_line.partialOp i (PowerSeries.C Polynomial.X)) = _
    rw [← sec8f_line_x i, sec8f_partial_x, map_one, Polynomial.derivative'_apply,
      Polynomial.derivative_X])
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const a]
  rw [map_add, sec8f_partial_mul, sec8f_partial_h, (sec8f_line.shift_spec i).1, zero_mul,
    zero_add, map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_add]
  exact (DFunLike.congr_fun hδ _).trans (Polynomial.derivative'_apply _)

private theorem sec8f_line_iter_one (i : Fin sec8f_line.dim)
    (v : Fin 2 → PowerSeries (Polynomial ℤ)) (k : ℕ) :
    PowerSeries.constantCoeff (((⇑(sec8f_twoStep i))^[k] v) 1) =
      (⇑Polynomial.derivative)^[k] (PowerSeries.constantCoeff (v 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sec8f_twoStep_one,
      sec8f_line_rho, ih]

private theorem sec8f_line_iter_zero (i : Fin sec8f_line.dim)
    (v : Fin 2 → PowerSeries (Polynomial ℤ)) (k : ℕ) :
    PowerSeries.constantCoeff (((⇑(sec8f_twoStep i))^[k + 1] v) 0) =
      (⇑Polynomial.derivative)^[k + 1] (PowerSeries.constantCoeff (v 0)) +
        (k + 1) • (⇑Polynomial.derivative)^[k] (PowerSeries.constantCoeff (v 1)) := by
  induction k with
  | zero =>
    rw [Function.iterate_one, Function.iterate_one, Function.iterate_zero, id_eq, zero_add,
      one_smul, sec8f_twoStep_zero, map_add, sec8f_line_rho, (sec8f_line.shift_spec i).2.1]
  | succ k ih =>
    rw [Function.iterate_succ_apply' (f := ⇑(sec8f_twoStep i)), sec8f_twoStep_zero, map_add,
      sec8f_line_rho, ih, (sec8f_line.shift_spec i).2.1, sec8f_line_iter_one, map_add,
      map_nsmul, ← Function.iterate_succ_apply' (f := ⇑Polynomial.derivative),
      ← Function.iterate_succ_apply' (f := ⇑Polynomial.derivative), succ_nsmul _ (k + 1),
      add_assoc]

/-- On the line, every vector is killed modulo `h` by high iterates of the two-step operator. -/
private theorem sec8f_line_qn (i : Fin sec8f_line.dim) (v : Fin 2 → PowerSeries (Polynomial ℤ)) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ j,
      PowerSeries.constantCoeff (((⇑(sec8f_twoStep i))^[k] v) j) = 0 := by
  refine ⟨max (PowerSeries.constantCoeff (v 0)).natDegree
    (PowerSeries.constantCoeff (v 1)).natDegree + 2, fun k hk => ?_⟩
  have hl := le_max_left (PowerSeries.constantCoeff (v 0)).natDegree
    (PowerSeries.constantCoeff (v 1)).natDegree
  have hr := le_max_right (PowerSeries.constantCoeff (v 0)).natDegree
    (PowerSeries.constantCoeff (v 1)).natDegree
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [sec8f_line_iter_zero, Polynomial.iterate_derivative_eq_zero (by omega),
      Polynomial.iterate_derivative_eq_zero (by omega), smul_zero, add_zero]
  · rw [sec8f_line_iter_one, Polynomial.iterate_derivative_eq_zero (by omega)]

/-- The two-step module of Example 8.3.1 on the integral line. -/
private noncomputable def sec8f_lineConnection : sec8f_line.Connection where
  M := ModuleCat.of (PowerSeries sec8f_line.R.obj) (Fin 2 → PowerSeries sec8f_line.R.obj)
  finite := inferInstanceAs (Module.Finite (PowerSeries sec8f_line.R.obj)
    (Fin 2 → PowerSeries sec8f_line.R.obj))
  projective := inferInstanceAs (Module.Projective (PowerSeries sec8f_line.R.obj)
    (Fin 2 → PowerSeries sec8f_line.R.obj))
  D i := sec8f_twoStep i
  scalar i c v := sec8f_twoStep_scalar i c v
  leibniz i a v := sec8f_twoStep_leibniz i a v
  commute i j := by
    obtain rfl := Subsingleton.elim i j
    exact Function.Commute.refl _
  quasiNilpotent v i n := by
    obtain ⟨k₀, hk⟩ := sec8f_line_qn i v
    refine ⟨k₀, fun k hk' => ?_⟩
    have hz : ∀ j, ∃ z, ((⇑(sec8f_twoStep i))^[k] v) j = PowerSeries.X * z :=
      fun j => PowerSeries.X_dvd_iff.mpr (hk k hk' j)
    choose z hz using hz
    exact ⟨0, z, funext fun j => by rw [smul_zero, zero_add]; exact hz j⟩

end Sec8fLine

/-- Paper: Complete Example I.3.4.2.4, p. 95. On the integral line a free module has basis
e₀,e₁ with D(e₁) = e₀ and D(e₀) = 0. In particular the joint hypotheses
allow a nonzero operator and a nonconstant scalar derivative. -/
theorem two_step_witness : ∃ (F : Frame) (i : Fin F.dim) (_ : F.R.obj ≃+* Polynomial ℤ)
    (M : F.Connection) (b : Module.Basis (Fin 2) (PowerSeries F.R.obj) M.M),
    F.dim = 1 ∧ F.partialOp i (F.x i) = 1 ∧ M.D i (b 0) = 0 ∧ M.D i (b 1) = b 0 ∧
    b 0 ≠ 0 ∧ Nonempty (TensorStructure F) := by
  obtain ⟨T, -⟩ := crystal_equivalence sec8f_line
    ⟨Spec sec8f_line.R.obj, sec8f_spec_smooth sec8f_line⟩ (Iso.refl _)
  have h1 : (Pi.single 0 1 : Fin 2 → PowerSeries sec8f_line.R.obj) 1 = 0 :=
    Pi.single_eq_of_ne (by decide) _
  have h0 : (Pi.single 0 1 : Fin 2 → PowerSeries sec8f_line.R.obj) 0 = 1 := Pi.single_eq_same _ _
  have hD0 : sec8f_twoStep (F := sec8f_line) 0 (Pi.single 0 1) = 0 := by
    funext j
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨by rw [sec8f_twoStep_zero, h0, h1, sec8f_partial_one, map_zero, add_zero]; rfl,
      by rw [sec8f_twoStep_one, h1, map_zero]; rfl⟩
  have hD1 : sec8f_twoStep (F := sec8f_line) 0 (Pi.single 1 1) = Pi.single 0 1 := by
    have h1' : (Pi.single 1 1 : Fin 2 → PowerSeries sec8f_line.R.obj) 1 = 1 :=
      Pi.single_eq_same _ _
    have h0' : (Pi.single 1 1 : Fin 2 → PowerSeries sec8f_line.R.obj) 0 = 0 :=
      Pi.single_eq_of_ne (by decide) _
    funext j
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨by rw [sec8f_twoStep_zero, h0', h1', map_zero, map_one, zero_add, h0],
      by rw [sec8f_twoStep_one, h1', sec8f_partial_one, h1]⟩
  have hb (k : Fin 2) : Pi.basisFun (PowerSeries sec8f_line.R.obj) (Fin 2) k = Pi.single k 1 :=
    Pi.basisFun_apply _ _ k
  refine ⟨sec8f_line, 0, RingEquiv.refl _, sec8f_lineConnection, Pi.basisFun _ (Fin 2), rfl,
    sec8f_partial_x 0, ?_, ?_, ?_, ⟨T⟩⟩
  · exact (congrArg (sec8f_twoStep (F := sec8f_line) 0) (hb 0)).trans hD0
  · exact (congrArg (sec8f_twoStep (F := sec8f_line) 0) (hb 1)).trans (hD1.trans (hb 0).symm)
  · intro h
    exact one_ne_zero (h0.symm.trans ((congrFun (hb 0) 0).symm.trans (congrFun h 0)))

end Frame
end Masullo.ADII.Site
