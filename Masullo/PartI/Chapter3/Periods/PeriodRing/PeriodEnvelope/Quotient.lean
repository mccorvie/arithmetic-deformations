module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Adjunction
import TauCeti.RingTheory.AdicCompletion.Finite
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! The closed ideal and the p-completed special fibre in ADII Theorem 9.2.1,
p. 24. The two maps on representatives determine the quotient, without a
noetherian hypothesis on either factor. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open scoped TensorProduct

section Completion

variable {B T : Type*} [CommRing B] [CommRing T] (p : ℕ)

local notation "J(" A ")" => Ideal.span {(p : A)}
local notation "W" => AdicCompletion J(B) B

/-- Completeness of the p-adic completion for its intrinsic p-adic ideal. -/
theorem padic_complete (B : Type*) [CommRing B] :
    IsAdicComplete (Ideal.span {(p : AdicCompletion J(B) B)}) (AdicCompletion J(B) B) := by
  have hc := AdicCompletion.isAdicComplete_self J(B) (Submodule.fg_span_singleton _)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hc

/-- Extension of a ring map to the p-completion. -/
theorem padic_lift (f : B →+* T) [IsAdicComplete J(T) T] :
    ∃ g : W →+* T, g.comp (algebraMap B W) = f := by
  have h : (J(B)).map f ≤ J(T) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨AdicCompletion.liftOfComplete f h,
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap f h)⟩

/-- Uniqueness of extensions from p-completion. -/
theorem padic_hom_ext [IsHausdorff J(T) T] {f g : W →+* T}
    (h : f.comp (algebraMap B W) = g.comp (algebraMap B W)) : f = g := by
  have H (k : W →+* T) : (J(B)).map (algebraMap B W) ≤ (J(T)).comap k := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      map_natCast]
  exact AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (H f) (H g) h

/-- A map from a complete ring to the p-completion is surjective if it
carries the ideal of definition onto (p) and hits every representative. -/
theorem padic_onto (I : Ideal T) [IsAdicComplete I T] (f : T →+* W)
    (hi : I.map f = J(W)) (h : ∀ b : B, ∃ t, f t = algebraMap B W b) :
    Function.Surjective f := by
  have : IsHausdorff (I.map f) W := by
    rw [hi]
    exact (padic_complete p B).toIsHausdorff
  apply surjective_of_mk_map_comp_surjective (I := I) f
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (I := J(B)) (Submodule.fg_span_singleton _) 1 y
  obtain ⟨t, ht⟩ := h b
  refine ⟨t, ?_⟩
  rw [RingHom.comp_apply, ht, eq_comm, Ideal.Quotient.eq, hi]
  rwa [pow_one, Ideal.map_span, Set.image_singleton, map_natCast] at hb

/-- Quotienting by a closed ideal containing x leaves a p-adically complete ring. -/
theorem closed_quotient_complete (x : B) (M : Ideal B)
    [IsAdicComplete (Ideal.span {(p : B), x}) B]
    (hM : close (Ideal.span {(p : B), x}) M = M) (hx : x ∈ M) :
    IsAdicComplete J(B ⧸ M) (B ⧸ M) := by
  let I := Ideal.span {(p : B), x}
  let π := Ideal.Quotient.mk M
  have he : I.map π = J(B ⧸ M) := by
    rw [Ideal.map_span, Set.image_pair, map_natCast,
      show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, Ideal.span_pair_zero]
  rw [← he]
  have hp : IsPrecomplete (I.map π) (B ⧸ M) := by
    apply (IsPrecomplete.map_algebraMap_iff (S := B ⧸ M) (I := I) (M := B ⧸ M)).mpr
    exact IsPrecomplete.of_surjective I (Ideal.Quotient.mkₐ B M).toLinearMap
      Ideal.Quotient.mk_surjective
  have hs : IsHausdorff (I.map π) (B ⧸ M) := by
    constructor
    intro y hy
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← hM, close, Ideal.mem_iInf]
    intro n
    specialize hy n
    rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow,
      Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at hy
    obtain ⟨t, ht, he⟩ := hy
    exact Submodule.mem_sup.mpr ⟨_, Ideal.Quotient.eq.mp he.symm, _, ht, sub_add_cancel z t⟩
  exact IsAdicComplete.mk

end Completion

section Tensor

variable (R : Type*) [CommRing R] (p : ℕ) {A B T : Type*}
  [CommRing A] [CommRing B] [CommRing T] [Algebra R A] [Algebra R B]

local notation "U" => A ⊗[R] B
local notation "i" => Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)
local notation "j" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight
  (R := R) (A := A) (B := B))

/-- A balanced map on the two factors gives a ring homomorphism from
the ordinary tensor product. -/
theorem tensor_lift (a : A →+* T) (b : B →+* T)
    (hab : a.comp (algebraMap R A) = b.comp (algebraMap R B)) :
    ∃ f : U →+* T, f.comp i = a ∧ f.comp j = b := by
  let := (a.comp (algebraMap R A)).toAlgebra
  let l : A →ₐ[R] T := { a with commutes' := fun _ => rfl }
  let r : B →ₐ[R] T := { b with commutes' := fun x => RingHom.congr_fun hab.symm x }
  refine ⟨(Algebra.TensorProduct.productMap l r).toRingHom, RingHom.ext fun x => ?_,
    RingHom.ext fun y => ?_⟩
  · exact (congrArg (l x * ·) (map_one r)).trans (mul_one _)
  · exact (congrArg (· * r y) (map_one l)).trans (one_mul _)

/-- The completed tensor also admits maps to p-adically complete rings
where ξ vanishes. No δ-structure is required on the quotient. -/
theorem tensor_lift_zero (ξ : A) (a : A →+* T) (b : B →+* T)
    (hab : a.comp (algebraMap R A) = b.comp (algebraMap R B)) (hξ : a ξ = 0)
    [IsAdicComplete (Ideal.span {(p : T)}) T] :
    ∃ f : AdicCompletion (tensorIdeal R p ξ B) U →+* T,
      f.comp (left R p ξ B) = a ∧ f.comp (right R p ξ B) = b := by
  obtain ⟨g, hl, hr⟩ := tensor_lift R a b hab
  have hi : (tensorIdeal R p ξ B).map g ≤ Ideal.span {(p : T)} := by
    rw [tensorIdeal, Ideal.map_span, Set.image_pair, map_natCast,
      ← RingHom.comp_apply, hl, hξ, Ideal.span_pair_zero]
  let f := AdicCompletion.liftOfComplete g hi
  have hf : f.comp (algebraMap U _) = g :=
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap g hi)
  exact ⟨f, by rw [left, ← RingHom.comp_assoc, hf, hl],
    by rw [right, ← RingHom.comp_assoc, hf, hr]⟩

end Tensor

section Fibre

variable {A P O R D : Type*} [CommRing A] [CommRing P] [CommRing O] [CommRing R] [CommRing D]
  (p : ℕ)

local notation "U" => O ⊗[ℤ] R
local notation "T" => AdicCompletion (Ideal.span {(p : U)}) U
local notation "l" => RingHom.comp (algebraMap U T)
  (Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (A := O) (B := R))
local notation "r" => RingHom.comp (algebraMap U T)
  (AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := O) (B := R)))

private theorem hits_tensor (θ : A →+* O) (v : P →+* R)
    (hθ : Function.Surjective θ) (hv : Function.Surjective v)
    (i : A →+* D) (j : P →+* D) (f : D →+* T)
    (hi : f.comp i = (l).comp θ) (hj : f.comp j = (r).comp v) :
    ∀ b : U, ∃ d, f d = algebraMap U T b := by
  intro b
  induction b using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨a, rfl⟩ := hθ x
    obtain ⟨z, rfl⟩ := hv y
    refine ⟨i a * j z, ?_⟩
    rw [map_mul, ← RingHom.comp_apply, hi, ← RingHom.comp_apply f j, hj]
    change algebraMap U T (θ a ⊗ₜ[ℤ] (1 : R)) * algebraMap U T ((1 : O) ⊗ₜ[ℤ] v z) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

private theorem fibre_inverse (θ : A →+* O) (v : P →+* R)
    (hθ : Function.Surjective θ) (hv : Function.Surjective v)
    (i : A →+* D) (j : P →+* D) (M : Ideal D)
    [IsAdicComplete (Ideal.span {(p : D ⧸ M)}) (D ⧸ M)]
    (hi : RingHom.ker θ ≤ M.comap i) (hj : RingHom.ker v ≤ M.comap j) :
    let π := Ideal.Quotient.mk M
    ∃ g : T →+* D ⧸ M, (g.comp l).comp θ = π.comp i ∧ (g.comp r).comp v = π.comp j := by
  intro π
  have ha : RingHom.ker θ ≤ RingHom.ker (π.comp i) :=
    fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hi hx)
  have hb : RingHom.ker v ≤ RingHom.ker (π.comp j) :=
    fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hj hx)
  let a := θ.liftOfSurjective hθ ⟨_, ha⟩
  let b := v.liftOfSurjective hv ⟨_, hb⟩
  obtain ⟨m, hl, hr⟩ := tensor_lift ℤ a b (Subsingleton.elim _ _)
  obtain ⟨g, hg⟩ := padic_lift p m
  refine ⟨g, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hg, hl]
    exact θ.liftOfSurjective_comp hθ ⟨_, ha⟩
  · rw [← RingHom.comp_assoc, hg, hr]
    exact v.liftOfSurjective_comp hv ⟨_, hb⟩

/-- Criterion for the closed ideal of a completed pair to cut out the
p-completed tensor of the two special fibres. The last hypothesis is
uniqueness of maps on the quotient, tested on representatives. -/
theorem fibre_quotient (θ : A →+* O) (v : P →+* R)
    (hθ : Function.Surjective θ) (hv : Function.Surjective v)
    (ξ : A) (hξ : RingHom.ker θ = Ideal.span {ξ})
    (i : A →+* D) (j : P →+* D) (M : Ideal D)
    [IsAdicComplete (Ideal.span {(p : D), i ξ}) D]
    (hc : close (Ideal.span {(p : D), i ξ}) M = M)
    (hx : i ξ ∈ M) (hj : RingHom.ker v ≤ M.comap j)
    (f : D →+* T) (hf : M ≤ RingHom.ker f)
    (hfi : f.comp i = (l).comp θ) (hfj : f.comp j = (r).comp v)
    (hu : let π := Ideal.Quotient.mk M
          ∀ g : D →+* D ⧸ M, M ≤ RingHom.ker g → g.comp i = π.comp i →
            g.comp j = π.comp j → g = π) :
    Function.Surjective f ∧ RingHom.ker f = M := by
  have hs : θ ξ = 0 := RingHom.mem_ker.mp (by rw [hξ]; exact Ideal.mem_span_singleton_self _)
  have hz : f (i ξ) = 0 := by
    rw [← RingHom.comp_apply, hfi, RingHom.comp_apply, hs, map_zero]
  have hi : RingHom.ker θ ≤ M.comap i := by
    rw [hξ, Ideal.span_singleton_le_iff_mem]
    exact hx
  refine ⟨padic_onto p (Ideal.span {(p : D), i ξ}) f ?_
    (hits_tensor p θ v hθ hv i j f hfi hfj), le_antisymm ?_ hf⟩
  · rw [Ideal.map_span, Set.image_pair, map_natCast, hz, Ideal.span_pair_zero]
  have := closed_quotient_complete p (i ξ) M hc hx
  obtain ⟨g, ha, hb⟩ := fibre_inverse p θ v hθ hv i j M hi hj
  have he : g.comp f = Ideal.Quotient.mk M := by
    apply hu
    · intro x h
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (hf h), map_zero]
    · rw [RingHom.comp_assoc, hfi, ← RingHom.comp_assoc, ha]
    · rw [RingHom.comp_assoc, hfj, ← RingHom.comp_assoc, hb]
  intro x h
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← he, RingHom.comp_apply, RingHom.mem_ker.mp h, map_zero]

end Fibre

end Masullo.ADII.Scholze.PeriodEnvelope
