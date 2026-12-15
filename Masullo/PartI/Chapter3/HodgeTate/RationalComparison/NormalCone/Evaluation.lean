module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Stage
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.Tactic.Ring

/-!
ADII v1, Theorem 10.5.1, p. 38, lines 3007–3024 (`eq:hab-cone`).
Complete, Theorem I.1.6.3.1, p. 44, lines 3109–3138 and Theorem I.3.1.3.1,
p. 77, lines 5705–5720. We evaluate the actual fractions along a first-order
displacement. Smoothness supplies a displacement taking every equation
to its universal conormal class.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open MvPolynomial
open scoped TensorProduct

section Clearing

variable {P R T : Type} [CommRing P] [CommRing R] [CommRing T]
  (i : P →+* R) (j : P →+* T) (a : P)

/-- Both coordinates have the same numerator after clearing a power of the denominator. -/
private def clears (x : R) (y : T) : Prop :=
  ∃ (n : ℕ) (p : P), i a ^ n * x = i p ∧ j a ^ n * y = j p

private theorem clears_base (p : P) : clears i j a (i p) (j p) :=
  ⟨0, p, by rw [pow_zero, one_mul], by rw [pow_zero, one_mul]⟩

private theorem clears_add {x x' : R} {y y' : T}
    (h : clears i j a x y) (h' : clears i j a x' y') :
    clears i j a (x + x') (y + y') := by
  obtain ⟨n, p, hp, hq⟩ := h
  obtain ⟨m, r, hr, hs⟩ := h'
  refine ⟨n + m, a ^ m * p + a ^ n * r, ?_, ?_⟩
  · rw [pow_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hr]
    ring
  · rw [pow_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hq, ← hs]
    ring

private theorem clears_mul {x x' : R} {y y' : T}
    (h : clears i j a x y) (h' : clears i j a x' y') :
    clears i j a (x * x') (y * y') := by
  obtain ⟨n, p, hp, hq⟩ := h
  obtain ⟨m, r, hr, hs⟩ := h'
  refine ⟨n + m, p * r, ?_, ?_⟩
  · rw [pow_add, map_mul, ← hp, ← hr, mul_mul_mul_comm]
  · rw [pow_add, map_mul, ← hq, ← hs, mul_mul_mul_comm]

private theorem clears_unique (hi : Function.Injective i) (ha : IsLeftRegular (j a))
    {x : R} {y y' : T} (h : clears i j a x y) (h' : clears i j a x y') : y = y' := by
  obtain ⟨n, p, hp, hq⟩ := h
  obtain ⟨m, r, hr, hs⟩ := h'
  have e : a ^ m * p = a ^ n * r := by
    apply hi
    rw [map_mul, map_mul, map_pow, map_pow, ← hp, ← hr, mul_left_comm]
  have H := congrArg j e
  rw [map_mul, map_mul, map_pow, map_pow, ← hq, ← hs, mul_left_comm] at H
  exact ha.pow m (ha.pow n H)

private theorem extend {V : Type} [CommRing V] [Algebra V R]
    (hi : Function.Injective i) (ha : IsLeftRegular (j a))
    (hV : ∀ v, ∃ p, i p = algebraMap V R v) (s : Set R)
    (hs : ∀ x ∈ s, ∃ y, clears i j a x y) :
    ∃ F : Algebra.adjoin V s →+* T, ∀ x y, clears i j a x.val y → F x = y := by
  have h (x : R) (hx : x ∈ Algebra.adjoin V s) : ∃ y, clears i j a x y := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hs x hx
    | algebraMap v =>
      obtain ⟨p, hp⟩ := hV v
      exact ⟨j p, hp ▸ clears_base i j a p⟩
    | add x z _ _ hx hz =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨w, hw⟩ := hz
      exact ⟨y + w, clears_add i j a hy hw⟩
    | mul x z _ _ hx hz =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨w, hw⟩ := hz
      exact ⟨y * w, clears_mul i j a hy hw⟩
  choose f hf using fun x : Algebra.adjoin V s => h x.val x.property
  have he (x : Algebra.adjoin V s) (y : T) (hy : clears i j a x.val y) : f x = y :=
    clears_unique i j a hi ha (hf x) hy
  refine ⟨{ toFun := f
            map_zero' := he 0 _ ?_
            map_one' := he 1 _ ?_
            map_add' := fun x z => he _ _ (clears_add i j a (hf x) (hf z))
            map_mul' := fun x z => he _ _ (clears_mul i j a (hf x) (hf z)) }, he⟩
  · change clears i j a 1 1
    simpa only [map_one] using clears_base i j a 1
  · change clears i j a 0 0
    simpa only [map_zero] using clears_base i j a 0

end Clearing

variable {V L K B : Type} [CommRing V] [CommRing L] [Field K] [Algebra V K]
  [CommRing B] {r : ℕ}

local notation "P[" R "]" => MvPolynomial (Fin r) R
local notation "inc(" R ")" => (MvPolynomial.map (σ := Fin r) (algebraMap ℤ R))
local notation "D[" I "," s "]" =>
  (Algebra.adjoin V (Set.union (Set.range X) (Set.image (divided s) (I : Set P[ℤ]))))

private theorem regular_tensor (π : V →+* L) [Module.Flat ℤ L]
    (hs : Function.Surjective π) (t : V) (ht : IsLeftRegular t)
    (hk : RingHom.ker π = Ideal.span {t}) (B : Type) [CommRing B] :
    IsLeftRegular ((1 : B) ⊗ₜ[ℤ] t) := by
  let g := LinearMap.mulLeft ℤ t
  let f := π.toAddMonoidHom.toIntLinearMap
  have h : Function.Exact g f := by
    intro v
    change π v = 0 ↔ ∃ w, t * w = v
    rw [← RingHom.mem_ker, hk, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have eq (x : B ⊗[ℤ] V) : g.lTensor B x = (1 ⊗ₜ[ℤ] t) * x := by
    induction x using TensorProduct.inductionOn with
    | tmul b v => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  intro x y he
  apply LinearMap.lTensor_injective_of_exact_of_flat f hs g ht h B
  rw [eq, eq]
  exact he

section Taylor

private theorem taylor {T : Type} [CommRing T] (a : V →+* T) (b : B →+* T) (t : V)
    (x : P[ℤ] →+* B) (d : P[ℤ] →+ B)
    (hd : ∀ f g, d (f * g) = x f * d g + x g * d f)
    (hC : ∀ c, d (C c) = 0) (f : P[ℤ]) :
    ∃ w, eval₂Hom a (fun i => b (x (X i)) + a t * b (d (X i))) (inc(V) f) =
      b (x f) + a t * (b (d f) + a t * w) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_⟩
    rw [MvPolynomial.map_C (algebraMap ℤ V), eval₂Hom_C, hC, map_zero, mul_zero, add_zero, mul_zero, add_zero]
    exact DFunLike.congr_fun (Subsingleton.elim (a.comp (algebraMap ℤ V))
      (b.comp (x.comp C))) c
  | add f g hf hg =>
    obtain ⟨u, hu⟩ := hf
    obtain ⟨v, hv⟩ := hg
    refine ⟨u + v, ?_⟩
    simp only [map_add, hu, hv]
    ring
  | mul_X f i hf =>
    obtain ⟨u, hu⟩ := hf
    refine ⟨u * (b (x (X i)) + a t * b (d (X i))) + b (d f) * b (d (X i)), ?_⟩
    simp only [map_mul, hu, map_X, eval₂Hom_X', hd, map_add]
    ring

end Taylor

private theorem frac_clears {t : V} (s : K) (hs : s = algebraMap V K t) (ht : s ≠ 0)
    (f : P[ℤ]) :
    MvPolynomial.map (algebraMap V K) (C t) * divided s f =
      MvPolynomial.map (algebraMap V K) (inc(V) f) := by
  rw [map_C, ← hs, divided, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul,
    map_map, ← IsScalarTower.algebraMap_eq]

private theorem evaluate_aux {T : Type} [CommRing T]
    (a : V →+* T) (b : B →+* T) (t : V) (s : K) (hs : s = algebraMap V K t)
    (ht : s ≠ 0) (hi : Function.Injective (algebraMap V K)) (ha : IsLeftRegular (a t))
    (I : Ideal P[ℤ]) (x : P[ℤ] →+* B) (d : P[ℤ] →+ B)
    (hx : ∀ f ∈ I, x f = 0) (hd : ∀ f g, d (f * g) = x f * d g + x g * d f)
    (hC : ∀ c, d (C c) = 0) :
    ∃ F : D[I,s] →+* T, (∀ v, F (algebraMap V _ v) = a v) ∧
      (∀ i, F ⟨X i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩ =
        b (x (X i)) + a t * b (d (X i))) ∧
      ∀ (f : I), ∃ w,
        F ⟨divided s f.val, Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩ =
        b (d f.val) + a t * w := by
  let i := MvPolynomial.map (σ := Fin r) (algebraMap V K)
  let j := eval₂Hom a (fun k => b (x (X k)) + a t * b (d (X k)))
  have hiC (v : V) : i (C v) = algebraMap V P[K] v := map_C _ _
  have hiX (k : Fin r) : i (X k) = X k := map_X _ _
  have hjC (v : V) : j (C v) = a v := eval₂Hom_C _ _ _
  have hjX (k : Fin r) : j (X k) = b (x (X k)) + a t * b (d (X k)) := eval₂Hom_X' _ _ _
  have hv (v : V) : clears i j (C t) (algebraMap V P[K] v) (a v) := by
    rw [← hiC, ← hjC]
    exact clears_base _ _ _ _
  have hX (k : Fin r) :
      clears i j (C t) (X k) (b (x (X k)) + a t * b (d (X k))) := by
    simpa only [hiX, hjX] using clears_base i j (C t) (X k)
  have hf (f : I) : ∃ w, clears i j (C t) (divided s f.val) (b (d f.val) + a t * w) := by
    obtain ⟨w, hw⟩ := taylor a b t x d hd hC f.val
    rw [hx _ f.property, map_zero, zero_add] at hw
    exact ⟨w, 1, inc(V) f.val, by rw [pow_one]; exact frac_clears s hs ht _,
      by rw [pow_one, hjC]; exact hw.symm⟩
  obtain ⟨F, hF⟩ := extend i j (C t) (map_injective _ hi) (by rw [hjC]; exact ha)
    (V := V) (fun v => ⟨C v, hiC v⟩) (Set.range X ∪ divided s '' (I : Set _)) (by
      rintro _ (⟨k, rfl⟩ | ⟨f, hf', rfl⟩)
      · exact ⟨_, hX k⟩
      · obtain ⟨w, hw⟩ := hf ⟨f, hf'⟩
        exact ⟨_, hw⟩)
  refine ⟨F, fun v => hF _ _ (hv v), fun k => hF _ _ (hX k), fun f => ?_⟩
  obtain ⟨w, hw⟩ := hf f
  exact ⟨w, hF _ _ hw⟩

private theorem evaluate (π : V →+* L) [Module.Flat ℤ L] (hπ : Function.Surjective π)
    (t : V) (hk : RingHom.ker π = Ideal.span {t}) (s : K) (hs : s = algebraMap V K t)
    (ht : s ≠ 0) (hi : Function.Injective (algebraMap V K))
    (I : Ideal P[ℤ]) (ρ : L →+* B) (x : P[ℤ] →+* B) (d : P[ℤ] →+ B)
    (hx : ∀ f ∈ I, x f = 0) (hd : ∀ f g, d (f * g) = x f * d g + x g * d f)
    (hC : ∀ c, d (C c) = 0) :
    ∃ F : D[I,s] →+* B, (∀ v, F (algebraMap V _ v) = ρ (π v)) ∧
      (∀ i, F ⟨X i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩ = x (X i)) ∧
      ∀ f : I, F ⟨divided s f.val, Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩ =
        d f.val := by
  let a : V →+* B ⊗[ℤ] V := Algebra.TensorProduct.includeRight.toRingHom
  let b : B →+* B ⊗[ℤ] V := algebraMap B _
  let e : B ⊗[ℤ] V →ₐ[B] B := Algebra.TensorProduct.lift (AlgHom.id B B)
    (ρ.comp π).toIntAlgHom fun _ _ => .all _ _
  have he (v : V) : e (a v) = ρ (π v) := one_mul _
  have het : e (a t) = 0 := by
    have h : π t = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.subset_span (Set.mem_singleton t))
    rw [he, h, map_zero]
  have reg : IsLeftRegular t := by
    intro y z h
    apply hi
    have H := congrArg (algebraMap V K) (show t * y = t * z from h)
    rw [map_mul, map_mul, ← hs] at H
    exact mul_left_cancel₀ ht H
  obtain ⟨F, hv, hX, hf⟩ := evaluate_aux a b t s hs ht hi
    (regular_tensor π hπ t reg hk B) I x d hx hd hC
  have heb (y : B) : e (b y) = y := e.commutes y
  refine ⟨e.toRingHom.comp F, fun v => (congrArg e (hv v)).trans (he v), ?_, ?_⟩
  · intro i
    rw [RingHom.comp_apply, hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add,
      map_mul, het, zero_mul, add_zero, heb]
  · intro f
    obtain ⟨w, hw⟩ := hf f
    rw [RingHom.comp_apply, hw, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add,
      map_mul, het, zero_mul, add_zero, heb]

local notation "N[" J "]" => SymmetricAlgebra (P[L] ⧸ J) (Ideal.Cotangent J)
local notation "base[" J "]" => (RingHom.comp (algebraMap (P[L] ⧸ J) N[J]) (Ideal.Quotient.mk J))
local notation "lin[" J "]" => (SymmetricAlgebra.ι (P[L] ⧸ J) (Ideal.Cotangent J))

/-- The universal conormal class of every equation extends to a derivation
on the ambient polynomial ring, by the smooth conormal splitting. -/
theorem conormal_derivation (J : Ideal P[L]) [Algebra.FormallySmooth L (P[L] ⧸ J)] :
    ∃ d : P[L] →+ N[J], (∀ f g, d (f * g) = base[J] f * d g + base[J] g * d f) ∧
      (∀ c, d (C c) = 0) ∧ ∀ f : J, d f.val = lin[J] (J.toCotangent f) := by
  let Q := P[L] ⧸ J
  have h : Function.Surjective (algebraMap P[L] Q) := Ideal.Quotient.mk_surjective
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := L) h).mp
    (inferInstanceAs (Algebra.FormallySmooth L (P[L] ⧸ J)))
  have hJ : RingHom.ker (algebraMap P[L] Q) = J := Ideal.mk_ker
  let φ := (Ideal.Cotangent.equivOfEq _ _ hJ).toLinearMap.comp l
  let D := KaehlerDifferential.D L P[L]
  let d : P[L] →+ N[J] :=
    lin[J].toAddMonoidHom.comp (φ.toAddMonoidHom.comp
      ((TensorProduct.mk P[L] Q _ 1).toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom))
  have hd (f) : d f = lin[J] (φ (1 ⊗ₜ[P[L]] D f)) := rfl
  refine ⟨d, ?_, ?_, ?_⟩
  · intro f g
    have sm (p : P[L]) (m : J.Cotangent) :
        lin[J] (p • m) = base[J] p * lin[J] m := by
      rw [← IsScalarTower.algebraMap_smul (P[L] ⧸ J) p m, map_smul, Algebra.smul_def]
      rfl
    rw [hd, hd, hd, D.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, map_add, map_smul, map_smul, map_add, sm, sm]
  · intro c
    rw [hd, ← MvPolynomial.algebraMap_eq, D.map_algebraMap, TensorProduct.tmul_zero,
      map_zero, map_zero]
  · intro f
    let g : RingHom.ker (algebraMap P[L] Q) := ⟨f.val, hJ.symm ▸ f.property⟩
    have hg := LinearMap.congr_fun hl (Ideal.toCotangent _ g)
    rw [LinearMap.comp_apply, KaehlerDifferential.kerCotangentToTensor_toCotangent,
      LinearMap.id_apply] at hg
    rw [hd]
    exact congrArg lin[J] ((congrArg (Ideal.Cotangent.equivOfEq _ _ hJ) hg).trans
      (Ideal.Cotangent.equivOfEq_toCotangent _ _ hJ g))

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Evaluation on the universal
normal vector. The map on fractions before reduction sends scalars through
the residue map, variables to their values and divided equations to their
classes in the symmetric algebra. -/
theorem normalEvaluation (π : V →+* L) [Module.Flat ℤ L] (hπ : Function.Surjective π)
    (t : V) (hk : RingHom.ker π = Ideal.span {t}) (s : K) (hs : s = algebraMap V K t)
    (ht : s ≠ 0) (hi : Function.Injective (algebraMap V K))
    (I : Ideal P[ℤ]) (J : Ideal P[L]) (hJ : J = I.map inc(L))
    [Algebra.FormallySmooth L (P[L] ⧸ J)] :
    ∃ F : D[I,s] →+* N[J], (∀ v, F (algebraMap V _ v) = base[J] (C (π v))) ∧
      (∀ i, F ⟨X i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩ = base[J] (X i)) ∧
      ∀ f : I, F ⟨divided s f.val, Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩ =
        lin[J] (J.toCotangent ⟨inc(L) f.val, hJ.symm ▸ Ideal.mem_map_of_mem _ f.property⟩) := by
  obtain ⟨d, hd, hC, hf⟩ := conormal_derivation J
  have hx (f : P[ℤ]) (h : f ∈ I) : base[J] (inc(L) f) = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      (show inc(L) f ∈ J from hJ.symm ▸ Ideal.mem_map_of_mem _ h), map_zero]
  obtain ⟨F, hv, hX, h⟩ := evaluate π hπ t hk s hs ht hi I (base[J].comp C)
    (base[J].comp inc(L)) (d.comp inc(L).toAddMonoidHom) hx
    (fun f g => by
      change d (inc(L) (f * g)) = _
      rw [map_mul, hd]
      rfl)
    (fun c => by
      change d (inc(L) (C c)) = 0
      rw [map_C, hC])
  refine ⟨F, hv, fun i => (hX i).trans (congrArg base[J] (map_X _ _)), fun f => ?_⟩
  exact (h f).trans (hf ⟨_, hJ.symm ▸ Ideal.mem_map_of_mem _ f.property⟩)

end Masullo.ADII.Hab.PowerDescent.NormalCone
