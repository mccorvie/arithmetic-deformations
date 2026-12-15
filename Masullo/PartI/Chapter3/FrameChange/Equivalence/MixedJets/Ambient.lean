module

public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Envelope
import TauCeti.RingTheory.AdicCompletion.Algebra
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian

/-!
# The two ambient factors on the ordinary diagonal

ADII v1 §9.5, pp. 29–30. Work with the actual p-completion of the tensor square.
The two maps on the h-completed source can be checked on the coefficients and h,
since h is nilpotent after evaluation.
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedJets

open Crystalline TauCeti
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))
local notation "pI(" p "," R ")" => Ideal.span {((p : ℕ) : R)}
local notation "padic(" p "," R ")" => AdicCompletion (pI(p, R)) R
local notation "P₀(" p "," R ")" => padic(p, R ⊗[ℤ] R)
local notation "hA(" R ")" => algebraMap S Ah(R) h
local notation "coeff(" R "," x ")" => algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] x)

section Coefficients

variable {R : Type} [CommRing R] {d : ℕ}

/-- The actual lattice in `MixedTransport` is Noetherian by the étale chart. -/
public theorem lattice_noetherian (F : ZFrame d R) (p m : ℕ) :
    IsNoetherianRing (padic(p, Am(R, m))) := by
  let A := S ⊗[ℤ] R
  have : IsNoetherianRing A := by
    let : Algebra (MvPolynomial (Fin d) S) A := F.lift.g.toRingHom.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin d) S) A := F.lift.etale
    exact Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin d) S) A
  have : IsNoetherianRing Ah(R) :=
    (completion_noetherian A (hIdeal(A)) inferInstance (Submodule.fg_span_singleton _)).1
  exact (completion_noetherian Am(R, m) (pI(p, Am(R, m))) inferInstance
    (Submodule.fg_span_singleton _)).1

/-- Paper: Complete §I.3.5.7. Multiplication on the completed tensor square.
The ordinary diagonal ideal is its kernel. -/
public def diagonal (p : ℕ) (R : Type) [CommRing R] : P₀(p, R) →+* padic(p, R) := by
  have := padic_complete p R
  let u := (algebraMap R (padic(p, R))).comp (Algebra.TensorProduct.lmul' ℤ).toRingHom
  exact AdicCompletion.liftOfComplete (I := pI(p, R ⊗[ℤ] R)) (J := pI(p, padic(p, R))) u
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])

/-- Multiplication agrees with the two ordinary coefficient maps. -/
public theorem diagonal_tmul (p : ℕ) (x y : R) :
    diagonal p R (algebraMap (R ⊗[ℤ] R) _ (x ⊗ₜ[ℤ] y)) =
      algebraMap R (padic(p, R)) (x * y) := by
  have := padic_complete p R
  rw [diagonal, AdicCompletion.liftOfComplete_algebraMap]
  rfl

/-- The coefficient map from the completed tensor square to the integral lattice
kills the ordinary diagonal ideal. -/
public theorem exists_coefficients (R : Type) [CommRing R] (p m : ℕ) :
    let L := padic(p, Am(R, m))
    let r := (algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _)
    ∃ a : P₀(p, R) →+* L, RingHom.ker (diagonal p R) ≤ RingHom.ker a ∧
      ∀ x y : R, a (algebraMap (R ⊗[ℤ] R) _ (x ⊗ₜ[ℤ] y)) = r (coeff(R, x * y)) := by
  intro L r
  have : IsAdicComplete (pI(p, L)) L := padic_complete _ _
  let a := (r.comp (algebraMap (S ⊗[ℤ] R) Ah(R))).comp
    (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] S ⊗[ℤ] R).toRingHom
  have ha : (pI(p, R)).map a ≤ pI(p, L) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let b := AdicCompletion.liftOfComplete a ha
  refine ⟨b.comp (diagonal p R), fun x hx => ?_, fun x y => ?_⟩
  · rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · rw [RingHom.comp_apply, diagonal_tmul]
    exact AdicCompletion.liftOfComplete_algebraMap a ha (x * y)

/-- The image of h in the integral lattice vanishes to the requested order. -/
public theorem lattice_nilpotent (R : Type) [CommRing R] (p m : ℕ) :
    let L := padic(p, Am(R, m))
    let r := (algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _)
    r (hA(R)) ^ m = 0 := by
  intro L r
  rw [RingHom.comp_apply, ← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m), map_zero]

private theorem exists_factorial_lift {A M : Type} [CommRing A] [CommRing M] (π : A →+* M)
    (p n : ℕ) :
    let L := padic(p, M)
    let C := Localization.Away (p : L)
    let N := (n.factorial : M)
    ∃ k : Localization.Away N →+* C,
      k.comp ((algebraMap M (Localization.Away N)).comp π) =
        (algebraMap L C).comp ((algebraMap M L).comp π) := by
  intro L C N
  have : IsAdicComplete (pI(p, L)) L := padic_complete _ _
  have hp : IsUnit (p : C) := by
    rw [← map_natCast (algebraMap L C)]
    exact IsLocalization.Away.algebraMap_isUnit _
  let a := (algebraMap L C).comp (algebraMap M L)
  have hu : IsUnit (a N) := by
    rw [show N = (n.factorial : M) from rfl, map_natCast]
    exact factorial_unit L hp _
  refine ⟨IsLocalization.Away.lift N hu, RingHom.ext fun x => ?_⟩
  exact IsLocalization.Away.lift_eq («S» := Localization.Away N) N hu (π x)

/-- The open map into the same overlap, with the precise compatibility
required in `MixedTransport`. -/
public theorem exists_open_map (R : Type) [CommRing R] (p m : ℕ) :
    let L := padic(p, Am(R, m))
    let C := Localization.Away (p : L)
    let r := (algebraMap L C).comp ((algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _))
    ∃ k : Bm(R, m) →+* C, k.comp (precMap R m) = r := by
  exact exists_factorial_lift (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m)) p (m + 1)

end Coefficients

section Slots

variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C]

private theorem exists_slot (p : ℕ) [IsAdicComplete (pI(p, B)) B] (a : R →+* B)
    (v : B) (hv : (p : B) ∣ v ∨ IsNilpotent v) :
    ∃ b : Ah(R) →+* B, b (hA(R)) = v ∧ ∀ x : R, b (coeff(R, x)) = a x := by
  let D := S ⊗[ℤ] R
  let u : D →+* B := (Algebra.TensorProduct.lift (Polynomial.aeval (v + 1))
    a.toIntAlgHom (fun _ _ => Commute.all _ _)).toRingHom
  have hu : u (algebraMap S D h) = v := by
    simp only [D, u, h, Algebra.TensorProduct.algebraMap_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.lift_tmul, Algebra.algebraMap_self,
      RingHom.id_apply, map_one, mul_one, map_sub, Polynomial.aeval_X, add_sub_cancel_right]
  have hcoeff (x : R) : u ((1 : S) ⊗ₜ[ℤ] x) = a x := by
    simp only [D, u, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul, RingHom.toIntAlgHom_apply]
  suffices ∃ b : Ah(R) →+* B, ∀ x : D, b (algebraMap D Ah(R) x) = u x by
    obtain ⟨b, hb⟩ := this
    refine ⟨b, ?_, fun x => (hb _).trans (hcoeff x)⟩
    rw [IsScalarTower.algebraMap_apply S D Ah(R), hb, hu]
  rcases hv with hv | ⟨n, hn⟩
  · have hmap : (hIdeal(D)).map u ≤ pI(p, B) := by
      rw [Ideal.map_span, Set.image_singleton, hu, Ideal.span_singleton_le_iff_mem,
        Ideal.mem_span_singleton]
      exact hv
    exact ⟨AdicCompletion.liftOfComplete u hmap, AdicCompletion.liftOfComplete_algebraMap u hmap⟩
  · let I := hIdeal(D)
    have hk : ∀ x ∈ I ^ n, u x = 0 := by
      change I ^ n ≤ RingHom.ker u
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
        map_pow, hu, hn]
    refine ⟨(Ideal.Quotient.lift (I ^ n) u hk).comp (AdicCompletion.evalₐ I n).toRingHom,
      fun x => ?_⟩
    change Ideal.Quotient.lift (I ^ n) u hk (AdicCompletion.evalₐ I n (AdicCompletion.of I D x)) = _
    rw [AdicCompletion.evalₐ_of, Ideal.Quotient.lift_mk]

private theorem polynomial_ext {u v : Ah(R) →+* C}
    (hh : u (hA(R)) = v (hA(R))) (hr : ∀ x : R, u (coeff(R, x)) = v (coeff(R, x))) :
    u.comp (algebraMap (S ⊗[ℤ] R) Ah(R)) = v.comp (algebraMap (S ⊗[ℤ] R) Ah(R)) := by
  have he : u.comp (algebraMap S Ah(R)) = v.comp (algebraMap S Ah(R)) := by
    apply Polynomial.ringHom_ext
    · intro z
      rw [show (Polynomial.C z : S) = (z : S) from map_intCast Polynomial.C z,
        map_intCast, map_intCast]
    · change u (algebraMap S Ah(R) (Polynomial.X - 1)) =
        v (algebraMap S Ah(R) (Polynomial.X - 1)) at hh
      rw [map_sub, map_one, map_sub, map_one, map_sub, map_one, sub_left_inj] at hh
      exact hh
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s x =>
    have hs : s ⊗ₜ[ℤ] x = algebraMap S (S ⊗[ℤ] R) s * ((1 : S) ⊗ₜ[ℤ] x) := by
      simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hs, RingHom.comp_apply, RingHom.comp_apply, map_mul, map_mul, map_mul,
      ← IsScalarTower.algebraMap_apply, hr, show u (algebraMap S Ah(R) s) =
        v (algebraMap S Ah(R) s) from RingHom.congr_fun he s]

/-- At finite precision a ring map out of the completed constant lift is
determined by the parameter and the coefficients. -/
public theorem endpoint_ext {m : ℕ} {u v : Ah(R) →+* C} (hm : v (hA(R)) ^ m = 0)
    (hh : u (hA(R)) = v (hA(R))) (hr : ∀ x : R, u (coeff(R, x)) = v (coeff(R, x))) :
    u = v := by
  let D := S ⊗[ℤ] R
  apply RingHom.ext
  intro z
  obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (algebraMap S D h)) m z
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  have aux (k : Ah(R) →+* C) (hk : k (hA(R)) ^ m = 0) :
      k z = k (algebraMap D Ah(R) x) := by
    rw [← sub_eq_zero, ← map_sub, hy, map_mul, map_pow, hk, zero_mul]
  exact (aux u (by rw [hh, hm])).trans
    ((RingHom.congr_fun (polynomial_ext hh hr) x).trans (aux v hm).symm)

/-- The two actual ambient maps from the h-completion, for either `v = pt`
or the unscaled nilpotent parameter. These record ring maps only. -/
public theorem exists_slots (p : ℕ) [IsAdicComplete (pI(p, B)) B] (j : P₀(p, R) →+* B)
    (v : B) (hv : (p : B) ∣ v ∨ IsNilpotent v) :
    let i := j.comp (algebraMap (R ⊗[ℤ] R) _)
    ∃ a b : Ah(R) →+* B, a (hA(R)) = v ∧ b (hA(R)) = v ∧
      (∀ x : R, a (coeff(R, x)) = i (x ⊗ₜ[ℤ] 1)) ∧
      ∀ x : R, b (coeff(R, x)) = i (1 ⊗ₜ[ℤ] x) := by
  intro i
  let l := (Algebra.TensorProduct.includeLeft : R →ₐ[ℤ] R ⊗[ℤ] R).toRingHom
  let r := (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] R ⊗[ℤ] R).toRingHom
  obtain ⟨a, ha, ha'⟩ := exists_slot p (i.comp l) v hv
  obtain ⟨b, hb, hb'⟩ := exists_slot p (i.comp r) v hv
  exact ⟨a, b, ha, hb, ha', hb'⟩

/-- Recover both completed endpoint identities from the ordinary substitution
on the parameter and on products of coefficients. -/
public theorem slot_identities {m : ℕ} (r : Ah(R) →+* C) (hm : r (hA(R)) ^ m = 0)
    (i : R ⊗[ℤ] R →+* B) (g : B →+* C) {v : B} (hv : g v = r (hA(R)))
    (hcoeff : ∀ x y : R, g (i (x ⊗ₜ[ℤ] y)) = r (coeff(R, x * y)))
    {a b : Ah(R) →+* B} (ha : a (hA(R)) = v) (hb : b (hA(R)) = v)
    (ha' : ∀ x : R, a (coeff(R, x)) = i (x ⊗ₜ[ℤ] 1))
    (hb' : ∀ x : R, b (coeff(R, x)) = i (1 ⊗ₜ[ℤ] x)) :
    g.comp a = r ∧ g.comp b = r := by
  constructor
  · apply endpoint_ext hm ((congrArg g ha).trans hv)
    intro x
    rw [RingHom.comp_apply, ha', hcoeff, mul_one]
  · apply endpoint_ext hm ((congrArg g hb).trans hv)
    intro x
    rw [RingHom.comp_apply, hb', hcoeff, one_mul]

end Slots

end Masullo.ADII.Scholze.MixedJets
