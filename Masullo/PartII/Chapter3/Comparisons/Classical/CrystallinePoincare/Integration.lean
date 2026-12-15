module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Alternating
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Primitive
import Mathlib.LinearAlgebra.Isomorphisms

/-! Coordinate paths and primitives on the ordinary PD envelope modulo p. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.Poincare
open Crystalline DividedPowers
open scoped Classical

universe u

section Reduction
variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U] [Algebra S T] [Algebra S U]
    (p : ℕ)
local notation:max "P" A:arg => Ideal.span {(p : A)}
local notation:max "π" A:arg => Ideal.Quotient.mk (P A)

private theorem descends (f : T →ₗ[S] U) :
    LinearMap.ker (Ideal.Quotient.mkₐ S (P T)).toLinearMap ≤
      LinearMap.ker ((Ideal.Quotient.mkₐ S (P U)).toLinearMap.comp f) := by
  intro x hx
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  change π U (f ((p : T) * y)) = 0
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

/-- Reduction of an additive operator between algebras, keeping the base scalars. -/
public def reduce (f : T →ₗ[S] U) : (T ⧸ P T) →ₗ[S] (U ⧸ P U) :=
  (Ideal.Quotient.mkₐ S (P T)).toLinearMap.liftOfSurjective Ideal.Quotient.mk_surjective
    ⟨_, descends p f⟩

/-- Evaluation of a reduced operator on a representative. -/
public theorem reduce_mk (f : T →ₗ[S] U) (x : T) :
    reduce p f (π T x) = π U (f x) :=
  LinearMap.equivOfSurjective_apply (m := x) Ideal.Quotient.mk_surjective (descends p f)

end Reduction

attribute [local instance] dpMorphismRingHomClass

variable {A : DividedPowerRing.{u}} {ι : Type u} [Fintype ι] {J : Ideal (MvPolynomial ι A)}
    {hJ : A.ideal.map (algebraMap A (MvPolynomial ι A)) ≤ J}
    (E : DividedPowerEnvelope A (algebraMap A (MvPolynomial ι A)) J hJ)
    (p : ℕ)
local notation "R" => DividedPowerRing.carrier (DividedPowerEnvelope.object E)
local notation "γ" => E.object.dividedPowers
local notation "P" => Ideal.span {(p : R)}
local notation "T" => R ⧸ P
local notation "π" => Ideal.Quotient.mk P
local notation "Y" => envelopeCoord E
local notation "δ" => envelopeDelta E

/-- The partial derivative in the given ordinary PD envelope. -/
@[expose] public def partialD (i : ι) :
    letI := E.structureMap.toRingHom.toAlgebra
    R →ₗ[A] R := by
  let := E.structureMap.toRingHom.toAlgebra
  refine { δ i with map_smul' := fun a x => ?_ }
  obtain ⟨D,hD,-⟩ := PDCoordinate.delta_spec E i
  change δ i (E.structureMap a * x) = E.structureMap a * δ i x
  have hd : D (E.structureMap a) = 0 := D.map_ringHom a
  rw [← hD, D.leibniz, hd, smul_zero, add_zero, hD]
  rfl

/-- The partial derivative modulo p. -/
@[expose] public def modD (i : ι) :
    letI := E.structureMap.toRingHom.toAlgebra
    T →ₗ[A] T := by
  let := E.structureMap.toRingHom.toAlgebra
  exact reduce p (partialD E i)

/-- The reduced partial derivative may be computed before reduction. -/
public theorem modD_mk (i : ι) (x : R) :
    modD E p i (π x) = π (δ i x) := by
  let := E.structureMap.toRingHom.toAlgebra
  exact reduce_mk p (partialD E i) x

private theorem move (q r : DPMorphism (γ) (γ))
    (hq : q.comp E.structureMap = E.structureMap) (hr : r.comp E.structureMap = E.structureMap)
    (i : ι) (he : ∀ j, j ≠ i → r (Y j) = q (Y j))
    (hs : ∀ j, r (Y j) - q (Y j) ∈ E.object.ideal) :
    letI := E.structureMap.toRingHom.toAlgebra
    ∃ I : R →ₗ[A] R, (∀ x, I (δ i x) = r x - q x) ∧
      ∀ x k, δ k (I x) = (∑ j, I (δ j x) * δ k (q (Y j))) +
        r x * δ k (r (Y i) - q (Y i)) := by
  let := E.structureMap.toRingHom.toAlgebra
  obtain ⟨I,-,hl,hI,hg⟩ := PDCoordinate.integral_data E i q r (hr.trans hq.symm) he hs
  have ha (a : A) : q (E.structureMap a) = E.structureMap a := DFunLike.congr_fun hq a
  let L : R →ₗ[A] R :=
    { I with
      map_smul' := fun a x => by
        change I (E.structureMap a * x) = E.structureMap a * I x
        rw [hl, ha] }
  refine ⟨L, fun x => by rw [hI, add_sub_cancel_left]; rfl, fun x k => ?_⟩
  obtain ⟨D,hD,-⟩ := PDCoordinate.delta_spec E k
  rw [hq] at hg
  have H := hg D x
  simp only [hD] at H
  exact H

local notation "D" => modD E p

/-- Piecewise coordinate substitution, with the fundamental theorem of calculus
and the moving endpoint formula descended to the quotient by p. -/
public theorem paths (U : DPMorphism (γ) (γ))
    (ha : U.comp E.structureMap = E.structureMap)
    (hm : ∀ j, U (Y j) - Y j ∈ E.object.ideal) :
    letI := E.structureMap.toRingHom.toAlgebra
    let z := fun (s : Finset ι) j => if j ∈ s then π (U (Y j)) else π (Y j)
    ∃ F : Finset ι → T →ₗ[A] T, (∀ x, F ∅ x = x) ∧
      (∀ s, (∀ j, j ∉ s → U (Y j) = Y j) → ∀ x, F s (π x) = π (U x)) ∧
      ∀ s i, i ∉ s → ∃ I : T →ₗ[A] T, (∀ x, I (D i x) = F (insert i s) x - F s x) ∧
        ∀ x k, D k (I x) = (∑ j, I (D j x) * D k (z s j)) +
          F (insert i s) x * D k (z (insert i s) i - z s i) := by
  let := E.structureMap.toRingHom.toAlgebra
  intro z
  let b (s : Finset ι) (j : ι) := if j ∈ s then U (Y j) else Y j
  have hb (s j) : b s j - Y j ∈ E.object.ideal := by
    unfold b
    split
    · exact hm j
    · rw [sub_self]; exact Ideal.zero_mem _
  choose q hq hv using fun s => exists_envelope_dpMorphism E E.object E.structureMap (b s)
    (envelope_eval₂Hom_map_le_of_sub_mem E E.object (.id _) _ (hb s))
  let f (s) : R →ₗ[A] R :=
    { (q s).toRingHom.toAddMonoidHom with
      map_smul' := fun a x => by
        have he : q s (E.structureMap a) = E.structureMap a := DFunLike.congr_fun (hq s) _
        change q s (E.structureMap a * x) = E.structureMap a * q s x
        rw [map_mul, he] }
  let F s := reduce p (f s)
  have hf (s x) : F s (π x) = π (q s x) := reduce_mk p (f s) x
  have hz (s j) : z s j = π (q s (Y j)) := by
    rw [hv]; unfold z b; split <;> rfl
  refine ⟨F, ?_, ?_, ?_⟩
  · have he : q ∅ = .id _ := envelope_dpMorphism_ext E _ _ (hq _) fun j =>
      (hv _ _).trans (ite_eq_right (Finset.notMem_empty j))
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hf, he]; rfl
  · intro s hs x
    have he : q s = U := by
      apply envelope_dpMorphism_ext E _ _ ((hq s).trans ha.symm)
      intro j
      rw [hv]
      unfold b
      split
      · rfl
      · exact (hs j ‹_›).symm
    rw [hf, he]
  · intro s i _
    obtain ⟨I,hI,hg⟩ := move E (q s) (q (insert i s)) (hq _) (hq _) i
      (fun j hj => by simp only [hv, b, Finset.mem_insert, hj, false_or])
      (fun j => by
        rw [hv, hv, ← sub_sub_sub_cancel_right _ _ (Y j)]
        exact Ideal.sub_mem _ (hb _ _) (hb _ _))
    refine ⟨reduce p I, ?_, ?_⟩
    · intro x
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [modD_mk, reduce_mk, hI, map_sub, hf, hf]
    · intro x k
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [hz, ← map_sub (π), modD_mk, reduce_mk, hf, hg, map_add, map_sum, map_mul]

/-- Horizontal sections are invariant under simultaneous movement of all
coordinates on which their derivatives vanish. -/
public theorem fixed (U : DPMorphism (γ) (γ))
    (ha : U.comp E.structureMap = E.structureMap)
    (hm : ∀ j, U (Y j) - Y j ∈ E.object.ideal)
    (s : Finset ι) (hs : ∀ j, j ∉ s → U (Y j) = Y j)
    (x : R) (hx : ∀ j ∈ s, D j (π x) = 0) : π (U x) = π x := by
  let := E.structureMap.toRingHom.toAlgebra
  obtain ⟨F,h0,h1,hI⟩ := paths E p U ha hm
  rw [← h1 _ hs]
  clear hs
  induction s using Finset.induction_on with
  | empty => exact h0 _
  | @insert i s hi ih =>
    obtain ⟨I,ht,-⟩ := hI s i hi
    have h := ht (π x)
    rw [hx _ (Finset.mem_insert_self _ _), map_zero, eq_comm, sub_eq_zero] at h
    exact h.trans (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

/-- A primitive in one coordinate. The lower endpoint for that coordinate
is given by U, independent of the coordinate itself. -/
public theorem primitive (U : DPMorphism (γ) (γ))
    (ha : U.comp E.structureMap = E.structureMap)
    (hm : ∀ j, U (Y j) - Y j ∈ E.object.ideal)
    (i : ι) (hi : δ i (U (Y i)) = 0) :
    letI := E.structureMap.toRingHom.toAlgebra
    ∃ H : T →ₗ[A] T, (∀ x, D i (H x) = x) ∧
      ∀ j, j ≠ i → δ j (U (Y i)) = 0 → ∀ x, D j (H x) = H (D j x) := by
  let := E.structureMap.toRingHom.toAlgebra
  obtain ⟨F,h0,-,hI⟩ := paths E p U ha hm
  obtain ⟨I,ht,hg⟩ := hI ∅ i (Finset.notMem_empty i)
  have h (x : T) (k : ι) (hk : δ k (U (Y i)) = 0) :
      D k (I x) = I (D k x) + F (insert i ∅) x * (0 - if k = i then 1 else 0) := by
    simpa only [Finset.notMem_empty, Finset.mem_insert_self, ite_true, ite_false, map_sub,
      modD_mk, hk, envelopeDelta_coord, map_zero, apply_ite (π), map_one, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ] using hg x k
  refine ⟨-I, fun x => ?_, fun j hj hd x => ?_⟩
  · rw [LinearMap.neg_apply, map_neg, h x i hi, ite_eq_left rfl, zero_sub, mul_neg, mul_one,
      ht, h0]
    abel
  · rw [LinearMap.neg_apply, map_neg, h x j hd, ite_eq_right hj, sub_self, mul_zero, add_zero,
      LinearMap.neg_apply]

end Masullo.ADIV.PrimeComparison.Poincare
