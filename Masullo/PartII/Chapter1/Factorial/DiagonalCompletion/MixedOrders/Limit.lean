module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.MixedOrders.Weights
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FactorialLimit.Reduction
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Mixed orders and reduction of the factorial limit

Complete (2026-12-13), Proposition II.1.5.3.1 and Theorem II.1.5.3.2,
pp. 153–154. First compare the limits of the reduced levels. For the comparison
after completion we transfer the colon condition from the prime-power algebra,
using the same full scalar bᵣ on the two algebras. This requires no completeness
of the base and no colon hypothesis on the enlarged algebra.
-/

public section
noncomputable section
namespace Masullo.ADIV.MixedOrders
open FactorialLimit

universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] {I : Ideal A} {f : B →ₐ[A] C}
  {T : Masullo.System B} {U : Masullo.System C}

/-- Paper: Complete Definition II.1.4.1.1, p. 146. At each level the two systems
use the same scalar and the order ideal on B is pulled back from C. -/
@[expose] def WeightedLevels (f : B →ₐ[A] C) (T : Masullo.System B) (U : Masullo.System C) : Prop :=
  ∀ n, ∃ (b : A) (M : Ideal C),
    T.level n = Ideal.span {algebraMap A B b} * M.comap f ∧
    U.level n = Ideal.span {algebraMap A C b} * M

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. For the system of order ideals
Mᵣ, indexed at n = r−1, the tower defining the factorial completion. -/
@[expose] def factorialSystem (d : ℕ → A) (M : Masullo.System C) : Masullo.System C where
  level n := Ideal.span {algebraMap A C (weight d (n+1))} * M.level n
  anti := fun _ _ h => Ideal.mul_mono (Ideal.span_singleton_le_span_singleton.mpr
    (map_dvd (algebraMap A C) (weight_dvd d (Nat.succ_le_succ h)))) (M.anti h)

/-- The order system obtained by restricting the jets to the smaller algebra. -/
@[expose] def restrictOrder (f : B →ₐ[A] C) (M : Masullo.System C) : Masullo.System B where
  level n := (M.level n).comap f
  anti := fun _ _ h => Ideal.comap_mono (M.anti h)

/-- In particular all the limit comparisons below apply with the full
factorial and any decreasing family of rational jet kernels. -/
theorem factorial_levels (f : B →ₐ[A] C) (d : ℕ → A) (M : Masullo.System C) :
    WeightedLevels f (factorialSystem d (restrictOrder f M)) (factorialSystem d M) :=
  fun n => ⟨weight d (n+1), M.level n, rfl, rfl⟩

/-- The inclusion sends each weighted ideal into the corresponding ideal. -/
theorem WeightedLevels.map (hw : WeightedLevels f T U) (n : ℕ) :
    T.level n ≤ (U.level n).comap f.toRingHom := by
  obtain ⟨b, M, hb, hc⟩ := hw n
  rw [hb, hc, ← Ideal.map_le_iff_le_comap, Ideal.map_mul, Ideal.map_span,
    Set.image_singleton, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, f.commutes,
    Ideal.map_coe]
  exact Ideal.mul_mono le_rfl Ideal.map_comap_le

/-- Clearing persists for any positive power of the ideal. -/
theorem Clears.pow (hf : Clears I f) {s : ℕ} (hs : s ≠ 0) : Clears (I ^ s) f := by
  intro x
  obtain ⟨d, hd, h⟩ := hf x
  exact ⟨d, (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk I hs).mpr hd, h⟩

/-- The extension of each reduced level is the entire reduced level. -/
theorem WeightedLevels.map_addIdeal (hw : WeightedLevels f T U) (hf : Clears I f) (n : ℕ) :
    ((T.addIdeal (I.map (algebraMap A B))).level n).map f =
      (U.addIdeal (I.map (algebraMap A C))).level n := by
  obtain ⟨b, M, hb, hc⟩ := hw n
  have h := hf.map_precision 1 M b 1 (isUnit_one.map _)
  rw [mul_one, precision, precision, pow_one, sup_comm, sup_comm (I.map (algebraMap A C))] at h
  rw [Masullo.System.addIdeal_level, Masullo.System.addIdeal_level, hb, hc]
  exact h

section

private theorem cancel_mod {c d : A} (hd : IsUnit (Ideal.Quotient.mk (Ideal.span {c}) d))
    {J : Ideal C} {x : C} (hx : algebraMap A C c * x ∈ J) (hy : algebraMap A C d * x ∈ J) :
    x ∈ J := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hd
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have he : a * d - 1 ∈ Ideal.span {c} :=
    Ideal.Quotient.eq.mp (by rw [mul_comm, map_mul, ha, map_one])
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp he
  have hz : algebraMap A C (a * d - b * c) * x ∈ J := by
    rw [map_sub, map_mul, map_mul, sub_mul, mul_assoc, mul_assoc]
    exact J.sub_mem (J.mul_mem_left _ hy) (J.mul_mem_left _ hx)
  rwa [hb, sub_sub_cancel, map_one, one_mul] at hz

end

/-- Transfer one colon bound with exactly its original pair of orders.
Clear x and the unweighted factor of cx simultaneously. The product of the
two multipliers is a unit modulo c, while cx already lies in the lower level. -/
theorem WeightedLevels.colon (hw : WeightedLevels f T U) (hi : Function.Injective f)
    {c : A} (hf : Clears (Ideal.span {c}) f) {r t : ℕ} (hrt : r ≤ t)
    (hcol : ∀ y, algebraMap A B c * y ∈ T.level t → y ∈ T.level r)
    (x : C) (hx : algebraMap A C c * x ∈ U.level t) : x ∈ U.level r := by
  obtain ⟨b, M, hb, hc⟩ := hw t
  obtain ⟨z, hz, he⟩ := Ideal.mem_span_singleton_mul.mp (hc ▸ hx :
    algebraMap A C c * x ∈ Ideal.span {algebraMap A C b} * M)
  obtain ⟨d, hd, y, hy⟩ := hf x
  obtain ⟨e, hu, w, hw'⟩ := hf z
  have hm : w ∈ M.comap f := by
    rw [Ideal.mem_comap, ← hw']
    exact M.mul_mem_left _ hz
  have hmul : algebraMap A B c * (algebraMap A B e * y) =
      algebraMap A B b * (algebraMap A B d * w) := by
    apply hi
    simp only [map_mul, f.commutes, ← hy, ← hw']
    rw [mul_left_comm, mul_left_comm (algebraMap A C c), ← he,
      mul_left_comm (algebraMap A C b), mul_left_comm (algebraMap A C b),
      mul_left_comm (algebraMap A C d) (algebraMap A C e)]
  have hmem : algebraMap A B e * y ∈ T.level r := by
    apply hcol
    rw [hmul, hb]
    exact Ideal.mem_span_singleton_mul.mpr ⟨_, (M.comap f).mul_mem_left _ hm, rfl⟩
  apply cancel_mod (d := e * d) (by rw [map_mul]; exact hu.mul hd) (U.anti hrt hx)
  rw [map_mul, mul_assoc, hy, ← f.commutes, ← map_mul]
  exact hw.map r hmem

/-- In Proposition II.1.5.3.1 it suffices to check the reduction hypotheses
on the prime-power algebra. This includes the separate zero-ideal case. -/
theorem WeightedLevels.reduction (hw : WeightedLevels f T U) (hi : Function.Injective f)
    (hf : Clears I f) (hT : ReductionHypotheses T I) : ReductionHypotheses U I := by
  rcases hT with h | ⟨c, hc, rfl, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨c, hc, rfl, fun r => ?_⟩
    obtain ⟨t, hrt, hcol⟩ := h r
    exact ⟨t, hrt, hw.colon hi hf hrt hcol⟩

section

private theorem bijective_limit {g : B →+* C}
    (h : ∀ n, T.level n ≤ (U.level n).comap g)
    (k : T.limit → U.limit)
    (hk : ∀ (x : T.limit) n, (k x).val n = Ideal.quotientMap _ g (h n) (x.val n))
    (hb : ∀ n, Function.Bijective (Ideal.quotientMap _ g (h n))) :
    Function.Bijective k := by
  have heq : k = ⇑(T.map U g id monotone_id h) :=
    funext fun x => Subtype.ext (funext (hk x))
  rw [heq]
  constructor
  · intro x y he
    exact Subtype.ext (funext fun n => (hb n).1
      (congrArg (fun z : U.limit => z.val n) he))
  · intro y
    choose x hx using fun n => (hb n).2 (y.val n)
    have hcompat : x ∈ T.limit := by
      rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
      intro n
      apply (hb n).1
      change Ideal.quotientMap _ g (h n) (T.step n (x (n + 1))) = _
      rw [hx n, ← U.compat y (Nat.le_succ n), ← hx (n + 1)]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x (n + 1))
      rw [← ha]
      rfl
    exact ⟨⟨x, hcompat⟩, Subtype.ext (funext hx)⟩

end

local notation "L" => I.map (algebraMap A B)
local notation "L'" => I.map (algebraMap A C)

/-- Paper: Complete Equation (II.1.5.3.2), p. 153. The limits of the reduced levels
are canonically isomorphic. No colon or regularity hypothesis enters here. -/
def WeightedLevels.reducedEquiv (hw : WeightedLevels f T U) (hi : Function.Injective f)
    (hf : Clears I f) :
    letI := reducedAlgebra T I
    letI := reducedAlgebra U I
    (T.addIdeal L).limit ≃ₐ[A ⧸ I] (U.addIdeal L').limit := by
  letI := reducedAlgebra T I
  letI := reducedAlgebra U I
  refine AlgEquiv.ofBijective (reducedMap T I U f hw.map)
    (bijective_limit (map_level_sup T I U f hw.map) _
      (reducedMap_apply T I U f hw.map) fun n => ?_)
  have h : (I ^ 1).map (algebraMap A B) ≤ (T.addIdeal L).level n := by
    rw [pow_one, Masullo.System.addIdeal_level]
    exact le_sup_right
  let e := hf.quotientEquiv hi 1 h (hw.map_addIdeal hf n)
  have eq : Ideal.quotientMap _ f.toRingHom (map_level_sup T I U f hw.map n) = e.toRingEquiv.toRingHom := by
    ext x
    exact (hf.quotientEquiv_mk hi 1 h (hw.map_addIdeal hf n) x).symm
  rw [eq]
  exact e.bijective

/-- On each reduced coordinate the equivalence is induced by inclusion. -/
theorem WeightedLevels.reducedEquiv_apply (hw : WeightedLevels f T U) (hi : Function.Injective f)
    (hf : Clears I f) (x : (T.addIdeal L).limit) (n : ℕ) :
    (hw.reducedEquiv hi hf x).val n =
      Ideal.quotientMap _ f.toRingHom (map_level_sup T I U f hw.map n) (x.val n) :=
  reducedMap_apply T I U f hw.map x n

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. If reduction passes through the
prime-power limit by the colon criterion, then the two completed algebras
have the same reduction. Apply with I replaced by any positive power. -/
def WeightedLevels.completionEquiv (hw : WeightedLevels f T U) (hi : Function.Injective f)
    (hf : Clears I f) (ht : ReductionHypotheses T I) :
    letI := limitAlgebra T A
    letI := limitAlgebra U A
    (T.limit ⧸ I.map (algebraMap A T.limit)) ≃ₐ[A ⧸ I]
      (U.limit ⧸ I.map (algebraMap A U.limit)) := by
  letI := limitAlgebra T A
  letI := limitAlgebra U A
  letI := reducedAlgebra T I
  letI := reducedAlgebra U I
  exact ((quotientEquiv T I ht).trans (hw.reducedEquiv hi hf)).trans
    (quotientEquiv U I (hw.reduction hi hf ht)).symm

/-- The equivalence of reductions after completion is induced by the
original inclusion on compatible families. -/
theorem WeightedLevels.completionEquiv_mk (hw : WeightedLevels f T U) (hi : Function.Injective f)
    (hf : Clears I f) (ht : ReductionHypotheses T I) (x : T.limit) :
    letI := limitAlgebra T A
    letI := limitAlgebra U A
    hw.completionEquiv hi hf ht (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (limitMap T U f hw.map x) := by
  let := limitAlgebra T A
  let := limitAlgebra U A
  let := reducedAlgebra T I
  let := reducedAlgebra U I
  have hu := hw.reduction hi hf ht
  apply (quotientEquiv U I hu).injective
  rw [quotientEquiv_natural T I U f hw.map ht hu, completionEquiv,
    AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  rfl

section Derived

open CategoryTheory CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The map of completed algebras
induced by inclusion becomes an isomorphism after derived reduction.
Only the prime-power system needs an input colon bound. -/
theorem WeightedLevels.derived_isIso (hw : WeightedLevels f T U) (hi : Function.Injective f)
    (hf : Clears I f) (ht : ReductionHypotheses T I) :
    letI := limitAlgebra T A
    letI := limitAlgebra U A
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    IsIso ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)).functor.map
      (S.map (ModuleCat.ofHom (limitMap T U f hw.map).toLinearMap))) := by
  let := limitAlgebra T A
  let := limitAlgebra U A
  let := reducedAlgebra T I
  let := reducedAlgebra U I
  have hu := hw.reduction hi hf ht
  have : IsIso (ModuleCat.ofHom (reducedMap T I U f hw.map).toLinearMap) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (hw.reducedEquiv hi hf).bijective
  dsimp only
  rw [← isIso_comp_right_iff _ (derivedEquiv U I hu).hom,
    derivedEquiv_natural T I U f hw.map ht hu]
  infer_instance

end Derived
end Masullo.ADIV.MixedOrders
