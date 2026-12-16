module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Reduction
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Empty
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Regular
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Prismatic.Rigidity
import TauCeti.RingTheory.Prismatic.Orientation

/-! Complete II.3.8.4.1. Emptiness after completion on a relative affine. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory AlgebraicGeometry PrimeComparison TauCeti DeltaRing
attribute [local instance] HasDerivedCategory.standard
universe u


variable {T : Type u} [CommRing T] {p : Nat.Primes} [Fact p.val.Prime]
    [DeltaRing p.val T] (P : Prism p.val T)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) {e : T}
    (he : P.ideal = Ideal.span {e}) {R : CommAlgCat.{u} (T ⧸ P.ideal)}
    [Algebra.Smooth (T ⧸ P.ideal) R] {D : RelativeCech p R} (E : RelativeLaurent D e)

include perf he in
/-- In the empty case p is in the distinguished ideal of every test prism,
including prisms which are not assumed flat. -/
public theorem prime_mem_mark
    (h : let W := AdicCompletion (Ideal.span {(p.val : R)}) R
         IsEmpty (Spec (CommRingCat.of (Localization.Away (p.val : W)))))
    {S : CommAlgCat.{u} T} (Z : RelativeMark p R S) :
    (p.val : S) ∈ @Prism.ideal p.val _ S _ Z.delta Z.prism := by
  let o : P.Orientation := ⟨e, he⟩
  obtain ⟨n, x, hx⟩ := LaurentChart.empty_relation (S := R) p.val h
  have hp := LaurentChart.flat_perfect_residue_bound perf
    (isDistinguished_iff.mp o.isDistinguished) he n _ hx
  let := Z.delta
  let I := P.ideal.map (algebraMap T S)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Z.mark x)
  have ht := congrArg Z.mark hp
  rw [map_mul, map_natCast, map_sub, map_one, map_mul, map_natCast, ← hy, map_zero] at ht
  have hu : IsUnit (1 - (p.val : S) * y) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [sub_right_comm, sub_self, zero_sub]
    exact neg_mem (Ideal.mul_mem_right _ _ Z.prism.natCast_mem_jacobson)
  rw [Z.ideal_eq, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  apply (hu.map (Ideal.Quotient.mk I)).mul_right_cancel
  rw [zero_mul, map_sub, map_one, map_mul, map_natCast]
  exact ht

include perf he in
/-- The Frobenius-orbit localization inverts p at every simplex if the
generic fibre of the affine after p-adic completion is empty. -/
public theorem prime_unit_of_empty
    (h : let W := AdicCompletion (Ideal.span {(p.val : R)}) R
         IsEmpty (Spec (CommRingCat.of (Localization.Away (p.val : W)))))
    (a : SimplexCategory) : IsUnit (p.val : E.rings.obj a) := by
  let Z := D.point a
  let S := D.rings.obj a
  let := Z.delta
  have hp := prime_mem_mark P perf he h Z
  have hI : Ideal.span {(p.val : S)} = Z.prism.ideal :=
    DeltaRing.eq_of_le_of_natCast_mem_sup_map_frobenius
      ((Ideal.span_singleton_le_iff_mem _).mpr hp) Z.prism.ideal_le_jacobson
      Z.prism.natCast_mem_jacobson (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hd : (p.val : S) ∣ algebraMap T S e := by
    rw [← Ideal.mem_span_singleton, hI, Z.ideal_eq, congrArg (fun J => Ideal.map (algebraMap T S) J) he, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton_self _
  have hu : IsUnit (E.loc a (algebraMap T S e)) := by
    let := (E.loc a).toAlgebra
    let M := Submonoid.closure (Set.range (fun n : ℕ =>
      algebraMap T S ((DeltaRing.frobenius p.val T)^[n] e)))
    have : IsLocalization M (E.rings.obj a) := E.localizes a
    exact IsLocalization.map_units (E.rings.obj a)
      (⟨algebraMap T S e, Submonoid.subset_closure ⟨0, rfl⟩⟩ : M)
  have hm := map_dvd (E.loc a) hd
  rw [map_natCast] at hm
  exact isUnit_of_dvd_unit hm hu


open CategoryTheory.Pretriangulated FiniteFixed EtaleCoefficients

include perf he in
/-- The actual integral-to-Laurent comparison exists and is an isomorphism
modulo p in the empty case. The condition is on the given affine alone. -/
public theorem integral_of_empty
    (h : let W := AdicCompletion (Ideal.span {(p.val : R)}) R
         IsEmpty (Spec (CommRingCat.of (Localization.Away (p.val : W))))) :
    E.HasIntegralComparison := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  unfold RelativeLaurent.HasIntegralComparison
  intro Rhat Y U alt K φ fibre
  refine ⟨0, ?_⟩
  have hz := (LaurentChart.sections_zero Y h p.val).of_iso (integralReductionIso Y p.val)
  have hu := LaurentChart.nsmul_alternating E.rings p.val (prime_unit_of_empty P perf he E h)
  have hk := LaurentChart.lifted_reduction_zero K p.val hu
  obtain ⟨i, j, ht⟩ := finiteFixedPoints_isFibre φ p.val
  have ht' := Triangle.isZero₁_of_isIso₂ _ ht (hk.isIso hk _)
  have hf := ht'.of_iso (liftedReductionIso φ p.val)
  exact hz.isIso hf _


include perf he in
/-- In applying `nearbyCycles_affineBasis_of_integral`, only affines with
nonempty generic fibre need an integral comparison as input. -/
public theorem integral_of_nonempty_case
    (hn : let W := AdicCompletion (Ideal.span {(p.val : R)}) R
          Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
            E.HasIntegralComparison) : E.HasIntegralComparison := by
  let W := AdicCompletion (Ideal.span {(p.val : R)}) R
  let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
  rcases isEmpty_or_nonempty Y with h | h
  · exact integral_of_empty P perf he E h
  · exact hn h

end Masullo.ADIV.Interpolation.NearbyCycles
