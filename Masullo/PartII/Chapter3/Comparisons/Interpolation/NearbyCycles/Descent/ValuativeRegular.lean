module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportFormal
public import Mathlib.RingTheory.Valuation.ValuationRing
public import StacksFrontier.RingTheory.AbsolutelyIntegrallyClosed
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidValue
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.GenericConstants
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Acyclic.Absolutely

/-! Complete II.3.8.4.1, p. 211. Localization of products of absolutely
integrally closed valuation domains at coordinatewise regular denominators,
before and after reduction modulo the extended valuation prime. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeRegular
open CategoryTheory HomologicalComplex PrimeSpectrum PrismTilt
open scoped Pointwise nonZeroDivisors
universe u

section Comparison
variable {R : Type u} [CommRing R] (S : Submonoid R)

/-- If idempotent fractions have divisible numerators, they descend uniquely. -/
private theorem idempotents (hS : S ≤ R⁰)
    (hd : ∀ t s : R, s ∈ S → t * t = t * s → s ∣ t) :
    let g := algebraMap R (Localization S)
    Function.Bijective (fun z : {z : R // IsIdempotentElem z} ↦
      (⟨g z.val, z.property.map g⟩ : {w : Localization S // IsIdempotentElem w})) := by
  let g := algebraMap R (Localization S)
  have hi := IsLocalization.injective (Localization S) hS
  refine ⟨fun _ _ e ↦ Subtype.ext (hi (congrArg Subtype.val e)), ?_⟩
  intro z
  obtain ⟨⟨t, s⟩, he⟩ := IsLocalization.surj S z.val
  change z.val * g s = g t at he
  have ht : t * t = t * s := by
    apply hi
    change g _ = g _
    rw [map_mul, map_mul, ← he, mul_mul_mul_comm, z.property.eq, mul_assoc]
  obtain ⟨a, ha⟩ := hd t s s.property ht
  have haz : g a = z.val := by
    apply (IsLocalization.map_units (Localization S) s).mul_right_cancel
    rw [he, ha, map_mul, mul_comm]
  have hi' : IsIdempotentElem a := by
    apply hi
    change g (a * a) = g a
    rw [map_mul, haz, z.property.eq]
  exact ⟨⟨a, hi'⟩, Subtype.ext haz⟩

private theorem ring_functions {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B)
    (h : Function.Bijective (fun z : {z : A // IsIdempotentElem z} ↦
      (⟨g z.val, z.property.map g⟩ : {w : B // IsIdempotentElem w})))
    (K : Type (u+1)) [CommRing K] :
    Function.Bijective (LocallyConstant.comap (Sharp.pull g) (Z := K)) := by
  let e := Equiv.ofBijective _ h
  let E := clopensOfMultiplicativeEquiv e g.toMonoidHom (fun _ ↦ rfl)
  have he : ∀ s, ∀ y : PrimeSpectrum B, y ∈ E s ↔ comap g y ∈ s := by
    intro s y
    obtain ⟨x, rfl⟩ := isIdempotentElemEquivClopens.surjective s
    dsimp only [E]
    rw [clopensOfMultiplicativeEquiv_apply]
    exact Iff.rfl
  have eq : LocallyConstant.comap (Sharp.pull g) (Z := K) = ⇑(constantsEquiv E K) := by
    funext f
    ext y
    symm
    rw [constantsEquiv_apply_iff, he]
    rfl
  rw [eq]
  exact (constantsEquiv E K).bijective

private theorem localize (m : ℕ) [NeZero m] (hR : IsAbsolutelyIntegrallyClosed R)
    (hS : S ≤ R⁰) (hd : ∀ t s : R, s ∈ S → t * t = t * s → s ∣ t) :
    QuasiIso ((ArcSupport.etale m).map
      (CommRingCat.ofHom (algebraMap R (Localization S)))) := by
  refine RigidValue.compare _ m hR (isAbsolutelyIntegrallyClosed_localization R S _ hR) ?_
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ring_functions _ (idempotents S hS hd) (ULift.{u+1} (ZMod 0))

end Comparison

section Algebra
variable {V W : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing W] (p : Ideal V) [p.IsPrime] (f : V →+* W)

/-- Division by a denominator outside the prime preserves the extended ideal. -/
private theorem divide {s : W} (hs : s ∈ p.primeCompl.map f) {x : W}
    (hx : x ∈ p.map f) : ∃ y ∈ p.map f, s * y = x := by
  obtain ⟨t, ht, rfl⟩ := Submonoid.mem_map.mp hs
  suffices h : p.map f ≤ f t • p.map f from
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (h hx)
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  rw [Ideal.mem_comap, Submodule.mem_smul_pointwise_iff_exists]
  rcases ValuationRing.dvd_total t a with ⟨b, hb⟩ | h
  · rw [hb] at ha
    have hb' := (Ideal.IsPrime.mem_or_mem (inferInstance : p.IsPrime) ha).resolve_left ht
    exact ⟨f b, Ideal.mem_map_of_mem f hb', by rw [hb, map_mul]; rfl⟩
  · exact (ht (p.mem_of_dvd h ha)).elim

end Algebra

section Product
variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
variable {ι : Type u} {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    [∀ i, ValuationRing (A i)]

/-- In a coordinate where `t` divides `s`, the hypothesis gives `t * s ∣ t * t`.
Cancel nonzero `t` there and use total divisibility in the other coordinates. -/
private theorem divisible (t s : ∀ i, A i) (h : s * s ∣ t * t - t * s) : s ∣ t := by
  obtain ⟨a, ha⟩ := h
  suffices hv : ∀ i, s i ∣ t i by
    choose b hb using hv
    exact ⟨b, funext hb⟩
  intro i
  by_cases ht : t i = 0
  · rw [ht]
    exact dvd_zero _
  rcases ValuationRing.dvd_total (s i) (t i) with hs | hs
  · exact hs
  have hk : s i * s i ∣ t i * t i - t i * s i := ⟨a i, congrFun ha i⟩
  have hl : t i * s i ∣ t i * t i - t i * s i := (mul_dvd_mul_right hs _).trans hk
  apply (mul_dvd_mul_iff_left ht).mp
  simpa only [sub_add_cancel] using dvd_add hl (dvd_refl (t i * s i))


/-- Paper: Complete II.3.8.4.1, p. 211. Auxiliary valuative excision step.
For a product of absolutely integrally closed valuation domains where
all denominators are regular in every coordinate, both localization maps
induce quasi-isomorphisms of torsion étale cochains. -/
public theorem baseChange (m : ℕ) [NeZero m] (p : Ideal V) [p.IsPrime]
    (f : V →+* (∀ i, A i)) (hA : ∀ i, IsAbsolutelyIntegrallyClosed (A i))
    (hf : ∀ i s, s ∉ p → f s i ≠ 0) :
    let I := p.map f
    let S := p.primeCompl.map f
    QuasiIso ((ArcSupport.etale m).map
      (CommRingCat.ofHom (algebraMap (∀ i, A i) (Localization S)))) ∧
      QuasiIso ((ArcSupport.etale m).map (CommRingCat.ofHom
        (algebraMap ((∀ i, A i) ⧸ I) (Localization (S.map (Ideal.Quotient.mk I)))))) := by
  let I := p.map f
  let S := p.primeCompl.map f
  have hW := Acyclic.product_aic A hA
  have cancel (s : ∀ i, A i) (hs : s ∈ S) {a b : ∀ i, A i} (e : s * a = s * b) : a = b := by
    obtain ⟨x, hx, rfl⟩ := Submonoid.mem_map.mp hs
    exact funext fun i ↦ mul_left_cancel₀ (hf i x hx) (congrFun e i)
  refine ⟨localize S m hW ?_ ?_,
    localize _ m (isAbsolutelyIntegrallyClosed_quotient _ I hW) ?_ ?_⟩
  · intro s hs
    exact mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ cancel s hs (hx.trans (mul_zero s).symm)
  · intro t s _ ht
    exact divisible t s (by rw [ht, sub_self]; exact dvd_zero _)
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hz
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul] at hx
    obtain ⟨a, ha, he⟩ := divide p f hs (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((cancel s hs he) ▸ ha)
  · intro x z hz he
    obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hz
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, ← map_mul] at he
    obtain ⟨a, ha, he'⟩ := divide p f hs (Ideal.Quotient.eq.mp he)
    obtain ⟨b, _, hb⟩ := divide p f hs ha
    apply map_dvd
    apply divisible
    exact ⟨b, by rw [mul_assoc, hb, he']⟩

end Product
end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeRegular
