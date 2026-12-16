module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeResult
import Mathlib.Algebra.Ring.Equiv

/-! Auxiliary detection criterion for Complete II.3.8.4.1, p. 211. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativePartition

open CategoryTheory Limits ValuativeDetection
universe u

section Partition

private def partitionLimit {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)] (s : Set ι) :
    IsLimit (BinaryFan.mk (proj A s) (proj A sᶜ)) := by
  classical
  let e := RingEquiv.piEquivPiSubtypeProd (fun i ↦ i ∈ s) A
  refine BinaryFan.isLimitMk (fun t ↦ CommRingCat.ofHom
    (e.symm.toRingHom.comp (t.fst.hom.prod t.snd.hom))) ?_ ?_ ?_
  · intro t
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact congrArg Prod.fst (e.apply_symm_apply (t.fst.hom x, t.snd.hom x))
  · intro t
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact congrArg Prod.snd (e.apply_symm_apply (t.fst.hom x, t.snd.hom x))
  · intro t m h₁ h₂
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply e.injective
    refine Eq.trans ?_ (e.apply_symm_apply (t.fst.hom x, t.snd.hom x)).symm
    exact Prod.ext (congrArg (fun k ↦ CommRingCat.Hom.hom k x) h₁)
      (congrArg (fun k ↦ CommRingCat.Hom.hom k x) h₂)

private theorem map_zero_of_denominators {B : CommRingCat.{u}} [IsDomain B] [ValuationRing B]
    (p : Ideal B) {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)]
    (b : B ⟶ CommRingCat.of (∀ i, A i)) (h : ∀ i, ∃ s ∉ p, b.hom s i = 0) :
    p.map b.hom = ⊥ := by
  apply eq_bot_iff.mpr
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  rw [Ideal.mem_comap, Ideal.mem_bot]
  funext i
  obtain ⟨s, hs, e⟩ := h i
  rcases ValuationRing.dvd_total s x with ⟨y, rfl⟩ | hd
  · rw [map_mul, Pi.mul_apply, e, zero_mul]
    rfl
  · exact (hs (p.mem_of_dvd hd hx)).elim

end Partition

/-- Paper: Complete II.3.8.4.1, p. 211. For a comparison satisfying v-descent
and binary product gluing, it suffices to test algebras killing the prime and
products of absolutely integrally closed valuation domains in which every
denominator outside the prime survives in every coordinate. -/
public theorem detect {B : CommRingCat.{u}} [IsDomain B] [ValuationRing B]
    (p : Ideal B) [p.IsPrime]
    {F G : Under B ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ} (f : F ⟶ G)
    (hf : VDescent F) (hg : VDescent G)
    (pairs : ∀ {P X Y : Under B} (a : P ⟶ X) (b : P ⟶ Y),
      IsLimit (BinaryFan.mk a.right b.right) → QuasiIso (f.app X) → QuasiIso (f.app Y) →
        QuasiIso (f.app P))
    (hz : ∀ R : Under B, p.map R.hom.hom = ⊥ → QuasiIso (f.app R))
    (hr : ∀ {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
      [∀ i, ValuationRing (A i)], (∀ i, IsAbsolutelyIntegrallyClosed (A i)) →
      ∀ (b : B ⟶ CommRingCat.of (∀ i, A i)), (∀ i s, s ∉ p → b.hom s i ≠ 0) →
        QuasiIso (f.app (Under.mk b)))
    (R : Under B) : QuasiIso (f.app R) := by
  refine of_covers f (fun X ↦ ?_) R
  obtain ⟨ι, A, c, d, v, ha, g, h⟩ := ValuativeCover.exists_cover X.right
  let b := X.hom ≫ CommRingCat.ofHom g
  let a : X ⟶ Under.mk b := Under.homMk (CommRingCat.ofHom g) rfl
  refine ⟨_, a, hf _ _ a h, hg _ _ a h, ?_⟩
  let S : Set ι := {i | ∃ s ∉ p, b.hom s i = 0}
  refine pairs (over A b (proj A S)) (over A b (proj A Sᶜ)) (partitionLimit A S) ?_ ?_
  · exact hz _ (map_zero_of_denominators p (fun i : S ↦ A i.val) (b ≫ proj A S)
      (fun i ↦ i.property))
  · exact hr (fun i : ↥Sᶜ ↦ A i.val) (fun i ↦ ha i.val) (b ≫ proj A Sᶜ)
      (fun i s hs e ↦ i.property ⟨s, hs, e⟩)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativePartition
