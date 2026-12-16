module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FibreSection
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Polynomial.Quotient

/-! Complete I.3.5.7, p. 112. Lift the closed-fibre linear representative
to an operator contracting the relation ideal by one adic order. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial TauCeti DeltaRing
variable {ι B : Type} [CommRing B]
local notation "P(" L ")" => MvPolynomial ι L

private theorem lift_operator {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module B M] [Module B N] [Module.Projective B M] (L : Submodule B M)
    (π : M →ₗ[B] N) (v : N →ₗ[B] N) (hs : ∀ x, ∃ y ∈ L, π y = v (π x) - π x) :
    ∃ u : M →ₗ[B] M, (∀ x, u x - x ∈ L) ∧ ∀ x, π (u x) = v (π x) := by
  let f := π.comp L.subtype
  let g : M →ₗ[B] LinearMap.range f := (v.comp π - π).codRestrict _ fun x => by
    obtain ⟨y, hy, he⟩ := hs x
    exact ⟨⟨y,hy⟩, he⟩
  obtain ⟨w,hw⟩ := Module.projective_lifting_property f.rangeRestrict g
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  refine ⟨L.subtype.comp w + LinearMap.id, fun x => ?_, fun x => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.id_apply, add_sub_cancel_right]
    exact (w x).property
  · have he : π (L.subtype (w x)) = v (π x) - π x :=
      congrArg Subtype.val (LinearMap.congr_fun hw x)
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, he,
      sub_add_cancel]

private theorem contract_of_split (I : Ideal B) (L : Ideal P(B))
    (h : L ⊓ I.map C ≤ I.map C * L)
    (v : P(B ⧸ I) →ₗ[B ⧸ I] P(B ⧸ I))
    (hk : ∀ x ∈ L.map (MvPolynomial.map (Ideal.Quotient.mk I)), v x = 0)
    (hs : ∀ x, v x - x ∈ L.map (MvPolynomial.map (Ideal.Quotient.mk I))) :
    ∃ u : P(B) →ₗ[B] P(B), (∀ x, u x - x ∈ L) ∧ ∀ x ∈ L, u x ∈ I.map C * L := by
  let π : P(B) →ₗ[B] P(B ⧸ I) := (mapAlgHom (Ideal.Quotient.mkₐ B I)).toLinearMap
  let a := MvPolynomial.map (σ := ι) (Ideal.Quotient.mk I)
  have ha : Function.Surjective a := map_surjective _ (Ideal.Quotient.mk_surjective)
  obtain ⟨u,hu,he⟩ := lift_operator (L.restrictScalars B) π (v.restrictScalars B)
    (fun x => (Ideal.mem_map_iff_of_surjective a ha).mp (hs (π x)))
  refine ⟨u,hu,fun x hx => h ⟨?_,?_⟩⟩
  · change u x ∈ L; simpa only [sub_add_cancel] using L.add_mem (hu x) hx
  · have hz : MvPolynomial.map (Ideal.Quotient.mk I) (u x) = 0 :=
      (he x).trans (hk (a x) (Ideal.mem_map_of_mem a hx))
    apply mem_map_C_iff.mpr
    intro i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← coeff_map, hz, AddMonoidAlgebra.coeff_zero]
    rfl

/-- The integral relative equations before completion. -/
@[expose] def integral {p : ℕ} [Fact p.Prime] [DeltaRing p B]
    (hp : IsRegular (p : B)) (q : B) (c : ι → B) : Ideal (MvPolynomial (ι × ℕ) B) :=
  Ideal.span (Set.range (reduced hp q c (RingHom.id B)))

theorem map_integral {p : ℕ} [Fact p.Prime] [DeltaRing p B]
    (hp : IsRegular (p : B)) (q : B) (c : ι → B) {A : Type} [CommRing A] (a : B →+* A) :
    (integral hp q c).map (MvPolynomial.map a) = Ideal.span (Set.range (reduced hp q c a)) := by
  rw [integral, Ideal.map_span, ← Set.range_comp]
  simp only [Function.comp_def, reduced, MvPolynomial.map_id]
  rfl

theorem contract {d p : ℕ} [Fact p.Prime] [DeltaRing p B]
    (hp : IsRegular (p : B)) (q : B) (hq : delta p q = 0) (c : Fin d → B) :
    let I := Ideal.span {(p : B), q - 1}
    let L := integral hp q c
    ∃ u : MvPolynomial (Fin d × ℕ) B →ₗ[B] MvPolynomial (Fin d × ℕ) B,
      (∀ x, u x - x ∈ L) ∧ ∀ x ∈ L, u x ∈ I.map C * L := by
  intro I L
  let a := Ideal.Quotient.mk I
  have ha : a q = 1 := by
    rw [← sub_eq_zero, ← map_one a, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hpa : (p : B ⧸ I) = 0 := by
    rw [← map_natCast a]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert ..))
  obtain ⟨v,hk,hs⟩ := fibre_section hp q hq c a ha hpa
  apply contract_of_split I L (intersection_closed hp q hq c) v
  · rw [show L = integral hp q c from rfl,map_integral]
    exact hk
  · rw [show L = integral hp q c from rfl,map_integral]
    exact hs

end Masullo.ADII.Scholze.TaylorCrystal.Relative
