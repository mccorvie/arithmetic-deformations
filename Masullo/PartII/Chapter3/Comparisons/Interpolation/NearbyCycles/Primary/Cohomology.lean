module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Devissage
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Category.Grp.Zero

/-! Complete II.3.8.4.1. The Bockstein sequence for a complex with
primary cohomology and reduction concentrated in degree zero. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Primary
open CategoryTheory Category Limits Pretriangulated DerivedCategory HomologySequence
open PrimeComparison.FiniteFixed
universe v

private theorem scalar_triangle {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (p : ℕ) (X : DerivedCategory C) :
    ∃ (u : X ⟶ (derivedReduction p).obj X) (v : (derivedReduction p).obj X ⟶ X⟦1⟧),
      Triangle.mk (p • 𝟙 X) u v ∈ distTriang _ := by
  let K := Q.objPreimage X
  let e : X ≅ Q.obj K := (Q.objObjPreimageIso X).symm
  let T := Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (p • 𝟙 K))
  let r : (derivedReduction p).obj X ≅ T.obj₃ :=
    (derivedReduction p).mapIso e ≪≫ (derivedReductionIso p).app K
  refine ⟨e.hom ≫ T.mor₂ ≫ r.inv, r.hom ≫ T.mor₃ ≫ e.inv⟦1⟧', ?_⟩
  apply isomorphic_distinguished _ (mappingCone_triangle_distinguished (p • 𝟙 K))
  refine Triangle.isoMk _ _ e e r ?_ ?_ ?_
  · change (p • 𝟙 X) ≫ e.hom = e.hom ≫ Q.map (p • 𝟙 K)
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp,
      Preadditive.comp_nsmul, id_comp, comp_id]
  · change (e.hom ≫ T.mor₂ ≫ r.inv) ≫ r.hom = e.hom ≫ T.mor₂
    rw [assoc, assoc, r.inv_hom_id, comp_id]
  · change (r.hom ≫ T.mor₃ ≫ e.inv⟦1⟧') ≫ e.hom⟦1⟧' = r.hom ≫ T.mor₃
    rw [assoc, assoc, ← Functor.map_comp, e.inv_hom_id]
    simp [T]

private theorem vanish (p : ℕ) (A : AddCommGrpCat.{v})
    (ht : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0) (hm : Mono (p • 𝟙 A)) :
    IsZero A := by
  have inj : Function.Injective (fun x : A => p • x) :=
    (AddCommGrpCat.mono_iff_injective _).mp hm
  have hz (x : A) : x = 0 := by
    obtain ⟨n, hn⟩ := ht x
    induction n with
    | zero => simpa only [pow_zero, one_smul] using hn
    | succ n ih =>
      rw [pow_succ', mul_smul] at hn
      exact ih (inj (hn.trans (smul_zero p).symm))
  have : Subsingleton A := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton A

attribute [local instance] HasDerivedCategory.standard
local notation:max "H" i:arg => homologyFunctor AddCommGrpCat i

/-- Only degree one survives on the primary fibre. This group is p-divisible
and the connecting map identifies the degree-zero reduction with its kernel
of multiplication by p. -/
public theorem primary_sequence (p : ℕ) (P : DerivedCategory AddCommGrpCat.{v})
    (ht : ∀ (i : ℤ) (x : (H i).obj P), ∃ n : ℕ, p ^ n • x = 0)
    (hz : ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj ((derivedReduction p).obj P))) :
    (∀ i : ℤ, i ≠ 1 → IsZero ((H i).obj P)) ∧
    Function.Surjective (fun x : (H 1).obj P => p • x) ∧
    ∃ a : (H 0).obj ((derivedReduction p).obj P) ⟶ (H 1).obj P,
      Function.Injective a ∧ ∀ x : (H 1).obj P, p • x = 0 ↔ ∃ v, a v = x := by
  obtain ⟨u, v, hT⟩ := scalar_triangle p P
  let T := Triangle.mk (p • 𝟙 P) u v
  have zero (i : ℤ) (hi : i ≠ 1) : IsZero ((H i).obj P) := by
    apply vanish p _ (ht i)
    have hm : Mono ((H i).map (p • 𝟙 P)) :=
      (mono_homologyMap_mor₁_iff T hT (i-1) i).mpr ((hz (i-1) (by omega)).eq_of_src _ _)
    rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id] at hm
  refine ⟨zero, ?_, δ T 0 1, ?_, ?_⟩
  · have he : Epi ((H 1).map (p • 𝟙 P)) :=
      (epi_homologyMap_mor₁_iff T hT 1).mpr ((hz 1 (by decide)).eq_of_tgt _ _)
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at he
    exact (AddCommGrpCat.epi_iff_surjective _).mp he
  · intro x y hxy
    have h : (δ T 0 1) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz'⟩ := (ShortComplex.ab_exact_iff _).mp (exact₃ T hT 0 1) _ h
    have hzo : z = 0 := (AddCommGrpCat.subsingleton_of_isZero (zero 0 (by decide))).elim _ _
    rw [hzo, map_zero] at hz'
    exact sub_eq_zero.mp hz'.symm
  · have h : Function.Exact (δ T 0 1) ((H 1).map (p • 𝟙 P)) :=
      (ShortComplex.ab_exact_iff_function_exact _).mp (exact₁ T hT 0 1)
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
    exact h

end Masullo.ADIV.Interpolation.NearbyCycles.Primary
