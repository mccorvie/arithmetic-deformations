module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedUniversal
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Topology
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-! Complete II.3.8.4.1. The underlying residue functor takes values over
the original affine base. Covering sieves on the slice still use one arrow. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable (p R) in
/-- Send a perfect marked prism to its residue over the affine base. -/
@[expose] public def forget : (𝒫)ᵒᵖ ⥤ Over (op (CommRingCat.of R)) where
  obj X := Over.mk ((perfectMarking p R).app X.unop).op
  map f := Over.homMk ((perfectResidue p R).map f.unop).op
    (congrArg Quiver.Hom.op (mark f.unop))
  map_id X := by
    apply Over.OverMorphism.ext
    exact congrArg Quiver.Hom.op ((perfectResidue p R).map_id X.unop)
  map_comp f g := by
    apply Over.OverMorphism.ext
    exact congrArg Quiver.Hom.op ((perfectResidue p R).map_comp g.unop f.unop)

/-- Characterization of covering on the affine slice in terms of the
valuation condition on the underlying ring map. -/
public theorem over_iff (p : ℕ) {A : CommRingCat.{u}ᵒᵖ} {X : Over A} (S : Sieve X) :
    S ∈ (topology p).over A X ↔
      ∃ (Y : Over A) (f : Y ⟶ X), S f ∧ IsArcAt p f.left.unop.hom := by
  rw [GrothendieckTopology.mem_over_iff]
  constructor
  · rintro ⟨Y, f, hf, ha⟩
    exact ⟨Over.mk (f ≫ X.hom), Over.homMk f, (Sieve.overEquiv_iff S f).mp hf, ha⟩
  · rintro ⟨Y, f, hf, ha⟩
    refine ⟨Y.left, f.left, ?_, ha⟩
    exact (Sieve.overEquiv_symm_iff (Sieve.overEquiv X S) f).mp
      (by rw [OrderIso.symm_apply_apply]; exact hf)

/-- An arrow in the slice pointing at an object over the marking. -/
public def overMap {X : Over (op (CommRingCat.of R))} {Y : 𝒫}
    (g : X.left.unop ⟶ (perfectResidue p R).obj Y)
    (h : X.hom.unop ≫ g = (perfectMarking p R).app Y) :
    (forget p R).obj (op Y) ⟶ X := Over.homMk g.op (congrArg Quiver.Hom.op h)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B

/-- Every object of the slice has a cover from the marked site. -/
public theorem cover_dense (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (forget p B).IsCoverDense ((topology p.val).over _) := by
  constructor
  intro X
  obtain ⟨Y, g, hg, he, _⟩ := refine_under P hp X.hom.unop
  apply (over_iff _ _).mpr
  exact ⟨_, overMap (X := X) g he, Presieve.in_coverByImage _ _, hg⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
