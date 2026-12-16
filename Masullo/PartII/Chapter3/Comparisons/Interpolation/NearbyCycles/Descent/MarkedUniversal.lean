module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedProduct

/-! Complete II.3.8.4.1. Any affine scheme over the base can be covered by
a marked test for which maps in are characterized on residues. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

/-- For such a marked target its residue detects and supplies all maps into it. -/
@[expose] public def Universal (Y : 𝒫) : Prop :=
  Realizes ((perfectMarking p R).app Y).hom Y (RingEquiv.refl _)

/-- The marking is functorial on perfect tests. -/
public theorem mark {X Y : 𝒫} (f : X ⟶ Y) :
    (perfectMarking p R).app X ≫ (perfectResidue p R).map f = (perfectMarking p R).app Y := by
  have h := (perfectMarking p R).naturality f
  change 𝟙 _ ≫ _ = _ at h
  rw [Category.id_comp] at h
  exact h.symm

/-- A map over the affine base lifts uniquely into a universal target. -/
public theorem lift (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X Y : 𝒫} (hy : Universal Y) (g : (perfectResidue p R).obj X ⟶ (perfectResidue p R).obj Y)
    (hg : (perfectMarking p R).app X ≫ g = (perfectMarking p R).app Y) :
    ∃! f : X ⟶ Y, (perfectResidue p R).map f = g := by
  obtain ⟨f, hf, hu⟩ := Realizes.unique hy hp (X := X) g.hom
    (congrArg CommRingCat.Hom.hom hg)
  refine ⟨f, CommRingCat.hom_ext hf, fun k hk ↦ ?_⟩
  exact hu k (congrArg CommRingCat.Hom.hom hk)

/-- Detection of a commuting square in a universal target. -/
public theorem ext (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X Y : 𝒫} (hy : Universal Y) {f g : X ⟶ Y}
    (h : (perfectResidue p R).map f = (perfectResidue p R).map g) : f = g :=
  (lift hp hy _ (mark g)).unique h rfl

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B

/-- A singleton refinement of an arbitrary affine under B by the residue
ring of a universal perfect test. -/
public theorem refine_under (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {A : CommRingCat.{u}} (ρ : CommRingCat.of B ⟶ A) :
    ∃ (Y : 𝒯) (g : A ⟶ (F).obj Y), IsArcAt p.val g.hom ∧
      ρ ≫ g = (perfectMarking p B).app Y ∧ Universal Y := by
  obtain ⟨Y, g, hg, he, hy⟩ := refine_ring P hp ρ.hom
  exact ⟨Y, CommRingCat.ofHom g, hg, CommRingCat.hom_ext he, hy⟩

/-- A universal target is available over each marked test itself. -/
public theorem refine_test (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒯) :
    ∃ (Y : 𝒯) (f : X ⟶ Y), IsArcAt p.val ((F).map f).hom ∧ Universal Y := by
  obtain ⟨Y, g, hg, he, hy⟩ := refine_under P hp ((perfectMarking p B).app X)
  obtain ⟨f, hf, _⟩ := lift hp hy g he
  exact ⟨Y, f, hf.symm ▸ hg, hy⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
