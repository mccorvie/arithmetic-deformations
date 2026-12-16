module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSeparated

/-! Complete II.3.8.4.1. Use only ring elements on singleton arc covers
and test the gluing equality only on universal targets. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B


open LiftConstants
variable {e : T}
local notation "J" => testTopology p B
local notation "M" => laurentDiagram p B e ⋙ residueGroups p
local notation "L" => Sharp.tilt p B e

/-- A matching Laurent element descends if it descends on each universal
singleton cover. The matching condition itself need only be tested on
pairs of maps to universal targets. -/
public theorem sheaf (he : P.ideal = Ideal.span {e}) (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (glue : ∀ {X Y : 𝒯} (f : X ⟶ Y), IsArcAt p.val ((F).map f).hom →
      MarkedCover.Universal Y → ∀ z : (L).obj Y,
        (∀ {W : 𝒯}, MarkedCover.Universal W → ∀ a b : Y ⟶ W, f ≫ a = f ≫ b →
          ((L).map a).hom z = ((L).map b).hom z) →
        ∃ y : (L).obj X, ((L).map f).hom y = z) :
    Presheaf.IsSheaf J M := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  obtain ⟨Y, f, hf, ha, hu⟩ := MarkedCover.universal_cover P hp hS
  obtain ⟨y, hy⟩ := glue f ha hu (x f.op hf).down (fun {_} _ a b hab ↦
    congrArg ULift.down (hx a.op b.op hf hf (congrArg Quiver.Hom.op hab)))
  refine ⟨ULift.up y, ?_, ?_⟩
  · intro Z g hg
    obtain ⟨W, a, b, hsq, hcov, _⟩ := MarkedCover.square P hp g.unop f ha
    apply restriction P he a hcov
    have eq := hx a.op b.op hg hf (congrArg Quiver.Hom.op hsq)
    refine Eq.trans ?_ eq.symm
    change (M).map a.op.op ((M).map g.op (ULift.up.{u+1} y)) = (M).map b.op.op (x f.op hf)
    have h : (M).map f.op.op (ULift.up.{u+1} y) = x f.op hf := ULift.ext hy
    rw [← h]
    refine ((M).map_comp_apply g.op a.op.op (ULift.up.{u+1} y)).symm.trans ?_
    refine Eq.trans ?_ ((M).map_comp_apply f.op.op b.op.op (ULift.up.{u+1} y))
    exact congrArg (fun k : X.unop ⟶ W ↦ (M).map k.op.op (ULift.up.{u+1} y)) hsq
  · intro t ht
    exact restriction P he f ha ((ht f.op hf).trans (ULift.ext hy).symm)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
