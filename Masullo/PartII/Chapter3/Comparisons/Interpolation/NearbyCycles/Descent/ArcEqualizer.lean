module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPair

/-! Complete II.3.8.4.1. An elementary equalizer test for the ordinary sheaf
condition, with one pair of arrows for each given cover. -/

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

/-- Equality on a single refinement of the self-intersection detects
equality after restriction along any pair of maps above the source. -/
public theorem match_pair (he : P.ideal = Ideal.span {e}) (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X Y Z V : 𝒯} (f : X ⟶ Y) {a b : Y ⟶ Z} (h : f ≫ a = f ≫ b)
    (ha : IsArcAt p.val (overlap P f h).hom)
    (z : (L).obj Y) (hz : ((L).map a).hom z = ((L).map b).hom z)
    (c d : Y ⟶ V) (k : f ≫ c = f ≫ d) :
    ((L).map c).hom z = ((L).map d).hom z := by
  obtain ⟨W, u, v, hu, h₁, h₂⟩ := refine_pair P hp f h ha k
  apply tilt_injective he u hu
  have i : (L).map c ≫ (L).map u = (L).map a ≫ (L).map v := by
    rw [← Functor.map_comp, ← Functor.map_comp, h₁]
  have j : (L).map d ≫ (L).map u = (L).map b ≫ (L).map v := by
    rw [← Functor.map_comp, ← Functor.map_comp, h₂]
  refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom i) z).trans ?_
  exact (congrArg ((L).map v).hom hz).trans
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom j.symm) z)

/-- A matching element on one marked overlap comes from the base if the
ordinary Laurent presheaf is a sheaf. -/
public theorem of_sheaf (he : P.ideal = Ideal.span {e}) (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (hm : Presheaf.IsSheaf J M) {X Y Z : 𝒯} (f : X ⟶ Y)
    (hf : IsArcAt p.val ((F).map f).hom) {a b : Y ⟶ Z} (h : f ≫ a = f ≫ b)
    (ha : IsArcAt p.val (overlap P f h).hom)
    (z : (L).obj Y) (hz : ((L).map a).hom z = ((L).map b).hom z) :
    ∃ y : (L).obj X, ((L).map f).hom y = z := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type] at hm
  have hc : Sieve.generate (Presieve.singleton f.op) ∈ (J) (op X) :=
    (MarkedCover.mem_iff P hp _).mpr
      ⟨op Y, f.op, Sieve.le_generate _ _ _ (Presieve.singleton_self _), hf⟩
  have hs := hm.isSheafFor _ hc
  rw [Presieve.isSheafFor_singleton] at hs
  obtain ⟨y, hy, _⟩ := hs (ULift.up.{u+1} z) (by
    intro V c d k
    exact ULift.ext (match_pair P he hp f h ha z hz c.unop d.unop (congrArg Quiver.Hom.unop k)))
  exact ⟨y.down, congrArg ULift.down hy⟩

/-- The sheaf condition is equivalent to an equalizer calculation for
each universal cover, with just one chosen refinement of the residue
tensor product. The target rings are the actual Laurent reductions. -/
public theorem sheaf_iff (he : P.ideal = Ideal.span {e}) (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    Presheaf.IsSheaf J M ↔
      ∀ {X Y : 𝒯} (f : X ⟶ Y), IsArcAt p.val ((F).map f).hom → MarkedCover.Universal Y →
        ∃ (Z : 𝒯) (a b : Y ⟶ Z) (h : f ≫ a = f ≫ b), MarkedCover.Universal Z ∧
          IsArcAt p.val (overlap P f h).hom ∧
          ∀ z : (L).obj Y, ((L).map a).hom z = ((L).map b).hom z →
            ∃ y : (L).obj X, ((L).map f).hom y = z := by
  constructor
  · intro hm X Y f hf _
    obtain ⟨Z, a, b, h, hu, ha⟩ := pair P hp f
    exact ⟨Z, a, b, h, hu, ha, of_sheaf P he hp hm f hf h ha⟩
  · intro h
    apply sheaf P he hp
    intro X Y f hf hu z hz
    obtain ⟨Z, a, b, h, hv, _, gl⟩ := h f hf hu
    exact gl z (hz hv a b h)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
