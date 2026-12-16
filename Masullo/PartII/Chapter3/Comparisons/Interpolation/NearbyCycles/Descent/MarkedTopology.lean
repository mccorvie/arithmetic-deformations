module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedSquare

/-! Complete II.3.8.4.1. Singleton arc covers are cofinal for the generated
topology of perfect marked tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B

open LiftConstants

private def singleton (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    GrothendieckTopology (𝒯)ᵒᵖ where
  sieves X := {S | ∃ (Y : (𝒯)ᵒᵖ) (f : Y ⟶ X), S f ∧ IsArcAt p.val ((F).map f.unop).hom}
  top_mem' X := by
    refine ⟨X, 𝟙 X, trivial, ?_⟩
    rw [unop_id, CategoryTheory.Functor.map_id]
    exact IsArcAt.equiv _ (RingEquiv.refl _)
  pullback_stable' {X Y S} f := by
    rintro ⟨Z, g, hg, ha⟩
    obtain ⟨W, a, b, he, h, _⟩ := square P hp f.unop g.unop ha
    refine ⟨op W, a.op, ?_, h⟩
    change S (a.op ≫ f)
    rw [show a.op ≫ f = b.op ≫ g from congrArg Quiver.Hom.op he]
    exact S.downward_closed hg _
  transitive' {X S} hs U h := by
    obtain ⟨Y, f, hf, ha⟩ := hs
    obtain ⟨Z, g, hg, hb⟩ := h hf
    refine ⟨Z, g ≫ f, hg, ?_⟩
    rw [unop_comp, Functor.map_comp]
    exact ha.comp hb

/-- A sieve covers precisely when it contains one map covering at p on residues. -/
public theorem mem_iff (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X : (𝒯)ᵒᵖ} (S : Sieve X) :
    S ∈ testTopology p B X ↔
      ∃ (Y : (𝒯)ᵒᵖ) (f : Y ⟶ X), S f ∧ IsArcAt p.val ((F).map f.unop).hom := by
  constructor
  · intro h
    unfold testTopology at h
    refine (GrothendieckTopology.mem_sInf _ _).mp h (singleton (B := B) P hp) ?_
    intro U V f hf
    exact ⟨op V, f.op, Sieve.ofArrows_mk _ _ (), hf⟩
  · rintro ⟨Y, f, hf, ha⟩
    refine (testTopology p B).superset_covering ?_ (test_cover f.unop ha)
    exact (Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr (fun _ ↦ hf))

/-- The covering arrow can moreover be chosen to have a universal target
in the category of marked rings. -/
public theorem universal_cover (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X : (𝒯)ᵒᵖ} {S : Sieve X} (hs : S ∈ testTopology p B X) :
    ∃ (Y : 𝒯) (f : X.unop ⟶ Y), S f.op ∧ IsArcAt p.val ((F).map f).hom ∧ Universal Y := by
  obtain ⟨U, f, hf, ha⟩ := (mem_iff P hp S).mp hs
  obtain ⟨Y, g, hg, hy⟩ := MarkedCover.refine_test P hp U.unop
  refine ⟨Y, f.unop ≫ g, S.downward_closed hf g.op, ?_, hy⟩
  rw [Functor.map_comp]
  exact ha.comp hg


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
