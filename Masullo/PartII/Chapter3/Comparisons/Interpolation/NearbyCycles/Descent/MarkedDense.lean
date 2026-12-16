module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedSlice
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedTopology

/-! Complete II.3.8.4.1. The marked tests form a dense subsite of the
p-adic arc site over the affine algebra. -/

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
local notation "G" => forget p B
local notation "J" => testTopology p B
local notation "K" => GrothendieckTopology.over (topology (Subtype.val p)) (op (CommRingCat.of B))

private theorem locally_full (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (G).IsLocallyFull K := by
  constructor
  intro X Y f
  have hf : (perfectMarking p B).app Y.unop ≫ f.left.unop =
      (perfectMarking p B).app X.unop := congrArg Quiver.Hom.unop (Over.w f)
  obtain ⟨U, g, hg, hu⟩ := MarkedCover.refine_test P hp X.unop
  obtain ⟨b, hb, _⟩ := lift hp hu (f.left.unop ≫ (F).map g) (by
    erw [← Category.assoc, hf, mark])
  apply (over_iff _ _).mpr
  refine ⟨_, (G).map g.op, Sieve.image_mem_functorPushforward _ _ ?_, hg⟩
  exact ⟨b.op, Over.OverMorphism.ext (congrArg Quiver.Hom.op hb)⟩

private theorem locally_faithful (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (G).IsLocallyFaithful K := by
  constructor
  intro X Y f g h
  obtain ⟨U, a, ha, hu⟩ := MarkedCover.refine_test P hp X.unop
  apply (over_iff _ _).mpr
  refine ⟨_, (G).map a.op, Sieve.image_mem_functorPushforward _ _ ?_, ha⟩
  have hfg : (F).map f.unop = (F).map g.unop :=
    congrArg (fun m ↦ m.left.unop) h
  have h' : f.unop ≫ a = g.unop ≫ a :=
    MarkedCover.ext hp hu (by rw [Functor.map_comp, Functor.map_comp, hfg])
  exact congrArg Quiver.Hom.op h'

/-- The test for a pushed-forward sieve is identical to the singleton
covering condition on marked prisms. -/
public theorem push_iff (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X : (𝒯)ᵒᵖ} (S : Sieve X) :
    S.functorPushforward G ∈ (K) ((G).obj X) ↔ S ∈ (J) X := by
  rw [over_iff, mem_iff P hp]
  constructor
  · rintro ⟨Y, f, ⟨Z, g, h, hg, rfl⟩, ha⟩
    exact ⟨Z, g, hg, IsArcAt.of_comp (g := h.left.unop.hom) ha⟩
  · rintro ⟨Y, f, hf, ha⟩
    exact ⟨_, (G).map f, Sieve.image_mem_functorPushforward _ _ hf, ha⟩

/-- The residue functor has the dense subsite property over the base.
This includes local fullness and faithfulness on all marked tests. -/
public theorem dense (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (G).IsDenseSubsite J K where
  isCoverDense' := cover_dense P hp
  isLocallyFull' := locally_full P hp
  isLocallyFaithful' := locally_faithful P hp
  functorPushforward_mem_iff := push_iff P hp _


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
