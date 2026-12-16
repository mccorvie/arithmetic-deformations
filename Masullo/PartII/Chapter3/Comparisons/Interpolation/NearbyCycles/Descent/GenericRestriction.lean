module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericCochains
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericResidue
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectSections

/-! Complete II.3.8.4.1. Integral generic étale cochains on the
perfect tests, augmented by the original affine. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
open TauCeti CategoryTheory Coherent Reflection PrimeComparison
open scoped Simplicial
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}

variable (p R)
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

/-- Pull back the big-site cochain model to perfect tests using their markings. -/
@[expose] public def onTests : 𝒫 ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  perfectResidue p R ⋙ cochains p.val

/-- The maps from the original generic fibre commute with all refinements,
as cochain maps. -/
@[expose] public def restrict :
    (Functor.const 𝒫).obj ((cochains p.val).obj (CommRingCat.of R)) ⟶ onTests p R where
  app X := (cochains p.val).map ((perfectMarking p R).app X)
  naturality X Y f := by
    have h := (perfectMarking p R).naturality f
    change 𝟙 _ ≫ _ = _ at h
    rw [Category.id_comp] at h
    change 𝟙 _ ≫ _ = _ ≫ (cochains p.val).map ((perfectResidue p R).map f)
    rw [Category.id_comp, ← Functor.map_comp, ← h]

variable {p R} {e : T}

/-- The universal perfected tuple in each Čech degree. -/
@[expose] public def terms (he : H = Ideal.span {e})
    (D : RelativeCech p R) : SimplexCategory ⥤ 𝒫 :=
  chart D ⋙ reflect (p := p) R he

/-- Integral generic cochains on the perfected Čech diagram. -/
@[expose] public def diagram (he : H = Ideal.span {e})
    (D : RelativeCech p R) : SimplexCategory ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  terms he D ⋙ onTests p R

/-- The strict augmentation into the perfect Čech terms. -/
@[expose] public def augmentation (he : H = Ideal.span {e})
    (D : RelativeCech p R) :
    (Functor.const SimplexCategory).obj ((cochains p.val).obj (CommRingCat.of R)) ⟶ diagram he D :=
  Functor.whiskerLeft (terms he D) (restrict p R)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
