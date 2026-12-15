module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison

/-! Geometric parameters shared by the diagonal constructions of ADIV §4. -/

public section
namespace Masullo.ADIV

open AlgebraicGeometry CategoryTheory
universe u

/-- Paper: ADIV §4.1, p. 19. A smooth scheme over the special fibre of a normalized
bounded global prism. Crystallinity is an additional hypothesis in the comparison theorems. -/
structure CrystalSpace where
  ring : CommRingCat.{u}
  prism : GlobalPrism ring
  normalization : Normalization prism
  scheme : Scheme.{u}
  toBase : scheme ⟶ Spec (CommRingCat.of (ring ⧸ prism.I))
  [smooth : Smooth toBase]

/-- Paper: ADIV §4.1, p. 19. Package the standing parameters of a smooth scheme. -/
@[reducible, expose] def Normalization.space {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth g] : CrystalSpace.{u} where
  ring := CommRingCat.of A
  prism := G
  normalization := N
  scheme := Y
  toBase := g
  smooth := ‹Smooth g›

/-- Paper: Complete Definition II.3.5.2.1, p. 187. A smooth family over a smooth normalized
base. Properness is used for the perfectness and base-change theorems. -/
structure SmoothFamily where
  base : CrystalSpace.{u}
  source : Scheme.{u}
  map : source ⟶ base.scheme
  [smooth : Smooth map]

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Regard a smooth morphism as a family over
the specified normalized prism. -/
@[reducible, expose] def Normalization.family {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) {X Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (f : X ⟶ Y) [Smooth g] [Smooth f] : SmoothFamily.{u} where
  base := N.space g
  source := X
  map := f
  smooth := ‹Smooth f›

end Masullo.ADIV
