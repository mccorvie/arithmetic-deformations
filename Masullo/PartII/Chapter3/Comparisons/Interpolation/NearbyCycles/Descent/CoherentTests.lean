module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceCover

/-! Complete II.3.8.4.1. The test category of bounded prisms with a
relative marking and its functors of lifts and localized coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
open TauCeti CategoryTheory PrimeComparison CrystallinePullback Choices
universe u

/-- A bounded prism over the original base marked by the given affine. -/
public structure Test (p : Nat.Primes) [Fact p.val.Prime] {T : Type u} [CommRing T]
    [DeltaRing p.val T] {H : Ideal T} (R : CommAlgCat.{u} (T ⧸ H)) where
  ring : CommAlgCat.{u} T
  point : RelativeMark p R ring

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}

/-- The morphisms preserve both the marking and δ. -/
public instance testCategory : Category.{u} (Test p R) where
  Hom X Y := {f : X.ring ⟶ Y.ring // Respects X.point Y.point f}
  id X := ⟨𝟙 X.ring, fun _ ↦ rfl, fun _ _ h ↦ h⟩
  comp f g := ⟨f.val ≫ g.val, f.property.comp g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- The generator lifts form a covariant functor on marked prisms. -/
@[expose] public def vertices (D : RelativeCech p R) : Test p R ⥤ Type u where
  obj X := Vertex D X.point
  map {X Y} f := ↾(transport D X.point Y.point f.val f.property)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every test admits choices of lifts. -/
public theorem nonempty_vertices (D : RelativeCech p R) (X : Test p R) :
    Nonempty ((vertices D).obj X) := vertex_nonempty D X.point

variable (p R) (e : T)

/-- The orbit localization of each test ring, functorially. -/
@[expose] public def coefficients : Test p R ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (Localization (Completed.orbit p e X.ring))
  map f := CommRingCat.ofHom (changeRing (p := p) e f.val)
  map_id X := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := Localization (Completed.orbit p e X.ring))
      (Completed.orbit p e X.ring) (RingHom.ext fun x ↦ ?_)
    exact changeRing_loc X.point X.point e (𝟙 X.ring) x
  map_comp {X Y Z} f g := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := Localization (Completed.orbit p e X.ring))
      (Completed.orbit p e X.ring) (RingHom.ext fun x ↦ ?_)
    refine (changeRing_loc X.point Z.point e (f.val ≫ g.val) x).trans ?_
    symm
    exact (congrArg (changeRing (p := p) e g.val) (changeRing_loc X.point Y.point e f.val x)).trans
      (changeRing_loc Y.point Z.point e g.val _)

/-- The integral Frobenius on the coefficient functor. -/
@[expose] public def operation : coefficients p R e ⟶ coefficients p R e where
  app X := CommRingCat.ofHom (canonical X.point e).frob
  naturality X Y f :=
    CommRingCat.hom_ext (RingHom.ext fun x ↦ (changeRing_comm X.point Y.point e f.val f.property x).symm)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
