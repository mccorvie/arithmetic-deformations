module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectReflect
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Adjunction.Basic

/-! Complete II.3.8.4.1. Perfection is left adjoint to the inclusion
of perfect marked tests. The unit retains its ring-level description. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti CategoryTheory Coherent
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T} (he : H = Ideal.span {e})

/-- The object property cutting out the perfect tests. -/
@[expose] public def tests (p : Nat.Primes) [Fact p.val.Prime] [DeltaRing p.val T]
    (R : CommAlgCat.{u} (T ⧸ H)) : ObjectProperty (Test p R) := Perfect

local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)
local notation "U" => ObjectProperty.ι (tests p R)

private def target (X : Test p R) : 𝒫 :=
  ⟨(exists_target X he).choose, (exists_target X he).choose_spec.choose_spec.1⟩

private def arrow (X : Test p R) : X ⟶ (target he X).obj :=
  (exists_target X he).choose_spec.choose

private theorem universal (X : Test p R) : UniversalRing e (arrow he X) :=
  (exists_target X he).choose_spec.choose_spec.2

private def homEquiv (X : Test p R) (Y : 𝒫) :
    (target he X ⟶ Y) ≃ (X ⟶ (U).obj Y) where
  toFun g := arrow he X ≫ g.hom
  invFun f := ObjectProperty.homMk (unique_factor he (universal he X) Y.property f).choose
  left_inv g := ObjectProperty.hom_ext (tests p R)
    ((unique_factor he (universal he X) Y.property (arrow he X ≫ g.hom)).choose_spec.2
      g.hom rfl).symm
  right_inv f := (unique_factor he (universal he X) Y.property f).choose_spec.1

private theorem natural (X : Test p R) (Y Y' : 𝒫) (g : Y ⟶ Y') (h : target he X ⟶ Y) :
    homEquiv he X Y' (h ≫ g) = homEquiv he X Y h ≫ (U).map g :=
  (Category.assoc (arrow he X) h.hom g.hom).symm

variable (R) in
/-- Completed perfection on bounded marked tests, functorially. -/
public def reflect (he : H = Ideal.span {e}) :
    Test p R ⥤ 𝒫 :=
  Adjunction.leftAdjointOfEquiv (G := U) (F_obj := target he) (homEquiv he) (natural he)

variable (R) in
/-- Maps into perfect marked tests are represented on the perfect subcategory. -/
public def adjunction (he : H = Ideal.span {e}) :
    reflect (p := p) R he ⊣ U :=
  Adjunction.adjunctionOfEquivLeft (G := U) (F_obj := target he) (homEquiv he) (natural he)

/-- On underlying rings the unit still solves the factorization problem
for every jointly complete perfect target. -/
public theorem unit_universal (X : Test p R) :
    UniversalRing e ((adjunction (p := p) R he).unit.app X) := by
  rw [adjunction, Adjunction.adjunctionOfEquivLeft_unit_app]
  change UniversalRing e (arrow he X ≫ 𝟙 _)
  rw [Category.comp_id]
  exact universal he X

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
