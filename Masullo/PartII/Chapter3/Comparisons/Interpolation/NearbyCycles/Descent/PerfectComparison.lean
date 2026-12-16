module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestFixed

/-! Complete II.3.8.4.1. Integral specialization of the Laurent diagram
along the reflection into perfect marked prisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti CategoryTheory Coherent PrimeComparison
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T} (he : H = Ideal.span {e})

local notation "U" => ObjectProperty.ι (tests p R)

section
variable (D : RelativeCech p R)

/-- The universal terms with their completed direct perfections. -/
@[expose] public def perfected : CosimplicialObject (Test p R) :=
  chart D ⋙ reflect (p := p) R he ⋙ U

/-- The map of marked prisms in each simplex, compatible with the entire diagram. -/
@[expose] public def unit : chart D ⟶ perfected he D :=
  Functor.whiskerLeft (chart D) (adjunction (p := p) R he).unit

public theorem perfect_obj (a : SimplexCategory) : Perfect ((perfected he D).obj a) :=
  ((reflect (p := p) R he).obj ((chart D).obj a)).property

public theorem unit_property (a : SimplexCategory) :
    UniversalRing e ((unit he D).app a) :=
  unit_universal he ((chart D).obj a)

/-- The Laurent rings on the perfected presentation, with no reduction. -/
@[expose] public def rings : CosimplicialObject CommRingCat.{u} :=
  perfected he D ⋙ coefficients p R e

/-- The integral action on this presentation. -/
@[expose] public def action : rings he D ⟶ rings he D :=
  Functor.whiskerLeft (perfected he D) (operation p R e)

end

variable {D : RelativeCech p R} (L : RelativeLaurent D e)

/-- The integral arrow out of the original Laurent terms. -/
@[expose] public def comparison : L.rings ⟶ rings he D :=
  (Global.orbitIso L).hom ≫ Functor.whiskerRight (unit he D) (coefficients p R e)

/-- The arrow intertwines the Frobenius endomorphisms on the nose. -/
public theorem comparison_comm :
    L.frob ≫ comparison he L = comparison he L ≫ action he D := by
  unfold comparison
  erw [← Category.assoc, Global.orbitIso_comm, Category.assoc, Category.assoc]
  congr 1
  exact NatTrans.ext (funext fun a ↦ ((operation p R e).naturality ((unit he D).app a)).symm)

/-- Specialization of the original integral fixed complex to perfect tests. -/
@[expose] public def toPerfect : Choices.fixedObject L.frob ⟶ Choices.fixedObject (action he D) :=
  Choices.induced L.frob (action he D) (comparison he L) (comparison_comm he L)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
