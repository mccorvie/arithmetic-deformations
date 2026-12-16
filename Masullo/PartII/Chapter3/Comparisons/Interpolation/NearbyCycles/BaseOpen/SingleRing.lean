module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.Columns

/-! Complete II.3.8.4.1. Reduction from a constant cosimplicial ring to
the ordinary shifted cone of one minus Frobenius on that ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen

open CategoryTheory CochainComplex PrimeComparison ArtinSchreier FiniteFixed

universe u
local notation "U" => forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
local notation:max "cst" X:arg => Functor.obj (Functor.const SimplexCategory) X

variable (S : CommRingCat.{u}) (g : S ⟶ S)

/-- One minus an endomorphism of a single additive group, in degrees 0 and 1. -/
@[expose] public def singleFibre : CochainComplex AddCommGrpCat.{u} ℤ :=
  mappingCocone (𝟙 _ - singleGroup.map g)

/-- The constant augmentation intertwines the given ring endomorphism. -/
public theorem integral_comm :
    singleGroup.map g ≫ includeColumn (U) S =
      includeColumn (U) S ≫ cochains.map ((Functor.const _).map g) :=
  includeColumn_comm (U) S ((U).map g) (Functor.whiskerRight ((Functor.const _).map g) (U))
    (fun _ => rfl)

/-- The integral single-ring complex maps to the full integral fibre. -/
@[expose] public def integralMap : singleFibre S g ⟶
    mappingCocone (𝟙 _ - cochains.map ((Functor.const _).map g)) :=
  fibreMap _ _ _ (integral_comm S g)

/-- The integral map is a quasi-isomorphism, before taking coefficients. -/
public theorem quasiIso_integralMap : QuasiIso (integralMap S g) :=
  quasiIso_cocone _ _ _ (FiniteFixed.sub_comm _ _ _ (integral_comm S g))
    (quasiIso_includeColumn (U) S)

/-- The comparison also holds on the actual finite fixed-point complexes. -/
public theorem quasiIso_finiteMap (m : ℕ) :
    QuasiIso (fixedMap _ _ m _ (integral_comm S g)) :=
  (quasiIso_fixedMap_iff _ _ _ (integral_comm S g) m).mpr
    (quasiIso_reduction m _ (quasiIso_integralMap S g))

variable (p : Nat.Primes)

/-- The ordinary Artin–Schreier complex of S/p with differential 1−F. -/
@[expose] public def artinSchreier (p : Nat.Primes) (S : CommRingCat.{u}) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  singleFibre ((modPrime p).obj S) ((absoluteFrobenius p).app S)

local notation "V" => modPrime p ⋙ U

/-- Equivariance for the p-power action on the quotient. -/
public theorem reduced_comm :
    singleGroup.map ((absoluteFrobenius p).app S) ≫ includeColumn (V) S =
      includeColumn (V) S ≫ powerMap p (cst S) :=
  includeColumn_comm (V) S ((U).map ((absoluteFrobenius p).app S))
    (Functor.whiskerRight (power p (cst S)) (U)) (fun _ => rfl)

/-- The ordinary Artin–Schreier complex includes into its constant totalization. -/
@[expose] public def reducedMap : artinSchreier p S ⟶ (alternatingFibre p).obj (cst S) :=
  fibreMap _ _ _ (reduced_comm S p)

/-- The reduced single-ring inclusion is a quasi-isomorphism. -/
public theorem quasiIso_reducedMap : QuasiIso (reducedMap S p) :=
  quasiIso_cocone _ _ _ (FiniteFixed.sub_comm _ _ _ (reduced_comm S p))
    (quasiIso_includeColumn (V) S)

end Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen
