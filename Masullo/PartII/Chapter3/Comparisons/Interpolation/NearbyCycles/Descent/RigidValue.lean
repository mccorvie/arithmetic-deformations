module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidValueModel

/-! Complete II.3.8.4.1. Recognition of the actual map of torsion cochains
between absolutely integrally closed affines. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidValue
universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Generic
open PrimeComparison.EtaleCoefficients PrimeComparison.FiniteFixed DerivedCategory
attribute [local instance] HasDerivedCategory.standard
local notation:max "H" i:arg => DerivedCategory.homologyFunctor AddCommGrpCat i
local notation "emb" => ComplexShape.embeddingUpNat

open HomologicalComplex TorsionTotal

variable {R S : CommRingCat.{u}} (f : R ⟶ S)

private theorem across {A B C D : AddCommGrpCat.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (i : A ≅ C) (j : B ≅ D) (w : f ≫ j.hom = i.hom ≫ g) (h : IsIso g) : IsIso f :=
  IsIso.of_isIso_fac_right w

private theorem integral_zero
    (h : IsIso ((Sharp.functions (ULift.{u+1} (ZMod 0))).map f)) :
    IsIso (homologyMap (integral.map f) 0) := by
  let e := Sharp.zero _ integers
  have w : homologyMap (integral.map f) 0 ≫ e.hom.app S =
      e.hom.app R ≫ (Sharp.functions (ULift.{u+1} (ZMod 0))).map f := e.hom.naturality f
  exact across (e.app R) (e.app S) w h

private theorem derived_zero {K L : CochainComplex AddCommGrpCat.{u} ℕ} (g : K ⟶ L)
    (h : IsIso (homologyMap g 0)) :
    IsIso ((H 0).map (Q.map (extendMap g emb))) := by
  have h' : IsIso (homologyMap (extendMap g emb) 0) :=
    IsIso.of_isIso_fac_right (extendHomologyIso_hom_naturality g emb (ComplexShape.embeddingUpNat_f 0))
  let e := homologyFunctorFactors AddCommGrpCat.{u} 0
  have w : (H 0).map (Q.map (extendMap g emb)) ≫ e.hom.app _ =
      e.hom.app _ ≫ homologyMap (extendMap g emb) 0 := e.hom.naturality _
  exact IsIso.of_isIso_fac_right w

private theorem zero_part {K L : CochainComplex AddCommGrpCat.{u} ℕ} (m : ℕ)
    (f : K ⟶ L) (h : ArcRelative.Zero f) : ArcRelative.Zero ((part m _).map f) := by
  intro x hx hfx
  let k := (inclusion m AddCommGrpCat.{u}).app K
  let l := (inclusion m AddCommGrpCat.{u}).app L
  have hi : Mono (k.f 0) := inferInstanceAs (Mono (kernel.ι (m • 𝟙 (K.X 0))))
  have eq : f.f 0 (k.f 0 x) = l.f 0 (((part m _).map f).f 0 x) :=
    DFunLike.congr_fun (congrArg (fun u ↦ AddCommGrpCat.Hom.hom (u.f 0))
      ((inclusion m AddCommGrpCat.{u}).naturality f).symm) x
  apply (AddCommGrpCat.mono_iff_injective (k.f 0)).mp hi
  rw [map_zero]
  exact h _ (by rw [← ArcRelative.map_d, hx, map_zero]) (by rw [eq, hfx, map_zero])

/-- Injectivity on closed degree-zero cochains needs only the integral functions. -/
public theorem zero (m : ℕ) (h : IsIso ((Sharp.functions (ULift.{u+1} (ZMod 0))).map f)) :
    ArcRelative.Zero ((ArcSupport.etale m).map f) :=
  zero_part m (integral.map f) (ArcRelative.zero_of_isIso _ (integral_zero f h))

/-- On absolutely integrally closed affines a bijection on integral locally
constant functions suffices for the actual cochain map to be a quasi-isomorphism. -/
public theorem compare (m : ℕ) [NeZero m] (hr : IsAbsolutelyIntegrallyClosed R)
    (hs : IsAbsolutelyIntegrallyClosed S)
    (h : IsIso ((Sharp.functions (ULift.{u+1} (ZMod 0))).map f)) :
    QuasiIso ((ArcSupport.etale m).map f) := by
  apply (TorsionTotal.reduction_iff m (integral.map f) (divisible m R) (divisible m S)).mp
  exact quasi m _ (derived_zero _ (integral_zero f h)) (regular m R) (regular m S)
    (concentrated m R hr) (concentrated m S hs)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidValue
