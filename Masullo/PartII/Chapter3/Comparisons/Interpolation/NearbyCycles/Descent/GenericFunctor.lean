module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SectionsFunctor
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Generic
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Puncture

/-! Complete II.3.8.4.1. A functorial model for the generic étale
side of nearby cycles and local concentration of its cohomology. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big
open AlgebraicGeometry CategoryTheory Limits Opposite PrimeComparison.EtaleCoefficients Completed
attribute [local instance] HasDerivedCategory.standard
universe u

variable (p : ℕ)

/-- The commutative ring obtained by p-adic completion followed by
inversion of the image of p, functorially in all ring homomorphisms. -/
public def punctured : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj R := puncture (p : R)
  map f := CommRingCat.ofHom (punctureMap f.hom (map_natCast _ p))
  map_id R := CommRingCat.hom_ext (punctureMap_id (p : R) rfl)
  map_comp f g := CommRingCat.hom_ext
    (punctureMap_comp (map_natCast f.hom p) (map_natCast g.hom p) (map_natCast _ p))

/-- Identify the morphism on punctured completions with the corresponding
localization of the map of completions. -/
public theorem punctured_map {R S : CommRingCat.{u}} (f : R ⟶ S) :
    ∃ (i : (punctured p).obj R ≃+* puncture (p : R))
      (j : (punctured p).obj S ≃+* puncture (p : S)),
      ∀ x, j (((punctured p).map f).hom x) =
        punctureMap f.hom (map_natCast f.hom p) (i x) :=
  ⟨RingEquiv.refl _, RingEquiv.refl _, fun _ => rfl⟩

/-- Choose the identification of each punctured completion once for all
arrows, so it can be used simultaneously on both legs of an overlap. -/
public theorem punctured_natural :
    ∃ i : ∀ R : CommRingCat.{u}, (punctured p).obj R ≃+* puncture (p : R),
      ∀ {R S : CommRingCat.{u}} (f : R ⟶ S) x, i S (((punctured p).map f).hom x) =
        punctureMap f.hom (map_natCast f.hom p) (i R x) :=
  ⟨fun _ ↦ RingEquiv.refl _, fun _ _ ↦ rfl⟩

/-- Identify the functorial puncture with the affine generic fibre. -/
public theorem punctured_obj (R : CommRingCat.{u}) :
    let W := AdicCompletion (Ideal.span {(p : R)}) R
    (punctured p).obj R = CommRingCat.of (Localization.Away (p : W)) := by
  dsimp only [punctured, puncture]
  rw [map_natCast]

variable (m : ℕ)

/-- The generic étale complex on the opposite of the affine site. -/
public def generic : (CommRingCat.{u}ᵒᵖ)ᵒᵖ ⥤ DerivedCategory AddCommGrpCat.{u+1} :=
  (punctured p).op.op ⋙ Scheme.Spec.op ⋙ sectionsFunctor m

/-- The object comparison uses exactly the p-adic generic open and
finite coefficients of the affine formula. -/
public def genericIso (R : CommRingCat.{u}) :
    let W := AdicCompletion (Ideal.span {(p : R)}) R
    (generic p m).obj (op (op R)) ≅
      value (Spec (CommRingCat.of (Localization.Away (p : W)))) m := by
  intro W
  change (sectionsFunctor m).obj (op (Spec ((punctured p).obj R))) ≅ _
  rw [punctured_obj]
  exact sectionsFunctorIso m _

/-- Local concentration of the generic étale complex, for every positive
modulus, including all powers of the distinguished prime. -/
public theorem generic_concentrated [Fact p.Prime] [NeZero m]
    (n : ℤ) (hn : n ≠ 0) :
    IsZero ((presheafToSheaf (topology p) AddCommGrpCat.{u+1}).obj
      (generic p m ⋙ DerivedCategory.homologyFunctor _ n)) :=
  generic_local_zero p m _ (fun R => ⟨genericIso p m R⟩) n hn

/-- Every ring maps naturally into its completed generic fibre. -/
public def toPunctured : 𝟭 CommRingCat.{u} ⟶ punctured p where
  app R := CommRingCat.ofHom (into (p : R))
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x ↦
    (punctureMap_into f.hom (map_natCast f.hom p) x).symm)

/-- On a p-complete ring this is localization away from p, over the
original ring. -/
public theorem punctured_complete (R : CommRingCat.{u}) [IsAdicComplete (Ideal.span {(p : R)}) R] :
    ∃ i : Localization.Away (p : R) ≃+* (punctured p).obj R,
      ∀ x, i (algebraMap R _ x) = ((toPunctured p).app R).hom x := by
  let W := AdicCompletion (Ideal.span {(p : R)}) R
  let i := (AdicCompletion.ofAlgEquiv (Ideal.span {(p : R)})).toRingEquiv
  let t := algebraMap R W (p : R)
  have h : (Submonoid.powers (p : R)).map i.toMonoidHom = Submonoid.powers t :=
    Submonoid.map_powers _ _
  refine ⟨IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (p : R))
    (Localization.Away (p : R)) (T := Submonoid.powers t) (Localization.Away t) i h, ?_⟩
  intro x
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (S := Localization.Away (p : R)) (Q := Localization.Away t) (T := Submonoid.powers t) (j := i) h x

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big
