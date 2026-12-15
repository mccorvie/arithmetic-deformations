module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Masullo.PartII.Chapter3.Comparisons.Classical.ArtinSchreier.Fibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.AdditiveSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ConstantKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.AdditiveSheafAssociatedStructure
import StacksFrontier.CategoryTheory.Sites.UniverseLiftDerived

/-!
# Artin–Schreier on the characteristic-p affine

ADIV v1, §5.5, pp. 32–33, and Complete, §II.3.8.4, pp. 210–211.
This is the calculation on the tilted side. The generic fibre in
`affine_etale` still requires a comparison with the tilt.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ArtinSchreier

open AlgebraicGeometry CategoryTheory Limits Opposite Stacks.ArtinSchreier
open Stacks.Sheaves.UniverseLift

attribute [local instance] HasDerivedCategory.standard
  Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse
attribute [local instance 0] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale
  Stacks.EtaleCohomology.enoughInjectives_sheaf_smallEtale

universe u

section Vanishing

variable (X : Scheme.{u}) [IsAffine X] (U : X.Etale)

attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt in
private theorem base_vanishing (hU : IsTerminal U) (n : ℕ) (hn : 0 < n) :
    IsZero ((((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op U)).rightDerived n).obj
      (additiveSheafBase X)) := by
  let e := Stacks.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections
    X.smallEtaleTopology (additiveSheafBase X) n U
  let d := Stacks.Cohomology.TerminalCohomology.h'IsoH.{u}
    X.smallEtaleTopology (additiveSheafBase X) n U hU
  exact IsZero.of_iso (AddCommGrpCat.isZero_iff_subsingleton.mpr
    (subsingleton_sheafH_additiveSheafBase_of_isAffine X n hn)) (e.symm ≪≫ d)

private theorem vanishing (hU : IsTerminal U) (n : ℕ) (hn : 0 < n) :
    IsZero ((((sheafSections X.smallEtaleTopology AddCommGrpCat.{u+1}).obj (op U)).rightDerived n).obj
      (additiveSheaf.{u, u+1} X)) := by
  let G := (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op U)
  let H := (sheafSections X.smallEtaleTopology AddCommGrpCat.{u+1}).obj (op U)
  let L := AddCommGrpCat.uliftFunctor.{u+1,u}
  have : L.PreservesHomology := Functor.preservesHomologyOfExact _
  let e := Functor.rightDerivedIsoOfSquare (uliftSheafFunctor.{u+1,u} X.smallEtaleTopology)
    G H L (sheafSectionsULiftIso X.smallEtaleTopology U) n
  exact (L.map_isZero (base_vanishing X U hU n hn)).of_iso
    ((e.app (additiveSheafBase X)) ≪≫ (H.rightDerived n).mapIso
      (additiveSheafBaseUliftIso X)).symm

end Vanishing

section Affine

variable (R : Type u) [CommRing R] {p : ℕ}

/-- Paper: Complete Example II.3.8.4.2, p. 211. The additive map in the fixed-point
complex, for any ring in which the prime vanishes. -/
@[expose] def oneSubFrobenius (hp : p.Prime) (hR : (p : R) = 0) :
    AddCommGrpCat.of R ⟶ AddCommGrpCat.of R :=
  𝟙 _ - AddCommGrpCat.ofHom (frobeniusRingHom R hp hR).toAddMonoidHom

/-- The differential on functions is subtraction in the order used in ADIV. -/
theorem oneSubFrobenius_apply (hp : p.Prime) (hR : (p : R) = 0) (x : R) :
    oneSubFrobenius R hp hR x = x - x ^ p := rfl

/-- The sign and the power map are compatible with homomorphisms of rings. -/
theorem oneSubFrobenius_naturality (hp : p.Prime) (hR : (p : R) = 0)
    {S : Type u} [CommRing S] (hS : (p : S) = 0)
    (f : R →+* S) :
    oneSubFrobenius R hp hR ≫ AddCommGrpCat.ofHom f.toAddMonoidHom =
      AddCommGrpCat.ofHom f.toAddMonoidHom ≫ oneSubFrobenius S hp hS := by
  ext x
  exact (map_sub f x (x ^ p)).trans (congrArg (f x - ·) (map_pow f x p))

local notation "X" => Spec (CommRingCat.of R)

section

private def selfTerminal (Y : Scheme.{u}) : IsTerminal (Scheme.Etale.mk (𝟙 Y)) :=
  have : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun _ => inferInstance⟩
  MorphismProperty.Over.mkIdTerminal _ _

private def functionsIso (U : (X).Etale) (hU : IsTerminal U) :
    CommRingCat.of R ≅ Γ(U.left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm ≪≫
    (globalFunctionsPresheaf X).mapIso (hU.uniqueUpToIso (selfTerminal X)).op

private theorem spec_char (hR' : (p : R) = 0) : (p : Γ(X, ⊤)) = 0 := by
  let f := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  exact (map_natCast f p).symm.trans ((congrArg f hR').trans (map_zero f))

-- The two copies of the additive sheaf are identified by e and -e,
-- so the inclusion of constants has its usual sign.
private theorem sign_square (hp : p.Prime) (hR : (p : R) = 0)
    (U : (X).Etale) (e : CommRingCat.of R ≅ Γ(U.left, ⊤)) :
    let a := additiveCoefficients.{u,u+1}.mapIso e
    AddCommGrpCat.uliftFunctor.{u+1,u}.map (oneSubFrobenius R hp hR) ≫ (-a).hom =
      a.hom ≫ (artinSchreierMap.{u,u+1} X hp (spec_char R hR)).hom.app (op U) := by
  intro a
  ext x
  apply ULift.ext
  change -e.hom.hom (x.down - x.down ^ p) = (e.hom.hom x.down) ^ p - e.hom.hom x.down
  rw [map_sub, map_pow, neg_sub]

end

/-- Paper: Complete Theorem II.3.8.4.1 and Example II.3.8.4.2, p. 211.
On the characteristic-p affine, evaluation of any injective resolution
of the constant mod p sheaf at any terminal étale object computes the
fibre of one minus Frobenius. This uses the same extension by zero and
coefficient universe as `affine_etale`. -/
def affineIso (hp : p.Prime) (hR : (p : R) = 0)
    (I : InjectiveResolution ((constantSheaf (Scheme.smallEtaleTopology X)
      AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod p)))))
    (U : (X).Etale) (hU : IsTerminal U) :
    let sections := sheafToPresheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u+1} ⋙
      (evaluation _ _).obj (op U)
    let g := AddCommGrpCat.uliftFunctor.{u+1,u}.map (oneSubFrobenius R hp hR)
    DerivedCategory.Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat) ≅
      DerivedCategory.Q.obj ((CochainComplex.mappingCone
        ((CochainComplex.singleFunctor _ 0).map g))⟦(-1 : ℤ)⟧) := by
  intro sections g
  let a := additiveCoefficients.{u,u+1}.mapIso (functionsIso R U hU)
  have h := vanishing X U hU
  exact resolutionIsoFibre sections
    (constantArtinSchreierSequence_shortExact.{u,u+1} X hp (spec_char R hR)) I h h g
    a (-a) (sign_square R hp hR U (functionsIso R U hU))

/-- The comparison is unchanged under a morphism of augmented resolutions.
In particular the sign chosen for the Artin–Schreier arrow is independent
of the resolution. -/
theorem affineIso_naturality (hp : p.Prime) (hR : (p : R) = 0)
    {I J : InjectiveResolution ((constantSheaf (Scheme.smallEtaleTopology X)
      AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod p))))}
    (ψ : I.cocomplex ⟶ J.cocomplex) (hψ : I.ι ≫ ψ = J.ι)
    (U : (X).Etale) (hU : IsTerminal U) :
    let sections := sheafToPresheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u+1} ⋙
      (evaluation _ _).obj (op U)
    DerivedCategory.Q.map (HomologicalComplex.extendMap ((sections.mapHomologicalComplex _).map ψ)
        ComplexShape.embeddingUpNat) ≫ (affineIso R hp hR J U hU).hom =
      (affineIso R hp hR I U hU).hom := by
  intro sections
  let a := additiveCoefficients.{u,u+1}.mapIso (functionsIso R U hU)
  have h := vanishing X U hU
  exact resolutionIsoFibre_naturality sections
    (constantArtinSchreierSequence_shortExact.{u,u+1} X hp (spec_char R hR))
    (I := I) (J := J) ψ hψ h h _ a (-a) (sign_square R hp hR U (functionsIso R U hU))

section

open CochainComplex

private def coneIso {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} {f : K ⟶ K} {g : L ⟶ L}
    (e : K ≅ L) (w : f ≫ e.hom = e.hom ≫ g) : mappingCone f ≅ mappingCone g where
  hom := mappingCone.map f g e.hom e.hom w
  inv := mappingCone.map g f e.inv e.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, w, e.inv_hom_id_assoc])
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    simp only [e.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    simp only [e.inv_hom_id, mappingCone.map_id]

private def liftFibreIso {M : AddCommGrpCat.{u}} (f : M ⟶ M) :
    let L := AddCommGrpCat.uliftFunctor.{u+1,u}
    (L.mapHomologicalComplex _).obj
        ((mappingCone ((singleFunctor _ 0).map f))⟦(-1 : ℤ)⟧) ≅
      (mappingCone ((singleFunctor _ 0).map (L.map f)))⟦(-1 : ℤ)⟧ := by
  intro L
  let t := (singleFunctor _ 0).map f
  let E := HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0
  refine ((L.mapHomologicalComplex (.up ℤ)).commShiftIso (-1 : ℤ)).app (mappingCone t) ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (mappingCone.mapHomologicalComplexIso t L ≪≫
      coneIso (E.app M) (E.hom.naturality f))

end

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. In the convention of `affine_etale`,
the fibre is formed in the smaller coefficient universe and then lifted
termwise. The input is the characteristic-p affine on the tilted side. -/
def affineUliftIso (hp : p.Prime) (hR : (p : R) = 0)
    (I : InjectiveResolution ((constantSheaf (Scheme.smallEtaleTopology X)
      AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod p)))))
    (U : (X).Etale) (hU : IsTerminal U) :
    let sections := sheafToPresheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u+1} ⋙
      (evaluation _ _).obj (op U)
    let fixed := (CochainComplex.mappingCone
      ((CochainComplex.singleFunctor _ 0).map (oneSubFrobenius R hp hR)))⟦(-1 : ℤ)⟧
    DerivedCategory.Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat) ≅ DerivedCategory.Q.obj
      ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _).obj fixed) :=
  affineIso R hp hR I U hU ≪≫
    DerivedCategory.Q.mapIso (liftFibreIso (oneSubFrobenius R hp hR)).symm

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The mod p computation over a characteristic-p
affine with the existential choices of resolution and terminal object made
as in the generic-fibre statement. -/
theorem affine (hp : p.Prime) (hR : (p : R) = 0) :
    let η := Spec (CommRingCat.of R)
    let F := (constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod p)))
    let φ := (CochainComplex.singleFunctor AddCommGrpCat.{u} 0).map
      (AddCommGrpCat.ofHom (frobeniusRingHom R hp hR).toAddMonoidHom)
    let fixed := (CochainComplex.mappingCone (𝟙 _ - φ))⟦(-1 : ℤ)⟧
    ∃ (I : InjectiveResolution F) (U : η.Etale), Nonempty (IsTerminal U) ∧
      let sections := sheafToPresheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
        (evaluation _ _).obj (op U)
      Nonempty (DerivedCategory.Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
          ComplexShape.embeddingUpNat) ≅ DerivedCategory.Q.obj
          ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _).obj fixed)) := by
  intro η F φ fixed
  let I := injectiveResolution F
  refine ⟨I, Scheme.Etale.mk (𝟙 η), ⟨selfTerminal η⟩, ?_⟩
  have e := affineUliftIso R hp hR I _ (selfTerminal η)
  have hf : (CochainComplex.singleFunctor _ 0).map (oneSubFrobenius R hp hR) = 𝟙 _ - φ := by
    rw [oneSubFrobenius, Functor.map_sub, CategoryTheory.Functor.map_id]
  rw [hf] at e
  exact ⟨e⟩

end Affine

end Masullo.ADIV.PrimeComparison.ArtinSchreier
