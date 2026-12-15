module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FirstComparison.Site
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineFibres
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineFibres.Acyclic
import StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelian
import StacksFrontier.CategoryTheory.Sites.UniverseLiftColimits
import StacksFrontier.CategoryTheory.Sites.UniverseLiftSeparator
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.Algebra.Homology.Functor

/-!
# Derived sections on the first-level site

ADII v1, Theorem 8.2.1, Eq. (8.2.2), p. 18. Restrict a single sheaf
resolution to parameter order one, forget the completed scalars and lift
the groups to the classical coefficient universe. The geometric direction
of arrows makes the restriction exact and injective-preserving.
-/

public section
noncomputable section
namespace Masullo.ADII.Site.FirstComparison
open CategoryTheory Limits Opposite AlgebraicGeometry Descent Masullo.ADII.Affine
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ
local notation "Obj(" Y ")" => ObjectProperty.FullSubcategory (firstLevel Y)
local notation "J(" Y ")" => Functor.inducedTopology (ObjectProperty.ι (firstLevel Y)) (zariski Y)

open AffineFibres HomologicalComplex Stacks.Sheaves.UniverseLift
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "ModS" => (ModuleCat Sh : Type 1)
local notation "SmallAb" => (AddCommGrpCat : Type 1)
attribute [local instance] first_sheafify inclusion_cocontinuous

section Restrict

variable (Y : SmSch)

private theorem colim_mono (d : (Object Y)ᵒᵖ) :
    (colim : (CostructuredArrow (firstLevel Y).ι.op d ⥤ ModS) ⥤ _).PreservesMonomorphisms := by
  by_cases h : firstLevel Y d.unop
  · let x : Obj(Y) := ⟨d.unop, h⟩
    have : HasTerminal (CostructuredArrow (firstLevel Y).ι.op d) :=
      inferInstanceAs (HasTerminal (CostructuredArrow (firstLevel Y).ι.op
        ((firstLevel Y).ι.op.obj (op x))))
    infer_instance
  · have : IsEmpty (CostructuredArrow (firstLevel Y).ι.op d) :=
      ⟨fun c => h (downward c.hom.unop c.left.unop.property)⟩
    refine ⟨fun {F G} f _ => ?_⟩
    have hz : IsZero (colimit F) := by
      rw [IsZero.iff_id_eq_zero]
      apply colimit.hom_ext
      intro c
      exact isEmptyElim c
    exact ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩

private def restrictFirst : Sheaf (zariski Y) ModS ⥤ Sheaf (J(Y)) ModS :=
  (firstLevel Y).ι.sheafPushforwardContinuous ModS _ _

private instance restrictFirst_additive : (restrictFirst Y).Additive := ⟨by intros; rfl⟩

private theorem restrictFirst_exact : (restrictFirst Y).PreservesHomology := by
  have : (restrictFirst Y).IsLeftAdjoint :=
    ((firstLevel Y).ι.sheafAdjunctionCocontinuous ModS (J(Y)) (zariski Y)).isLeftAdjoint
  have : (restrictFirst Y).IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (firstLevel Y).ι
      ModS (J(Y)) (zariski Y)).isRightAdjoint
  infer_instance

private theorem restrictFirst_injective : (restrictFirst Y).PreservesInjectiveObjects := by
  let i := (firstLevel Y).ι
  have : (i.op.lan : (_ ⥤ ModS) ⥤ _).PreservesMonomorphisms :=
    lan_preservesMonomorphisms Sh _ (colim_mono Y)
  have : (Functor.sheafPullbackConstruction.sheafPullback i ModS (J(Y))
      (zariski Y)).PreservesMonomorphisms := by
    have : (sheafToPresheaf (J(Y)) ModS).PreservesMonomorphisms := inferInstance
    have : (presheafToSheaf (zariski Y) ModS).PreservesMonomorphisms := inferInstance
    exact inferInstanceAs ((sheafToPresheaf (J(Y)) ModS ⋙ i.op.lan ⋙
      presheafToSheaf (zariski Y) ModS).PreservesMonomorphisms)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous i ModS (J(Y)) (zariski Y))

end Restrict

section Lift

variable {C : Type} [SmallCategory C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{1}]

private theorem lift_exact :
    (sheafCompose J AddCommGrpCat.uliftFunctor.{1,0}).PreservesHomology := by
  let L := sheafCompose J AddCommGrpCat.uliftFunctor.{1,0}
  have : J.WEqualsLocallyBijective Ab := Stacks.SheafOfModules.coefficientLocallyBijective.{0,0,1} J
  have : PreservesFiniteLimits L := by
    refine ⟨fun D _ _ => ?_⟩
    have : PreservesLimitsOfShape D (L ⋙ sheafToPresheaf J Ab) :=
      inferInstanceAs (PreservesLimitsOfShape D (sheafToPresheaf J SmallAb ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{1,0}))
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J _)
  have : PreservesFiniteColimits L :=
    have : PreservesColimitsOfSize.{0,0} L :=
      sheafCompose_uliftFunctor_preservesColimits.{0,0,0,1} (J := J)
    PreservesColimitsOfSize.preservesFiniteColimits L
  exact Functor.preservesHomologyOfExact L

private theorem lift_injective :
    (sheafCompose J AddCommGrpCat.uliftFunctor.{1,0}).PreservesInjectiveObjects := by
  have : J.WEqualsLocallyBijective Ab := Stacks.SheafOfModules.coefficientLocallyBijective.{0,0,1} J
  have : HasSeparator (Sheaf J SmallAb) := by infer_instance
  have : IsGrothendieckAbelian.{1} (Sheaf J Ab) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J Ab
  exact preservesInjectiveObjects_uliftSheafFunctor_of_hasSeparator.{1,1,0} J

end Lift

section Resolve

variable (Y : SmSch)

private def liftFirst : Sheaf (zariski Y) ModS ⥤ Sheaf (J(Y)) Ab :=
  restrictFirst Y ⋙ sheafCompose (J(Y)) (forget₂ ModS SmallAb) ⋙
    sheafCompose (J(Y)) AddCommGrpCat.uliftFunctor.{1,0}

private instance liftFirst_additive : (liftFirst Y).Additive := ⟨by intros; rfl⟩

private theorem liftFirst_injective : (liftFirst Y).PreservesInjectiveObjects := by
  have : Module.Flat ℤ Sh := Module.Flat.trans ℤ (Polynomial ℤ) Sh
  have := restrictFirst_injective Y
  have := forget_injective (J(Y)) Sh
  have := lift_injective (J(Y))
  unfold liftFirst
  infer_instance

local notation "F" => (ObjectProperty.FullSubcategory.mk _ (modules_isSheaf Y) : Sheaf (zariski Y) ModS)

private theorem lifted (I : InjectiveResolution F) :
    QuasiIso (((liftFirst Y).mapHomologicalComplex upN).map I.ι) := by
  have := restrictFirst_exact Y
  have := forget_additive (J(Y)) Sh
  have := forget_exact (J(Y)) Sh
  have := lift_exact (J(Y))
  let R := (restrictFirst Y).mapHomologicalComplex upN
  let U := (sheafCompose (J(Y)) (forget₂ ModS SmallAb)).mapHomologicalComplex upN
  let L := (sheafCompose (J(Y)) AddCommGrpCat.uliftFunctor.{1,0}).mapHomologicalComplex upN
  change QuasiIso (L.map (U.map (R.map I.ι)))
  have : (sheafCompose (J(Y)) AddCommGrpCat.uliftFunctor.{1,0}).Additive := ⟨by intros; rfl⟩
  have h₁ : QuasiIso (R.map I.ι) := quasiIso_map_of_preservesHomology I.ι (restrictFirst Y)
  have h₂ : QuasiIso (U.map (R.map I.ι)) :=
    quasiIso_map_of_preservesHomology (R.map I.ι) (sheafCompose (J(Y)) (forget₂ ModS SmallAb))
  exact quasiIso_map_of_preservesHomology _ (sheafCompose (J(Y)) AddCommGrpCat.uliftFunctor.{1,0})

private def additiveIso : additive Y ≅ (liftFirst Y).obj F :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerLeft (firstLevel Y).ι.op
      (Functor.isoWhiskerRight (structure_additive Y).some.symm AddCommGrpCat.uliftFunctor.{1}))

private theorem evaluated (I : InjectiveResolution F) :
    QuasiIso (((indexSections Y).mapHomologicalComplex upN).map
      (((liftFirst Y).mapHomologicalComplex upN).map I.ι)) := by
  rw [quasiIso_iff_evaluation]
  intro i
  let G := forget₂ ModS SmallAb ⋙ AddCommGrpCat.uliftFunctor.{1,0}
  let T := sheafToPresheaf (zariski Y) ModS ⋙
      (evaluation _ _).obj (op ((whole Y).obj i.unop.obj))
  have : QuasiIso ((T.mapHomologicalComplex upN).map I.ι) :=
    structure_fiber_quasiIso Y I i.unop.obj
  change QuasiIso ((G.mapHomologicalComplex upN).map ((T.mapHomologicalComplex upN).map I.ι))
  infer_instance

private def firstResolution (I : InjectiveResolution F) : InjectiveResolution (additive Y) where
  cocomplex := ((liftFirst Y).mapHomologicalComplex upN).obj I.cocomplex
  injective j := by
    have := liftFirst_injective Y
    exact (liftFirst Y).injective_obj_of_injective (I.injective j)
  ι := (CochainComplex.single₀ _).map (additiveIso Y).hom ≫
    (singleMapHomologicalComplex (liftFirst Y) upN 0).inv.app F ≫
      ((liftFirst Y).mapHomologicalComplex upN).map I.ι
  quasiIso := by
    have := lifted Y I
    exact quasiIso_comp _ _

private theorem firstResolution_evaluated (I : InjectiveResolution F) :
    QuasiIso (((indexSections Y).mapHomologicalComplex upN).map (firstResolution Y I).ι) := by
  dsimp only [firstResolution]
  rw [← Category.assoc, Functor.map_comp]
  have := evaluated Y I
  exact quasiIso_comp _ _

end Resolve

section Limits

variable (Y : SmSch)

private def resolveDiagram (I : InjectiveResolution (additive Y))
    (h : QuasiIso (((indexSections Y).mapHomologicalComplex upN).map I.ι)) :
    InjectiveResolution (coefficients Y) where
  cocomplex := ((indexSections Y).mapHomologicalComplex upN).obj I.cocomplex
  injective j := sections_injective Y (I.cocomplex.X j)
  ι := (CochainComplex.single₀ _).map (coefficients_iso Y).some.hom ≫
    (singleMapHomologicalComplex (indexSections Y) upN 0).inv.app (additive Y) ≫
      ((indexSections Y).mapHomologicalComplex upN).map I.ι
  quasiIso := quasiIso_comp _ _

/-- Paper: ADII Eq. (8.2.2), p. 18, at m = 1. There is an injective
resolution of the indicated additive sheaf whose restrictions to the whole
thickenings resolve their actual diagram of additive groups. The section
complex is isomorphic to the limit of that diagram resolution. -/
theorem first_resolution :
    ∃ (I : InjectiveResolution (additive Y)) (D : InjectiveResolution (coefficients Y)),
      QuasiIso (((indexSections Y).mapHomologicalComplex upN).map I.ι) ∧
      D.cocomplex = ((indexSections Y).mapHomologicalComplex upN).obj I.cocomplex ∧
      Nonempty ((((sheafToPresheaf (J(Y)) Ab ⋙ lim).mapHomologicalComplex upN).obj I.cocomplex) ≅
        ((lim.mapHomologicalComplex upN).obj D.cocomplex)) := by
  obtain ⟨u, hq, hi⟩ := (exists_resolution Y).choose_spec
  let R : InjectiveResolution (⟨_, modules_isSheaf Y⟩ : Sheaf (zariski Y) ModS) :=
    { cocomplex := (exists_resolution Y).choose, ι := u, quasiIso := hq, injective := hi }
  let I := firstResolution Y R
  have h := firstResolution_evaluated Y R
  exact ⟨I, resolveDiagram Y I h, h, rfl, sections_limit Y I.cocomplex⟩

/-- Paper: Complete Theorem I.3.2.1.4, p. 84, first level of Eq. (ADII 8.2.2).
Both sides have exactly the coefficient universe and bounded-below
derived-category convention of the global crystalline comparison. -/
theorem first_derived_limit :
    let J := (firstLevel Y).ι.inducedTopology (zariski Y)
    letI : HasSheafify J Ab := first_sheafify Y
    let O : Sheaf J Ab := ⟨_, first_isSheaf Y⟩
    ∃ (I : CochainComplex (Sheaf J Ab) ℕ)
      (u : (CochainComplex.single₀ _).obj O ⟶ I), QuasiIso u ∧ (∀ j, Injective (I.X j)) ∧
      ∃ D : InjectiveResolution (coefficients Y),
      Nonempty ((GlobalCris.toDerivedPlus _).obj
        (((sheafToPresheaf J Ab ⋙ lim).mapHomologicalComplex upN).obj I) ≅
        (GlobalCris.toDerivedPlus _).obj ((lim.mapHomologicalComplex upN).obj D.cocomplex)) := by
  obtain ⟨I, D, _, _, ⟨e⟩⟩ := first_resolution Y
  exact ⟨I.cocomplex, I.ι, I.quasiIso, I.injective, D, ⟨(GlobalCris.toDerivedPlus _).mapIso e⟩⟩

end Limits

end Masullo.ADII.Site.FirstComparison
