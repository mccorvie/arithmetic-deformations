module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Simplex
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
public import StacksFrontier.Homology.Perfect.StupidFiltration
public import Mathlib.CategoryTheory.Adjunction.Additive
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
ADIV §5.3. Taking derived limits in the simplex direction first leaves a
derived limit over the chart category. All functors preserve the finite
coefficient ring and the original universe of modules.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open StacksDraft.StupidFiltration
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
local notation "P" => C × SimplexCategory
local notation "E" => ComplexShape.embeddingUpNat
local notation "p₁" => CategoryTheory.Prod.fst C SimplexCategory

/-- Assemble a family of cochain complexes into a complex of diagrams. -/
@[expose] public def assemble (K : C ⥤ CochainComplex (ModuleCat.{u} R) ℕ) : CochainComplex (C ⥤ (ModuleCat.{u} R)) ℕ where
  X n := K ⋙ HomologicalComplex.eval _ _ n
  d n m :=
    { app := fun c => (K.obj c).d n m
      naturality := fun _ _ g => (K.map g).comm n m }
  shape n m h := NatTrans.ext (funext fun c => (K.obj c).shape n m h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun c => (K.obj c).d_comp_d i j k)

/-- Simultaneous comparison to an arbitrary complex of chart diagrams. -/
public def assembleMap {D : P ⥤ (ModuleCat.{u} R)} {K : C ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
    (a : Functor.curry.obj D ⋙ alternatingCofaceMapComplex _ ⟶ K) :
    simplexComplex.obj D ⟶ assemble K where
  f n :=
    { app := fun c => (a.app c).f n
      naturality := fun _ _ g => congrArg (fun z => z.f n) (a.naturality g) }
  comm' i j _ := by
    refine NatTrans.ext (funext fun c => ?_)
    let b := (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      ((evaluation C (ModuleCat.{u} R)).obj c)).app (Functor.curry.obj D).flip
    exact (b.hom ≫ a.app c).comm i j

/-- Objectwise quasi-isomorphisms give a quasi-isomorphism in the diagram category. -/
public theorem assembleMap_quasiIso {D : P ⥤ (ModuleCat.{u} R)} {K : C ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
    (a : Functor.curry.obj D ⋙ alternatingCofaceMapComplex _ ⟶ K)
    (h : ∀ c, QuasiIso (a.app c)) : QuasiIso (assembleMap a) := by
  apply (quasiIso_iff_evaluation _).mpr
  intro c
  let b := (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    ((evaluation C (ModuleCat.{u} R)).obj c)).app (Functor.curry.obj D).flip
  exact (quasiIso_iff_comp_left b.hom (a.app c)).mpr (h c)

/-- Derived sections of a complex of diagrams on a small category. -/
@[expose] public def sectionsOfComplex (K : CochainComplex (C ⥤ (ModuleCat.{u} R)) ℕ) : DerivedCategory (ModuleCat.{u} R) :=
  let L := lim (J := C) (C := (ModuleCat.{u} R))
  letI := CoefficientReduction.diagram_injectives C R
  letI : (Functor.const C (C := (ModuleCat.{u} R))).Additive := ⟨by intros; rfl⟩
  letI : (L).Additive := constLimAdj.right_adjoint_additive
  derivedObjNat L K

/-- Quasi-isomorphisms of complexes of diagrams induce equivalences of derived sections. -/
public def sectionsIso {K M : CochainComplex (C ⥤ (ModuleCat.{u} R)) ℕ} (a : K ⟶ M) (h : QuasiIso a) :
    sectionsOfComplex K ≅ sectionsOfComplex M := by
  let L := lim (J := C) (C := (ModuleCat.{u} R))
  letI := CoefficientReduction.diagram_injectives C R
  letI : (Functor.const C (C := (ModuleCat.{u} R))).Additive := ⟨by intros; rfl⟩
  letI : (L).Additive := constLimAdj.right_adjoint_additive
  let i : DerivedCategory.Plus.Qh.obj (CategoryTheory.Functor.plusObj (K.extend E)
      ⟨0, inferInstance⟩) ≅ DerivedCategory.Plus.Qh.obj (CategoryTheory.Functor.plusObj (M.extend E)
      ⟨0, inferInstance⟩) :=
    DerivedCategory.Plus.ι.preimageIso ((DerivedCategory.quotientCompQhIso _).app _ ≪≫
      asIso (Q.map (extendMap a E)) ≪≫ (DerivedCategory.quotientCompQhIso _).symm.app _)
  exact DerivedCategory.Plus.ι.mapIso ((L).rightDerivedFunctorPlus.mapIso i)

private def derivedProjection {D : P ⥤ (ModuleCat.{u} R)} (J : InjectiveResolution D) :
    Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex) ≅
      sectionsOfComplex ((((p₁).ran (H := (ModuleCat.{u} R))).mapHomologicalComplex (.up ℕ)).obj J.cocomplex) := by
  let L := lim (J := C) (C := (ModuleCat.{u} R))
  letI := CoefficientReduction.diagram_injectives C R
  letI : (Functor.const C (C := (ModuleCat.{u} R))).Additive := ⟨by intros; rfl⟩
  letI : (L).Additive := constLimAdj.right_adjoint_additive
  let U := (p₁).ran (H := (ModuleCat.{u} R))
  let b := (p₁).ranAdjunction (ModuleCat.{u} R)
  letI := b.right_adjoint_additive
  have hp : (U).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms b
  let i : (lim : (P ⥤ (ModuleCat.{u} R)) ⥤ (ModuleCat.{u} R)) ≅ U ⋙ L :=
    constLimAdj.rightAdjointUniq ((constLimAdj (J := C) (C := (ModuleCat.{u} R))).comp b)
  let K := ((U).mapHomologicalComplex (.up ℤ)).obj J.cochainComplex
  have hb : CochainComplex.plus (C ⥤ (ModuleCat.{u} R)) K := ⟨0, by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => (U).map_isZero (J.cochainComplex.isZero_of_isStrictlyGE 0 n hn)⟩
  let Kp := CategoryTheory.Functor.plusObj K hb
  have hinj (n : ℤ) : Injective (K.X n) := (U).injective_obj (J.cochainComplex.X n)
  have := (L).isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic Kp
    (fun n => (L).rightAcyclic_of_injective (K.X n))
  let M := ((U).mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let Mp := CategoryTheory.Functor.plusObj (M.extend E) ⟨0, inferInstance⟩
  let k : DerivedCategory.Plus.Qh.obj Kp ≅ DerivedCategory.Plus.Qh.obj Mp :=
    DerivedCategory.Plus.ι.preimageIso ((DerivedCategory.quotientCompQhIso _).app K ≪≫
      Q.mapIso (mapHomologicalComplexExtendIso U J.cocomplex E).symm ≪≫
      (DerivedCategory.quotientCompQhIso _).symm.app _)
  exact Q.mapIso ((NatIso.mapHomologicalComplex i (.up ℤ)).app J.cochainComplex) ≪≫
    ((L).mapHomologicalComplexQhIso hb).symm ≪≫
    DerivedCategory.Plus.ι.mapIso (asIso ((L).rightDerivedFunctorPlusUnith.app Kp) ≪≫
      (L).rightDerivedFunctorPlus.mapIso k)

/-- Derived sections over the product are derived sections of alternating
simplex cochains over the first variable. -/
public def simplexSectionsIso {D : P ⥤ (ModuleCat.{u} R)} (J : InjectiveResolution D) :
    Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex) ≅
      sectionsOfComplex (simplexComplex.obj D) := by
  let a := (simplexResolution J).2.1
  let b := (simplexResolution J).2.2
  exact derivedProjection J ≪≫ sectionsIso a.val a.property ≪≫ (sectionsIso b.val b.property).symm

/-- The component of an assembled comparison is its value at that chart and degree. -/
public theorem assembleMap_app {D : P ⥤ ModuleCat.{u} R}
    {K : C ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
    (a : Functor.curry.obj D ⋙ alternatingCofaceMapComplex _ ⟶ K) (n : ℕ) (c : C) :
    ((assembleMap a).f n).app c = (a.app c).f n := by rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
