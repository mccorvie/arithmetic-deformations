module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FirstComparison.Resolution
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Successive limits on the first level

Separate the simplex and factorial precision from the labelled affine opens.
The same resolution computes both derived limits, since restriction to a
label and the inner limit both preserve injective objects.
-/

public section
noncomputable section
namespace Masullo.ADII.Site.FirstComparison
open CategoryTheory Limits Opposite AlgebraicGeometry Descent Masullo.ADII.Affine
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ
local notation "Pos(" Y ")" => ObjectProperty.FullSubcategory (positive Y)
local notation "J(" Y ")" => Functor.inducedTopology (ObjectProperty.ι (firstLevel Y)) (zariski Y)

section Products
variable (Y : SmSch)

/-- The ring-direction index, with the positive factorial precision n
represented by n − 1, and the parameter level fixed at one. -/
@[expose] def assemble : LabelledOpen Y × Idx ⥤ (Pos(Y))ᵒᵖ where
  obj x := (fixed x.1).obj x.2
  map {x y} f :=
    let h : LabelledOpen.Restricts x.1 y.1 := leOfHom f.1
    Quiver.Hom.op (ObjectProperty.homMk (show Index.Hom _ _ from
      ⟨h.inc, h.labels, f.2.1, le_rfl,
       PNat.coe_le_coe _ _ |>.mp (Nat.succ_le_succ (leOfHom f.2.2.unop))⟩))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The product presentation retains exactly the arrows of the first level. -/
theorem assemble_equivalence : (assemble Y).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h => Prod.ext (Subsingleton.elim _ _)
    (Prod.ext (congrArg (fun f => f.unop.hom.θ) h) (Subsingleton.elim _ _))⟩
  full := by
    constructor
    intro x y f
    have h : LabelledOpen.Restricts x.1 y.1 := ⟨f.unop.hom.inc, f.unop.hom.labels⟩
    have hn : y.2.2.unop ≤ x.2.2.unop := Nat.le_of_succ_le_succ
      ((PNat.coe_le_coe _ _).mpr f.unop.hom.factorialLE)
    exact ⟨⟨homOfLE h, f.unop.hom.θ, (homOfLE hn).op⟩, rfl⟩
  essSurj := by
    constructor
    rintro ⟨⟨⟨U,V,a,m,n⟩,hm⟩⟩
    change m = 1 at hm
    subst m
    refine ⟨(⟨U,V⟩, a, op n.natPred), ⟨eqToIso ?_⟩⟩
    change op (⟨⟨U,V,a,1,n.natPred.succPNat⟩, rfl⟩ : Pos(Y)) = _
    rw [PNat.succPNat_natPred]

attribute [local instance] assemble_equivalence

/-- Resolve the simplex-precision diagram for every label at once. -/
@[expose] def inner : ((Pos(Y))ᵒᵖ ⥤ Ab) ⥤ LabelledOpen Y ⥤ Ab :=
  (Functor.whiskeringLeft _ _ _).obj (assemble Y) ⋙
    Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim

instance inner_zero : (inner Y).PreservesZeroMorphisms where
  map_zero X Z := by
    refine NatTrans.ext (funext fun L => limit.hom_ext fun i => ?_)
    let t := (Functor.curry.map (Functor.whiskerLeft (assemble Y) (0 : X ⟶ Z))).app L
    exact (limit.map_π t i).trans (by
      rw [show t.app i = 0 from rfl, comp_zero]
      exact zero_comp.symm)

private theorem eval_injectives (L : LabelledOpen Y) :
    ((evaluation _ (Idx ⥤ Ab)).obj L).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint (Idx ⥤ Ab) L).PreservesMonomorphisms := by
    constructor
    intro M N g hg
    have (j : LabelledOpen Y) :
        Mono (((evaluationLeftAdjoint (Idx ⥤ Ab) L).map g).app j) := by
      let D := Discrete (L ⟶ j)
      let t := (Functor.const D).map g
      have : Mono t := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := Idx ⥤ Ab)).map t))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight _ L)

private theorem curried_injective (D : (Pos(Y))ᵒᵖ ⥤ Ab) [Injective D] :
    Injective (Functor.curry.obj (assemble Y ⋙ D)) := by
  let W := (Functor.whiskeringLeft _ _ Ab).obj (assemble Y)
  have : Injective (W.obj D) := W.injective_obj D
  exact Functor.currying.symm.functor.injective_obj (W.obj D)

/-- Restriction to one labelled open preserves injectives. -/
theorem fixed_injective (L : LabelledOpen Y) (D : (Pos(Y))ᵒᵖ ⥤ Ab) [Injective D] :
    Injective (fixed L ⋙ D) := by
  have := eval_injectives Y L
  exact ((evaluation _ (Idx ⥤ Ab)).obj L).injective_obj_of_injective (curried_injective Y D)

/-- The inner limits of injective diagrams are injective diagrams on labelled opens. -/
theorem inner_injective (D : (Pos(Y))ᵒᵖ ⥤ Ab) [Injective D] :
    Injective ((inner Y).obj D) :=
  ((constLimAdj (J := Idx) (C := Ab)).whiskerRight (LabelledOpen Y)).map_injective _
    (curried_injective Y D)

private def fubini : (lim (J := LabelledOpen Y × Idx) (C := Ab)) ≅
    Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim ⋙ lim :=
  NatIso.ofComponents (fun D => limitIsoLimitCurryCompLim D) (by
    intro D E f
    refine limit.hom_ext (fun L => limit.hom_ext (fun i => ?_))
    let g := Functor.whiskerRight (Functor.curry.map f) lim
    change ((lim.map f ≫ (limitIsoLimitCurryCompLim E).hom) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _ =
      (((limitIsoLimitCurryCompLim D).hom ≫ lim.map g) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _
    simp only [Category.assoc, limitIsoLimitCurryCompLim_hom_π_π, limit.map_π]
    change _ = _ ≫ _ ≫ lim.map ((Functor.curry.map f).app L) ≫ _
    rw [limit.map_π, limitIsoLimitCurryCompLim_hom_π_π_assoc]
    rfl)

/-- Fubini is natural before passing to complexes. -/
theorem iterated_iso : Nonempty (lim ≅ inner Y ⋙ lim) :=
  ⟨(Functor.Initial.limIso (assemble Y)).symm ≪≫
    Functor.isoWhiskerLeft _ (fubini Y)⟩

open HomologicalComplex

/-- One global diagram resolution resolves the actual additive groups
of the first-level sheaf at each fixed labelled open. -/
theorem chart_resolution (L : LabelledOpen Y) (D : InjectiveResolution (coefficients Y)) :
    let W := (Functor.whiskeringLeft _ _ Ab).obj (fixed L)
    ∃ T : InjectiveResolution (chartSections L),
      T.cocomplex = (W.mapHomologicalComplex upN).obj D.cocomplex := by
  intro W
  have := quasiIso_map_of_preservesHomology D.ι W
  exact ⟨{
    cocomplex := (W.mapHomologicalComplex upN).obj D.cocomplex
    injective j := fixed_injective Y L (D.cocomplex.X j)
    ι := (CochainComplex.single₀ _).map (chartSections_iso L).some.inv ≫
      (singleMapHomologicalComplex W upN 0).inv.app (coefficients Y) ≫
        (W.mapHomologicalComplex upN).map D.ι
    quasiIso := quasiIso_comp _ _
  }, rfl⟩

attribute [local instance] first_sheafify

/-- Paper: ADII Eq. (8.2.2), p. 18. First take the derived limit over all
simplex operators and precisions, then over labelled affine opens. The
result is the section complex of a resolution on the induced site. -/
theorem first_iterated_limit :
    ∃ (I : InjectiveResolution (additive Y)) (D : InjectiveResolution (coefficients Y)),
      (∀ j, Injective ((inner Y).obj (D.cocomplex.X j))) ∧
      Nonempty ((((sheafToPresheaf (J(Y)) Ab ⋙ lim).mapHomologicalComplex upN).obj I.cocomplex) ≅
        (lim.mapHomologicalComplex upN).obj
          (((inner Y).mapHomologicalComplex upN).obj D.cocomplex)) := by
  obtain ⟨I,D,_,_,⟨e⟩⟩ := first_resolution Y
  exact ⟨I, D, fun j => inner_injective Y (D.cocomplex.X j),
    ⟨e ≪≫ (NatIso.mapHomologicalComplex (iterated_iso Y).some upN).app D.cocomplex⟩⟩

end Products

end Masullo.ADII.Site.FirstComparison
