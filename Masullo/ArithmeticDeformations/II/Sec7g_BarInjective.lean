module

public import Masullo.ArithmeticDeformations.II.Sec7g_BarYoneda
public import Masullo.ArithmeticDeformations.II.Sec7g_SiteTest
public import Masullo.ArithmeticDeformations.II.Sec7g_SmoothSite
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.Yoneda
import Masullo.ArithmeticDeformations.II.Sec7g_BarInjective_Imports

/-!
# Restricted sections of a complex of injectives on the smooth affine site

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956, especially
955). For the functorial pullbacks, take linear maps out of the free module
on the restricted representable. The two free-forgetful adjunctions identify
their underlying groups with `AffineBar.Representables.restrictedSections`.

Evaluation on the first vertex of a chain gives the cone over the affine
bar diagram. After forgetting scalars its augmentation in each coefficient
degree agrees with `AffineBar.Representables.barAugmentation`. For injective
sheaves over the completed base, the row quasi-isomorphisms therefore give
a natural quasi-isomorphism to the additive total complex.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.SmallCharts

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology Masullo.ADII.Affine
open AffineBar AffineBar.Representables
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "upN" => ComplexShape.up ℕ
local notation "Ab" => (AddCommGrpCat : Type 1)
attribute [local instance] cochainProducts ToricPresentation.affineTensorSigns

variable {R : Type} [CommRing R]
local notation "ModR" => (ModuleCat R : Type 1)
local notation "ForAb" => (forget₂ ModR Ab)
local notation "ev" => HomologicalComplex.eval ModR upN
local notation "forgetJ" => Functor.mapHomologicalComplex (sheafToPresheaf etaleTopology ModR) upN
local notation "charts" => (Presheaf.restrictedYoneda U)

section Sections

/-- Linear natural transformations out of the free module on the restricted
representable. A morphism of coefficients acts by postcomposition. -/
@[expose] def moduleSections (R : Type) [CommRing R] :
    (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} R :=
  linearYoneda R _ ⋙ (Functor.whiskeringLeft _ _ _).obj
    (charts ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R)).op

instance moduleSections_additive : (moduleSections R).Additive where
  map_add := by
    intro F G f g
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro x
    exact Preadditive.comp_add _ _ _ x f g

variable (J : CochainComplex (Sheaf etaleTopology (ModuleCat.{0} R)) ℕ)
  {Y Z : Scheme.{0}} {A : C}

/-- Paper: Theorem 7.3.1, p. 16. The complex of restricted sections on
arbitrary schemes, with pullback by precomposition. -/
@[expose] def sectionComplex : Scheme.{0}ᵒᵖ ⥤ CochainComplex ModR ℕ :=
  sectionDiagram (((moduleSections R).mapHomologicalComplex upN).obj ((forgetJ).obj J))

/-- Degree `q` consists of linear transformations into the presheaf of `J.X q`. -/
theorem sectionComplex_X (Y : Scheme.{0}) (q : ℕ) :
    ((sectionComplex J).obj (op Y)).X q =
      ModuleCat.of R ((charts).obj Y ⋙ ModuleCat.free R ⟶ (J.X q).obj) := rfl

/-- Pullback acts on generators by postcomposition of chart maps. -/
theorem sectionComplex_map_f_apply (f : Y ⟶ Z) (q : ℕ)
    (x : (charts).obj Z ⋙ ModuleCat.free R ⟶ (J.X q).obj) :
    ((sectionComplex J).map f.op).f q x =
      Functor.whiskerRight ((charts).map f) (ModuleCat.free R) ≫ x := rfl

/-- The cochain differential acts on the coefficient sheaf. -/
theorem sectionComplex_d_apply (Y : Scheme.{0}) (i j : ℕ)
    (x : (charts).obj Y ⋙ ModuleCat.free R ⟶ (J.X i).obj) :
    ((sectionComplex J).obj (op Y)).d i j x = x ≫ (J.d i j).hom := rfl

section

variable (P : Cᵒᵖ ⥤ Type) (F : Cᵒᵖ ⥤ ModuleCat.{0} R)

private def freeEquiv :
    (P ⋙ ModuleCat.free R ⟶ F) ≃ (P ⋙ AddCommGrpCat.free ⟶ F ⋙ ForAb) :=
  (((ModuleCat.adj R).whiskerRight Cᵒᵖ).homEquiv P F).trans
    ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv P (F ⋙ ForAb)).symm

private theorem freeEquiv_apply (x : P ⋙ ModuleCat.free R ⟶ F) (T : Cᵒᵖ) (u : P.obj T) :
    (freeEquiv P F x).app T (FreeAddCommGroup.of u) = x.app T (ModuleCat.freeMk u) := by
  let e := (AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv P (F ⋙ ForAb)
  have h : e (freeEquiv P F x) = (((ModuleCat.adj R).whiskerRight Cᵒᵖ).homEquiv P F) x :=
    e.apply_symm_apply _
  change (e (freeEquiv P F x)).app T u = _
  rw [h]
  rfl

private theorem freeEquiv_symm_apply (x : P ⋙ AddCommGrpCat.free ⟶ F ⋙ ForAb)
    (T : Cᵒᵖ) (u : P.obj T) :
    ((freeEquiv P F).symm x).app T (ModuleCat.freeMk u) = x.app T (FreeAddCommGroup.of u) := by
  rw [← freeEquiv_apply, Equiv.apply_symm_apply]

private def freeAddEquiv :
    (P ⋙ ModuleCat.free R ⟶ F) ≃+ (P ⋙ AddCommGrpCat.free ⟶ F ⋙ ForAb) where
  toEquiv := freeEquiv P F
  map_add' x y := by
    apply NatTrans.ext
    funext T
    apply AddCommGrpCat.hom_ext
    apply FreeAddCommGroup.lift_ext
    intro u
    change (freeEquiv P F (x + y)).app T (FreeAddCommGroup.of u) =
      (freeEquiv P F x).app T (FreeAddCommGroup.of u) +
        (freeEquiv P F y).app T (FreeAddCommGroup.of u)
    rw [freeEquiv_apply, freeEquiv_apply, freeEquiv_apply]
    rfl

private theorem freeEquiv_natural {Q : Cᵒᵖ ⥤ Type} (g : P ⟶ Q)
    (x : Q ⋙ ModuleCat.free R ⟶ F) :
    freeEquiv P F (Functor.whiskerRight g (ModuleCat.free R) ≫ x) =
      Functor.whiskerRight g AddCommGrpCat.free ≫ freeEquiv Q F x := by
  let a := (ModuleCat.adj R).whiskerRight Cᵒᵖ
  let b := AddCommGrpCat.adj.whiskerRight Cᵒᵖ
  exact (congrArg (b.homEquiv P (F ⋙ ForAb)).symm (a.homEquiv_naturality_left g x)).trans
    (b.homEquiv_naturality_left_symm (Y := F ⋙ ForAb) g (a.homEquiv Q F x))

private theorem freeEquiv_postcomp {G : Cᵒᵖ ⥤ ModR} (g : F ⟶ G)
    (x : P ⋙ ModuleCat.free R ⟶ F) :
    freeEquiv P G (x ≫ g) = freeEquiv P F x ≫ Functor.whiskerRight g ForAb := by
  apply NatTrans.ext
  funext T
  apply AddCommGrpCat.hom_ext
  apply FreeAddCommGroup.lift_ext
  intro u
  change (freeEquiv P G (x ≫ g)).app T (FreeAddCommGroup.of u) =
    g.app T ((freeEquiv P F x).app T (FreeAddCommGroup.of u))
  rw [freeEquiv_apply, freeEquiv_apply]
  rfl

end

/-- Paper: Theorem 7.3.1, p. 16. Forgetting scalars in degree `q` gives
the abelian restricted sections, naturally for all maps of schemes. -/
def sectionComplexIso (q : ℕ) :
    sectionComplex J ⋙ ev q ⋙ ForAb ≅ restrictedSections U ((J.X q).obj ⋙ ForAb) :=
  NatIso.ofComponents
    (fun Y => (freeAddEquiv ((charts).obj Y.unop) (J.X q).obj).toAddCommGrpIso)
    (fun g => ConcreteCategory.hom_ext _ _ (freeEquiv_natural _ _ ((charts).map g.unop)))

/-- Both realizations give the same value on a chart generator. -/
theorem sectionComplexIso_hom_apply (q : ℕ) (f : U.obj A ⟶ Y)
    (x : (charts).obj Y ⋙ ModuleCat.free R ⟶ (J.X q).obj) :
    ((sectionComplexIso J q).hom.app (op Y) x).app (op A) (FreeAddCommGroup.of f) =
      x.app (op A) (ModuleCat.freeMk f) :=
  freeEquiv_apply _ _ x (op A) f

/-- The inverse uses the same chart values on module generators. -/
theorem sectionComplexIso_inv_apply (q : ℕ) (f : U.obj A ⟶ Y)
    (x : (charts).obj Y ⋙ AddCommGrpCat.free ⟶ (J.X q).obj ⋙ ForAb) :
    ((sectionComplexIso J q).inv.app (op Y) x).app (op A) (ModuleCat.freeMk f) =
      x.app (op A) (FreeAddCommGroup.of f) :=
  freeEquiv_symm_apply ((charts).obj Y) (J.X q).obj x (op A) f

/-- In the abelian description pullback is precomposition with the map
of free presheaves induced by the morphism of schemes. -/
@[reassoc] theorem sectionComplexIso_naturality (q : ℕ) (f : Y ⟶ Z) :
    (ForAb).map (((sectionComplex J).map f.op).f q) ≫ (sectionComplexIso J q).hom.app (op Y) =
      (sectionComplexIso J q).hom.app (op Z) ≫
        (restrictedSections U ((J.X q).obj ⋙ ForAb)).map f.op :=
  (sectionComplexIso J q).hom.naturality f.op

/-- The isomorphisms carry the differential to postcomposition with the
underlying abelian presheaf morphism. -/
@[reassoc] theorem sectionComplexIso_d (Y : Scheme.{0}) (i j : ℕ) :
    (ForAb).map (((sectionComplex J).obj (op Y)).d i j) ≫ (sectionComplexIso J j).hom.app (op Y) =
      (sectionComplexIso J i).hom.app (op Y) ≫
        (preadditiveYoneda.map (Functor.whiskerRight (J.d i j).hom ForAb)).app
          (op ((charts).obj Y ⋙ AddCommGrpCat.free)) :=
  ConcreteCategory.hom_ext _ _ (freeEquiv_postcomp ((charts).obj Y) _ (J.d i j).hom)

end Sections

section Evaluation

variable (J : CochainComplex (Sheaf etaleTopology (ModuleCat.{0} R)) ℕ)
  {Y Z : Scheme.{0}} {A B : C}

private def generatorEval (P : Cᵒᵖ ⥤ Type) (F : Cᵒᵖ ⥤ ModuleCat.{0} R)
    (T : Cᵒᵖ) (u : P.obj T) : ModuleCat.of R (P ⋙ ModuleCat.free R ⟶ F) ⟶ F.obj T :=
  ModuleCat.ofHom
    { toFun := fun x => x.app T (ModuleCat.freeMk u)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- Evaluate a section on an individual chart over the base. -/
def sectionEval (f : U.obj A ⟶ Y) :
    (sectionComplex J).obj (op Y) ⟶ (sectionDiagram ((forgetJ).obj J)).obj (op A) where
  f q := generatorEval ((charts).obj Y) (J.X q).obj (op A) f
  comm' _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- Chart evaluation takes the value at the corresponding free generator. -/
theorem sectionEval_f_apply (f : U.obj A ⟶ Y) (q : ℕ)
    (x : (charts).obj Y ⋙ ModuleCat.free R ⟶ (J.X q).obj) :
    (sectionEval J f).f q x = x.app (op A) (ModuleCat.freeMk f) := by rfl

/-- Restriction between charts uses the transition maps of the sheaves. -/
@[reassoc] theorem sectionEval_restrict (g : A ⟶ B) (f : U.obj B ⟶ Y) :
    sectionEval J f ≫ (sectionDiagram ((forgetJ).obj J)).map g.op =
      sectionEval J (U.map g ≫ f) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ConcreteCategory.hom_ext
  intro x
  let y : (charts).obj Y ⋙ ModuleCat.free R ⟶ (J.X q).obj := x
  refine (y.naturality_apply g.op (ModuleCat.freeMk f)).symm.trans ?_
  exact congrArg (y.app (op A)) (ModuleCat.free_map_apply (((charts).obj Y).map g.op) f)

/-- Pulling back from `Z` to `Y` composes the given chart map with `g`. -/
@[reassoc] theorem sectionComplex_map_eval (g : Y ⟶ Z) (f : U.obj A ⟶ Y) :
    (sectionComplex J).map g.op ≫ sectionEval J f = sectionEval J (f ≫ g) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ConcreteCategory.hom_ext
  intro x
  let y : (charts).obj Z ⋙ ModuleCat.free R ⟶ (J.X q).obj := x
  exact congrArg (y.app (op A)) (ModuleCat.free_map_apply (((charts).map g).app (op A)) f)

end Evaluation

section Augmentation

variable (J : CochainComplex (Sheaf etaleTopology (ModuleCat.{0} R)) ℕ)
  {Y Z : Scheme.{0}} {a : SimplexCategory}

local notation "F" => (sectionDiagram (Functor.obj forgetJ J))

/-- The cone over the bar diagram evaluates on the first chart of every chain. -/
def sectionBarCone (Y : Scheme.{0}) :
    (Functor.const SimplexCategory).obj ((sectionComplex J).obj (op Y)) ⟶
      (bar U F).obj (op Y) where
  app a := Pi.lift fun s : Index U Y a => sectionEval J s.base
  naturality a b θ := by
    apply AffineBar.hom_ext
    intro s
    erw [Functor.const_obj_map, Category.id_comp, Category.assoc, map_π]
    dsimp only [π]
    erw [Pi.lift_comp_π, Pi.lift_comp_π_assoc, sectionEval_restrict, Index.first_base]

/-- Projection at a chain is evaluation at the structure map of its first chart. -/
@[reassoc] theorem sectionBarCone_π (s : Index U Y a) :
    (sectionBarCone J Y).app a ≫ π F s = sectionEval J s.base :=
  Pi.lift_comp_π (f := coeff F) (fun i : Index U Y a => sectionEval J i.base) s

/-- All simplex levels of the cone are natural for pullbacks of schemes. -/
theorem sectionBarCone_naturality (f : Y ⟶ Z) :
    sectionBarCone J Z ≫ (bar U F).map f.op =
      (Functor.const SimplexCategory).map ((sectionComplex J).map f.op) ≫ sectionBarCone J Y := by
  refine NatTrans.ext (funext fun a => ?_)
  apply AffineBar.hom_ext
  intro s
  dsimp only [NatTrans.comp_app, Functor.const_map_app]
  erw [Category.assoc, pullback_π, sectionBarCone_π, Category.assoc, sectionBarCone_π,
    sectionComplex_map_eval, Index.base_post]
  rfl

/-- Paper: Theorem 7.3.1, p. 16. The natural map from sections to the simple
complex on all affine chains over the base. -/
def sectionBarComparison : sectionComplex J ⟶ bar U F ⋙ additiveTotal R where
  app Y := totalAugmentation (sectionBarCone J Y.unop)
  naturality _ _ f := (totalAugmentation_naturality _ _ _ _
    (sectionBarCone_naturality J f.unop)).symm

/-- The comparison is the cochain map associated to the evaluation cone. -/
theorem sectionBarComparison_app (Y : Scheme.{0}) :
    (sectionBarComparison J).app (op Y) = totalAugmentation (sectionBarCone J Y) := by rfl

/-- In degree `q` the comparison lands in the summand of bidegree `(0,q)`. -/
theorem sectionBarComparison_f (Y : Scheme.{0}) (q : ℕ) :
    ((sectionBarComparison J).app (op Y)).f q =
      ((sectionBarCone J Y).app ⦋0⦌).f q ≫
        (additiveBicomplex ((bar U F).obj (op Y))).ιTotal upN 0 q q (Nat.zero_add q) :=
  totalAugmentation_f _ q

end Augmentation

section Products

variable {E : Type 1} [Category.{0} E] [HasProducts.{0} E] (D : Cᵒᵖ ⥤ E)
  (G : E ⥤ Ab) [∀ T : Type, PreservesLimitsOfShape (Discrete T) G]

/-- The product comparisons commute with restriction of chart chains. -/
private def barProductIso (Y : Scheme.{0}) :
    (bar U D).obj (op Y) ⋙ G ≅ (bar U (D ⋙ G)).obj (op Y) :=
  NatIso.ofComponents (fun a => PreservesProduct.iso G (coeff D : Index U Y a → E))
    (fun {a b} θ => by
      apply AffineBar.hom_ext
      intro s
      change (G.map (((bar U D).obj (op Y)).map θ) ≫
        piComparison G (coeff D : Index U Y b → E)) ≫ _ =
        (piComparison G (coeff D : Index U Y a → E) ≫ _) ≫ _
      erw [Category.assoc, piComparison_comp_π, ← G.map_comp, map_π, G.map_comp,
        Category.assoc, map_π, ← Category.assoc, piComparison_comp_π]
      rfl)

private theorem barProductIso_π {Y : Scheme.{0}} {a : SimplexCategory} (s : Index U Y a) :
    (barProductIso D G Y).hom.app a ≫ π (D ⋙ G) s = G.map (π D s) :=
  piComparison_comp_π G (coeff D) s

end Products

section Rows

variable (J : CochainComplex (Sheaf etaleTopology (ModuleCat.{0} R)) ℕ)
local notation "F" => (sectionDiagram (Functor.obj forgetJ J))

/-- Evaluation in degree `q` and forgetting scalars commute with both the
alternating cofaces and the products over all chart chains. -/
def sectionBarRowIso (Y : Scheme.{0}) (q : ℕ) :
    ((ForAb).mapHomologicalComplex upN).obj
        ((additiveBicomplex ((bar U F).obj (op Y))).flip.X q) ≅
      (alternatingCofaceMapComplex Ab).obj ((bar U ((J.X q).obj ⋙ ForAb)).obj (op Y)) :=
  (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (ev q ⋙ ForAb)).app ((bar U F).obj (op Y)) ≪≫
    (alternatingCofaceMapComplex Ab).mapIso (barProductIso F (ev q ⋙ ForAb) Y)

/-- The row comparison records the original projection in each bar degree. -/
@[reassoc] theorem sectionBarRowIso_hom_f_π {Y : Scheme.{0}} (q p : ℕ) (s : Index U Y ⦋p⦌) :
    (sectionBarRowIso J Y q).hom.f p ≫ π ((J.X q).obj ⋙ ForAb) s =
      (ForAb).map ((π F s).f q) := by
  have h : (sectionBarRowIso J Y q).hom.f p =
      (barProductIso F (ev q ⋙ ForAb) Y).hom.app ⦋p⦌ := Category.id_comp _
  rw [h]
  exact barProductIso_π F (ev q ⋙ ForAb) s

private theorem sectionBarCone_zero {Y : Scheme.{0}} (q : ℕ) (s : Index U Y ⦋0⦌) :
    (ForAb).map (((sectionBarCone J Y).app ⦋0⦌).f q) ≫ (ForAb).map ((π F s).f q) =
      (sectionComplexIso J q).hom.app (op Y) ≫
        ((barAugmentation U ((J.X q).obj ⋙ ForAb)).app (op Y)).f 0 ≫
          π ((J.X q).obj ⋙ ForAb) s := by
  rw [← Functor.map_comp, ← HomologicalComplex.comp_f, sectionBarCone_π]
  apply ConcreteCategory.hom_ext
  intro x
  let y : (charts).obj Y ⋙ ModuleCat.free R ⟶ (J.X q).obj := x
  exact (sectionEval_f_apply J s.base q y).trans
    ((sectionComplexIso_hom_apply J q s.base y).symm.trans
      (barAugmentation_π U ((J.X q).obj ⋙ ForAb) s
        ((sectionComplexIso J q).hom.app (op Y) y)).symm)

private theorem singleMap_inv_zero (M : ModR) :
    ((HomologicalComplex.singleMapHomologicalComplex ForAb upN 0).inv.app M).f 0 =
      𝟙 ((ForAb).obj M) := rfl

/-- The row map, after forgetting scalars, agrees with the augmentation of
the free abelian chart resolution via the degree and row identifications. -/
theorem sectionBarRowIso_comm (Y : Scheme.{0}) (q : ℕ) :
    (HomologicalComplex.singleMapHomologicalComplex ForAb upN 0).inv.app
        (((sectionComplex J).obj (op Y)).X q) ≫
      ((ForAb).mapHomologicalComplex upN).map (rowAugmentation (sectionBarCone J Y) q) ≫
        (sectionBarRowIso J Y q).hom =
    (CochainComplex.single₀ Ab).map ((sectionComplexIso J q).hom.app (op Y)) ≫
      (barAugmentation U ((J.X q).obj ⋙ ForAb)).app (op Y) := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  erw [singleMap_inv_zero, Category.id_comp, Functor.mapHomologicalComplex_map_f,
    rowAugmentation_f_zero, CochainComplex.single₀_map_f_zero]
  apply AffineBar.hom_ext
  intro s
  erw [Category.assoc, sectionBarRowIso_hom_f_π, Category.assoc]
  exact sectionBarCone_zero J q s

/-- Forgetting scalars detects the row quasi-isomorphism. -/
theorem quasiIso_sectionBarRow_iff (Y : Scheme.{0}) (q : ℕ) :
    QuasiIso (rowAugmentation (sectionBarCone J Y) q) ↔
      QuasiIso ((barAugmentation U ((J.X q).obj ⋙ ForAb)).app (op Y)) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ ForAb,
    ← quasiIso_iff_comp_right _ (sectionBarRowIso J Y q).hom,
    ← quasiIso_iff_comp_left ((HomologicalComplex.singleMapHomologicalComplex ForAb upN 0).inv.app
      (((sectionComplex J).obj (op Y)).X q)), sectionBarRowIso_comm, quasiIso_iff_comp_left]

end Rows

section Injectives

local notation "ModSh" => (ModuleCat Sh : Type 1)

variable (J : CochainComplex (Sheaf etaleTopology ModSh) ℕ)

/-- Paper: Theorem 7.3.1, p. 16. Each injective coefficient sheaf gives a
quasi-isomorphism from restricted sections to the alternating bar cochains. -/
theorem quasiIso_sectionBarRow (hJ : ∀ q, Injective (J.X q)) (Y : Scheme.{0}) (q : ℕ) :
    QuasiIso (rowAugmentation (sectionBarCone J Y) q) := by
  have := injective_forgetScalars_X J hJ q
  exact (quasiIso_sectionBarRow_iff J Y q).mpr
    (quasiIso_barAugmentation U ((sheafCompose etaleTopology (forget₂ ModSh Ab)).obj (J.X q)) Y)

/-- Paper: Theorem 7.3.1, p. 16. For a nonnegative complex of injective
sheaves of completed-base modules the natural comparison with the additive
bar totalization is a quasi-isomorphism at every scheme. -/
theorem quasiIso_sectionBarComparison (hJ : ∀ q, Injective (J.X q)) (Y : Scheme.{0}ᵒᵖ) :
    QuasiIso ((sectionBarComparison J).app Y) :=
  totalAugmentation_quasiIso (sectionBarCone J Y.unop) (quasiIso_sectionBarRow J hJ Y.unop)

end Injectives

end Masullo.ADII.Descent.SmallCharts
