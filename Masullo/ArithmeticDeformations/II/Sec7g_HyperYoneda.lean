module

public import Masullo.ArithmeticDeformations.II.Sec7g_EtaleNerve
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import StacksFrontier.CategoryTheory.Sites.Hypercovering.HomComplexAugmentation

/-!
# Yoneda comparison for the represented étale nerve

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 926–955, especially 947 and 951).
The free abelian sheaf on a represented level corepresents evaluation there. This
identifies the Hom complex with alternating cochains of sections, including its
augmentation and pullback along refinements. The comparison uses the whole scheme
at each level. It does not require a decomposition into affine components.

The site has objects in `Type 1` and morphisms in `Type`. Sections are small,
whereas sheaf morphisms live in `Type 1`, so we lift after forming the cochains.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open scoped Simplicial

section Yoneda

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{0}]

/-- The adjoint of a map out of the free sheaf evaluates that map on the unit.
At the identity of `T` this evaluation preserves addition definitionally. -/
private def yonedaAddEquiv (T : C) (F : Sheaf J AddCommGrpCat.{0}) :
    ((Presheaf.freeAbelianSheaf J).obj (yoneda.obj T) ⟶ F) ≃+ F.obj.obj (op T) where
  toEquiv := ((Presheaf.freeAbelianSheafAdj J).homEquiv (yoneda.obj T) F).trans yonedaEquiv
  map_add' _ _ := rfl

/-- Additive Yoneda for the free abelian sheaf on a representable, natural in
the coefficient sheaf. -/
def freeAbelianYonedaIso (T : C) :
    preadditiveCoyoneda.obj (op ((Presheaf.freeAbelianSheaf J).obj (yoneda.obj T))) ≅
      sheafToPresheaf J AddCommGrpCat.{0} ⋙
        (evaluation Cᵒᵖ AddCommGrpCat.{0}).obj (op T) ⋙ AddCommGrpCat.uliftFunctor.{1, 0} :=
  NatIso.ofComponents
    (fun F => ((yonedaAddEquiv J T F).trans AddEquiv.ulift.symm).toAddCommGrpIso)
    (fun {_ _} _ => by
      apply ConcreteCategory.hom_ext
      intro f
      rfl)

/-- The forward map takes the adjoint and evaluates it at the identity. -/
theorem freeAbelianYonedaIso_hom_app_apply (T : C) (F : Sheaf J AddCommGrpCat.{0})
    (a : (Presheaf.freeAbelianSheaf J).obj (yoneda.obj T) ⟶ F) :
    (freeAbelianYonedaIso J T).hom.app F a =
      ULift.up (yonedaEquiv (((Presheaf.freeAbelianSheafAdj J).homEquiv (yoneda.obj T) F) a)) := by
  rfl

/-- Precomposition with the free sheaf map attached to `g` is restriction along `g`. -/
theorem freeAbelianYonedaIso_naturality {T T' : C} (g : T' ⟶ T)
    (F : Sheaf J AddCommGrpCat.{0}) :
    (preadditiveYoneda.obj F).map ((Presheaf.freeAbelianSheaf J).map (yoneda.map g)).op ≫
        (freeAbelianYonedaIso J T').hom.app F =
      (freeAbelianYonedaIso J T).hom.app F ≫
        AddCommGrpCat.uliftFunctor.{1, 0}.map (F.obj.map g.op) := by
  apply ConcreteCategory.hom_ext
  intro f
  apply congrArg ULift.up
  exact (congrArg yonedaEquiv
    ((Presheaf.freeAbelianSheafAdj J).homEquiv_naturality_left (yoneda.map g) f)).trans
    (yonedaEquiv_naturality _ g).symm

/-- Precomposition with the alternating face sum gives the alternating coface sum.
The passage to the opposite category preserves the integer coefficients. -/
private theorem yonedaIso_d (D : SimplicialObject C) (F : Sheaf J AddCommGrpCat.{0}) (n : ℕ) :
    (freeAbelianYonedaIso J (D _⦋n⦌)).hom.app F ≫
        AddCommGrpCat.uliftFunctor.{1, 0}.map
          (((alternatingCofaceMapComplex _).obj (D.rightOp ⋙ F.obj)).d n (n + 1)) =
      (preadditiveYoneda.obj F).map
        (((SimplicialObject.freeAbelianSheafComplexFunctor J).obj (D ⋙ yoneda)).d
          (n + 1) n).op ≫ (freeAbelianYonedaIso J (D _⦋n + 1⦌)).hom.app F := by
  have hd : ((alternatingCofaceMapComplex _).obj (D.rightOp ⋙ F.obj)).d n (n + 1) =
      AlternatingCofaceMapComplex.objD (D.rightOp ⋙ F.obj) n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (D.rightOp ⋙ F.obj)) n
  rw [hd]
  simp only [SimplicialObject.freeAbelianSheafComplexFunctor, Functor.comp_obj,
    alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
    AlternatingCofaceMapComplex.objD, op_sum, op_zsmul, Functor.map_sum, Functor.map_zsmul]
  erw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  exact congrArg (fun f => (-1 : ℤ) ^ i.val • f)
    (freeAbelianYonedaIso_naturality J (D.δ i) F).symm

/-- Factor the augmentation through the presheaf represented by the base. -/
private theorem yonedaIso_terminal {T T' : C} (g : T' ⟶ T)
    (e : yoneda.obj T ≅ ⊤_ (Cᵒᵖ ⥤ Type)) (a : yoneda.obj T' ⟶ ⊤_ (Cᵒᵖ ⥤ Type))
    (F : Sheaf J AddCommGrpCat.{0}) :
    (preadditiveYoneda.obj F).map ((Presheaf.freeAbelianSheaf J).map a).op ≫
        (freeAbelianYonedaIso J T').hom.app F =
      ((preadditiveYoneda.obj F).map ((Presheaf.freeAbelianSheaf J).map e.hom).op ≫
        (freeAbelianYonedaIso J T).hom.app F) ≫
          AddCommGrpCat.uliftFunctor.{1, 0}.map (F.obj.map g.op) := by
  rw [terminal.hom_ext a (yoneda.map g ≫ e.hom), Functor.map_comp, op_comp, Functor.map_comp]
  let h := (preadditiveYoneda.obj F).map ((Presheaf.freeAbelianSheaf J).map e.hom).op
  exact (Category.assoc h _ _).trans
    ((congrArg (h ≫ ·) (freeAbelianYonedaIso_naturality J g F)).trans
      (Category.assoc h _ _).symm)

end Yoneda

variable {X : Scheme.{0}} (U : AffineHypercover X)

/-- Paper: Theorem 7.3.1, p. 16. Alternating cochains obtained by evaluating an
abelian étale sheaf on the realized levels of the hypercover. -/
@[expose] def levelCochains :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{0} ⥤ CochainComplex AddCommGrpCat.{1} ℕ :=
  sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0} ⋙
    (Functor.whiskeringLeft _ _ _).obj (levels U).rightOp ⋙
    alternatingCofaceMapComplex _ ⋙
    AddCommGrpCat.uliftFunctor.{1, 0}.mapHomologicalComplex (ComplexShape.up ℕ)

/-- The lift acts on the alternating coface complex of the small groups of sections. -/
theorem levelCochains_obj (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) :
    (levelCochains U).obj F =
      (AddCommGrpCat.uliftFunctor.{1, 0}.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((alternatingCofaceMapComplex _).obj ((levels U).rightOp ⋙ F.obj)) := rfl

/-- A coefficient morphism acts by its components on the levels. -/
theorem levelCochains_map_f {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}}
    (a : F ⟶ G) (n : ℕ) :
    ((levelCochains U).map a).f n =
      AddCommGrpCat.uliftFunctor.{1, 0}.map (a.hom.app (op ((levels U) _⦋n⦌))) := rfl

/-- Paper: Theorem 7.3.1, p. 16. The Hom complex of the free abelian sheaves
of the represented nerve is naturally isomorphic to the complex of sections. -/
def freeAbelianSheafHomCxIso :
    freeAbelianSheafHomCx X.smallEtaleTopology (augmented U) ≅ levelCochains U :=
  NatIso.ofComponents
    (fun F => HomologicalComplex.Hom.isoOfComponents
      (fun n => (freeAbelianYonedaIso X.smallEtaleTopology ((levels U) _⦋n⦌)).app F)
      (fun i j hij => by
        obtain rfl : i + 1 = j := hij
        exact yonedaIso_d X.smallEtaleTopology (levels U) F i))
    (fun {F G} f => HomologicalComplex.hom_ext _ _ fun n =>
      (freeAbelianYonedaIso X.smallEtaleTopology ((levels U) _⦋n⦌)).hom.naturality f)

/-- The functor of level cochains is additive in the coefficients. -/
instance levelCochains_additive : (levelCochains U).Additive :=
  Functor.additive_of_iso (freeAbelianSheafHomCxIso U)

/-- In each degree the comparison is the additive Yoneda map. -/
theorem freeAbelianSheafHomCxIso_hom_app_f
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) (n : ℕ) :
    ((freeAbelianSheafHomCxIso U).hom.app F).f n =
      (freeAbelianYonedaIso X.smallEtaleTopology ((levels U) _⦋n⦌)).hom.app F := by
  rfl

/-- The inverse comparison is the inverse Yoneda map in each degree. -/
theorem freeAbelianSheafHomCxIso_inv_app_f
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) (n : ℕ) :
    ((freeAbelianSheafHomCxIso U).inv.app F).f n =
      (freeAbelianYonedaIso X.smallEtaleTopology ((levels U) _⦋n⦌)).inv.app F := by
  rfl

section Augmentation

private def etaleIdIsTerminal (X : Scheme.{0}) : IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
  IsTerminal.ofUniqueHom
    (fun T => MorphismProperty.Over.homMk T.hom (Category.comp_id _))
    (fun _ f => MorphismProperty.Over.Hom.ext
      ((Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f)))

private def terminalYonedaIso (X : Scheme.{0}) :
    yoneda.obj (Scheme.Etale.mk (𝟙 X)) ≅ ⊤_ (X.Etaleᵒᵖ ⥤ Type) :=
  (IsTerminal.isTerminalObj yoneda _ (etaleIdIsTerminal X)).uniqueUpToIso
    terminalIsTerminal

/-- Paper: Theorem 7.3.1, p. 16. Sections over the augmentation presheaf are
sections over the identity étale object of `X`, naturally in the sheaf. -/
def freeAbelianSheafSectionsIso :
    freeAbelianSheafSections X.smallEtaleTopology (augmented U) ≅
      sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0} ⋙
        (evaluation X.Etaleᵒᵖ AddCommGrpCat.{0}).obj (op (Scheme.Etale.mk (𝟙 X))) ⋙
          AddCommGrpCat.uliftFunctor.{1, 0} :=
  preadditiveCoyoneda.mapIso
      ((Presheaf.freeAbelianSheaf X.smallEtaleTopology).mapIso (terminalYonedaIso X)).op ≪≫
    freeAbelianYonedaIso X.smallEtaleTopology (Scheme.Etale.mk (𝟙 X))

/-- The map to the terminal étale object given by the original augmentation in degree zero. -/
@[expose] def levelZeroToBase : (levels U) _⦋0⦌ ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk (U.augmentation.app (op ⦋0⦌)) (Category.comp_id _)

variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0})

/-- The map on sections first restricts along the unique map from the
representable of the identity étale object to the terminal presheaf. -/
theorem freeAbelianSheafSectionsIso_hom_app :
    (freeAbelianSheafSectionsIso U).hom.app F =
      (preadditiveYoneda.obj F).map ((Presheaf.freeAbelianSheaf X.smallEtaleTopology).map
        (terminal.from (yoneda.obj (Scheme.Etale.mk (𝟙 X))))).op ≫
          (freeAbelianYonedaIso X.smallEtaleTopology (Scheme.Etale.mk (𝟙 X))).hom.app F := by
  rw [terminal.hom_ext (terminal.from _) (terminalYonedaIso X).hom]
  rfl

/-- Under Yoneda the map into zeroth cochains is restriction along the augmentation. -/
theorem freeAbelianSheafEpsZero_restriction :
    freeAbelianSheafEpsZero X.smallEtaleTopology (augmented U) F ≫
        ((freeAbelianSheafHomCxIso U).hom.app F).f 0 =
      (freeAbelianSheafSectionsIso U).hom.app F ≫
        AddCommGrpCat.uliftFunctor.{1, 0}.map (F.obj.map (levelZeroToBase U).op) :=
  yonedaIso_terminal X.smallEtaleTopology (levelZeroToBase U) (terminalYonedaIso X)
    ((augmentation U).app (op ⦋0⦌)) F

/-- Paper: Theorem 7.3.1, p. 16. In degree zero the Stacks augmentation of
cochain complexes is restriction from the base to the zeroth level, after
identifying degree zero of the single complex with its coefficient group. -/
theorem freeAbelianSheafEpsNat_restriction :
    (freeAbelianSheafEpsNat X.smallEtaleTopology (augmented U) F).f 0 ≫
        ((freeAbelianSheafHomCxIso U).hom.app F).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
        ((freeAbelianSheafSections X.smallEtaleTopology (augmented U)).obj F)).hom ≫
        (freeAbelianSheafSectionsIso U).hom.app F ≫
          AddCommGrpCat.uliftFunctor.{1, 0}.map (F.obj.map (levelZeroToBase U).op) := by
  rw [freeAbelianSheafEpsNat, HomologicalComplex.mkHomFromSingle_f, Category.assoc,
    freeAbelianSheafEpsZero_restriction]
  rfl

end Augmentation

section Refinement

variable {U V : AffineHypercover X}

/-- A refinement gives a map of augmented nerves over the identity of the
terminal presheaf. -/
@[expose] def augmentedMap (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    augmented U ⟶ augmented V where
  left := map f hf
  right := 𝟙 _
  w := by
    refine NatTrans.ext (funext fun n => ?_)
    exact terminal.hom_ext _ _

/-- A map of realized simplicial objects induces pullback on level cochains. -/
@[expose] def levelCochainsPrecomp (g : levels U ⟶ levels V) :
    levelCochains V ⟶ levelCochains U :=
  Functor.whiskerLeft (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0})
    (Functor.whiskerRight ((Functor.whiskeringLeft _ _ _).map (NatTrans.rightOp g))
      (alternatingCofaceMapComplex _ ⋙
        AddCommGrpCat.uliftFunctor.{1, 0}.mapHomologicalComplex (ComplexShape.up ℕ)))

/-- Pullback in degree `n` is restriction along the map of `n`th levels. -/
theorem levelCochainsPrecomp_app_f (g : levels U ⟶ levels V)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) (n : ℕ) :
    ((levelCochainsPrecomp g).app F).f n =
      AddCommGrpCat.uliftFunctor.{1, 0}.map (F.obj.map (g.app (op ⦋n⦌)).op) := rfl

/-- Paper: Theorem 7.3.1, p. 16. For any refinement, precomposition on the
free abelian sheaf model corresponds to pullback on cochains of sections. -/
theorem freeAbelianSheafHomCxIso_refinement (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    freeAbelianSheafHomCxPrecomp X.smallEtaleTopology (augmentedMap f hf) ≫
        (freeAbelianSheafHomCxIso U).hom =
      (freeAbelianSheafHomCxIso V).hom ≫ levelCochainsPrecomp (levelsMap f hf) := by
  refine NatTrans.ext (funext fun F => HomologicalComplex.hom_ext _ _ fun n => ?_)
  exact freeAbelianYonedaIso_naturality X.smallEtaleTopology
    ((levelsMap f hf).app (op ⦋n⦌)) F

/-- On the base, a refinement induces the identity under the sections comparison. -/
theorem freeAbelianSheafSectionsIso_refinement (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    freeAbelianSheafSectionsPrecomp X.smallEtaleTopology (augmentedMap f hf) ≫
        (freeAbelianSheafSectionsIso U).hom = (freeAbelianSheafSectionsIso V).hom := by
  let H := (Presheaf.freeAbelianSheaf.{0} X.smallEtaleTopology).op ⋙ preadditiveCoyoneda
  exact (congrArg (· ≫ (freeAbelianSheafSectionsIso U).hom)
    (H.map_id (op (augmented U).right))).trans (Category.id_comp _)

end Refinement

end Masullo.ADII.Descent.EtaleNerve
