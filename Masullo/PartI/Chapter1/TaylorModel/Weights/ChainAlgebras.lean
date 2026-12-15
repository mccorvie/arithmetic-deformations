module

public import Masullo.PartI.Chapter3.EtaleFrames.Comparison
public import Mathlib.CategoryTheory.Localization.Predicate
import Masullo.PartI.Chapter1.TaylorModel.Weights.Imports

/-! Taylor model for §I.1.6.4. Integral commutative algebra objects are presented by
commutative ℐ-diagrams of unbounded complexes (Richter–Sagave, *A strictly
commutative model for the cochain algebra of a space*). The indexing maps are
injections of finite sets. Multiplication takes two independent indexing sets
to their disjoint union. On positive fibrant objects, weak equivalences are
detected by evaluation at a singleton. -/

public section
noncomputable section
namespace Masullo.ADII.Higher

open CategoryTheory
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "oneI" => FintypeCat.of (Fin 1)

/-- Paper: Theorem I.1.6.4.3, p. 46. The complexes indexed by finite sets form a
diagram on injections. Every injection out of a nonempty set induces a
quasi-isomorphism in a positive fibrant diagram. -/
structure InjectionDiagram (R : CommRingCat.{0}) where
  level : FintypeCat.{0} → CochainComplex (ModuleCat.{0} R) ℤ
  rename {I J : FintypeCat.{0}} (u : I ↪ J) : level I ⟶ level J
  rename_id (I : FintypeCat.{0}) : rename (I := I) (J := I) (Function.Embedding.refl I) = 𝟙 _
  rename_comp {I J K : FintypeCat.{0}} (u : I ↪ J) (v : J ↪ K) :
    rename (I := I) (J := K) (u.trans v) = rename (I := I) (J := J) u ≫ rename (I := J) (J := K) v
  positive {I J : FintypeCat.{0}} (u : I ↪ J) (hI : Nonempty I) : QuasiIso (rename (I := I) (J := J) u)

/-- Paper: Theorem I.1.6.4.3, p. 46. The operations on a diagram are an element
in degree zero at the empty index and an external bilinear product from the
levels at I and J to the level at their disjoint union. -/
structure ExternalProduct (R : CommRingCat.{0}) extends InjectionDiagram R where
  unit : (level emptyI).X 0
  mul (I J : FintypeCat.{0}) (p q : ℤ) :
    (level I).X p →ₗ[R] (level J).X q →ₗ[R] (level sumI(I,J)).X (p+q)

/-- Paper: Theorem I.1.6.4.3, p. 46. The external product is natural on pairs
of injections, has a closed unit, and satisfies associativity, graded
commutativity and the Leibniz rule. -/
structure ExternalProduct.Laws {R : CommRingCat.{0}} (D : ExternalProduct R) : Prop where
  unit_closed : (D.level emptyI).d 0 1 D.unit = 0
  natural {I J K L : FintypeCat.{0}} (u : I ↪ K) (v : J ↪ L) (p q : ℤ)
      (x : (D.level I).X p) (y : (D.level J).X q) :
    (D.rename (I := sumI(I,J)) (J := sumI(K,L)) (u.sumMap v)).f _ (D.mul I J p q x y) =
      D.mul K L p q ((D.rename u).f p x) ((D.rename v).f q y)
  left_unit (I : FintypeCat.{0}) (p : ℤ) (x : (D.level I).X p) :
    HEq ((D.rename (I := sumI(emptyI,I)) (J := I) (Equiv.emptySum (Fin 0) I).toEmbedding).f _
      (D.mul _ _ 0 p D.unit x)) x
  right_unit (I : FintypeCat.{0}) (p : ℤ) (x : (D.level I).X p) :
    HEq ((D.rename (I := sumI(I,emptyI)) (J := I) (Equiv.sumEmpty I (Fin 0)).toEmbedding).f _
      (D.mul _ _ p 0 x D.unit)) x
  assoc (I J K : FintypeCat.{0}) (p q r : ℤ) (x : (D.level I).X p)
      (y : (D.level J).X q) (z : (D.level K).X r) :
    HEq ((D.rename (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
      (Equiv.sumAssoc I J K).toEmbedding).f _ (D.mul _ K _ r (D.mul I J p q x y) z))
      (D.mul I _ p _ x (D.mul J K q r y z))
  comm (I J : FintypeCat.{0}) (p q : ℤ) (x : (D.level I).X p) (y : (D.level J).X q) :
    HEq ((D.rename (I := sumI(I,J)) (J := sumI(J,I)) (Equiv.sumComm I J).toEmbedding).f _
      (D.mul I J p q x y)) ((if Even (p*q) then (1:ℤ) else -1) • D.mul J I q p y x)
  leibniz (I J : FintypeCat.{0}) (p q : ℤ) (x : (D.level I).X p) (y : (D.level J).X q) :
    (D.level sumI(I,J)).d (p+q) (p+q+1) (D.mul I J p q x y) =
      ((D.level sumI(I,J)).XIsoOfEq (show p+1+q = p+q+1 by omega)).hom
        (D.mul I J (p+1) q ((D.level I).d p (p+1) x) y) +
      (if Even p then (1:ℤ) else -1) •
        ((D.level sumI(I,J)).XIsoOfEq (show p+(q+1) = p+q+1 by omega)).hom
          (D.mul I J p (q+1) x ((D.level J).d q (q+1) y))

/-- Paper: Theorem I.1.6.4.3, p. 46. A positive fibrant commutative ℐ-chain
algebra over the coefficient ring R. -/
structure ChainAlgebra (R : CommRingCat.{0}) extends ExternalProduct R where
  laws : toExternalProduct.Laws

namespace ChainAlgebra

variable {R : CommRingCat.{0}}

/-- Paper: Theorem I.1.6.4.3, p. 46. Morphisms commute with every injection,
the unit and each external multiplication as maps of complexes. -/
@[ext] structure Hom (A B : ChainAlgebra R) where
  app (I : FintypeCat.{0}) : A.level I ⟶ B.level I
  natural {I J : FintypeCat.{0}} (u : I ↪ J) : A.rename u ≫ app J = app I ≫ B.rename u
  unit : (app emptyI).f 0 A.unit = B.unit
  mul (I J : FintypeCat.{0}) (p q : ℤ) (x : (A.level I).X p) (y : (A.level J).X q) :
    (app sumI(I,J)).f _ (A.mul I J p q x y) = B.mul I J p q ((app I).f p x) ((app J).f q y)

instance instCategoryChainAlgebraSec7d : Category (ChainAlgebra R) where
  Hom := Hom
  id A := { app := fun _ => 𝟙 _, natural := fun _ => by simp, unit := rfl, mul := fun _ _ _ _ _ _ => rfl }
  comp f g := {
    app := fun I => f.app I ≫ g.app I
    natural := fun u => by rw [← Category.assoc, f.natural, Category.assoc, g.natural, Category.assoc]
    unit := (congrArg ((g.app emptyI).f 0) f.unit).trans g.unit
    mul := fun I J p q x y => (congrArg ((g.app sumI(I,J)).f _) (f.mul I J p q x y)).trans (g.mul _ _ _ _ _ _) }

/-- Paper: Theorem I.1.6.4.3, p. 46. Evaluation at the singleton gives the
underlying complex in the positive fibrant model. -/
@[expose] def evaluation (R : CommRingCat.{0}) : ChainAlgebra R ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj A := A.level oneI
  map f := f.app oneI

end ChainAlgebra

/-- Paper: Theorem I.1.6.4.3, p. 46. The positive fibrant ℐ-algebras at the
specific coefficient ring Ŝ of the manuscript. -/
def IAlgebra := ChainAlgebra (CommRingCat.of Sh)

instance instCategoryIAlgebraSec7d : Category IAlgebra :=
  inferInstanceAs (Category (ChainAlgebra (CommRingCat.of Sh)))

namespace IAlgebra

/-- Paper: Theorem I.1.6.4.3, p. 46. Exposes the level complexes, injections and
external products of a completed-base algebra through the presentation equivalence. -/
def presentation : IAlgebra ≌ ChainAlgebra (CommRingCat.of Sh) := CategoryTheory.Equivalence.refl

/-- Paper: Theorem I.1.6.4.3, p. 46. The underlying Ŝ-complex of an algebra is
its level at a singleton. -/
@[expose] def underlying : IAlgebra ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  presentation.functor ⋙ ChainAlgebra.evaluation (CommRingCat.of Sh)

/-- Paper: Theorem I.1.6.4.3, p. 46. On a presented algebra the forgetful functor
recovers the specified singleton level. -/
theorem underlying_presentation (A : IAlgebra) :
    underlying.obj A = (presentation.functor.obj A).level oneI := rfl

/-- Paper: Theorem I.1.6.4.3, p. 46. The weak equivalences inverted in the
integral model are the singleton quasi-isomorphisms. -/
@[expose] def weakEquivalences : MorphismProperty IAlgebra := fun _ _ f => QuasiIso (underlying.map f)

/-- Paper: Theorem I.1.6.4.3, p. 46. Diagram equivalences are tested at every
object, before localizing the category of diagrams. -/
@[expose] def diagramEquivalences {C : Type*} [Category* C] (W : MorphismProperty C) (J : Type*) [Category* J] :
    MorphismProperty (J ⥤ C) := fun _ _ f => ∀ j, W (f.app j)

/-- Paper: Theorem I.1.6.4.3, p. 46. Constant diagrams respect weak equivalences. -/
theorem const_inverts {C : Type*} [Category* C] (W : MorphismProperty C) (J : Type*) [Category* J] :
    W.IsInvertedBy (Functor.const J ⋙ (diagramEquivalences W J).Q) := by
  intro X Y f hf
  rw [Functor.comp_map]
  apply (diagramEquivalences W J).Q_inverts
  intro j
  simpa only [Functor.const_map_app] using hf

/-- Paper: Theorem I.1.6.4.3, p. 46. The constant-diagram functor on localized
diagram categories sends derived morphisms to coherent constant diagrams. -/
@[expose] def derivedConst {C : Type*} [Category* C] (W : MorphismProperty C) (J : Type*) [Category* J] :=
  Localization.Construction.lift (Functor.const J ⋙ (diagramEquivalences W J).Q) (const_inverts W J)

/-- Paper: Theorem I.1.6.4.3, p. 46. An algebra homotopy limit represents coherent
cones from constant algebras. The cone lives in the localization of the
strict diagram category at objectwise weak equivalences. -/
@[expose] def IsHomotopyLimit {C J : Type*} [Category* C] [Category* J] (W : MorphismProperty C)
    (D : J ⥤ C) (A : C) : Prop :=
  ∃ c : (derivedConst W J).obj (W.Q.obj A) ⟶ (diagramEquivalences W J).Q.obj D,
    ∀ T : C, Function.Bijective (fun f : W.Q.obj T ⟶ W.Q.obj A => (derivedConst W J).map f ≫ c)

/-- Paper: Theorem I.3.2.1.4, p. 84. A specified strict cone computes a
homotopy limit if its image in the localized diagram category represents
coherent cones from every test object. -/
@[expose] def IsHomotopyLimitCone {C J : Type*} [Category* C] [Category* J]
    (W : MorphismProperty C) {A : C} {D : J ⥤ C} (c : (Functor.const J).obj A ⟶ D) : Prop :=
  let fac : W.Q ⋙ derivedConst W J = Functor.const J ⋙ (diagramEquivalences W J).Q :=
    Localization.Construction.fac _ _
  ∀ B : C, Function.Bijective (fun f : W.Q.obj B ⟶ W.Q.obj A =>
    (derivedConst W J).map f ≫ eqToHom (Functor.congr_obj fac A) ≫ (diagramEquivalences W J).Q.map c)

end IAlgebra
end Masullo.ADII.Higher
