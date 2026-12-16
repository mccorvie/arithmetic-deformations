module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Restriction
public import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Abelian.RightDerived

/-! Complete II.3.8.4.1. Simultaneous computation of small étale
cohomology on all schemes by a single complex of big-site sheaves. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big
open AlgebraicGeometry CategoryTheory Limits Opposite PrimeComparison.EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard enough
universe u

variable (I : CochainComplex (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) ℕ)

/-- Evaluate term by term on the big site. The restriction maps are
strictly functorial already at the level of cochain complexes. -/
public def evaluate : Scheme.{u}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ where
  obj X := ((sheafToPresheaf Scheme.etaleTopology AddCommGrpCat.{u+1} ⋙
    (evaluation _ _).obj X).mapHomologicalComplex _).obj I
  map f := (NatTrans.mapHomologicalComplex
    (Functor.whiskerLeft (sheafToPresheaf Scheme.etaleTopology AddCommGrpCat.{u+1})
      ((evaluation _ _).map f)) _).app I
  map_id X := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    rw [Functor.map_comp, Functor.whiskerLeft_comp, NatTrans.mapHomologicalComplex_comp]
    rfl

variable (m : ℕ)

private def resolution :
    InjectiveResolution ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) :=
  InjectiveResolution.of _

/-- A single functor on schemes for the finite étale coefficient models. -/
public def sectionsFunctor : Scheme.{u}ᵒᵖ ⥤ DerivedCategory AddCommGrpCat.{u+1} :=
  evaluate (resolution.{u} m).cocomplex ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙
    DerivedCategory.Q

/-- Evaluation gives precisely the small étale derived object used by
the affine comparison. -/
public def sectionsFunctorIso (X : Scheme.{u}) :
    (sectionsFunctor m).obj (op X) ≅ value X m :=
  valueIso X m (resolution m)

/-- Evaluation of any one big-site resolution computes the small-site
value. This form keeps the evaluation functor bundled in the source. -/
public def evaluatedValueIso (X : Scheme.{u})
    (J : InjectiveResolution ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod m))))) :
    DerivedCategory.Q.obj (((evaluate J.cocomplex).obj (op X)).extend
      ComplexShape.embeddingUpNat) ≅ value X m :=
  valueIso X m J

section
open HomologicalComplex

private theorem zero_natural {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {A : C} (P : InjectiveResolution A) {F G : C ⥤ D} [F.Additive] [G.Additive] (t : F ⟶ G) :
    t.app A ≫ P.toRightDerivedZero' G ≫
        ((G.mapHomologicalComplex _).obj P.cocomplex).homologyπ 0 =
      (P.toRightDerivedZero' F ≫ ((F.mapHomologicalComplex _).obj P.cocomplex).homologyπ 0) ≫
        homologyMap ((t.mapHomologicalComplex _).app P.cocomplex) 0 := by
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono (iCycles _ _)).mp
  rw [Category.assoc, Category.assoc, cyclesMap_i, P.toRightDerivedZero'_comp_iCycles,
    P.toRightDerivedZero'_comp_iCycles_assoc]
  exact (t.naturality (P.ι.f 0)).symm

/-- The degree-zero calculation commutes with restriction along all
scheme morphisms. The isomorphism comes from the resolution map. -/
public def valueZeroIso {A : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}}
    (P : InjectiveResolution A) :
    A.obj ≅ evaluate P.cocomplex ⋙
      HomologicalComplex.homologyFunctor AddCommGrpCat.{u+1} (.up ℕ) 0 :=
  NatIso.ofComponents (fun X ↦ asIso (P.toRightDerivedZero'
    (sheafToPresheaf Scheme.etaleTopology AddCommGrpCat ⋙ (evaluation _ _).obj X)) ≪≫
    CochainComplex.isoHomologyπ₀ _) (fun {_ _} f ↦
      zero_natural P (Functor.whiskerLeft (sheafToPresheaf Scheme.etaleTopology AddCommGrpCat)
        ((evaluation _ _).map f)))

end

/-- The term in degree i is evaluation of the i-th sheaf itself. -/
public theorem evaluate_X (X : Scheme.{u}) (i : ℕ) :
    ((evaluate I).obj (op X)).X i = (I.X i).obj.obj (op X) := by
  exact Eq.refl _

/-- Evaluation in a fixed degree recovers the presheaf, including all
restriction maps. This allows restriction to an open to be tested on
the injective sheaf before passing to the torsion subgroup. -/
public theorem evaluate_eval (i : ℕ) :
    evaluate I ⋙ HomologicalComplex.eval _ (.up ℕ) i = (I.X i).obj := by
  rfl

/-- Termwise evaluation agrees as a functor with the pointwise complex
of presheaves. This also identifies the differentials and restriction maps. -/
public theorem evaluate_asFunctor :
    evaluate I = (((sheafToPresheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).mapHomologicalComplex
      (.up ℕ)).obj I).asFunctor := by
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big
