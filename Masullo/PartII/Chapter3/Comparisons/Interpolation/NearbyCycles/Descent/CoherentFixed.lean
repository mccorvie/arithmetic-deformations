module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceFixed
public import Mathlib.Algebra.Homology.Functor

/-! Complete II.3.8.4.1. Integral fixed points as an actual complex
of functors. The quasi-isomorphism criterion is objectwise. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
open CategoryTheory HomologicalComplex PrimeComparison ArtinSchreier FiniteFixed
universe u

section
variable {J : Type*} [Category* J] {B : Type*} [Category* B] [Abelian B]

/-- Organize a functor to cochain complexes as a cochain complex in
the functor category, including the action on morphisms. -/
@[expose] public def transpose :
    (J ⥤ CochainComplex B ℤ) ⥤ CochainComplex (J ⥤ B) ℤ where
  obj K :=
    { X := fun n ↦ K ⋙ HomologicalComplex.eval B (.up ℤ) n
      d := fun i j ↦ Functor.whiskerLeft K (dNatTrans B (.up ℤ) i j)
      shape := fun i j h ↦ NatTrans.ext (funext fun X ↦ (K.obj X).shape i j h)
      d_comp_d' := fun i j k _ _ ↦ NatTrans.ext (funext fun X ↦ (K.obj X).d_comp_d i j k) }
  map f :=
    { f := fun n ↦ Functor.whiskerRight f (HomologicalComplex.eval B (.up ℤ) n)
      comm' := fun i j _ ↦ NatTrans.ext (funext fun X ↦ (f.app X).comm i j) }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Pointwise comparison suffices to invert a map of complexes of functors. -/
public theorem quasiIso_transpose {K L : J ⥤ CochainComplex B ℤ} (f : K ⟶ L)
    (h : ∀ X, QuasiIso (f.app X)) : QuasiIso (transpose.map f) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mpr h

end

variable {J : Type*} [Category* J] {P S : J ⥤ CosimplicialObject CommRingCat.{u}}
    (F : P ⟶ P) (G : S ⟶ S)

/-- The strict integral fixed fibre before passing to derived categories. -/
@[expose] public def fixed : J ⥤ CochainComplex AddCommGrpCat.{u} ℤ :=
  fibres (P ⋙ cochains) (Functor.whiskerRight F cochains)

/-- The square on alternating integral cochains commutes at each test. -/
public theorem square (f : P ⟶ S) (hf : F ≫ f = f ≫ G) (X : J) :
    cochains.map (F.app X) ≫ cochains.map (f.app X) =
      cochains.map (f.app X) ≫ cochains.map (G.app X) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg cochains.map (NatTrans.congr_app hf X)

/-- A strictly equivariant morphism induces a map of diagrams of complexes. -/
@[expose] public def compare (f : P ⟶ S) (hf : F ≫ f = f ≫ G) :
    fixed F ⟶ fixed G where
  app X := fibreMap _ _ _ (square F G f hf X)
  naturality X Y a := by
    refine fibre_square ((Functor.whiskerRight F cochains).naturality a).symm
      (square F G f hf Y) (square F G f hf X)
      ((Functor.whiskerRight G cochains).naturality a).symm ?_
    exact (cochains.map_comp (P.map a) (f.app Y)).symm.trans
      ((congrArg cochains.map (f.naturality a)).trans (cochains.map_comp _ _))

/-- A quasi-isomorphism on the underlying complexes at each test induces
a quasi-isomorphism of the complexes of fixed fibres in the functor category. -/
public theorem quasiIso_compare (f : P ⟶ S) (hf : F ≫ f = f ≫ G)
    (h : ∀ X, QuasiIso (cochains.map (f.app X))) :
    QuasiIso (transpose.map (compare F G f hf)) := by
  apply quasiIso_transpose
  intro X
  exact BaseOpen.quasiIso_cocone _ _ _ (sub_comm _ _ _ (square F G f hf X)) (h X)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
