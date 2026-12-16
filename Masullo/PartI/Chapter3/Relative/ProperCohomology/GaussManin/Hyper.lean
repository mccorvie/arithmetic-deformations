module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre.Charts
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Functorial evaluation in the bounded below derived category. In particular,
the same functor will act on reduction, absolute forms and derivatives. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory HomologicalComplex CochainComplex
attribute [local instance] HasDerivedCategory.standard
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "extN" => ComplexShape.embeddingUpNat

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Extension by zero, retaining the lower bound. -/
@[expose] def bounded (C : Type*) [Category* C] [Abelian C] :
    CochainComplex C ℕ ⥤ CochainComplex.Plus C :=
  (CochainComplex.plus C).lift ((extN).extendFunctor C) (fun K => ⟨0, by
    change CochainComplex.IsStrictlyGE (K.extend extN) 0
    infer_instance⟩)

instance boundedAdditive : (bounded C).Additive where
  map_add := by
    intro X Y f g
    exact ObjectProperty.hom_ext _ (extendMap_add f g extN)

variable (G : C ⥤ D) [G.Additive] [EnoughInjectives C] (j : ℤ)

/-- Hypercohomology, functorial even on maps between different complexes. -/
@[expose] def hyper : CochainComplex C ℕ ⥤ D :=
  bounded C ⋙ DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D j

instance hyperAdditive : (hyper G j).Additive := by
  unfold hyper
  infer_instance

lemma bounded_iso {X Y : CochainComplex C ℕ} (f : X ⟶ Y) [QuasiIso f] :
    IsIso (DerivedCategory.Plus.Q.map ((bounded C).map f)) :=
  Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) _
    (show QuasiIso (extendMap f extN) by infer_instance)

instance hyper_iso {X Y : CochainComplex C ℕ} (f : X ⟶ Y) [QuasiIso f] :
    IsIso ((hyper G j).map f) := by
  have := bounded_iso f
  unfold hyper
  simp only [Functor.comp_map]
  infer_instance

theorem unit_iso (I : CochainComplex C ℕ) [∀ n, Injective (I.X n)] :
    IsIso (G.rightDerivedFunctorPlusUnit.app ((bounded C).obj I)) := by
  let L := HomologicalComplex.liftObjectProperty (isInjective C) (I.extend extN)
    (fun n => by infer_instance)
  have hL : CochainComplex.IsStrictlyGE L 0 := by
    rw [← isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    change CochainComplex.IsStrictlyGE (I.extend extN) 0
    infer_instance
  let K : CochainComplex.Plus (InjectiveObject C) := ⟨L, 0, hL⟩
  exact inferInstanceAs (IsIso (G.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)))


/-- The unit is an equivalence on a termwise injective resolution. -/
def comparison (I : CochainComplex C ℕ) [∀ n, Injective (I.X n)] :
    (((G.mapHomologicalComplex upN).obj I).extend extN).homology j ≅ (hyper G j).obj I :=
  letI := unit_iso G I
  let H := DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D j
  (homologyFunctor D upZ j).mapIso (mapHomologicalComplexExtendIso G I extN) ≪≫
    (DerivedCategory.homologyFunctorFactors D j).symm.app _ ≪≫
    H.mapIso (asIso (G.rightDerivedFunctorPlusUnit.app ((bounded C).obj I)))

theorem comparison_natural {I J : CochainComplex C ℕ} [∀ n, Injective (I.X n)]
    [∀ n, Injective (J.X n)] (g : I ⟶ J) :
    homologyMap (extendMap ((G.mapHomologicalComplex upN).map g) extN) j ≫
      (comparison G j J).hom = (comparison G j I).hom ≫ (hyper G j).map g := by
  let H := DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D j
  let e := DerivedCategory.homologyFunctorFactors D j
  let u := G.rightDerivedFunctorPlusUnit
  let l := G.mapHomologicalComplex upZ
  let h := homologyFunctor D upZ j
  let a := mapHomologicalComplexExtendIso G I extN
  let b := mapHomologicalComplexExtendIso G J extN
  have hw : extendMap ((G.mapHomologicalComplex upN).map g) extN ≫ b.hom =
      a.hom ≫ l.map (extendMap g extN) := by
    apply (cancel_epi a.inv).mp
    rw [Iso.inv_hom_id_assoc, ← Category.assoc,
      ← mapHomologicalComplexExtendIso_inv_naturality G I g extN, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hu := congrArg H.map (u.naturality ((bounded C).map g))
  rw [Functor.map_comp, Functor.map_comp] at hu
  change h.map (extendMap ((G.mapHomologicalComplex upN).map g) extN) ≫ h.map b.hom ≫
      e.inv.app (l.obj (J.extend extN)) ≫ H.map (u.app ((bounded C).obj J)) =
    (h.map a.hom ≫ e.inv.app (l.obj (I.extend extN)) ≫ H.map (u.app ((bounded C).obj I))) ≫
      H.map ((DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus).map ((bounded C).map g))
  rw [← Category.assoc, ← h.map_comp, hw, h.map_comp, Category.assoc, Category.assoc]
  have hn := e.inv.naturality (l.map (extendMap g extN))
  change h.map (l.map (extendMap g extN)) ≫ _ = _ at hn
  erw [← Category.assoc (h.map (l.map (extendMap g extN))), hn, Category.assoc, Category.assoc]
  exact congrArg (fun z => h.map a.hom ≫ e.inv.app (l.obj (I.extend extN)) ≫ z) hu

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
