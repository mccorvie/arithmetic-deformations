module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, pp. 26–27. Cone comparisons for hypercohomology.

We use the map from a cone to the third term of a short complex. Its being a
quasi-isomorphism can be checked objectwise before exact sheafification. The
short complex need not be exact in each degree. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.GlobalFibre

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open CategoryTheory.Pretriangulated
local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat
attribute [local instance] HasDerivedCategory.standard

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A square of quasi-isomorphisms induces a quasi-isomorphism of cones. -/
theorem quasiIso_coneMap {X Y X' Y' : CochainComplex C ℤ} (f : X ⟶ Y) (g : X' ⟶ Y')
    (u : X ⟶ X') (v : Y ⟶ Y') (h : f ≫ v = u ≫ g) [QuasiIso u] [QuasiIso v] :
    QuasiIso (mappingCone.map f g u v h) := by
  rw [← isIso_Q_map_iff_quasiIso]
  exact isIso₃_of_isIso₁₂ (Q.mapTriangle.map (mappingCone.triangleMap f g u v h))
    (mappingCone_triangle_distinguished f) (mappingCone_triangle_distinguished g)
    (inferInstanceAs (IsIso (Q.map u))) (inferInstanceAs (IsIso (Q.map v)))

/-- Invariance of the canonical cone comparison under a quasi-isomorphism
of short complexes in all three positions. -/
theorem desc_iff_of_quasiIso {S T : ShortComplex (CochainComplex C ℤ)} (a : S ⟶ T)
    (h₁ : QuasiIso a.τ₁) (h₂ : QuasiIso a.τ₂) (h₃ : QuasiIso a.τ₃) :
    QuasiIso (mappingCone.descShortComplex S) ↔ QuasiIso (mappingCone.descShortComplex T) := by
  have := quasiIso_coneMap S.f T.f a.τ₁ a.τ₂ a.comm₁₂.symm
  rw [← quasiIso_iff_comp_right _ a.τ₃, ← mappingCone.descShortComplex_naturality a,
    quasiIso_iff_comp_left]

/-- A test for the cone comparison after applying an additive functor.
The complexes are first extended from nonnegative to integer degrees. -/
theorem desc_map_extend_iff (S : ShortComplex (CochainComplex C ℕ)) (F : C ⥤ D) [F.Additive] :
    QuasiIso (mappingCone.descShortComplex
      ((S.map (F.mapHomologicalComplex upN)).map ((extN).extendFunctor D))) ↔
    QuasiIso ((F.mapHomologicalComplex upZ).map
      (mappingCone.descShortComplex (S.map ((extN).extendFunctor C)))) := by
  let T := S.map ((extN).extendFunctor C)
  let a : T.map (F.mapHomologicalComplex upZ) ⟶
      (S.map (F.mapHomologicalComplex upN)).map ((extN).extendFunctor D) :=
    { τ₁ := (mapHomologicalComplexExtendIso F S.X₁ extN).inv
      τ₂ := (mapHomologicalComplexExtendIso F S.X₂ extN).inv
      τ₃ := (mapHomologicalComplexExtendIso F S.X₃ extN).inv
      comm₁₂ := (mapHomologicalComplexExtendIso_inv_naturality F _ S.f extN).symm
      comm₂₃ := (mapHomologicalComplexExtendIso_inv_naturality F _ S.g extN).symm }
  have ha := desc_iff_of_quasiIso a
    (by dsimp only [a]; infer_instance) (by dsimp only [a]; infer_instance)
    (by dsimp only [a]; infer_instance)
  rw [← ha, ← mappingCone.mapHomologicalComplexIso_hom_descShortComplex,
    quasiIso_iff_comp_left]

/-- Detecting the canonical cone comparison objectwise on a diagram. -/
theorem desc_of_evaluation {T : Type*} [Category* T]
    (S : ShortComplex (CochainComplex (T ⥤ C) ℕ))
    (h : ∀ t, QuasiIso (mappingCone.descShortComplex
      ((S.map (((evaluation T C).obj t).mapHomologicalComplex upN)).map
        ((extN).extendFunctor C)))) :
    QuasiIso (mappingCone.descShortComplex (S.map ((extN).extendFunctor (T ⥤ C)))) :=
  (quasiIso_iff_evaluation _).mpr fun t => (desc_map_extend_iff S _).mp (h t)

section Injectives

private def homotopyIso {X Y : CochainComplex C ℤ} [X.IsKInjective] [Y.IsKInjective]
    (e : Q.obj X ≅ Q.obj Y) :
    (HomotopyCategory.quotient C upZ).obj X ≅ (HomotopyCategory.quotient C upZ).obj Y := by
  let a := quotientCompQhIso C
  let i := a.app X ≪≫ e ≪≫ (a.app Y).symm
  let f := Equiv.ofBijective _ (IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C upZ).obj X) Y)
  let g := Equiv.ofBijective _ (IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C upZ).obj Y) X)
  have hf : Qh.map (f.symm i.hom) = i.hom := f.apply_symm_apply i.hom
  have hg : Qh.map (g.symm i.inv) = i.inv := g.apply_symm_apply i.inv
  refine ⟨f.symm i.hom, g.symm i.inv, ?_, ?_⟩
  · apply (IsKInjective.Qh_map_bijective _ X).injective
    rw [Functor.map_comp, hf, hg, i.hom_inv_id, Qh.map_id]
    rfl
  · apply (IsKInjective.Qh_map_bijective _ Y).injective
    rw [Functor.map_comp, hf, hg, i.inv_hom_id, Qh.map_id]
    rfl

private def evalIso (G : C ⥤ D) [G.Additive]
    {X Y : CochainComplex C ℤ} [X.IsKInjective] [Y.IsKInjective]
    (e : Q.obj X ≅ Q.obj Y) :
    Q.obj ((G.mapHomologicalComplex upZ).obj X) ≅ Q.obj ((G.mapHomologicalComplex upZ).obj Y) :=
  (quotientCompQhIso D).symm.app _ ≪≫
    Qh.mapIso ((G.mapHomotopyCategory upZ).mapIso (homotopyIso e)) ≪≫
    (quotientCompQhIso D).app _

private theorem coneKInjective {I L : CochainComplex C ℤ}
    [I.IsKInjective] [L.IsKInjective] (f : I ⟶ L) :
    (mappingCone f).IsKInjective :=
  (isKInjective_two_out_of_three_of_distTriang (K := I) (L := L) (M := mappingCone f)
    _ _ _ (HomotopyCategory.mappingCone_triangleh_distinguished f)).2.2 inferInstance inferInstance

/-- An additive functor applied to injective resolutions computes the image
of a cone. The isomorphism in the source derived category may come from
an arbitrary zigzag. -/
theorem eval_injective_cone (G : C ⥤ D) [G.Additive] {I L J : CochainComplex C ℕ}
    [∀ n, Injective (I.X n)] [∀ n, Injective (L.X n)] [∀ n, Injective (J.X n)] (g : I ⟶ L)
    (e : Q.obj (mappingCone (extendMap g extN)) ≅ Q.obj (J.extend extN)) :
    Nonempty (Q.obj (mappingCone (extendMap ((G.mapHomologicalComplex upN).map g) extN)) ≅
      Q.obj (((G.mapHomologicalComplex upN).obj J).extend extN)) := by
  have := coneKInjective (extendMap g extN)
  let v := (mapHomologicalComplexExtendIso G I extN).inv
  let u := (mapHomologicalComplexExtendIso G L extN).inv
  let w := mapHomologicalComplexExtendIso_inv_naturality G I g extN
  have := quasiIso_coneMap _ _ v u w
  exact ⟨(asIso (Q.map (mappingCone.map _ _ v u w))).symm ≪≫
    Q.mapIso (mappingCone.mapHomologicalComplexIso (extendMap g extN) G).symm ≪≫
    evalIso G e ≪≫ Q.mapIso (mapHomologicalComplexExtendIso G J extN).symm⟩

end Injectives

end Masullo.ADII.Scholze.GlobalFibre
