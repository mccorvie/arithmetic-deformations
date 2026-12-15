module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedRetract
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23, and Complete II.3.5.1.2, p. 187. Contracting
the diagram by adding the pullbacks of a fixed set of generators. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits
universe u

section
variable {C : Type*} [Category* C] {A : Type u} [CommRing A]
    (P : ObjectProperty C) [HasLimitsOfShape C (ModuleCat.{u} A)]
    [HasLimitsOfShape P.FullSubcategory (ModuleCat.{u} A)]
    (p : P.FullSubcategory) (F : C ⥤ C)
    (α : 𝟭 C ⟶ F) (β : (Functor.const C).obj p.obj ⟶ F)

include β

private theorem contracted_limit
    (hP : ∀ x, P x → P (F.obj x)) (ha : ∀ x, F.map (α.app x) = α.app (F.obj x))
    (hi : ∀ x, IsIso (α.app (F.obj x))) (hp : IsIso (α.app p.obj))
    (M : C ⥤ ModuleCat.{u} A) :
    IsIso (limit.pre (F ⋙ M) P.ι) := by
  let t (x : C) := inv (α.app p.obj) ≫ β.app x
  let K := F ⋙ M
  let L := P.ι ⋙ K
  let c : Cone K :=
    { pt := limit L
      π :=
        { app := fun x => limit.π L p ≫ M.map (t x)
          naturality := fun {x y} f => by
            have h : t x ≫ F.map f = t y := by
              dsimp only [t]
              rw [Category.assoc, ← β.naturality f]
              exact congrArg (inv (α.app p.obj) ≫ ·) (Category.id_comp _)
            change 𝟙 _ ≫ _ = (_ ≫ M.map (t x)) ≫ M.map (F.map f)
            rw [Category.id_comp, Category.assoc, ← M.map_comp, h] } }
  have ht (x : C) : t x ≫ F.map (α.app x) = F.map (β.app x) := by
    dsimp only [t]
    rw [Category.assoc, ha]
    erw [α.naturality (β.app x)]
    exact IsIso.inv_hom_id_assoc _ _
  have : ∀ x, IsIso (M.map (F.map (α.app x))) := fun x => by rw [ha]; infer_instance
  refine ⟨limit.lift K c, ?_, ?_⟩
  · apply limit.hom_ext
    intro x
    rw [Category.assoc, limit.lift_π]
    change limit.pre K P.ι ≫ limit.π L p ≫ M.map (t x) = _
    rw [limit.pre_π_assoc]
    apply (cancel_mono (M.map (F.map (α.app x)))).mp
    rw [Category.assoc, ← M.map_comp, ht, Category.id_comp]
    exact (limit.w K (β.app x)).trans (limit.w K (α.app x)).symm
  · apply limit.hom_ext
    intro x
    rw [Category.assoc, limit.pre_π, limit.lift_π]
    change limit.π L p ≫ M.map (t x.obj) = 𝟙 _ ≫ limit.π L x
    apply (cancel_mono (M.map (F.map (α.app x.obj)))).mp
    rw [Category.assoc, ← M.map_comp, ht, Category.id_comp]
    let y : P.FullSubcategory := ⟨_, hP x.obj x.property⟩
    exact (limit.w L (show p ⟶ y from ⟨β.app x.obj⟩)).trans
      (limit.w L (show x ⟶ y from ⟨α.app x.obj⟩)).symm

/-- An idempotent enlargement under a fixed chart contracts both categories.
Only the maps to the enlarged charts must be quasi-isomorphisms. -/
public theorem pre_quasi_of_enlargement
    (hP : ∀ x, P x → P (F.obj x)) (ha : ∀ x, F.map (α.app x) = α.app (F.obj x))
    (hi : ∀ x, IsIso (α.app (F.obj x))) (hp : IsIso (α.app p.obj))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) (hK : ∀ n, Injective (K.X n))
    (h : ∀ x, QuasiIso (K.asFunctor.map (α.app x))) : QuasiIso (pre P.ι K) := by
  let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj F
  let L := (U.mapHomologicalComplex _).obj K
  let f : K ⟶ L :=
    { f := fun n => Functor.whiskerRight α (K.X n)
      comm' := fun n m _ => NatTrans.ext (funext fun x => (K.d n m).naturality (α.app x)) }
  have : QuasiIso f := (HomologicalComplex.quasiIso_iff_evaluation f).mpr h
  have (n : ℕ) : IsIso ((pre P.ι L).f n) :=
    contracted_limit P p F α β hP ha hi hp (K.X n)
  have : IsIso (pre P.ι L) := HomologicalComplex.Hom.isIso_of_components _
  exact pre_quasi_of_iso _ hK f

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
