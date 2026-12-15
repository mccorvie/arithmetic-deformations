module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Powers
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Site
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Equiv

/-! Comparison of coefficient functors and their values under an equivalence. -/

public section
noncomputable section
namespace Masullo.ADIV.AdicComparison
open CategoryTheory Opposite ModuleCat ChartDescent
universe u

section
variable {C K L : Type*} [Category* C] [Category* K] [Category* L]
  {R : Cᵒᵖ ⥤ CommRingCat.{u}} {S : Kᵒᵖ ⥤ CommRingCat.{u}}
  {W T : Lᵒᵖ ⥤ CommRingCat.{u}}

/-- If the completed coefficients give both systems by reduction, the
map from the first reduction to the second gives an equivalence too. -/
theorem compare_equiv (V : Kᵒᵖ ⥤ Cᵒᵖ) (U : Lᵒᵖ ⥤ Kᵒᵖ)
    (p : V ⋙ R ⟶ S) (q : U ⋙ S ⟶ T) (r : (U ⋙ V) ⋙ R ⟶ W)
    (e : W ≅ T) (hp : (changeSystem V p).IsEquivalence)
    (hr : (changeSystem (U ⋙ V) r).IsEquivalence)
    (h : ∀ i, (q.app i).hom.comp (p.app (U.obj i)).hom =
      (e.hom.app i).hom.comp (r.app i).hom) :
    (changeSystem U q).IsEquivalence := by
  let s := r ≫ e.hom
  obtain ⟨a⟩ := change_comp V p U q s h
  obtain ⟨b⟩ := change_comp (U ⋙ V) r (𝟭 _) (T := T) e.hom s (fun _ => rfl)
  have := change_iso e
  have : (changeSystem V p ⋙ changeSystem U q).IsEquivalence :=
    Functor.isEquivalence_of_iso (b.symm ≪≫ a)
  exact Functor.isEquivalence_of_comp_left (changeSystem V p) (changeSystem U q)

end

section
variable {C K D : Type*} [Category* C] [Category* K] [Category* D]
  {R : Cᵒᵖ ⥤ CommRingCat.{u}} {W : Kᵒᵖ ⥤ CommRingCat.{u}}
  (V : Kᵒᵖ ⥤ Cᵒᵖ) (p : V ⋙ R ⟶ W)
local notation "Src" => ObjectProperty.FullSubcategory (FiniteCartesian R)
local notation "Tgt" => ObjectProperty.FullSubcategory (FiniteCartesian W)

/-- Transport scalar extension through the inverse of a chart restriction
equivalence. The evaluation maps are natural in chart and coefficient arrows. -/
theorem evaluation (H : D ⥤ Tgt) (hH : H.IsEquivalence) (hp : (changeSystem V p).IsEquivalence) :
    ∃ F : Src ≌ D, ∃ e : ∀ (M : Src) i, (extendScalars (p.app i).hom).obj
        (M.obj.obj (V.obj i)) ≅ (H.obj (F.functor.obj M)).obj.obj i,
      let val := fun (M : Src) i =>
        (extendRestrictScalarsAdj (p.app i).hom).homEquiv _ _ (e M i).hom
      (∀ (M : Src) {i j} (t : i ⟶ j) x,
        (H.obj (F.functor.obj M)).obj.map t (val M i x) =
          val M j (M.obj.map (V.map t) x)) ∧
      ∀ {M N : Src} (g : M ⟶ N) i x,
        (H.map (F.functor.map g)).hom.app i (val M i x) =
          val N i (g.hom.app (V.obj i) x) := by
  let G := changeSystem V p
  let F := G.asEquivalence.trans H.asEquivalence.symm
  let d : G ≅ F.functor ⋙ H := Functor.isoWhiskerLeft G H.asEquivalence.counitIso.symm
  let A := ObjectProperty.ι (FiniteCartesian W)
  let e (M : Src) i := (A ⋙ PresheafOfModules.evaluation _ i).mapIso (d.app M)
  refine ⟨F,e,?_⟩
  intro val
  constructor
  · intro M i j t x
    exact (PresheafOfModules.naturality_apply (d.hom.app M).hom t (gen (p.app i).hom x)).symm.trans
      (congrArg (e M j).hom (changeSystem_gen V p M t x))
  · intro M N g i x
    have h := congrArg (fun k => k.hom.app i (gen (p.app i).hom x)) (d.hom.naturality g).symm
    exact h.trans (congrArg (e N i).hom (map_gen (p.app i).hom (g.hom.app (V.obj i)) x))

end

section Precision
open AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth
variable (B : CrystalSpace.{u})
local notation "J" => DiagonalChart B.toBase × SimplexCategory
local notation "Powers" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "S" => Functor.op (Functor.op (positive B)) ⋙ AdicDiagram.system B.toBase B.normalization
local notation "O" => PrismaticOpen.crystalRings B.toBase B.normalization

/-- Retain the adic precision and forget the factorial precision. -/
@[expose] def powerIndex : PrecisionIndex B.toBase ⥤ Powers where
  obj i := (i.1, i.2.1)
  map t := (t.1, homOfLE (leOfHom t.2).1)

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Reduction of the positive power system
to finite chart sections is an equivalence, for any natural ring maps
whose composites with the power projections are the finite projections. -/
theorem sections_equiv (hc : B.prism.IsICrystalline)
    (q : (powerIndex B).op.op ⋙ (S) ⟶ (whole B).op ⋙ (O))
    (hq : ∀ i : PrecisionIndex B.toBase, ∀ x,
      q.app (op (op i)) ((powerProjection B).app (op (op ((powerIndex B).obj i))) x) =
        (Scheme.ΓSpecIso ((coeff B).obj i)).inv (proj B i x)) :
    (changeSystem (powerIndex B).op.op q).IsEquivalence := by
  let V := (CategoryTheory.Prod.fst (J) ℕ+ᵒᵈ).op.op
  apply compare_equiv V (powerIndex B).op.op (powerProjection B) q
    (quotient B) (affineIso B) (power_equiv B) (quotient_equiv B hc)
  intro i
  exact RingHom.ext (hq i.unop.unop)

end Precision
end Masullo.ADIV.AdicComparison
