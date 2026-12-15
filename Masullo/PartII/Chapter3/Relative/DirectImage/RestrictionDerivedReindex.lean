module

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Category.ModuleCat.AB

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2. The effect on the comparison morphism of replacing
both indexing categories by initial subcategories. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits Opposite
universe u

section
variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
    (H : C ⥤ D) [H.Full] [H.Faithful]
    {L : B ⥤ D} {R : D ⥤ B} (d : L ⊣ R) (P : ObjectProperty B)

include d in
private theorem lift_initial (h : ∀ s, P (R.obj (H.obj s)))
    (K : P.FullSubcategory ⥤ C) (e : K ⋙ H ≅ P.ι ⋙ L) : K.Initial := by
  constructor
  intro s
  let t : P.FullSubcategory := ⟨_, h s⟩
  let i : K.obj t ⟶ s := H.preimage (e.hom.app t ≫ d.counit.app _)
  let a : CostructuredArrow K s := CostructuredArrow.mk i
  have ha (b : CostructuredArrow K s) : Nonempty (b ⟶ a) := by
    let f := e.inv.app b.left ≫ H.map b.hom
    let k : b.left ⟶ t := ⟨d.homEquiv _ _ f⟩
    refine ⟨CostructuredArrow.homMk k ?_⟩
    apply H.map_injective
    have h₁ : H.map (K.map k) ≫ e.hom.app t = e.hom.app b.left ≫ L.map (P.ι.map k) :=
      e.hom.naturality k
    have h₂ : L.map (P.ι.map k) ≫ d.counit.app (H.obj s) = f := by
      have hf := (d.homEquiv _ _).symm_apply_apply f
      rw [Adjunction.homEquiv_symm_apply] at hf
      exact hf
    change H.map (K.map k ≫ H.preimage (e.hom.app t ≫ d.counit.app (H.obj s))) = H.map b.hom
    rw [H.map_comp, H.map_preimage, ← Category.assoc, h₁, Category.assoc, h₂]
    exact e.hom_inv_id_app_assoc _ _
  have : Nonempty (CostructuredArrow K s) := ⟨a⟩
  exact zigzag_isConnected fun x y => Zigzag.of_hom_inv (ha x).some (ha y).some

end

section
variable {A : Type u} [CommRing A] {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [HasLimitsOfShape C (ModuleCat.{u} A)] [HasLimitsOfShape D (ModuleCat.{u} A)]
    [HasLimitsOfShape B (ModuleCat.{u} A)]
    (H : C ⥤ D) (I : CochainComplex (D ⥤ ModuleCat.{u} A) ℕ)

/-- The canonical change of index on a diagram of cochains. -/
@[expose] public def pre :
    let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H
    (lim.mapHomologicalComplex _).obj I ⟶
      (lim.mapHomologicalComplex _).obj ((U.mapHomologicalComplex _).obj I) :=
  ⟨fun n => limit.pre (I.X n) H, fun n m _ => (limit.map_pre (I.d n m) H).symm⟩

private theorem pre_iso [H.Initial] : IsIso (pre H I) := by
  have (n : ℕ) : IsIso ((pre H I).f n) := inferInstanceAs (IsIso (limit.pre (I.X n) H))
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem pre_pre (K : B ⥤ C) :
    let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H
    pre H I ≫ pre K ((U.mapHomologicalComplex _).obj I) = pre (K ⋙ H) I := by
  ext1 n
  exact limit.pre_pre (I.X n) H K

private theorem pre_congr (K : C ⥤ D) (e : H ≅ K) :
    ∃ i : _ ≅ _, pre K I = pre H I ≫ i.hom := by
  let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H
  let V := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj K
  let L := lim (J := C) (C := ModuleCat.{u} A)
  let i (n : ℕ) := L.mapIso (Functor.isoWhiskerRight e (I.X n))
  let k : (L.mapHomologicalComplex _).obj ((U.mapHomologicalComplex _).obj I) ≅
      (L.mapHomologicalComplex _).obj ((V.mapHomologicalComplex _).obj I) :=
    HomologicalComplex.Hom.isoOfComponents i (by
      intro n m _
      change L.map (Functor.whiskerRight e.hom (I.X n)) ≫ L.map (Functor.whiskerLeft K (I.d n m)) =
        L.map (Functor.whiskerLeft H (I.d n m)) ≫ L.map (Functor.whiskerRight e.hom (I.X m))
      rw [← L.map_comp, ← L.map_comp]
      exact congrArg L.map (NatTrans.ext (funext fun s => (I.d n m).naturality (e.hom.app s))))
  exact ⟨k, HomologicalComplex.hom_ext _ _ fun n => limit.map_pre' (I.X n) e.hom⟩

/-- If the left adjoint carries the indicated subcategory into the image
of H and the right adjoint sends that image back into the subcategory,
restriction on limits reduces to restriction on the smaller diagram.
This holds after applying any functor, in particular derived reduction. -/
public theorem reindex_iff [H.Full] [H.Faithful] {L : B ⥤ D} {R : D ⥤ B} (d : L ⊣ R)
    (P : ObjectProperty B) [HasLimitsOfShape P.FullSubcategory (ModuleCat.{u} A)]
    (h : ∀ s, P (R.obj (H.obj s))) (k : ∀ t : P.FullSubcategory, H.essImage (L.obj t.obj))
    {E : Type*} [Category* E] (F : CochainComplex (ModuleCat.{u} A) ℕ ⥤ E) :
    let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj L
    IsIso (F.map (pre H I)) ↔ IsIso (F.map (pre P.ι ((U.mapHomologicalComplex _).obj I))) := by
  intro U
  let K := Functor.essImage.liftFunctor (P.ι ⋙ L) H k
  let e : K ⋙ H ≅ P.ι ⋙ L := Functor.essImage.liftFunctorCompIso _ _ k
  have : K.Initial := lift_initial H d P h K e
  have : L.Initial := Functor.initial_of_adjunction d
  let V := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H
  have := pre_iso K ((V.mapHomologicalComplex _).obj I)
  have := pre_iso L I
  obtain ⟨i, hi⟩ := pre_congr _ I _ e
  have eq := pre_pre H I K
  have eq' := pre_pre L I P.ι
  rw [← eq, ← eq'] at hi
  rw [← isIso_comp_right_iff _ (F.map (pre K ((V.mapHomologicalComplex _).obj I))),
    ← F.map_comp, ← isIso_comp_left_iff (F.map (pre L I)), ← F.map_comp]
  rw [hi, F.map_comp _ i.hom, isIso_comp_right_iff _ (F.map i.hom)]

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
