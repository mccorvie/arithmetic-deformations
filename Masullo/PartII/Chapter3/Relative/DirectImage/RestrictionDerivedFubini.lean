module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedReindex
public import Mathlib.CategoryTheory.Limits.Fubini

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. Restriction commutes with computing the
simplicial and precision limits first, including the map on cochains. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits
universe u

variable {A : Type u} [CommRing A] {C D : Type*} [Category* C] [Category* D]

section
variable [HasLimitsOfShape D (ModuleCat.{u} A)]

/-- Take limits in the second variable, keeping all substitutions in the first. -/
@[expose] public def fibreLimit (C D : Type*) [Category* C] [Category* D]
    (A : Type u) [CommRing A] [HasLimitsOfShape D (ModuleCat.{u} A)] :
    (C × D ⥤ ModuleCat.{u} A) ⥤ (C ⥤ ModuleCat.{u} A) :=
  Functor.curry ⋙ (Functor.whiskeringRight C _ _).obj (lim (J := D) (C := ModuleCat.{u} A))

/-- The partial limit acts term by term on complexes. -/
public theorem fibreLimit_zero : (fibreLimit C D A).PreservesZeroMorphisms where
  map_zero F G := by
    ext p : 2
    change limMap ((Functor.curry.map (0 : F ⟶ G)).app p) = 0
    refine limit.hom_ext fun q => ?_
    rw [limMap_π, zero_comp]
    change limit.π _ q ≫ 0 = 0
    exact comp_zero

attribute [local instance] fibreLimit_zero

variable [HasLimitsOfShape C (ModuleCat.{u} A)] [HasLimitsOfShape (C × D) (ModuleCat.{u} A)]

private def iterated (I : CochainComplex (C × D ⥤ ModuleCat.{u} A) ℕ) :
    (lim.mapHomologicalComplex _).obj I ≅ (lim.mapHomologicalComplex _).obj
      (((fibreLimit C D A).mapHomologicalComplex _).obj I) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => limitIsoLimitCurryCompLim (I.X n)) ?_
  intro n m _
  let α := I.d n m
  refine limit.hom_ext fun p => ?_
  refine limit.hom_ext fun q => ?_
  let β := Functor.whiskerRight (Functor.curry.map α) (lim (J := D) (C := ModuleCat.{u} A))
  change (((limitIsoLimitCurryCompLim (I.X n)).hom ≫ limMap β) ≫
      limit.π (Functor.curry.obj (I.X m) ⋙ lim) p) ≫ limit.π ((Functor.curry.obj (I.X m)).obj p) q =
    ((limMap α ≫ (limitIsoLimitCurryCompLim (I.X m)).hom) ≫
      limit.π (Functor.curry.obj (I.X m) ⋙ lim) p) ≫ limit.π ((Functor.curry.obj (I.X m)).obj p) q
  simp only [Category.assoc, limitIsoLimitCurryCompLim_hom_π_π, limMap_π]
  change _ ≫ _ ≫ limMap ((Functor.curry.map α).app p) ≫ limit.π _ q = _
  rw [limMap_π, limitIsoLimitCurryCompLim_hom_π_π_assoc]
  rfl

variable (P : ObjectProperty C) [HasLimitsOfShape P.FullSubcategory (ModuleCat.{u} A)]
    [HasLimitsOfShape (P.FullSubcategory × D) (ModuleCat.{u} A)]

private theorem square (I : CochainComplex (C × D ⥤ ModuleCat.{u} A) ℕ) :
    let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (P.ι.prod (𝟭 D))
    pre (P.ι.prod (𝟭 D)) I ≫ (iterated ((U.mapHomologicalComplex _).obj I)).hom =
      (iterated I).hom ≫ pre P.ι (((fibreLimit C D A).mapHomologicalComplex _).obj I) := by
  intro U
  ext1 n
  refine limit.hom_ext fun p => ?_
  refine limit.hom_ext fun q => ?_
  let M := I.X n
  let R := P.ι.prod (𝟭 D) ⋙ M
  let L := Functor.curry.obj M ⋙ lim
  change ((limit.pre M (P.ι.prod (𝟭 D)) ≫ (limitIsoLimitCurryCompLim R).hom) ≫
      limit.π (Functor.curry.obj R ⋙ lim) p) ≫ limit.π ((Functor.curry.obj R).obj p) q =
    (((limitIsoLimitCurryCompLim M).hom ≫ limit.pre L P.ι) ≫
      limit.π (P.ι ⋙ L) p) ≫ limit.π ((Functor.curry.obj M).obj (p.obj)) q
  rw [Category.assoc, Category.assoc, limitIsoLimitCurryCompLim_hom_π_π,
    limit.pre_π, Category.assoc _ (limit.pre L P.ι), limit.pre_π, Category.assoc]
  exact (limitIsoLimitCurryCompLim_hom_π_π M (j := p.obj) (k := q)).symm

private def pack (D : Type*) [Category* D] :
    P.FullSubcategory × D ⥤ (ObjectProperty.FullSubcategory (fun x : C × D => P x.1)) where
  obj x := ⟨(x.1.obj, x.2), x.1.property⟩
  map f := ⟨(f.1.hom, f.2)⟩

private theorem pack_initial : (pack P D).Initial := by
  let U : ObjectProperty (C × D) := fun x => P x.1
  let K : U.FullSubcategory ⥤ P.FullSubcategory × D :=
    { obj := fun x => (⟨x.obj.1, x.property⟩, x.obj.2)
      map := fun f => (⟨f.hom.1⟩, f.hom.2) }
  let e : P.FullSubcategory × D ≌ U.FullSubcategory :=
    { functor := pack P D
      inverse := K
      unitIso := Iso.refl _
      counitIso := Iso.refl _
      functor_unitIso_comp := fun _ => Category.id_comp _ }
  exact Functor.initial_of_adjunction e.toAdjunction

/-- Restricting on the product is equivalent to restricting the partial
limits. The square is a square of the canonical restriction maps and can
be mapped by derived reduction without any exactness hypothesis on it. -/
public theorem fibreLimit_iff
    [HasLimitsOfShape (ObjectProperty.FullSubcategory (fun x : C × D => P x.1))
      (ModuleCat.{u} A)]
    (I : CochainComplex (C × D ⥤ ModuleCat.{u} A) ℕ)
    {E : Type*} [Category* E] (F : CochainComplex (ModuleCat.{u} A) ℕ ⥤ E) :
    let U : ObjectProperty (C × D) := fun x => P x.1
    IsIso (F.map (pre U.ι I)) ↔
      IsIso (F.map (pre P.ι (((fibreLimit C D A).mapHomologicalComplex _).obj I))) := by
  intro U
  let V := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj U.ι
  let L := (V.mapHomologicalComplex _).obj I
  have := pack_initial P (D := D)
  have : IsIso (pre (pack P D) L) := by
    have (n : ℕ) : IsIso ((pre (pack P D) L).f n) :=
      inferInstanceAs (IsIso (limit.pre (L.X n) (pack P D)))
    exact HomologicalComplex.Hom.isIso_of_components _
  have eq : pre U.ι I ≫ pre (pack P D) L = pre (P.ι.prod (𝟭 D)) I := by
    ext1 n
    exact limit.pre_pre (I.X n) U.ι (pack P D)
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (P.ι.prod (𝟭 D))
  let i := iterated ((W.mapHomologicalComplex _).obj I)
  rw [← isIso_comp_right_iff _ (F.map (pre (pack P D) L)), ← F.map_comp, eq]
  erw [← isIso_comp_right_iff _ (F.map i.hom), ← F.map_comp]
  have h := square P I
  erw [h, F.map_comp, isIso_comp_left_iff]
  exact Iff.rfl

end

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
