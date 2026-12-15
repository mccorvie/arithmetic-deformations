module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Slices
public import Mathlib.Algebra.Homology.QuasiIso
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Functor

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Descent on a basis of the target.
Restriction on compatible families is controlled by the local comparisons
and the single augmentation from the smooth tests to their basis diagram. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits
universe u
attribute [local instance] sliceLimits

section
variable {A : Type u} [CommRing A] {C : Type (u+1)} [Category.{u} C]
    [EssentiallySmall.{u} C] {B : Type u} [SmallCategory B]
    (P : B → ObjectProperty C) [HasLimitsOfShape C (ModuleCat.{u} A)]

/-- Restrict a compatible family to each basis open, retaining all its test components. -/
@[expose] public def basisCone (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (M : C ⥤ ModuleCat.{u} A) : Cone (slices P r M) where
  pt := limit M
  π :=
    { app i := limit.pre M (P i).ι
      naturality i j a := by
        erw [Functor.const_obj_map, Category.id_comp]
        exact (limit.pre_pre M (P i).ι (ObjectProperty.ιOfLE (r a))).symm }

/-- The augmentation from sections over all tests to the compatible
sections over the basis. Each leg restricts the original limiting cone. -/
@[expose] public def coverMap (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    (lim.mapHomologicalComplex _).obj K ⟶
      (lim.mapHomologicalComplex _).obj (sliceComplex P r K) where
  f n := limit.lift _ (basisCone P r (K.X n))
  comm' n m _ := by
    apply limit.hom_ext
    intro i
    change (limit.lift _ (basisCone P r (K.X n)) ≫ limMap ((sliceComplex P r K).d n m)) ≫ _ =
      (limMap (K.d n m) ≫ limit.lift _ (basisCone P r (K.X m))) ≫ _
    erw [Category.assoc, limMap_π, limit.lift_π_assoc, Category.assoc, limit.lift_π]
    exact (limit.map_pre (K.d n m) (P i).ι).symm

private theorem cover_iso_at (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    (p : C → B) (hp : ∀ x, P (p x) x)
    (h : ∀ x i, P i x → Nonempty (i ⟶ p x))
    (M : C ⥤ ModuleCat.{u} A) : IsIso (limit.lift _ (basisCone P r M)) := by
  let L := slices P r M
  let π (i : B) (x : C) (hx : P i x) :=
    limit.π L i ≫ limit.π ((P i).ι ⋙ M) ⟨x, hx⟩
  have e (i : B) (x : C) (hx : P i x) : π i x hx = π (p x) x (hp x) := by
    let a := (h x i hx).some
    dsimp only [π]
    erw [← limit.w L a, Category.assoc]
    exact congrArg (limit.π L i ≫ ·)
      (limit.pre_π ((P i).ι ⋙ M) (ObjectProperty.ιOfLE (r a)) ⟨x, hp x⟩)
      |>.symm
  let c : Cone M :=
    { pt := limit L
      π :=
        { app x := π (p x) x (hp x)
          naturality := fun {x y} a => by
            erw [Functor.const_obj_map, Category.id_comp, ← e (p x) y (s _ a (hp x))]
            dsimp only [π]
            erw [Category.assoc]
            exact congrArg (limit.π L (p x) ≫ ·) (limit.w ((P (p x)).ι ⋙ M)
              (show (⟨x, hp x⟩ : (P (p x)).FullSubcategory) ⟶ ⟨y, s _ a (hp x)⟩ from ⟨a⟩)).symm } }
  refine ⟨limit.lift M c, ?_, ?_⟩
  · refine limit.hom_ext (F := M) ?_
    intro x
    erw [Category.assoc, limit.lift_π, Category.id_comp]
    change limit.lift _ (basisCone P r M) ≫ limit.π L (p x) ≫ limit.π ((P (p x)).ι ⋙ M) ⟨x, hp x⟩ = _
    erw [limit.lift_π_assoc]
    exact limit.pre_π M (P (p x)).ι ⟨x, hp x⟩
  · apply limit.hom_ext
    intro i
    erw [Category.assoc, limit.lift_π, Category.id_comp]
    refine limit.hom_ext (F := (P i).ι ⋙ M) ?_
    intro x
    change (limit.lift M c ≫ limit.pre M (P i).ι) ≫ _ = _
    erw [Category.assoc, limit.pre_π, limit.lift_π]
    exact (e i x.obj x.property).symm

/-- When every test has a smallest basis neighborhood, there is no
descent condition to impose. This applies to the open-immersion tests. -/
public theorem coverMap_isIso (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    (h : ∀ x, ∃ i, P i x ∧ ∀ j, P j x → Nonempty (j ⟶ i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) : IsIso (coverMap P r K) := by
  choose p hp h using h
  have (n : ℕ) : IsIso ((coverMap P r K).f n) := cover_iso_at P r s p hp h (K.X n)
  exact HomologicalComplex.Hom.isIso_of_components _

end

section

variable {A : Type u} [CommRing A] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [EssentiallySmall.{u} C] [EssentiallySmall.{u} D] {B : Type u} [SmallCategory B]
    (P : B → ObjectProperty C) (H : D ⥤ C)

private def onPart (i : B) : ObjectProperty D := fun x => P i (H.obj x)

/-- Change of tests inside a slice. -/
@[expose] public def sliceInclusion (i : B) :
    ObjectProperty.FullSubcategory (fun x => P i (H.obj x)) ⥤ (P i).FullSubcategory where
  obj x := ⟨H.obj x.obj, x.property⟩
  map f := ⟨H.map f.hom⟩
  map_id _ := ObjectProperty.hom_ext _ (H.map_id _)
  map_comp _ _ := ObjectProperty.hom_ext _ (H.map_comp _ _)

private def compareSlices (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    let V := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H
    sliceComplex P r K ⟶ sliceComplex (onPart P H)
      (fun {_ _} a x => r a (H.obj x)) ((V.mapHomologicalComplex _).obj K) where
  f n :=
    { app i := limit.pre ((P i).ι ⋙ K.X n) (sliceInclusion P H i)
      naturality i j a := by
        refine limit.hom_ext (F := (onPart P H j).ι ⋙ H ⋙ K.X n) ?_
        intro x
        dsimp only [sliceComplex, slices]
        erw [Category.assoc, limit.pre_π, limit.pre_π, Category.assoc, limit.pre_π, limit.pre_π]
        rfl }
  comm' n m _ := NatTrans.ext (funext fun i =>
    (limit.map_pre (Functor.whiskerLeft (P i).ι (K.d n m)) (sliceInclusion P H i)).symm)

private theorem compare_homotopy [Quiver.IsThin B]
    (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    (hs : ∀ (x : C) {i j k : B} (_ : i ⟶ j) (_ : i ⟶ k), P j x → P k x →
      ∃ t : B, P t x ∧ Nonempty (j ⟶ t) ∧ Nonempty (k ⟶ t))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ)
    (hK : ∀ n, Injective (K.X n)) (hH : ∀ n, Injective (H ⋙ K.X n))
    (h : ∀ i, let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (P i).ι
      QuasiIso (pre (sliceInclusion P H i) ((U.mapHomologicalComplex _).obj K))) :
    HomologicalComplex.homotopyEquivalences _ _ (compareSlices P H r K) := by
  let V := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H
  let L := sliceComplex (onPart P H) (fun {_ _} a x => r a (H.obj x))
    ((V.mapHomologicalComplex _).obj K)
  have h₁ (n : ℕ) : Injective ((sliceComplex P r K).X n) :=
    slices_injective P r s hs (K.X n)
  have h₂ (n : ℕ) : Injective (L.X n) :=
    slices_injective (onPart P H) (fun {_ _} a x => r a (H.obj x))
      (fun i {_ _} a => s i (H.map a)) (fun x => hs (H.obj x)) (H ⋙ K.X n)
  apply (@CochainComplex.quasiIso_iff_of_injective _ _ _ _ _ h₁ h₂ _).mp
  exact (HomologicalComplex.quasiIso_iff_evaluation (compareSlices P H r K)).mpr h

variable [HasLimitsOfShape C (ModuleCat.{u} A)] [HasLimitsOfShape D (ModuleCat.{u} A)]

private theorem cover_square (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    let V := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H
    pre H K ≫ coverMap (onPart P H) (fun {_ _} a x => r a (H.obj x))
      ((V.mapHomologicalComplex _).obj K) =
      coverMap P r K ≫ (lim.mapHomologicalComplex _).map (compareSlices P H r K) := by
  intro V
  ext1 n
  apply limit.hom_ext
  intro i
  dsimp only [HomologicalComplex.comp_f, coverMap, Functor.mapHomologicalComplex_map_f]
  erw [Category.assoc, limit.lift_π, Category.assoc, ← limMap_eq, limMap_π, limit.lift_π_assoc]
  exact (limit.pre_pre (K.X n) H (onPart P H i).ι).trans
    (limit.pre_pre (K.X n) (P i).ι (sliceInclusion P H i)).symm

/-- Local quasi-isomorphisms on all basis opens give a homotopy
equivalence after assembling the families. If each test of the smaller
diagram has a smallest basis neighborhood, the original comparison is
therefore equivalent to the augmentation of the larger diagram alone. -/
public theorem cover_iff [Quiver.IsThin B]
    (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    (hs : ∀ (x : C) {i j k : B} (_ : i ⟶ j) (_ : i ⟶ k), P j x → P k x →
      ∃ t : B, P t x ∧ Nonempty (j ⟶ t) ∧ Nonempty (k ⟶ t))
    (hmin : ∀ x : D, ∃ i, P i (H.obj x) ∧ ∀ j, P j (H.obj x) → Nonempty (j ⟶ i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ)
    (hK : ∀ n, Injective (K.X n)) (hH : ∀ n, Injective (H ⋙ K.X n))
    (h : ∀ i, let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (P i).ι
      QuasiIso (pre (sliceInclusion P H i) ((U.mapHomologicalComplex _).obj K)))
    {E : Type*} [Category* E] (F : CochainComplex (ModuleCat.{u} A) ℕ ⥤ E)
    (hf : ∀ {X Y} (a : X ⟶ Y), QuasiIso a → IsIso (F.map a)) :
    IsIso (F.map (pre H K)) ↔ IsIso (F.map (coverMap P r K)) := by
  let W := lim (J := B) (C := ModuleCat.{u} A)
  have : W.Additive := W.additive_of_preserves_binary_products
  let V := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H
  let a := coverMap (onPart P H) (fun {_ _} f x => r f (H.obj x))
    ((V.mapHomologicalComplex _).obj K)
  let b := (W.mapHomologicalComplex _).map (compareSlices P H r K)
  have : IsIso a := coverMap_isIso (onPart P H) _ (fun i {_ _} f => s i (H.map f)) hmin _
  have : IsIso (F.map b) := hf b (homotopyEquivalences_le_quasiIso _ _ _
    (W.homotopyEquivalences_mapHomologicalComplex_map _
      (compare_homotopy P H r s hs K hK hH h)))
  have eq : pre H K ≫ a = coverMap P r K ≫ b := cover_square P H r K
  rw [← isIso_comp_right_iff _ (F.map a), ← F.map_comp, eq, F.map_comp, isIso_comp_right_iff]

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
