module

public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.FormsSheaf
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.EtaleSlice
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.QCAffineSections
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SingleRow
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.CoverBase
import Masullo.PartI.Chapter3.EtaleDescent.Affine.Refinement

/-! Theorem I.3.2.1.4, p. 84. Acyclicity of ordinary forms on affine étale charts. -/

public section
noncomputable section
namespace Masullo.ADII.Descent.FormsSlice

open CategoryTheory Limits Opposite AlgebraicGeometry KaehlerDifferential Masullo.ADII.Affine
open scoped TensorProduct
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "forgetZ" => forget₂ ModZ Ab
local notation "Forms" R:arg n:arg => (⋀[R]^(n) (Ω[R⁄ℤ]))

variable {X : Scheme.{0}} (U : X.AffineEtale)
local notation "A" => U.left.unop
local notation "C" => Scheme.AffineEtale (Spec A)

private def structureMap (V : C) : A ⟶ V.left.unop :=
  (Scheme.Spec.preimage V.hom).unop

private theorem spec_structureMap (V : C) : Spec.map (structureMap U V) = V.hom :=
  Scheme.Spec.map_preimage V.hom

private theorem structureMap_etale (V : C) : (structureMap U V).hom.Etale := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
  rw [spec_structureMap]
  exact V.prop

private theorem structureMap_comp {V W : C} (g : V ⟶ W) :
    structureMap U W ≫ g.left.unop = structureMap U V := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  rw [op_comp, Functor.map_comp]
  change Scheme.Spec.map g.left ≫ Spec.map (structureMap U W) = Spec.map (structureMap U V)
  rw [spec_structureMap, spec_structureMap]
  exact g.w

private def composite (V : C) : X.AffineEtale :=
  letI : Etale V.hom := V.prop
  letI : Etale U.hom := U.prop
  Scheme.AffineEtale.mk (V.hom ≫ U.hom)

private def toChart (V : C) : composite U V ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (structureMap U V).op trivial
    (congrArg (· ≫ U.hom) (spec_structureMap U V))

private def compositeMap {V W : C} (g : V ⟶ W) : composite U V ⟶ composite U W :=
  MorphismProperty.CostructuredArrow.homMk g.left trivial
    ((Category.assoc _ W.hom U.hom).symm.trans (congrArg (· ≫ U.hom) g.w))

private def overChart : C ⥤ Over U where
  obj V := Over.mk (toChart U V)
  map {_ _} g := Over.homMk (compositeMap U g) (by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact congrArg Quiver.Hom.op (structureMap_comp U g))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def specIso (V : C) :
    qcEtaleSpec (structureMap_etale U V) ≅ (Scheme.AffineEtale.Spec (Spec A)).obj V :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ V.hom = Spec.map (structureMap U V)
    rw [Category.id_comp, spec_structureMap])

private theorem specIso_naturality {V W : C} (g : V ⟶ W) :
    qcEtaleSpecMap (structureMap_etale U W) (structureMap_etale U V) g.left.unop
      (structureMap_comp U g) ≫ (specIso U W).hom =
      (specIso U V).hom ≫ (Scheme.AffineEtale.Spec (Spec A)).map g := by
  apply MorphismProperty.Over.Hom.ext
  exact (Category.comp_id (Scheme.Spec.map g.left)).trans (Category.id_comp _).symm


end FormsSlice

namespace FormsSlice
open CategoryTheory Limits Opposite AlgebraicGeometry KaehlerDifferential Masullo.ADII.Affine
open scoped TensorProduct
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "forgetZ" => forget₂ ModZ Ab
local notation "Forms" R:arg n:arg => (⋀[R]^(n) (Ω[R⁄ℤ]))

variable (Y : smoothSchemes.FullSubcategory) (U : Y.obj.AffineEtale)
local notation "A" => U.left.unop
local notation "C" => Scheme.AffineEtale (Spec A)
local notation "ι" => Scheme.AffineEtale.Spec (Spec A)
variable (M : ModuleCat.{0} U.left.unop)

private def qcTensorSection (V : C) :
    (qcEtaleSheaf M).obj.obj (op ((ι).obj V)) ≅
      (forgetZ).obj ((@chartTensor Y U M _ (inferInstanceAs (Module U.left.unop M))).obj (op ((overChart U).obj V))) :=
  (qcEtaleSheaf M).obj.mapIso (specIso U V).op ≪≫
    qcEtaleSectionsIso M (structureMap_etale U V)

private theorem paste {D : Type*} [Category* D] (S : Dᵒᵖ ⥤ Ab)
    {x y z w : D} {a b : Ab}
    {f : x ⟶ y} {l : z ⟶ x} {r : w ⟶ y} {g : z ⟶ w}
    (h : g ≫ r = l ≫ f) (s : S.obj (op w) ⟶ a) (t : S.obj (op z) ⟶ b) (u : a ⟶ b)
    (hh : S.map g.op ≫ t = s ≫ u) :
    S.map f.op ≫ S.map l.op ≫ t = (S.map r.op ≫ s) ≫ u := by
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, ← h, op_comp, Functor.map_comp,
    Category.assoc, hh, Category.assoc]

private def qcChartIso :
    (ι).op ⋙ (qcEtaleSheaf M).obj ≅ (overChart U).op ⋙ (@chartTensor Y U M _ (inferInstanceAs (Module U.left.unop M))) ⋙ forgetZ :=
  NatIso.ofComponents (fun V => qcTensorSection Y U M V.unop) (fun {V W} g => by
    exact paste (qcEtaleSheaf M).obj (specIso_naturality U g.unop)
      (qcEtaleSectionsIso M (structureMap_etale U V.unop)).hom
      (qcEtaleSectionsIso M (structureMap_etale U W.unop)).hom
      (qcEtaleTensorMap M g.unop.left.unop (structureMap_comp U g.unop))
      (qcEtaleSectionsIso_naturality M (structureMap_etale U V.unop)
        (structureMap_etale U W.unop) g.unop.left.unop (structureMap_comp U g.unop)))

variable (q : ℕ)
local notation "F" => Functor.obj (sheafCompose Y.obj.smallEtaleTopology forgetZ) (etaleFormsSheaf Y q)
local notation "T" => Functor.obj (Scheme.AffineEtale.Spec Y.obj) U
local notation "Ωq" => ModuleCat.of A (Forms A q)

private def affineIso :
    (ι).op ⋙ ((EtaleSlice.restrict T).obj F).obj ≅ (ι).op ⋙ (qcEtaleSheaf Ωq).obj :=
  Functor.isoWhiskerLeft (overChart U).op
    (Functor.isoWhiskerRight ((Functor.isoWhiskerLeft (Over.forget U).op
      (etaleFormsSheafIso Y q)) ≪≫ (chartFormsTensorIso Y U q).symm) (forgetZ)) ≪≫
    (qcChartIso Y U Ωq).symm

private def sliceIso :
    (EtaleSlice.restrict T).obj F ≅ qcEtaleSheaf Ωq :=
  let K := (Scheme.AffineEtale.sheafEquiv (Spec A) Ab).inverse
  let L := sheafToPresheaf (Scheme.AffineEtale.topology (Spec A)) Ab
  (K ⋙ L).preimageIso (affineIso Y U q)

/-- Paper: Theorem I.3.2.1.4, p. 84. On each affine étale chart, ordinary
forms restrict to the sheaf of the module of forms on that chart. -/
theorem isZero_forms_H' (n : ℕ) (hn : 0 < n) :
    IsZero (Sheaf.H'.{0} F n T) :=
  EtaleSlice.isZero_H'_of_restrictIso T F (sliceIso Y U q) n
    (isZero_qcEtaleSheaf_H' Ωq (Scheme.Etale.mk (𝟙 (Spec A)))
      (hU := inferInstanceAs (IsAffine (Spec A))) n hn)

end Masullo.ADII.Descent.FormsSlice

namespace Masullo.ADII.Descent

open CategoryTheory AlgebraicGeometry Masullo.ADII.Affine

/-- Paper: Theorem I.3.2.1.4, p. 84. Pullback by any refinement of affine étale
hypercovers induces a quasi-isomorphism on the ordinary de Rham totals. -/
theorem deRham_refinement {X : Scheme.{0}} {U V : AffineHypercover X}
    (g : U.U ⟶ V.U)
    (hg : Functor.whiskerRight g realizeFamily ≫ V.augmentation = U.augmentation) :
    QuasiIso (additivePullback deRham g) := by
  let Y : smoothSchemes.FullSubcategory := ⟨X, U.smooth_base⟩
  exact EtaleNerve.deRham_quasiIso_of_forms_acyclic (Y := Y) (U := U) (V := V) g hg
    (fun q T => FormsSlice.isZero_forms_H' Y T q)

/-- Paper: Theorem I.3.2.1.4, p. 84. Only the natural comparison of Proposition I.1.7.2.1, p. 50 remains as an input to the refinement assertion. -/
theorem refinement_of_diagram_comparison
    (hspan : ∃ (W : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ)
      (i : reduced ⟶ W) (j : deRham ⟶ W),
      (∀ A, QuasiIso (i.app A)) ∧ (∀ A, QuasiIso (j.app A)))
    {X : Scheme.{0}} {U V : AffineHypercover X} (g : U.U ⟶ V.U)
    (hg : Functor.whiskerRight g realizeFamily ≫ V.augmentation = U.augmentation) :
    QuasiIso (normalizeMap (diagonalMap g)) :=
  refinement_of_additive hspan g (deRham_refinement g hg)

end Masullo.ADII.Descent
