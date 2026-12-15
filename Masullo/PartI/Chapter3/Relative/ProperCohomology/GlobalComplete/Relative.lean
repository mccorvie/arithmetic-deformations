module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Forms
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Acyclic

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26, invoking §7.3. Over a fixed
affine étale chart, the underlying abelian presheaf of relative forms
is the quasi-coherent sheaf of that chart's relative forms. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Descent EtaleNerve
open KaehlerDifferential
open scoped TensorProduct

variable {Y : smoothSchemes.FullSubcategory} (U : Y.obj.AffineEtale)
local notation "A" => U.left.unop
local notation "C" => Scheme.AffineEtale (Spec A)
local notation "sp" => Scheme.AffineEtale.Spec (Spec A)
local notation "Ab" => (AddCommGrpCat : Type 1)

private def chartStructure (V : C) : A ⟶ V.left.unop :=
  (Scheme.Spec.preimage V.hom).unop

private theorem spec_chartStructure (V : C) : Spec.map (chartStructure U V) = V.hom :=
  Scheme.Spec.map_preimage V.hom

private theorem chartStructure_etale (V : C) : (chartStructure U V).hom.Etale := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
  rw [spec_chartStructure]
  exact V.prop

private theorem chartStructure_comp {V W : C} (g : V ⟶ W) :
    chartStructure U W ≫ g.left.unop = chartStructure U V := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  rw [op_comp, Functor.map_comp]
  change Scheme.Spec.map g.left ≫ Spec.map (chartStructure U W) = Spec.map (chartStructure U V)
  rw [spec_chartStructure, spec_chartStructure]
  exact g.w

private def toChart (V : C) : (chartCompose U).obj V ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (chartStructure U V).op trivial
    (congrArg (· ≫ U.hom) (spec_chartStructure U V))

private theorem toChart_comp {V W : C} (g : V ⟶ W) :
    (chartCompose U).map g ≫ toChart U W = toChart U V := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  exact congrArg Quiver.Hom.op (chartStructure_comp U g)

private def structureIso (V : C) :
    qcEtaleSpec (chartStructure_etale U V) ≅ (sp).obj V :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ V.hom = Spec.map (chartStructure U V)
    rw [Category.id_comp, spec_chartStructure])

private theorem structureIso_naturality {V W : C} (g : V ⟶ W) :
    qcEtaleSpecMap (chartStructure_etale U W) (chartStructure_etale U V) g.left.unop
      (chartStructure_comp U g) ≫ (structureIso U W).hom =
      (structureIso U V).hom ≫ (sp).map g := by
  apply MorphismProperty.Over.Hom.ext
  exact (Category.comp_id (Scheme.Spec.map g.left)).trans (Category.id_comp _).symm

private def tensorIso (M : ModuleCat.{0} A) (V : C) :
    letI := (chartStructure U V).hom.toAlgebra
    (qcEtaleSheaf M).obj.obj (op ((sp).obj V)) ≅ AddCommGrpCat.of (V.left.unop ⊗[A] M) :=
  (qcEtaleSheaf M).obj.mapIso (structureIso U V).op ≪≫
    qcEtaleSectionsIso M (chartStructure_etale U V)

private theorem paste {D : Type*} [Category* D] (S : Dᵒᵖ ⥤ Ab)
    {x y z w : D} {a b : Ab}
    {f : x ⟶ y} {l : z ⟶ x} {r : w ⟶ y} {g : z ⟶ w}
    (h : g ≫ r = l ≫ f) (s : S.obj (op w) ⟶ a) (t : S.obj (op z) ⟶ b) (u : a ⟶ b)
    (hh : S.map g.op ≫ t = s ≫ u) :
    S.map f.op ≫ S.map l.op ≫ t = (S.map r.op ≫ s) ≫ u := by
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, ← h, op_comp, Functor.map_comp,
    Category.assoc, hh, Category.assoc]

private theorem tensorIso_naturality (M : ModuleCat.{0} A) {V W : C} (g : V ⟶ W) :
    (qcEtaleSheaf M).obj.map ((sp).map g).op ≫ (tensorIso U M V).hom =
      (tensorIso U M W).hom ≫ qcEtaleTensorMap M g.left.unop (chartStructure_comp U g) := by
  exact paste (qcEtaleSheaf M).obj (structureIso_naturality U g)
    (qcEtaleSectionsIso M (chartStructure_etale U W)).hom
    (qcEtaleSectionsIso M (chartStructure_etale U V)).hom
    (qcEtaleTensorMap M g.left.unop (chartStructure_comp U g))
    (qcEtaleSectionsIso_naturality M (chartStructure_etale U W)
      (chartStructure_etale U V) g.left.unop (chartStructure_comp U g))

variable {R : Type} [CommRing R] (f : Y.obj ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)
local notation "Forms" V:arg => (⋀[relChartRing f V]^n (Ω[relChartRing f V⁄R]))
private def coeff : ModuleCat.{0} A :=
  ModuleCat.of (relChartRing f U) (Forms U)

private def scale (V : Y.obj.AffineEtale) (b : V.left.unop) (x : Forms V) : Forms V :=
  (fun r : relChartRing f V => r • x) b

local notation "M" => coeff U f n
local notation "CR" => relChartRings f

private def pull {V W : Y.obj.AffineEtale} (g : V ⟶ W) :
    Forms W →ₗ[R] Forms V := relativePullback ((CR).map g.op) n

private theorem pull_comp {V W : Y.obj.AffineEtale} (g : V ⟶ W) (k : W ⟶ U) (ω : Forms U) :
    pull f n (g ≫ k) ω = pull f n g (pull f n k ω) :=
  ConcreteCategory.congr_hom (((relChartComplex f (relDeRham R)).X n).map_comp k.op g.op) ω

private theorem exists_tensorComparison
    (hmap : ∀ {D E : (smoothAlgebras R).FullSubcategory} (g : D ⟶ E),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) (V : C) :
    letI := (chartStructure U V).hom.toAlgebra
    ∃ e : AddCommGrpCat.of (V.left.unop ⊗[A] (M)) ≅ AddCommGrpCat.of (Forms ((chartCompose U).obj V)),
      ∀ (b : V.left.unop) (ω : M),
        e.hom (b ⊗ₜ[A] ω) = scale f n ((chartCompose U).obj V) b (pull f n (toChart U V) ω) :=
  relativeForms_iso ((CR).map (toChart U V).op) n (chartStructure_etale U V) (hmap _)

private theorem tensor_ext {D B : CommRingCat.{0}} (u : D ⟶ B)
    (N : ModuleCat.{0} D) {L : Ab}
    (i j : (letI := u.hom.toAlgebra; AddCommGrpCat.of (B ⊗[D] N)) ⟶ L)
    (h : letI := u.hom.toAlgebra
         ∀ (b : B) (ω : N), i (b ⊗ₜ[D] ω) = j (b ⊗ₜ[D] ω)) : i = j := by
  let := u.hom.toAlgebra
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul b ω => exact h b ω
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem pull_scale (hmap : ∀ {D E : (smoothAlgebras R).FullSubcategory} (g : D ⟶ E),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) {V W : Y.obj.AffineEtale} (g : V ⟶ W)
    (b : W.left.unop) (ω : Forms W) :
    pull f n g (scale f n W b ω) = scale f n V (g.left.unop b) (pull f n g ω) :=
  relativePullback_smul ((CR).map g.op) n (hmap _) b ω

local notation "AbForms" V:arg => AddCommGrpCat.of (Forms (Functor.obj (chartCompose U) V))
private def pullAb {V W : C} (g : V ⟶ W) :
    AbForms W ⟶ AbForms V :=
  AddCommGrpCat.ofHom (pull f n ((chartCompose U).map g)).toAddMonoidHom

private theorem tensorComparison_naturality (hmap : ∀ {D E : (smoothAlgebras R).FullSubcategory} (g : D ⟶ E),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) {V W : C} (g : V ⟶ W) :
    qcEtaleTensorMap (M) g.left.unop (chartStructure_comp U g) ≫
        (exists_tensorComparison U f n hmap V).choose.hom =
      (exists_tensorComparison U f n hmap W).choose.hom ≫ pullAb U f n g := by
  refine tensor_ext (chartStructure U W) (M) _ _ fun b ω => ?_
  let := (chartStructure U W).hom.toAlgebra
  let := (chartStructure U V).hom.toAlgebra
  let k := (chartCompose U).map g
  have h := (exists_tensorComparison U f n hmap V).choose_spec (g.left.unop b) ω
  refine h.trans ?_
  have he := congrArg (pull f n k) ((exists_tensorComparison U f n hmap W).choose_spec b ω)
  refine Eq.trans ?_ he.symm
  refine Eq.trans ?_ (pull_scale f n hmap k b (pull f n (toChart U W) ω)).symm
  exact congrArg (scale f n ((chartCompose U).obj V) (g.left.unop b))
    ((congrArg (fun a => pull f n a ω) (toChart_comp U g).symm).trans
      (pull_comp U f n k (toChart U W) ω))

variable {B : Type} [CommRing B] (π : B →+* R)
local notation "res" => ModuleCat.restrictScalars (algebraMap ℤ B)
local notation "forgetZ" => forget₂ (ModuleCat ℤ : Type 1) Ab
local notation "K" => relChartComplex f (relDeRham R ⋙
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars π) (ComplexShape.up ℕ))

private def formsIso (hmap : ∀ {D E : (smoothAlgebras R).FullSubcategory} (g : D ⟶ E),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) :
    (sp).op ⋙ (qcEtaleSheaf (M)).obj ≅ (chartCompose U).op ⋙ (K).X n ⋙ res ⋙ forgetZ :=
  NatIso.ofComponents (fun V =>
    tensorIso U (M) V.unop ≪≫ (exists_tensorComparison U f n hmap V.unop).choose)
    (fun {V W} g => by
      change (qcEtaleSheaf (M)).obj.map ((sp).map g.unop).op ≫
          ((tensorIso U (M) W.unop).hom ≫ _) =
        ((tensorIso U (M) V.unop).hom ≫ _) ≫ pullAb U f n g.unop
      rw [← Category.assoc, tensorIso_naturality, Category.assoc, Category.assoc,
        tensorComparison_naturality U f n hmap])

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Affine étale descent for each term of
relative de Rham, with scalars restricted along any coefficient map. The
hypothesis records the definition of `relDeRhamMap` from Sec9e. -/
theorem quasiIso_relativeForms (hmap : ∀ {D E : (smoothAlgebras R).FullSubcategory} (g : D ⟶ E),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) (V : AffineHypercover (Scheme.Spec.obj U.left)) :
    QuasiIso (rowAugmentation ((chartTest U V).augmentation (K)) n) :=
  quasiIso_chartRow_of_qc U V (K) n (M) (formsIso U f n π hmap).symm

end Masullo.ADII.Scholze.Projectivity
