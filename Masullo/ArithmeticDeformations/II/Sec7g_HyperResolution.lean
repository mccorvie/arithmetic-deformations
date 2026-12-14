module

public import Masullo.ArithmeticDeformations.II.Sec7g_EtaleEvaluation
public import Masullo.ArithmeticDeformations.II.Sec7g_Additive
public import Mathlib.Algebra.Homology.Functor
import Masullo.ArithmeticDeformations.II.Sec7g_HyperResolution_Imports

/-!
# Additive refinement invariance from a complex of étale sheaves

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955, especially 947 and 951).
We implement the additive comparison in the hypercover argument by two
first-quadrant totalizations. Row acyclicity identifies the total of level
sections with sections of the resolution at the identity of the base.
Simplexwise quasi-isomorphisms identify the original diagram's total with
this total of level sections. Both comparisons respect refinement.

The complex of sheaves is an input. The row hypotheses are explicit, as
are the quasi-isomorphisms on the affine components. For a smooth base
`affineComparison` assembles the maps from a single map on the affine basis.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open scoped Simplicial
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] cochainProducts

variable {B : Type} [CommRing B] {X : Scheme.{0}}

section Total

open HomologicalComplex₂ Preadditive
attribute [local instance] ToricPresentation.affineTensorSigns

/- The column comparison for natural degrees is private in GeneralBases §5.
We use its extension by zero on both axes, as in GeneralBases §6c, with
the signs of `additiveTotal`. The extra summands on each integral
antidiagonal are zero. -/
section Columns

open HomologicalComplex StacksDraft.TotalComplexQuasiIso

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]

private theorem total_ι_d (B : HomologicalComplex₂ V upN upN)
    (p q n : ℕ) (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1) :
    B.ιTotal upN p q n h ≫ (B.total upN).d n (n+1) =
      (B.d p (p+1)).f q ≫ B.ιTotal upN (p+1) q (n+1) h₁ +
        ComplexShape.ε₂ upN upN upN (p, q) •
          ((B.X p).d q (q+1) ≫ B.ιTotal upN p (q+1) (n+1) h₂) := by
  rw [HomologicalComplex₂.total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q (n+1) h₁,
    B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) (n+1) h₂]
  exact congrArg (fun x ↦ x + _) (one_smul ℤˣ _)

local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "innerExt" =>
  Functor.mapHomologicalComplex (ComplexShape.embeddingUpNat.extendFunctor V) upN

variable (V) in
private def extendBicomplex :
    HomologicalComplex₂ V upN upN ⥤ HomologicalComplex₂ V upZ upZ :=
  innerExt ⋙ ComplexShape.embeddingUpNat.extendFunctor (CochainComplex V ℤ)

variable (B : HomologicalComplex₂ V upN upN)

private def columnIso (p : ℕ) :
    ((extendBicomplex V).obj B).X (p : ℤ) ≅ (B.X p).extend emb :=
  ((innerExt).obj B).extendXIso emb (i := p) rfl

private def entryIso (p q : ℕ) :
    (((extendBicomplex V).obj B).X (p : ℤ)).X (q : ℤ) ≅ (B.X p).X q :=
  (eval V upZ (q : ℤ)).mapIso (columnIso B p) ≪≫ (B.X p).extendXIso emb (i := q) rfl

private theorem zero_extend_neg {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) (p : ℤ) (hp : p < 0) : IsZero ((K.extend emb).X p) :=
  K.isZero_extend_X emb p (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)

private theorem zero_outer_neg (p : ℤ) (hp : p < 0) : IsZero (((extendBicomplex V).obj B).X p) :=
  zero_extend_neg ((innerExt).obj B) p hp

private theorem zero_inner_neg (p q : ℤ) (hq : q < 0) :
    IsZero ((((extendBicomplex V).obj B).X p).X q) := by
  cases p with
  | negSucc k => exact (eval V upZ q).map_isZero (zero_outer_neg B _ (by omega))
  | ofNat k =>
    apply IsZero.of_iso _ ((eval V upZ q).mapIso (columnIso B k))
    exact zero_extend_neg (B.X k) q hq

private theorem cast_row_d (p p' q : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).obj B).d (p : ℤ) (p' : ℤ)).f (q : ℤ) =
      (B.d p p').f q ≫ (entryIso B p' q).inv := by
  have hd : ((extendBicomplex V).obj B).d (p : ℤ) (p' : ℤ) =
      (columnIso B p).hom ≫ extendMap (B.d p p') emb ≫ (columnIso B p').inv :=
    extend_d_eq ((innerExt).obj B) emb (i := p) (j := p') rfl rfl
  rw [hd, comp_f, comp_f, extendMap_f _ emb (i := q) (i' := (q : ℤ)) rfl]
  simp only [entryIso, Iso.trans_inv, Category.assoc]
  simp only [Functor.mapIso_inv, eval_map, ← comp_f_assoc, Iso.inv_hom_id, id_f,
    Category.id_comp, Iso.inv_hom_id_assoc]

private theorem cast_col_d (p q q' : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).obj B).X (p : ℤ)).d (q : ℤ) (q' : ℤ) =
      (B.X p).d q q' ≫ (entryIso B p q').inv := by
  change ((_ ≫ (columnIso B p).inv.f (q : ℤ)) ≫ _) = _
  rw [Category.assoc, (columnIso B p).inv.comm,
    extend_d_eq (B.X p) emb (i := q) (j := q') (i' := (q : ℤ)) (j' := (q' : ℤ)) rfl rfl]
  simp only [entryIso, Iso.trans_inv, Functor.mapIso_inv, eval_map, Category.assoc,
    Iso.inv_hom_id_assoc]

private def totalCast (n : ℕ) :
    (B.total upN).X n ⟶ (((extendBicomplex V).obj B).total upZ).X (n : ℤ) :=
  B.totalDesc fun p q (h : p + q = n) ↦ (entryIso B p q).inv ≫
    ((extendBicomplex V).obj B).ιTotal upZ p q n (by change (p : ℤ) + q = n; exact_mod_cast h)

@[reassoc] private theorem ι_totalCast (p q n : ℕ) (h : p + q = n) :
    B.ιTotal upN p q n h ≫ totalCast B n = (entryIso B p q).inv ≫
      ((extendBicomplex V).obj B).ιTotal upZ p q n (by change (p : ℤ) + q = n; exact_mod_cast h) :=
  B.ι_totalDesc _ _ _ h

private def castSummand (n : ℕ) (p q : ℤ) (h : p + q = (n : ℤ)) :
    (((extendBicomplex V).obj B).X p).X q ⟶ (B.total upN).X n :=
  match p, q, h with
  | .ofNat i, .ofNat j, hij => (entryIso B i j).hom ≫ B.ιTotal upN i j n (by
      change (i : ℤ) + j = n at hij
      exact_mod_cast hij)
  | .negSucc _, _, _ | .ofNat _, .negSucc _, _ => 0

private def totalCastIso (n : ℕ) :
    (B.total upN).X n ≅ (((extendBicomplex V).obj B).total upZ).X (n : ℤ) where
  hom := totalCast B n
  inv := ((extendBicomplex V).obj B).totalDesc (castSummand B n)
  hom_inv_id := by
    apply total.hom_ext
    intro p q h
    simp only [ι_totalCast_assoc, ι_totalDesc, castSummand, Iso.inv_hom_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply total.hom_ext
    intro p q h
    cases p with
    | negSucc i => exact ((eval V upZ q).map_isZero (zero_outer_neg B _ (by omega))).eq_of_src _ _
    | ofNat i =>
      cases q with
      | negSucc j => exact (zero_inner_neg B _ _ (by omega)).eq_of_src _ _
      | ofNat j =>
        simp only [ι_totalDesc_assoc, castSummand, Category.assoc, ι_totalCast,
          Iso.hom_inv_id_assoc, Category.comp_id]
        rfl

private theorem cast_total_comm (n : ℕ) : totalCast B n ≫
    (((extendBicomplex V).obj B).total upZ).d (n : ℤ) (↑(n+1 : ℕ)) =
      (B.total upN).d n (n+1) ≫ totalCast B (n+1) := by
  let Z := (extendBicomplex V).obj B
  apply total.hom_ext
  intro p q (h : p + q = n)
  have hz₁ : (p + 1 : ℕ) + q = n + 1 := by omega
  have hz₂ : p + (q + 1) = n + 1 := by omega
  have he : ComplexShape.ε₂ upZ upZ upZ ((p : ℤ), (q : ℤ)) = ComplexShape.ε₂ upN upN upN (p,q) := by
    apply Units.ext
    exact Int.coe_negOnePow_natCast p
  rw [ι_totalCast_assoc, ← Category.assoc (B.ιTotal ..), total_ι_d B p q n h hz₁ hz₂]
  rw [total_d, comp_add, Z.ι_D₁, Z.ι_D₂,
    Z.d₁_eq upZ (show (upZ).Rel (p : ℤ) (↑(p+1 : ℕ)) from rfl) (q : ℤ) _
      (show (↑(p+1 : ℕ) : ℤ) + q = ↑(n+1 : ℕ) by exact_mod_cast hz₁),
    Z.d₂_eq upZ (p : ℤ) (show (upZ).Rel (q : ℤ) (↑(q+1 : ℕ)) from rfl) _
      (show (p : ℤ) + ↑(q+1 : ℕ) = ↑(n+1 : ℕ) by exact_mod_cast hz₂), he]
  simp only [show ComplexShape.ε₁ upZ upZ upZ ((p : ℤ),(q : ℤ)) = 1 from rfl,
    one_smul, comp_add, add_comp, Linear.comp_units_smul, Linear.units_smul_comp,
    Category.assoc, ι_totalCast]
  rw [← Category.assoc, cast_row_d, Category.assoc, ← Category.assoc (entryIso B p q).inv,
    cast_col_d, Category.assoc]

private def extendedTotalIsoX : ∀ i : ℤ, ((B.total upN).extend emb).X i ≅
    (((extendBicomplex V).obj B).total upZ).X i
  | .ofNat n => (B.total upN).extendXIso emb (i := n) rfl ≪≫ totalCastIso B n
  | .negSucc k => IsZero.iso
      (zero_extend_neg (B.total upN) (.negSucc k) (by omega))
      (isZero_total_X _ 0 (zero_inner_neg B) (zero_outer_neg B) _ (by omega))

private def extendedTotalIso : (B.total upN).extend emb ≅ ((extendBicomplex V).obj B).total upZ :=
  HomologicalComplex.Hom.isoOfComponents (extendedTotalIsoX B) (by
    rintro (n | k) j rfl
    · change (_ ≫ totalCast B n) ≫ _ = _ ≫ _ ≫ totalCast B (n+1)
      erw [Category.assoc, cast_total_comm B n, extend_d_eq (B.total upN) emb (i := n) (j := n+1)
        (i' := (n : ℤ)) (j' := (↑(n+1 : ℕ))) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · exact (zero_extend_neg (B.total upN) (.negSucc k) (by omega)).eq_of_src _ _)

variable {B} {D : HomologicalComplex₂ V upN upN} (f : B ⟶ D)

private theorem column_naturality (p : ℕ) :
    ((extendBicomplex V).map f).f (p : ℤ) =
      (columnIso B p).hom ≫ extendMap (f.f p) emb ≫ (columnIso D p).inv :=
  extendMap_f ((innerExt).map f) emb (i := p) rfl

@[reassoc] private theorem entry_naturality (p q : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).map f).f (p : ℤ)).f (q : ℤ) =
      (f.f p).f q ≫ (entryIso D p q).inv := by
  rw [column_naturality, comp_f, comp_f, extendMap_f _ emb (i := q) (i' := (q : ℤ)) rfl]
  simp only [entryIso, Iso.trans_inv, Category.assoc, Functor.mapIso_inv, eval_map,
    ← comp_f_assoc, Iso.inv_hom_id, id_f, Category.id_comp, Iso.inv_hom_id_assoc]

private theorem totalCast_naturality (n : ℕ) :
    (total.map f upN).f n ≫ totalCast D n =
      totalCast B n ≫ (total.map ((extendBicomplex V).map f) upZ).f (n : ℤ) := by
  apply total.hom_ext
  intro p q h
  simp only [ιTotal_map_assoc, ι_totalCast, ι_totalCast_assoc, ιTotal_map,
    entry_naturality_assoc]

private theorem extendedTotal_naturality :
    extendMap (total.map f upN) emb ≫ (extendedTotalIso D).hom =
      (extendedTotalIso B).hom ≫ total.map ((extendBicomplex V).map f) upZ := by
  apply HomologicalComplex.hom_ext
  rintro (n | k)
  · change (extendMap _ emb).f (n : ℤ) ≫ _ ≫ totalCast D n =
      (_ ≫ totalCast B n) ≫ _
    rw [extendMap_f _ emb (i := n) (i' := (n : ℤ)) rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, totalCast_naturality]
    rfl
  · exact (zero_extend_neg (B.total upN) (.negSucc k) (by omega)).eq_of_src _ _

/-- Extend by zero along both axes and use the bounded comparison on integer-indexed complexes. -/
private theorem total_quasiIso_of_columns (hf : ∀ p, QuasiIso (f.f p)) :
    QuasiIso (total.map f upN) := by
  have h (p : ℤ) : QuasiIso (((extendBicomplex V).map f).f p) := by
    cases p with
    | ofNat n =>
      change QuasiIso (((extendBicomplex V).map f).f (n : ℤ))
      rw [column_naturality f n]
      have := (quasiIso_extendMap_iff (f.f n) emb).2 (hf n)
      exact quasiIso_comp _ _
    | negSucc k =>
      have := isIso_of_isZero_of_isZero (((extendBicomplex V).map f).f (.negSucc k))
        (zero_outer_neg B (.negSucc k) (by omega)) (zero_outer_neg D (.negSucc k) (by omega))
      infer_instance
  have ht := quasiIso_total_map ((extendBicomplex V).map f) 0
    (zero_inner_neg B) (zero_outer_neg B) (zero_inner_neg D) (zero_outer_neg D) h
  apply (quasiIso_extendMap_iff _ emb).1
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (extendedTotalIso B)
    (extendedTotalIso D) (extendedTotal_naturality f).symm)).2 ht

end Columns

/-- A simplexwise quasi-isomorphism induces a quasi-isomorphism on
the additive total complexes. -/
theorem quasiIso_additiveTotal_map
    {D E : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ} (a : D ⟶ E)
    (ha : ∀ p, QuasiIso (a.app p)) : QuasiIso ((additiveTotal B).map a) :=
  total_quasiIso_of_columns ((AlgebraicTopology.alternatingCofaceMapComplex _).map a)
    (fun p => ha ⦋p⦌)

end Total

section Products

/-- Products of modules are exact. Apply this to the short complex
computing cohomology in each natural degree. -/
private theorem quasiIso_product {ι : Type} {K L : ι → CochainComplex (ModuleCat.{0} B) ℕ}
    (f : ∀ i, K i ⟶ L i) (hf : ∀ i, QuasiIso (f i)) : QuasiIso (Limits.Pi.map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} B) upN n
  have := Stacks.DerivedProducts.preservesLimitsOfShape_shortComplexHomologyFunctor
    (A := ModuleCat.{0} B) (I := ι)
  have : PreservesLimitsOfShape (Discrete ι) H :=
    comp_preservesLimitsOfShape (HomologicalComplex.shortComplexFunctor _ upN n)
      (ShortComplex.homologyFunctor _)
  have : ∀ i, IsIso (H.map (f i)) := fun i =>
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((hf i).quasiIsoAt n)
  have : IsIso (H.map (Limits.Pi.map f) ≫ piComparison H L) := by
    rw [← Stacks.DerivedProducts.piComparison_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right (H.map (Limits.Pi.map f)) (piComparison H L)

end Products

variable (J : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ)

/-- Paper: Theorem 7.3.1, p. 16. The sheaf of complexes obtained by
evaluating every term and differential. The sheaf condition is tested
degreewise, so chart evaluation applies directly to this sheaf. -/
@[expose] def sectionSheaf : Sheaf X.smallEtaleTopology (CochainComplex (ModuleCat.{0} B) ℕ) where
  obj := (((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B)).mapHomologicalComplex
    upN).obj J).asFunctor
  property := by
    refine (Presheaf.isSheaf_iff_isLimit _ _).2 fun T S hS => ⟨?_⟩
    exact HomologicalComplex.isLimitOfEval _ _ fun q =>
      ((Presheaf.isSheaf_iff_isLimit _ _).1 (J.X q).property S hS).some

/-- Evaluation of the coefficient complex at the identity étale object of the base. -/
@[expose] def baseSections : CochainComplex (ModuleCat.{0} B) ℕ :=
  (sectionSheaf J).obj.obj (op (Scheme.Etale.mk (𝟙 X)))

/-- The base complex agrees with degreewise evaluation at the terminal object. -/
theorem baseSections_eq :
    baseSections J =
      ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B) ⋙
        (evaluation _ _).obj (op (Scheme.Etale.mk (𝟙 X)))).mapHomologicalComplex upN).obj J := rfl

/-- Paper: Theorem 7.3.1, p. 16. The sections of the coefficient complex on
the realized levels of the hypercover, with the cosimplicial pullbacks. -/
@[expose] def levelSections (U : AffineHypercover X) :
    SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ :=
  (levels U).rightOp ⋙ (sectionSheaf J).obj

/-- In a fixed cochain degree, a simplex operator acts by sheaf restriction. -/
theorem levelSections_map_f (U : AffineHypercover X) {a b : SimplexCategory} (g : a ⟶ b)
    (q : ℕ) :
    ((levelSections J U).map g).f q = (J.X q).obj.map ((levels U).map g.op).op := rfl

/-- The differential is that of the sheaf complex evaluated on the whole level. -/
theorem levelSections_d (U : AffineHypercover X) (a : SimplexCategory) (q r : ℕ) :
    ((levelSections J U).obj a).d q r = (J.d q r).hom.app (op ((levels U).obj (op a))) := rfl

/-- The unique map to the terminal étale object is given by the original
augmentation of the realized simplicial scheme. -/
@[expose] def levelToBase (U : AffineHypercover X) (a : SimplexCategory) :
    (levels U).obj (op a) ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk (U.augmentation.app (op a)) (Category.comp_id _)

/-- Paper: Theorem 7.3.1, p. 16. Pullback of sections from the base to every level. -/
@[expose] def sectionsAugmentation (U : AffineHypercover X) :
    (Functor.const SimplexCategory).obj (baseSections J) ⟶ levelSections J U where
  app a := (sectionSheaf J).obj.map (levelToBase U a).op
  naturality a b g := by
    have h : (levels U).map g.op ≫ levelToBase U a = levelToBase U b :=
      MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w _)
    exact (Category.id_comp _).trans
      ((congrArg (fun k => (sectionSheaf J).obj.map k.op) h.symm).trans
        ((sectionSheaf J).obj.map_comp (levelToBase U a).op ((levels U).map g.op).op))

/-- Each component of the augmentation is the restriction of one sheaf. -/
theorem sectionsAugmentation_app_f (U : AffineHypercover X) (a : SimplexCategory) (q : ℕ) :
    ((sectionsAugmentation J U).app a).f q = (J.X q).obj.map (levelToBase U a).op := rfl

/-- In degree zero the horizontal row map is restriction to the zeroth level. -/
theorem rowAugmentation_sections_f_zero (U : AffineHypercover X) (q : ℕ) :
    (rowAugmentation (sectionsAugmentation J U) q).f 0 =
      (J.X q).obj.map (levelToBase U ⦋0⦌).op :=
  rowAugmentation_f_zero _ _

section Refinement

variable {U V W : AffineHypercover X}

/-- Paper: Theorem 7.3.1, p. 16. The map of cosimplicial complexes given
by restriction along a refinement over the base. -/
@[expose] def levelSectionsMap (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    levelSections J V ⟶ levelSections J U :=
  Functor.whiskerRight (levelsMap f hf).rightOp (sectionSheaf J).obj

/-- The map on sections uses the actual realized family map at every level. -/
theorem levelSectionsMap_app_f (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation)
    (a : SimplexCategory) (q : ℕ) :
    ((levelSectionsMap J f hf).app a).f q =
      (J.X q).obj.map ((levelsMap f hf).app (op a)).op := rfl

/-- Identity refinements act by the identity. -/
theorem levelSectionsMap_id (U : AffineHypercover X) :
    levelSectionsMap J (𝟙 U.U) (by rw [Functor.whiskerRight_id', Category.id_comp]) =
      𝟙 (levelSections J U) := by
  rw [levelSectionsMap, levelsMap_id, NatTrans.rightOp_id, Functor.whiskerRight_id']
  rfl

/-- Pullback reverses composition of refinements. -/
theorem levelSectionsMap_comp (f : U.U ⟶ V.U) (g : V.U ⟶ W.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation)
    (hg : Functor.whiskerRight g realizeFamily ≫ W.augmentation = V.augmentation) :
    levelSectionsMap J (f ≫ g) (by rw [Functor.whiskerRight_comp, Category.assoc, hg, hf]) =
      levelSectionsMap J g hg ≫ levelSectionsMap J f hf := by
  rw [levelSectionsMap, levelsMap_comp f g hf hg, NatTrans.rightOp_comp, Functor.whiskerRight_comp]
  rfl

/-- The two restrictions from the base agree over every simplex. -/
theorem sectionsAugmentation_refinement (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    sectionsAugmentation J V ≫ levelSectionsMap J f hf = sectionsAugmentation J U := by
  apply NatTrans.ext
  funext a
  have h : (levelsMap f hf).app (op a) ≫ levelToBase V a = levelToBase U a :=
    MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w _)
  exact ((sectionSheaf J).obj.map_comp (levelToBase V a).op
    ((levelsMap f hf).app (op a)).op).symm.trans
    (congrArg (fun k => (sectionSheaf J).obj.map k.op) h)

/-- The total edge map is invariant under pullback to a refinement over the same base. -/
theorem totalAugmentation_refinement (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    totalAugmentation (sectionsAugmentation J V) ≫ (additiveTotal B).map (levelSectionsMap J f hf) =
      totalAugmentation (sectionsAugmentation J U) := by
  refine (totalAugmentation_naturality _ _ (𝟙 (baseSections J)) _ ?_).trans (Category.id_comp _)
  rw [CategoryTheory.Functor.map_id, Category.id_comp, sectionsAugmentation_refinement]

/-- Paper: Theorem 7.3.1, p. 16. Row acyclicity on both hypercovers makes
the comparison of total complexes of sections a quasi-isomorphism. -/
theorem quasiIso_levelSectionsMap (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation)
    (hU : ∀ q, QuasiIso (rowAugmentation (sectionsAugmentation J U) q))
    (hV : ∀ q, QuasiIso (rowAugmentation (sectionsAugmentation J V) q)) :
    QuasiIso ((additiveTotal B).map (levelSectionsMap J f hf)) := by
  have := totalAugmentation_quasiIso _ hV
  rw [← quasiIso_iff_comp_left (totalAugmentation (sectionsAugmentation J V)),
    totalAugmentation_refinement]
  exact totalAugmentation_quasiIso _ hU

/-- Paper: Theorem 7.3.1, p. 16. A compatible pair of simplexwise
quasi-isomorphisms to the level sections transfers refinement invariance
to the original cosimplicial diagrams. -/
theorem quasiIso_refinement_of_comparison (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation)
    (hU : ∀ q, QuasiIso (rowAugmentation (sectionsAugmentation J U) q))
    (hV : ∀ q, QuasiIso (rowAugmentation (sectionsAugmentation J V) q))
    {D E : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ} (g : E ⟶ D)
    (aU : D ⟶ levelSections J U) (aV : E ⟶ levelSections J V)
    (haU : ∀ p, QuasiIso (aU.app p)) (haV : ∀ p, QuasiIso (aV.app p))
    (comm : g ≫ aU = aV ≫ levelSectionsMap J f hf) :
    QuasiIso ((additiveTotal B).map g) := by
  have := quasiIso_additiveTotal_map aU haU
  have := quasiIso_additiveTotal_map aV haV
  have := quasiIso_levelSectionsMap J f hf hU hV
  rw [← quasiIso_iff_comp_right _ ((additiveTotal B).map aU), ← Functor.map_comp, comm,
    Functor.map_comp]
  exact quasiIso_comp _ _

end Refinement

section Rows

open AlgebraicTopology

/-- The differential of a horizontal row is the alternating sum of the
restrictions for the individual coefficient sheaf. -/
private theorem rowSections_d (U : AffineHypercover X) (q n : ℕ) :
    ((additiveBicomplex (levelSections J U)).flip.X q).d n (n+1) =
      ((alternatingCofaceMapComplex _).obj ((levels U).rightOp ⋙ (J.X q).obj)).d n (n+1) := by
  let D := levelSections J U
  change (CochainComplex.of.d _ (AlternatingCofaceMapComplex.objD D) n (n+1)).f q =
    CochainComplex.of.d _ (AlternatingCofaceMapComplex.objD ((levels U).rightOp ⋙ (J.X q).obj))
      n (n+1)
  rw [CochainComplex.of_d, CochainComplex.of_d, AlternatingCofaceMapComplex.objD]
  exact (map_sum (HomologicalComplex.Hom.fAddMonoidHom
    (C₁ := D.obj ⦋n⦌) (C₂ := D.obj ⦋n + 1⦌) q)
    (fun i : Fin (n+2) => (-1 : ℤ) ^ i.val • D.map (SimplexCategory.δ i)) Finset.univ).trans rfl

/-- Paper: Theorem 7.3.1, p. 16. Identify a row of the double complex
with the cochains of just one sheaf on the realized levels. -/
def rowSectionsIso (U : AffineHypercover X) (q : ℕ) :
    (additiveBicomplex (levelSections J U)).flip.X q ≅
      (alternatingCofaceMapComplex _).obj ((levels U).rightOp ⋙ (J.X q).obj) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro n _ rfl
    exact (Category.id_comp _).trans ((rowSections_d J U q n).symm.trans
      (Category.comp_id _).symm))

/-- The row hypothesis may be verified using any single-sheaf augmentation
whose degree-zero map is restriction to level zero. -/
theorem quasiIso_rowAugmentation_iff (U : AffineHypercover X) (q : ℕ)
    (a : (CochainComplex.single₀ (ModuleCat B)).obj
        ((J.X q).obj.obj (op (Scheme.Etale.mk (𝟙 X)))) ⟶
      (alternatingCofaceMapComplex _).obj ((levels U).rightOp ⋙ (J.X q).obj))
    (ha : a.f 0 = (J.X q).obj.map (levelToBase U ⦋0⦌).op) :
    QuasiIso (rowAugmentation (sectionsAugmentation J U) q) ↔ QuasiIso a := by
  have he : rowAugmentation (sectionsAugmentation J U) q ≫ (rowSectionsIso J U q).hom = a := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, rowAugmentation_sections_f_zero, ha]
    exact Category.comp_id _
  rw [← quasiIso_iff_comp_right _ (rowSectionsIso J U q).hom, he]
  rfl

end Rows

section Affine

variable {F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}

/-- Paper: Theorem 7.3.1, p. 16. For a product diagram, check a comparison
at a simplex by restricting to each affine component. The index set may
be empty or infinite. -/
theorem quasiIso_app_of_chart_maps (U : AffineHypercover X)
    (a : U.U.rightOp ⋙ onFamilies F ⟶ levelSections J U) (p : SimplexCategory)
    (c : ∀ i : (U.U.obj (op p)).I, F.obj ((U.U.obj (op p)).obj i).unop ⟶
      (sectionSheaf J).obj.obj (op ((Scheme.AffineEtale.Spec X).obj
        ((chartFamily U (op p)).obj i))))
    (hc : ∀ i, QuasiIso (c i))
    (ha : ∀ i, a.app p ≫ (sectionSheaf J).obj.map (chartι U (op p) i).op =
      Pi.π (fun j => F.obj ((U.U.obj (op p)).obj j).unop) i ≫ c i) :
    QuasiIso (a.app p) := by
  have he : a.app p ≫ (chartEvaluationIso U (sectionSheaf J)).hom.app p = Limits.Pi.map c := by
    apply Pi.hom_ext
    intro i
    erw [Category.assoc, chartEvaluationIso_hom_π, Pi.map_π]
    exact ha i
  apply (quasiIso_iff_comp_right _ ((chartEvaluationIso U (sectionSheaf J)).hom.app p)).mp
  erw [he]
  exact quasiIso_product c hc

end Affine

section SmoothBase

variable {Y : smoothSchemes.FullSubcategory}
    {F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    {I : CochainComplex (Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B)) ℕ}
    (α : chartComplex Y F ⟶ ((restrictCharts Y B).mapHomologicalComplex upN).obj I)

/-- A map from the original chart complex to the restriction of a resolution
gives a cochain map on every affine étale chart, natural in the chart. -/
@[expose] def chartComparison :
    chartRings Y ⋙ F ⟶ (Scheme.AffineEtale.Spec Y.obj).op ⋙ (sectionSheaf I).obj :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex.map α

/-- The cochain map on each chart uses the given components in every degree. -/
theorem chartComparison_app_f (T : Y.obj.AffineEtaleᵒᵖ) (q : ℕ) :
    ((chartComparison α).app T).f q = (α.f q).app T := rfl

/-- Paper: Theorem 7.3.1, p. 16. Assemble the comparisons on affines by
taking products and gluing the resulting sections on each disjoint union. -/
def affineComparison (U : AffineHypercover Y.obj) :
    U.U.rightOp ⋙ onFamilies F ⟶ levelSections I U :=
  (chartProducts U _).map (chartComparison α) ≫ (chartEvaluationIso U (sectionSheaf I)).inv

/-- Under evaluation on the components the comparison is precisely the
map of products. -/
theorem affineComparison_chartIso (U : AffineHypercover Y.obj) :
    affineComparison α U ≫ (chartEvaluationIso U (sectionSheaf I)).hom =
      (chartProducts U _).map (chartComparison α) := by
  erw [affineComparison, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Restriction of the glued comparison recovers the prescribed cochain
map on the corresponding affine component. -/
theorem affineComparison_chart (U : AffineHypercover Y.obj) (p : SimplexCategory)
    (i : (U.U.obj (op p)).I) :
    (affineComparison α U).app p ≫ (sectionSheaf I).obj.map (chartι U (op p) i).op =
      Pi.π (fun j => F.obj ((U.U.obj (op p)).obj j).unop) i ≫
        (chartComparison α).app (op ((chartFamily U (op p)).obj i)) := by
  erw [← chartEvaluationIso_hom_π, ← Category.assoc]
  erw [← NatTrans.comp_app, affineComparison_chartIso]
  exact Pi.map_π (fun j => (chartComparison α).app (op ((chartFamily U (op p)).obj j))) i

/-- In degree `q` the chart evaluation of the comparison is the product
of the maps of presheaves `α.f q`, after projecting the product complex. -/
theorem affineComparison_chartEvaluation (U : AffineHypercover Y.obj)
    (p : SimplexCategory) (q : ℕ) :
    ((affineComparison α U).app p).f q ≫ ((chartEvaluationNatIso Y U B).hom.app (I.X q)).app p =
      (onFamiliesComparison F (HomologicalComplex.eval _ upN q)).app (op (U.U.obj (op p))) ≫
        ((chartProducts U _).map (α.f q)).app p := by
  apply Pi.hom_ext
  intro i
  let K := fun j => F.obj ((U.U.obj (op p)).obj j).unop
  change (((affineComparison α U).app p).f q ≫ (chartEvaluationIso U (I.X q)).hom.app p) ≫ _ =
    (piComparison (HomologicalComplex.eval _ upN q) K ≫
      Limits.Pi.map (fun j => (α.f q).app (op ((chartFamily U (op p)).obj j)))) ≫ _
  erw [Category.assoc, chartEvaluationIso_hom_π, Category.assoc (piComparison _ K),
    Pi.map_π, ← Category.assoc (piComparison _ K), piComparison_comp_π]
  exact congrArg (fun g => g.f q) (affineComparison_chart α U p i)

/-- Paper: Theorem 7.3.1, p. 16. The comparison constructed on the affine
basis commutes with every refinement over the base. -/
theorem affineComparison_refinement {U V : AffineHypercover Y.obj} (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    Functor.whiskerRight f.rightOp (onFamilies F) ≫ affineComparison α U =
      affineComparison α V ≫ levelSectionsMap I f hf := by
  apply (cancel_mono (chartEvaluationIso U (sectionSheaf I)).hom).mp
  erw [Category.assoc, affineComparison_chartIso, Category.assoc (affineComparison α V),
    levelSectionsMap, chartEvaluationIso_refinement, ← Category.assoc (affineComparison α V),
    affineComparison_chartIso]
  exact ((chartProductsMap _ f hf).naturality (chartComparison α)).symm

/-- A quasi-isomorphism on each component suffices for the comparison on
the entire realized level. -/
theorem quasiIso_affineComparison_app (U : AffineHypercover Y.obj) (p : SimplexCategory)
    (hα : ∀ i, QuasiIso ((chartComparison α).app (op ((chartFamily U (op p)).obj i)))) :
    QuasiIso ((affineComparison α U).app p) :=
  quasiIso_app_of_chart_maps I U (affineComparison α U) p _ hα (affineComparison_chart α U p)

/-- Paper: Theorem 7.3.1, p. 16. For an affine functor compared to a
resolution on the affine basis, row acyclicity and quasi-isomorphisms
on the component charts imply additive invariance under refinement. -/
theorem quasiIso_additivePullback_of_chartComparison {U V : AffineHypercover Y.obj}
    (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation)
    (hU : ∀ q, QuasiIso (rowAugmentation (sectionsAugmentation I U) q))
    (hV : ∀ q, QuasiIso (rowAugmentation (sectionsAugmentation I V) q))
    (haU : ∀ p i, QuasiIso ((chartComparison α).app (op ((chartFamily U (op p)).obj i))))
    (haV : ∀ p i, QuasiIso ((chartComparison α).app (op ((chartFamily V (op p)).obj i)))) :
    QuasiIso (additivePullback F f) :=
  quasiIso_refinement_of_comparison I f hf hU hV (Functor.whiskerRight f.rightOp (onFamilies F))
    (affineComparison α U) (affineComparison α V)
    (fun p => quasiIso_affineComparison_app α U p (haU p))
    (fun p => quasiIso_affineComparison_app α V p (haV p))
    (affineComparison_refinement α f hf)

end SmoothBase

end Masullo.ADII.Descent.EtaleNerve
