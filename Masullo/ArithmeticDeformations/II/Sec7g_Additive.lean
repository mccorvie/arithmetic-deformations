module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Core
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Masullo.GeneralBases.Sec5
import Masullo.ArithmeticDeformations.II.Sec7g_Reduction
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! §I.3.2.1. The ordinary additive hypercover complex, its affine
augmentation, and reduction of the comparison to individual form degrees. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open AlgebraicTopology HomologicalComplex₂ Preadditive
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] ToricPresentation.affineTensorSigns

section Total

variable {R : Type} [CommRing R]
    {K : CochainComplex (ModuleCat.{0} R) ℕ}
    {D E : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ}

/-- Paper: Theorem I.3.2.1.4, p. 84. Take alternating cofaces in the
hypercover direction. The second degree is the coefficient degree. -/
@[expose] def additiveBicomplex (D : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ) :
    HomologicalComplex₂ (ModuleCat.{0} R) upN upN :=
  (alternatingCofaceMapComplex _).obj D

/-- Paper: Theorem I.3.2.1.4, p. 84. The simple complex in the first
quadrant with vertical sign `(-1)^p` in hypercover degree `p`. -/
@[expose] def additiveTotal (R : Type) [CommRing R] :
    (SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ) ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  alternatingCofaceMapComplex _ ⋙ totalFunctor _ upN upN upN

variable (a : (Functor.const SimplexCategory).obj K ⟶ D)

private theorem aug_closed :
    a.app ⦋0⦌ ≫ (additiveBicomplex D).d 0 1 = 0 := by
  have eq (i : Fin 2) : a.app ⦋0⦌ ≫ D.map (SimplexCategory.δ i) = a.app ⦋1⦌ :=
    (a.naturality (SimplexCategory.δ i)).symm.trans (Category.id_comp _)
  change a.app ⦋0⦌ ≫ (∑ i : Fin 2, (-1 : ℤ) ^ i.val • D.map (SimplexCategory.δ i)) = 0
  simp only [Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul, comp_add, comp_neg,
    eq, add_neg_cancel]

private theorem aug_closed_f (q : ℕ) :
    (a.app ⦋0⦌).f q ≫ ((additiveBicomplex D).flip.X q).d 0 1 = 0 :=
  congrArg (fun f => f.f q) (aug_closed a)

/-- The horizontal augmentation in one coefficient degree. For de Rham
coefficients this is precisely the map to the alternating complex of forms. -/
def rowAugmentation (q : ℕ) :
    (CochainComplex.single₀ (ModuleCat R)).obj (K.X q) ⟶ (additiveBicomplex D).flip.X q :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨(a.app ⦋0⦌).f q, aug_closed_f a q⟩

/-- In hypercover degree zero the row map is the original cochain component. -/
theorem rowAugmentation_f_zero (q : ℕ) :
    (rowAugmentation a q).f 0 = (a.app ⦋0⦌).f q :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private def rowMap :
    ((CochainComplex.single₀ (ModuleCat R)).mapHomologicalComplex upN).obj K ⟶
      (additiveBicomplex D).flip where
  f := rowAugmentation a
  comm' := by
    rintro p _ rfl
    apply HomologicalComplex.from_single_hom_ext
    change (rowAugmentation a p ≫ (additiveBicomplex D).flip.d p (p+1)).f 0 =
      ((CochainComplex.single₀ _).map (K.d p (p+1)) ≫ rowAugmentation a (p+1)).f 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, rowAugmentation_f_zero,
      rowAugmentation_f_zero, CochainComplex.single₀_map_f_zero]
    exact (a.app ⦋0⦌).comm p (p+1)

private theorem edge_d (B : HomologicalComplex₂ (ModuleCat.{0} R) upN upN) (q : ℕ) :
    B.ιTotal upN 0 q q (Nat.zero_add q) ≫ (B.total upN).d q (q+1) =
      (B.d 0 1).f q ≫ B.ιTotal upN 1 q (q+1) (Nat.add_comm _ _) +
        (B.X 0).d q (q+1) ≫ B.ιTotal upN 0 (q+1) (q+1) (Nat.zero_add _) := by
  rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel 0 1 from rfl) q (q+1) (Nat.add_comm _ _),
    B.d₂_eq upN 0 (show (upN).Rel q (q+1) from rfl) (q+1) (Nat.zero_add _)]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ) ^ (0 : ℕ)) • _ = _
  rw [pow_zero, one_smul, one_smul]

/-- Paper: Theorem I.3.2.1.4, p. 84. The actual edge cochain map of an
augmented diagram, with no choice of a map in the derived category. -/
def totalAugmentation : K ⟶ (additiveTotal R).obj D :=
  CochainComplex.ofHom
    (fun q => (a.app ⦋0⦌).f q ≫ (additiveBicomplex D).ιTotal upN 0 q q (Nat.zero_add q))
    (fun q => by
      have h : (a.app ⦋0⦌).f q ≫ ((additiveBicomplex D).d 0 1).f q = 0 := aug_closed_f a q
      have hh : (a.app ⦋0⦌).f q ≫ ((additiveBicomplex D).X 0).d q (q+1) =
          K.d q (q+1) ≫ (a.app ⦋0⦌).f (q+1) := (a.app ⦋0⦌).comm q (q+1)
      symm
      erw [Category.assoc, edge_d (additiveBicomplex D), comp_add, ← Category.assoc, h,
        zero_comp, zero_add, ← Category.assoc, hh, Category.assoc])

/-- Paper: Theorem I.3.2.1.4, p. 84. Descent degree by degree in the
coefficients suffices for descent of the complex. -/
theorem totalAugmentation_quasiIso (h : ∀ q, QuasiIso (rowAugmentation a q)) :
    QuasiIso (totalAugmentation a) := by
  apply AffineCris.quasiIso_of_columnEdge K (B := additiveBicomplex D) (rowMap a) h
  intro q
  rw [show ((rowMap a).f q).f 0 = _ from rowAugmentation_f_zero a q]
  rfl

/-- The augmentation lands in the summand of outer degree zero. -/
theorem totalAugmentation_f (q : ℕ) :
    (totalAugmentation a).f q =
      (a.app ⦋0⦌).f q ≫ (additiveBicomplex D).ιTotal upN 0 q q (Nat.zero_add q) := by rfl

/-- A morphism of augmented diagrams acts on the simple complexes by
the map induced by its outer components. -/
theorem totalAugmentation_naturality {L : CochainComplex (ModuleCat.{0} R) ℕ}
    (b : (Functor.const SimplexCategory).obj L ⟶ E) (f : K ⟶ L) (g : D ⟶ E)
    (he : a ≫ g = (Functor.const SimplexCategory).map f ≫ b) :
    totalAugmentation a ≫ (additiveTotal R).map g = f ≫ totalAugmentation b := by
  apply HomologicalComplex.hom_ext
  intro q
  have h : (a.app ⦋0⦌).f q ≫ (g.app ⦋0⦌).f q = f.f q ≫ (b.app ⦋0⦌).f q :=
    congrArg (fun u => u.f q) (NatTrans.congr_app he ⦋0⦌)
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    totalAugmentation_f, totalAugmentation_f, Category.assoc]
  let m : additiveBicomplex D ⟶ additiveBicomplex E := (alternatingCofaceMapComplex _).map g
  exact (congrArg (_ ≫ ·) (ιTotal_map _ _ m upN 0 q q (Nat.zero_add q))).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _)))

end Total

/-- Degreewise small products exist in the coefficient complex categories. -/
theorem cochainProducts {R : Type} [CommRing R] :
    HasProducts.{0} (CochainComplex (ModuleCat.{0} R) ℕ) :=
  ⟨fun _ => inferInstance⟩

attribute [local instance] cochainProducts

section Comparison

variable {C D : Type*} [Category* C] [Category* D] [HasProducts.{0} C] [HasProducts.{0} D]
    (F : Sm ⥤ C) (G : C ⥤ D)

/-- Compare applying a functor to the product with taking the product
after applying the functor. The comparison is natural for all family maps. -/
@[expose] def onFamiliesComparison : onFamilies F ⋙ G ⟶ onFamilies (F ⋙ G) where
  app V := piComparison G (fun i => F.obj (V.unop.obj i).unop)
  naturality V W f := by
    refine Pi.hom_ext (f := fun i => G.obj (F.obj (W.unop.obj i).unop)) _ _ fun i => ?_
    change (G.map ((onFamilies F).map f.unop.op) ≫ piComparison G _) ≫ _ =
      (piComparison G _ ≫ (onFamilies (F ⋙ G)).map f.unop.op) ≫ _
    erw [Category.assoc, piComparison_comp_π, ← G.map_comp, onFamilies_map_π,
      G.map_comp, Category.assoc, onFamilies_map_π, ← Category.assoc, piComparison_comp_π]
    rfl

/-- Applying the product comparison to the augmentation recovers the
augmentation for the composite functor, with no preservation hypothesis. -/
theorem augmentFamilies_comparison (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (a : SimplexCategory) :
    G.map ((augmentFamilies F A U).app a) ≫
      (onFamiliesComparison F G).app (op (U.U.obj (op a))) = (augmentFamilies (F ⋙ G) A U).app a := by
  let V := U.U.obj (op a)
  refine Pi.hom_ext (f := fun i => G.obj (F.obj (V.obj i).unop)) _ _ fun i => ?_
  change (G.map _ ≫ piComparison G (fun j => F.obj (V.obj j).unop)) ≫ _ = _
  erw [Category.assoc, piComparison_comp_π, ← G.map_comp, augmentFamilies_π, augmentFamilies_π]
  rfl

variable {F}

/-- The map on products induced by a change of coefficients on all affines. -/
@[expose] def onFamiliesMap {H : Sm ⥤ C} (τ : F ⟶ H) : onFamilies F ⟶ onFamilies H :=
  (FormalCoproduct.evalOp _ _).map
    (Functor.whiskerLeft (opOpEquivalence _).functor τ)

/-- A change of coefficients on smooth affines acts on the entire cone,
including the specified augmentation. -/
theorem augmentFamilies_map {H : Sm ⥤ C} (τ : F ⟶ H) (A : Sm)
    (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
    augmentFamilies F A U ≫ Functor.whiskerLeft U.U.rightOp (onFamiliesMap τ) =
      (Functor.const SimplexCategory).map (τ.app A) ≫ augmentFamilies H A U := by
  apply NatTrans.ext
  funext a
  let V := U.U.obj (op a)
  refine Pi.hom_ext (f := fun i => H.obj (V.obj i).unop) _ _ fun i => ?_
  change ((augmentFamilies F A U).app a ≫ Limits.Pi.map (fun j : V.I => τ.app (V.obj j).unop)) ≫ _ =
    (τ.app A ≫ (augmentFamilies H A U).app a) ≫ _
  erw [Category.assoc, Pi.map_π, ← Category.assoc, augmentFamilies_π, Category.assoc,
    augmentFamilies_π, τ.naturality]

end Comparison

section Coefficients

local notation "red" => Functor.mapHomologicalComplex (ModuleCat.extendScalars completedBaseAug) upN

/-- Paper: Theorem I.3.2.1.4, p. 84. Normalizing the original algebra cone
and then projecting to the cochain products gives the cochain cone. -/
theorem normalize_affineAugmentation (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (a : SimplexCategory) :
    normalizeMap ((affineAugmentation A U).app a) ≫
      (onFamiliesComparison commonFunctor normalization).app (op (U.U.obj (op a))) =
        (augmentFamilies cochains A U).app a :=
  augmentFamilies_comparison commonFunctor normalization A U a

/-- Paper: Theorem I.3.2.1.4, p. 84. The canonical product comparison for
reduction to the special fibre is invertible, even for infinite families. -/
theorem reducedFamilies_isIso : IsIso (onFamiliesComparison cochains red) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro V
  exact reduction_cochain_product_isIso completedBaseAug (algebraMap S Sh h)
    specialFibre_quotient.1 specialFibre_quotient.2 (fun i => cochains.obj (V.unop.obj i).unop)

/-- Paper: Theorem I.3.2.1.4, p. 84. Reducing the augmentation gives exactly
the augmentation of the reduced diagram under this product comparison. -/
theorem reduce_augmentation (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (a : SimplexCategory) :
    (red).map ((augmentFamilies cochains A U).app a) ≫
      (onFamiliesComparison cochains red).app (op (U.U.obj (op a))) =
        (augmentFamilies reduced A U).app a :=
  augmentFamilies_comparison cochains red A U a

end Coefficients

section Pullback

variable {R : Type} [CommRing R] (F : Sm ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
    {A : Sm} {U V : SimplicialObject (FormalCoproduct.{0} Aff)}

/-- Paper: Theorem I.3.2.1.4, p. 84. The additive hypercover calculation
with products of the individual coefficient complexes. -/
@[expose] def additiveSections (U : SimplicialObject (FormalCoproduct.{0} Aff)) :=
  (additiveTotal R).obj (U.rightOp ⋙ onFamilies F)

/-- Each simplicial family map induces the pullback on the simple complex. -/
@[expose] def additivePullback (g : U ⟶ V) : additiveSections F V ⟶ additiveSections F U :=
  (additiveTotal R).map (Functor.whiskerRight g.rightOp (onFamilies F))

/-- The affine edge map to additive sections is natural under refinements. -/
theorem additive_refinement
    {U V : AffineHypercover (Scheme.Spec.obj (op A.obj))} (g : U.U ⟶ V.U)
    (hcomm : Functor.whiskerRight g realizeFamily ≫ V.augmentation = U.augmentation) :
    totalAugmentation (augmentFamilies F A V) ≫ additivePullback F g =
      totalAugmentation (augmentFamilies F A U) := by
  have h := totalAugmentation_naturality (augmentFamilies F A V) (augmentFamilies F A U)
    (𝟙 (F.obj A)) (Functor.whiskerRight g.rightOp (onFamilies F)) (by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact augmentFamilies_refinement F g hcomm)
  exact h.trans (Category.id_comp _)

/-- The form-degree comparisons on two covers of the same affine
already give the additive refinement map as a quasi-isomorphism. -/
theorem additive_refinement_of_rows
    {U V : AffineHypercover (Scheme.Spec.obj (op A.obj))} (g : U.U ⟶ V.U)
    (hcomm : Functor.whiskerRight g realizeFamily ≫ V.augmentation = U.augmentation)
    (hu : ∀ q, QuasiIso (rowAugmentation (augmentFamilies F A U) q))
    (hv : ∀ q, QuasiIso (rowAugmentation (augmentFamilies F A V) q)) :
    QuasiIso (additivePullback F g) := by
  have := totalAugmentation_quasiIso _ hv
  have : QuasiIso (totalAugmentation (augmentFamilies F A V) ≫ additivePullback F g) := by
    rw [additive_refinement F g hcomm]
    exact totalAugmentation_quasiIso _ hu
  exact quasiIso_of_comp_left (totalAugmentation (augmentFamilies F A V)) _

end Pullback

section Reduction

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "Ih" => Ideal.span {algebraMap S Sh h}
local notation "red" => Functor.mapHomologicalComplex (ModuleCat.extendScalars completedBaseAug) upN
local notation "Qz" =>
  (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat ℤ) ⋙ DerivedCategory.Q)

private theorem Qz_iso_iff {K L : CochainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ L) :
    IsIso ((Qz).map f) ↔ QuasiIso f :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).trans
    (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat)

private theorem quasiIso_of_comparison
    {K L M N : CochainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ L) (g : M ⟶ N)
    (i : (Qz).obj K ≅ (Qz).obj M) (j : (Qz).obj L ≅ (Qz).obj N)
    (h : (Qz).map f ≫ j.hom = i.hom ≫ (Qz).map g) (hg : QuasiIso g) :
    QuasiIso f := by
  have := (Qz_iso_iff g).mpr hg
  rw [← Qz_iso_iff, ← isIso_comp_right_iff _ j.hom, h]
  infer_instance

/-- Paper: Theorem I.3.2.1.4, p. 84. Reduction to the ordinary hypercover
augmentation for each individual sheaf of forms. The special-fibre comparison
must carry the actual augmentation to the edge map, in the derived category. -/
theorem diagonalAugmentation_quasiIso_of_forms (A : Sm)
    (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (hcA : IsDerivedComplete Ih
      (DerivedCategory.Q.obj ((cochains.obj A).extend ComplexShape.embeddingUpNat)))
    (hcU : IsDerivedComplete Ih
      (DerivedCategory.Q.obj ((sections U).extend ComplexShape.embeddingUpNat)))
    (eA : (Qz).obj (reduced.obj A) ≅ (Qz).obj (deRham.obj A))
    (eU : (Qz).obj ((red).obj (sections U)) ≅ (Qz).obj (additiveSections deRham U.U))
    (hcomm : (Qz).map ((red).map (normalizeMap (diagonalAugmentation A U))) ≫ eU.hom =
      eA.hom ≫ (Qz).map (totalAugmentation (augmentFamilies deRham A U)))
    (hforms : ∀ q, QuasiIso (rowAugmentation (augmentFamilies deRham A U) q)) :
    QuasiIso (normalizeMap (diagonalAugmentation A U)) :=
  diagonalAugmentation_quasiIso_of_reduction A U hcA hcU
    (quasiIso_of_comparison _ _ eA eU hcomm (totalAugmentation_quasiIso _ hforms))

/-- Paper: Theorem I.3.2.1.4, p. 84. The same comparison for a map of
hypercovers reduces refinement over an arbitrary base to the additive
pullback on ordinary de Rham simple complexes. -/
theorem refinement_of_deRham {X : Scheme.{0}} {U V : AffineHypercover X} (g : U.U ⟶ V.U)
    (hcU : IsDerivedComplete Ih
      (DerivedCategory.Q.obj ((sections U).extend ComplexShape.embeddingUpNat)))
    (hcV : IsDerivedComplete Ih
      (DerivedCategory.Q.obj ((sections V).extend ComplexShape.embeddingUpNat)))
    (eU : (Qz).obj ((red).obj (sections U)) ≅ (Qz).obj (additiveSections deRham U.U))
    (eV : (Qz).obj ((red).obj (sections V)) ≅ (Qz).obj (additiveSections deRham V.U))
    (hcomm : (Qz).map ((red).map (normalizeMap (diagonalMap g))) ≫ eU.hom =
      eV.hom ≫ (Qz).map (additivePullback deRham g))
    (hdeRham : QuasiIso (additivePullback deRham g)) :
    QuasiIso (normalizeMap (diagonalMap g)) :=
  refinement_of_reduction g hcU hcV (quasiIso_of_comparison _ _ eV eU hcomm hdeRham)

end Reduction

end Masullo.ADII.Descent
