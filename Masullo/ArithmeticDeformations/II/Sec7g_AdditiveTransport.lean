module

public import Masullo.ArithmeticDeformations.II.Sec7g_Additive
import Masullo.ArithmeticDeformations.II.Sec7g_AdditiveTransport_Imports

/-! # Change of coefficients for additive sections

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–947).
The diagram comparison of Proposition 7.2.2 is used as an explicit hypothesis.
Each of its two arrows acts on the products in every simplicial degree and
then on the simple complexes, compatibly with pullbacks and affine edge maps.
-/

public section
noncomputable section

namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open AlgebraicTopology HomologicalComplex₂
open scoped Simplicial

local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ
local notation "upN" => ComplexShape.up ℕ

attribute [local instance] cochainProducts
attribute [local instance] ToricPresentation.affineTensorSigns

section Products

variable {R : Type} [CommRing R]

-- Products of modules are exact. Apply this to the three-term complexes
-- computing cohomology in each degree, including degree zero.
private theorem quasiIso_piMap {I : Type}
    {K L : I → CochainComplex (ModuleCat.{0} R) ℕ}
    (f : ∀ i, K i ⟶ L i) (hf : ∀ i, QuasiIso (f i)) :
    QuasiIso (Limits.Pi.map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) upN n
  have := Stacks.DerivedProducts.preservesLimitsOfShape_shortComplexHomologyFunctor
    (A := ModuleCat.{0} R) (I := I)
  have : PreservesLimitsOfShape (Discrete I) H := inferInstanceAs
    (PreservesLimitsOfShape (Discrete I)
      (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have (i : I) : IsIso (H.map (f i)) :=
    (quasiIsoAt_iff_isIso_homologyMap (f i) n).mp ((hf i).quasiIsoAt n)
  have : IsIso (H.map (Limits.Pi.map f) ≫ piComparison H L) := by
    rw [← Stacks.DerivedProducts.piComparison_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right (H.map (Limits.Pi.map f)) (piComparison H L)

end Products

/-! The bounded comparison in StacksFrontier uses integer degrees. As in
`Masullo.GeneralBases.Sec5`, extend both axes by zero and identify the totals
naturally. Here we need the comparison for arbitrary maps of columns. -/

section FirstQuadrant

open Preadditive HomologicalComplex StacksDraft.TotalComplexQuasiIso

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]

local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "innerExt" =>
  Functor.mapHomologicalComplex (ComplexShape.embeddingUpNat.extendFunctor V) upN

private theorem extend_zero_of_neg {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) {p : ℤ} (hp : p < 0) : IsZero ((K.extend emb).X p) :=
  K.isZero_extend_X emb p (fun i => (ne_of_lt (hp.trans_le (Int.natCast_nonneg i))).symm)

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

private theorem zero_outer_neg (p : ℤ) (hp : p < 0) : IsZero (((extendBicomplex V).obj B).X p) :=
  extend_zero_of_neg ((innerExt).obj B) hp

private theorem zero_inner_neg (p q : ℤ) (hq : q < 0) :
    IsZero ((((extendBicomplex V).obj B).X p).X q) := by
  cases p with
  | negSucc k => exact (eval V upZ q).map_isZero (zero_outer_neg B _ (Int.negSucc_lt_zero k))
  | ofNat k =>
    apply IsZero.of_iso _ ((eval V upZ q).mapIso (columnIso B k))
    exact extend_zero_of_neg (B.X k) hq

-- This calculation applies both to horizontal differentials and to
-- components of morphisms of bicomplexes.
private theorem entry_map {D : HomologicalComplex₂ V upN upN} {p p' : ℕ}
    (u : B.X p ⟶ D.X p') (q : ℕ) :
    (entryIso B p q).inv ≫
      ((columnIso B p).hom ≫ extendMap u emb ≫ (columnIso D p').inv).f (q : ℤ) =
      u.f q ≫ (entryIso D p' q).inv := by
  rw [comp_f, comp_f, extendMap_f _ emb (i := q) (i' := (q : ℤ)) rfl]
  simp only [entryIso, Iso.trans_inv, Category.assoc, Functor.mapIso_inv, eval_map,
    ← comp_f_assoc, Iso.inv_hom_id, id_f, Category.id_comp, Iso.inv_hom_id_assoc]

private theorem cast_row_d (p p' q : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).obj B).d (p : ℤ) (p' : ℤ)).f (q : ℤ) =
      (B.d p p').f q ≫ (entryIso B p' q).inv := by
  have hd : ((extendBicomplex V).obj B).d (p : ℤ) (p' : ℤ) =
      (columnIso B p).hom ≫ extendMap (B.d p p') emb ≫ (columnIso B p').inv :=
    extend_d_eq ((innerExt).obj B) emb (i := p) (j := p') rfl rfl
  rw [hd]
  exact entry_map B (B.d p p') q

private theorem cast_col_d (p q q' : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).obj B).X (p : ℤ)).d (q : ℤ) (q' : ℤ) =
      (B.X p).d q q' ≫ (entryIso B p q').inv := by
  change ((_ ≫ (columnIso B p).inv.f (q : ℤ)) ≫ _) = _
  rw [Category.assoc, (columnIso B p).inv.comm,
    extend_d_eq (B.X p) emb (i := q) (j := q') (i' := (q : ℤ)) (j' := (q' : ℤ)) rfl rfl]
  simp only [entryIso, Iso.trans_inv, Functor.mapIso_inv, eval_map, Category.assoc, Iso.inv_hom_id_assoc]

-- The new summands on an integer antidiagonal all vanish. The inverse
-- sends those summands to zero and recovers each original summand.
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
    | negSucc i =>
      exact ((eval V upZ q).map_isZero (zero_outer_neg B _ (Int.negSucc_lt_zero i))).eq_of_src _ _
    | ofNat i =>
      cases q with
      | negSucc j => exact (zero_inner_neg B _ _ (Int.negSucc_lt_zero j)).eq_of_src _ _
      | ofNat j =>
        simp only [ι_totalDesc_assoc, castSummand, Category.assoc, ι_totalCast,
          Iso.hom_inv_id_assoc, Category.comp_id]
        rfl

-- On each summand the two differentials agree, since the vertical
-- sign in column p is unchanged by the cast from ℕ to ℤ.
private theorem cast_total_comm (n : ℕ) : totalCast B n ≫
    (((extendBicomplex V).obj B).total upZ).d (n : ℤ) (↑(n + 1 : ℕ)) =
      (B.total upN).d n (n + 1) ≫ totalCast B (n + 1) := by
  let Z := (extendBicomplex V).obj B
  apply total.hom_ext
  intro p q (h : p + q = n)
  have hz₁ : (p + 1 : ℕ) + q = n + 1 := by omega
  have hz₂ : p + (q + 1) = n + 1 := by omega
  have he : ComplexShape.ε₂ upZ upZ upZ ((p : ℤ), (q : ℤ)) = ComplexShape.ε₂ upN upN upN (p, q) := by
    apply Units.ext
    exact Int.coe_negOnePow_natCast p
  rw [ι_totalCast_assoc, ← Category.assoc (B.ιTotal ..),
    B.total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p + 1) from rfl) q (n + 1) hz₁,
    B.d₂_eq upN p (show (upN).Rel q (q + 1) from rfl) (n + 1) hz₂]
  rw [Z.total_d, comp_add, Z.ι_D₁, Z.ι_D₂,
    Z.d₁_eq upZ (show (upZ).Rel (p : ℤ) (↑(p + 1 : ℕ)) from rfl) (q : ℤ) _
      (show (↑(p + 1 : ℕ) : ℤ) + q = ↑(n + 1 : ℕ) by exact_mod_cast hz₁),
    Z.d₂_eq upZ (p : ℤ) (show (upZ).Rel (q : ℤ) (↑(q + 1 : ℕ)) from rfl) _
      (show (p : ℤ) + ↑(q + 1 : ℕ) = ↑(n + 1 : ℕ) by exact_mod_cast hz₂), he]
  simp only [ComplexShape.ε₁_def, one_smul, comp_add, add_comp,
    Linear.comp_units_smul, Linear.units_smul_comp,
    Category.assoc, ι_totalCast]
  rw [← Category.assoc, cast_row_d, Category.assoc, ← Category.assoc (entryIso B p q).inv,
    cast_col_d, Category.assoc]

private def extendedTotalIsoX : ∀ i : ℤ, ((B.total upN).extend emb).X i ≅
    (((extendBicomplex V).obj B).total upZ).X i
  | .ofNat n => (B.total upN).extendXIso emb (i := n) rfl ≪≫ totalCastIso B n
  | .negSucc k => IsZero.iso
      (extend_zero_of_neg (B.total upN) (Int.negSucc_lt_zero k))
      (isZero_total_X _ 0 (zero_inner_neg B) (zero_outer_neg B) _ (Int.negSucc_lt_zero k))

private def extendedTotalIso : (B.total upN).extend emb ≅ ((extendBicomplex V).obj B).total upZ :=
  HomologicalComplex.Hom.isoOfComponents (extendedTotalIsoX B) (by
    rintro (n | k) j rfl
    · change (_ ≫ totalCast B n) ≫ _ = _ ≫ _ ≫ totalCast B (n + 1)
      erw [Category.assoc, cast_total_comm B n, extend_d_eq (B.total upN) emb (i := n) (j := n + 1)
        (i' := (n : ℤ)) (j' := (↑(n + 1 : ℕ))) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · exact (extend_zero_of_neg (B.total upN) (Int.negSucc_lt_zero k)).eq_of_src _ _)

variable {B} {D : HomologicalComplex₂ V upN upN} (f : B ⟶ D)

private theorem column_naturality (p : ℕ) :
    ((extendBicomplex V).map f).f (p : ℤ) =
      (columnIso B p).hom ≫ extendMap (f.f p) emb ≫ (columnIso D p).inv :=
  extendMap_f ((innerExt).map f) emb (i := p) rfl

@[reassoc] private theorem entry_naturality (p q : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).map f).f (p : ℤ)).f (q : ℤ) =
      (f.f p).f q ≫ (entryIso D p q).inv := by
  rw [column_naturality]
  exact entry_map B (f.f p) q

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
  · exact (extend_zero_of_neg (B.total upN) (Int.negSucc_lt_zero k)).eq_of_src _ _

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
        (zero_outer_neg B _ (Int.negSucc_lt_zero k)) (zero_outer_neg D _ (Int.negSucc_lt_zero k))
      infer_instance
  have ht := quasiIso_total_map ((extendBicomplex V).map f) 0
    (zero_inner_neg B) (zero_outer_neg B) (zero_inner_neg D) (zero_outer_neg D) h
  apply (quasiIso_extendMap_iff _ emb).1
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (extendedTotalIso B)
    (extendedTotalIso D) (extendedTotal_naturality f).symm)).2 ht

end FirstQuadrant

section Total

variable {R : Type} [CommRing R]

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. A levelwise quasi-isomorphism
of cosimplicial coefficient complexes gives a quasi-isomorphism of the
first-quadrant simple complexes. -/
theorem additiveTotal_map_quasiIso
    {D E : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    (f : D ⟶ E) (hf : ∀ a, QuasiIso (f.app a)) :
    QuasiIso ((additiveTotal R).map f) :=
  total_quasiIso_of_columns ((alternatingCofaceMapComplex _).map f) (fun p => hf ⦋p⦌)

end Total

section Squares

private theorem quasiIso_iff_of_square {R : Type} [CommRing R]
    {K L M N : CochainComplex (ModuleCat.{0} R) ℕ}
    {f : K ⟶ L} {g : M ⟶ N} {i : K ⟶ M} {j : L ⟶ N}
    (h : f ≫ j = i ≫ g) (hi : QuasiIso i) (hj : QuasiIso j) :
    QuasiIso f ↔ QuasiIso g := by
  rw [← quasiIso_iff_comp_right f j, h, quasiIso_iff_comp_left]

end Squares

section Coefficients

variable {R : Type} [CommRing R]
    {F G : Sm ⥤ CochainComplex (ModuleCat.{0} R) ℕ} (τ : F ⟶ G)
    {U V : SimplicialObject (FormalCoproduct.{0} Aff)}

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. An objectwise quasi-isomorphism
of coefficients gives a quasi-isomorphism on every product of affine values. -/
theorem onFamiliesMap_quasiIso (hτ : ∀ A, QuasiIso (τ.app A))
    (T : (FormalCoproduct.{0} Aff)ᵒᵖ) : QuasiIso ((onFamiliesMap τ).app T) :=
  quasiIso_piMap (fun i : T.unop.I => τ.app (T.unop.obj i).unop)
    (fun i => hτ (T.unop.obj i).unop)

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. Apply a coefficient transformation
to every component of the simplicial family and take the simple complex. -/
@[expose] def additiveSectionsMap (U : SimplicialObject (FormalCoproduct.{0} Aff)) :
    additiveSections F U ⟶ additiveSections G U :=
  (additiveTotal R).map (Functor.whiskerLeft U.rightOp (onFamiliesMap τ))

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. Quasi-isomorphisms of coefficients
on smooth rings induce quasi-isomorphisms of additive sections. -/
theorem additiveSectionsMap_quasiIso (hτ : ∀ A, QuasiIso (τ.app A))
    (U : SimplicialObject (FormalCoproduct.{0} Aff)) : QuasiIso (additiveSectionsMap τ U) :=
  additiveTotal_map_quasiIso (Functor.whiskerLeft U.rightOp (onFamiliesMap τ))
    (fun a => onFamiliesMap_quasiIso τ hτ (U.rightOp.obj a))

/-- Change of coefficients commutes with pullback along every map of
simplicial families, without a condition on augmentations. -/
theorem additiveSectionsMap_naturality (g : U ⟶ V) :
    additivePullback F g ≫ additiveSectionsMap τ U =
      additiveSectionsMap τ V ≫ additivePullback G g := by
  have h := congrArg (additiveTotal R).map
    (Functor.whiskerLeft_comp_whiskerRight g.rightOp (onFamiliesMap τ)).symm
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. The coefficient map on the affine
and the map on additive sections respect the specified edge maps. -/
theorem totalAugmentation_additiveSectionsMap (A : Sm)
    (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
    totalAugmentation (augmentFamilies F A U) ≫ additiveSectionsMap τ U.U =
      τ.app A ≫ totalAugmentation (augmentFamilies G A U) :=
  totalAugmentation_naturality _ _ (τ.app A) _ (augmentFamilies_map τ A U)

/-- Pullback is a quasi-isomorphism for one coefficient functor exactly
when it is for an objectwise quasi-isomorphic coefficient functor. -/
theorem additivePullback_quasiIso_iff_of_map (hτ : ∀ A, QuasiIso (τ.app A)) (g : U ⟶ V) :
    QuasiIso (additivePullback F g) ↔ QuasiIso (additivePullback G g) :=
  quasiIso_iff_of_square (additiveSectionsMap_naturality τ g)
    (additiveSectionsMap_quasiIso τ hτ V) (additiveSectionsMap_quasiIso τ hτ U)

/-- The affine augmentation is a quasi-isomorphism for one coefficient
functor exactly when it is for an objectwise quasi-isomorphic one. -/
theorem totalAugmentation_quasiIso_iff_of_map (hτ : ∀ A, QuasiIso (τ.app A)) (A : Sm)
    (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
    QuasiIso (totalAugmentation (augmentFamilies F A U)) ↔
      QuasiIso (totalAugmentation (augmentFamilies G A U)) :=
  quasiIso_iff_of_square (totalAugmentation_additiveSectionsMap τ A U)
    (hτ A) (additiveSectionsMap_quasiIso τ hτ U.U)

end Coefficients

section SpecialFibre

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. Given the diagram comparison
of Proposition 7.2.2, additive pullback with reduced coefficients is a
quasi-isomorphism exactly when de Rham pullback is. -/
theorem additivePullback_reduced_quasiIso_iff
    (hspan : ∃ (W : Sm ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ)
      (i : reduced ⟶ W) (j : deRham ⟶ W),
      (∀ A, QuasiIso (i.app A)) ∧ (∀ A, QuasiIso (j.app A)))
    {U V : SimplicialObject (FormalCoproduct.{0} Aff)} (g : U ⟶ V) :
    QuasiIso (additivePullback reduced g) ↔ QuasiIso (additivePullback deRham g) := by
  obtain ⟨W, i, j, hi, hj⟩ := hspan
  exact (additivePullback_quasiIso_iff_of_map i hi g).trans
    (additivePullback_quasiIso_iff_of_map j hj g).symm

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. Given the same comparison,
the reduced affine edge map is a quasi-isomorphism exactly when the
ordinary de Rham augmentation is. -/
theorem totalAugmentation_reduced_quasiIso_iff
    (hspan : ∃ (W : Sm ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ)
      (i : reduced ⟶ W) (j : deRham ⟶ W),
      (∀ A, QuasiIso (i.app A)) ∧ (∀ A, QuasiIso (j.app A)))
    (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
    QuasiIso (totalAugmentation (augmentFamilies reduced A U)) ↔
      QuasiIso (totalAugmentation (augmentFamilies deRham A U)) := by
  obtain ⟨W, i, j, hi, hj⟩ := hspan
  exact (totalAugmentation_quasiIso_iff_of_map i hi A U).trans
    (totalAugmentation_quasiIso_iff_of_map j hj A U).symm

end SpecialFibre

end Masullo.ADII.Descent
