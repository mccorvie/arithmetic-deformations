module

public import Masullo.ArithmeticDeformations.II.Sec7g_Additive
import Masullo.ArithmeticDeformations.II.Sec7g_RowRefinement_Imports

/-!
# Refinement by form degree

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 947–955).
A map of simplicial families acts on each row by the alternating cochain map
of the products of that degree of the coefficients. The first-quadrant
comparison needs neither an affine base nor a uniform bound on form degrees.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open AlgebraicTopology HomologicalComplex₂ Preadditive
open scoped Simplicial
local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] cochainProducts ToricPresentation.affineTensorSigns

/-! ## First-quadrant comparison

Adapt the private extension argument of `Masullo.GeneralBases.Sec5` to the
signs of `additiveTotal`. Extending by zero on both axes only adds zero
summands to each antidiagonal. The resulting isomorphism is natural in the
bicomplex map, so the bounded comparison over ℤ applies to the given map.
-/
section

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
local notation "innerExt" => Functor.mapHomologicalComplex (ComplexShape.embeddingUpNat.extendFunctor V) upN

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
  ((innerExt).obj B).isZero_extend_X emb p (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)

private theorem zero_inner_neg (p q : ℤ) (hq : q < 0) : IsZero ((((extendBicomplex V).obj B).X p).X q) := by
  cases p with
  | negSucc k => exact (eval V upZ q).map_isZero (zero_outer_neg B _ (by omega))
  | ofNat k =>
    apply IsZero.of_iso _ ((eval V upZ q).mapIso (columnIso B k))
    exact (B.X k).isZero_extend_X emb q (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)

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
  simp only [entryIso, Iso.trans_inv, Functor.mapIso_inv, eval_map, Category.assoc, Iso.inv_hom_id_assoc]

private def totalCast (n : ℕ) : (B.total upN).X n ⟶ (((extendBicomplex V).obj B).total upZ).X (n : ℤ) :=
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

private def totalCastIso (n : ℕ) : (B.total upN).X n ≅ (((extendBicomplex V).obj B).total upZ).X (n : ℤ) where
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
      ((B.total upN).isZero_extend_X emb _ (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega))
      (isZero_total_X _ 0 (zero_inner_neg B) (zero_outer_neg B) _ (by omega))

private def extendedTotalIso : (B.total upN).extend emb ≅ ((extendBicomplex V).obj B).total upZ :=
  HomologicalComplex.Hom.isoOfComponents (extendedTotalIsoX B) (by
    rintro (n | k) j rfl
    · change (_ ≫ totalCast B n) ≫ _ = _ ≫ _ ≫ totalCast B (n+1)
      erw [Category.assoc, cast_total_comm B n, extend_d_eq (B.total upN) emb (i := n) (j := n+1)
        (i' := (n : ℤ)) (j' := (↑(n+1 : ℕ))) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · exact ((B.total upN).isZero_extend_X emb _ (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)).eq_of_src _ _)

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
  · exact ((B.total upN).isZero_extend_X emb _ (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)).eq_of_src _ _

/-- Extend by zero along both axes and use the bounded comparison on integer-indexed complexes. -/
private theorem total_quasiIso_of_columns (hf : ∀ p, QuasiIso (f.f p)) : QuasiIso (total.map f upN) := by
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

end

section

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]

private local instance cochainSymmetry : TotalComplexShapeSymmetry upN upN upN where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p*q)
  σ_ε₁ := by
    rintro p _ rfl q
    change _ * 1 = (-1 : ℤˣ)^q * (-1)^((p+1)*q)
    rw [mul_one, Nat.add_mul, one_mul, pow_add, mul_left_comm, Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change _ = 1 * (-1 : ℤˣ)^(p*(q+1))
    rw [one_mul, Nat.mul_add, Nat.mul_one, pow_add]
    rfl

/-- A quasi-isomorphism in each fixed second degree induces one on the
total complexes. The flip multiplies bidegree `(p,q)` by `(-1)^(p*q)`,
converting the vertical sign `(-1)^p` into the horizontal sign `(-1)^q`. -/
theorem quasiIso_totalMap_of_rows {B D : HomologicalComplex₂ V upN upN} (f : B ⟶ D)
    (h : ∀ q, QuasiIso (((flipFunctor V upN upN).map f).f q)) : QuasiIso (total.map f upN) := by
  let g : B.flip ⟶ D.flip := (flipFunctor V upN upN).map f
  have := total_quasiIso_of_columns g h
  apply quasiIso_of_arrow_mk_iso (total.map g upN) _ (Arrow.isoMk (B.totalFlipIso upN) (D.totalFlipIso upN) ?_)
  change (B.totalFlipIso upN).hom ≫ total.map f upN = total.map g upN ≫ (D.totalFlipIso upN).hom
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext
  intro q p h
  simp only [HomologicalComplex.comp_f, ιTotal_totalFlipIso_f_hom_assoc, Linear.units_smul_comp,
    ιTotal_map, ιTotal_map_assoc, ιTotal_totalFlipIso_f_hom, Linear.comp_units_smul]
  rfl

end

variable {R : Type} [CommRing R]
    {U V : SimplicialObject (FormalCoproduct.{0} Aff)}

section Rows

variable (F : Sm ⥤ CochainComplex (ModuleCat.{0} R) ℕ)

/-- Paper: Theorem 7.3.1, p. 16. The pullback in fixed coefficient degree
`q`, before identifying the degree of a product with a product of modules. -/
@[expose] def rowPullback (g : U ⟶ V) (q : ℕ) :
    (additiveBicomplex (V.rightOp ⋙ onFamilies F)).flip.X q ⟶
      (additiveBicomplex (U.rightOp ⋙ onFamilies F)).flip.X q :=
  ((flipFunctor _ upN upN).map ((alternatingCofaceMapComplex _).map
    (Functor.whiskerRight g.rightOp (onFamilies F)))).f q

/-- At each level the row pullback is the coefficient component of the family map. -/
theorem rowPullback_f (g : U ⟶ V) (q p : ℕ) :
    (rowPullback F g q).f p = ((onFamilies F).map (g.app (op ⦋p⦌)).op).f q := rfl

/-- Restrict a row to a chart by evaluating a projection of complexes. -/
@[expose] def rowProjection (U : SimplicialObject (FormalCoproduct.{0} Aff))
    (q p : ℕ) (i : (U.obj (op ⦋p⦌)).I) :
    ((additiveBicomplex (U.rightOp ⋙ onFamilies F)).flip.X q).X p ⟶
      (F.obj ((U.obj (op ⦋p⦌)).obj i).unop).X q :=
  (Pi.π (fun j => F.obj ((U.obj (op ⦋p⦌)).obj j).unop) i).f q

/-- On each chart the row pullback uses degree `q` of the functorial map. -/
@[reassoc (attr := simp)] theorem rowPullback_f_π (g : U ⟶ V) (q p : ℕ)
    (i : (U.obj (op ⦋p⦌)).I) :
    (rowPullback F g q).f p ≫ rowProjection F U q p i =
      rowProjection F V q p ((g.app (op ⦋p⦌)).f i) ≫ (F.map ((g.app (op ⦋p⦌)).φ i).unop).f q :=
  congrArg (fun f => f.f q) (onFamilies_map_π F (g.app (op ⦋p⦌)) i)

/-- The degree-zero row augmentation restricts to the given structure map. -/
@[reassoc (attr := simp)] theorem rowAugmentation_f_zero_π {A : Sm}
    (W : AffineHypercover (Scheme.Spec.obj (op A.obj))) (q : ℕ) (i : (W.U.obj (op ⦋0⦌)).I) :
    (rowAugmentation (augmentFamilies F A W) q).f 0 ≫ rowProjection F W.U q 0 i =
      (F.map (componentMap A (W.augmentation.app (op ⦋0⦌)) i)).f q := by
  rw [rowAugmentation_f_zero]
  exact congrArg (fun f => f.f q) (augmentFamilies_π F W ⦋0⦌ i)

/-- Paper: Theorem 7.3.1, p. 16. Rowwise invariance implies invariance of
the additive simple complex for an arbitrary map of simplicial families. -/
theorem additivePullback_quasiIso_of_rows (g : U ⟶ V)
    (h : ∀ q, QuasiIso (rowPullback F g q)) :
    QuasiIso (additivePullback F g) :=
  quasiIso_totalMap_of_rows ((alternatingCofaceMapComplex _).map
    (Functor.whiskerRight g.rightOp (onFamilies F))) h

end Rows

/-! ## Alternating cochains with module coefficients -/

section Alternating

variable (G : Sm ⥤ ModuleCat.{0} R)

/-- Projection to a chart of the product of modules in simplicial degree `p`.
The domain is written as the cochain term so the projection formulas apply
directly to cochain maps. -/
@[expose] def alternatingProjection (U : SimplicialObject (FormalCoproduct.{0} Aff))
    (p : ℕ) (i : (U.obj (op ⦋p⦌)).I) :
    ((alternatingCofaceMapComplex _).obj (U.rightOp ⋙ onFamilies G)).X p ⟶
      G.obj ((U.obj (op ⦋p⦌)).obj i).unop :=
  Pi.π (fun j => G.obj ((U.obj (op ⦋p⦌)).obj j).unop) i

/-- Maps into a term of the alternating complex agree if they agree on each chart. -/
theorem alternatingProjection_ext (U : SimplicialObject (FormalCoproduct.{0} Aff))
    (p : ℕ) {M : ModuleCat.{0} R}
    {f g : M ⟶ ((alternatingCofaceMapComplex _).obj (U.rightOp ⋙ onFamilies G)).X p}
    (h : ∀ i, f ≫ alternatingProjection G U p i = g ≫ alternatingProjection G U p i) :
    f = g :=
  Pi.hom_ext (f := fun j => G.obj ((U.obj (op ⦋p⦌)).obj j).unop) f g h

/-- Paper: Theorem 7.3.1, p. 16. Pullback on alternating cochains of products
for a single module-valued functor, for instance the sheaf of `q`-forms. -/
@[expose] def alternatingPullback (g : U ⟶ V) :
    (alternatingCofaceMapComplex _).obj (V.rightOp ⋙ onFamilies G) ⟶
      (alternatingCofaceMapComplex _).obj (U.rightOp ⋙ onFamilies G) :=
  (alternatingCofaceMapComplex _).map (Functor.whiskerRight g.rightOp (onFamilies G))

/-- Each simplicial level uses the indicated map of products. -/
theorem alternatingPullback_f (g : U ⟶ V) (p : ℕ) :
    (alternatingPullback G g).f p = (onFamilies G).map (g.app (op ⦋p⦌)).op := rfl

/-- Projecting the pullback to a chart first selects the target chart
and then applies the functor to the map of rings. -/
@[reassoc (attr := simp)] theorem alternatingPullback_f_π (g : U ⟶ V) (p : ℕ)
    (i : (U.obj (op ⦋p⦌)).I) :
    (alternatingPullback G g).f p ≫ alternatingProjection G U p i =
      alternatingProjection G V p ((g.app (op ⦋p⦌)).f i) ≫ G.map ((g.app (op ⦋p⦌)).φ i).unop :=
  onFamilies_map_π G _ i

variable {M : ModuleCat.{0} R} {D : SimplexCategory ⥤ ModuleCat.{0} R}
    (a : (Functor.const SimplexCategory).obj M ⟶ D)

/-- The augmentation of alternating cochains for a cone of modules. -/
def alternatingRowAugmentation :
    (CochainComplex.single₀ _).obj M ⟶ (alternatingCofaceMapComplex _).obj D :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨a.app ⦋0⦌, by
    have eq (i : Fin 2) : a.app ⦋0⦌ ≫ D.map (SimplexCategory.δ i) = a.app ⦋1⦌ :=
      (a.naturality (SimplexCategory.δ i)).symm.trans (Category.id_comp _)
    change a.app ⦋0⦌ ≫ (∑ i : Fin 2, (-1 : ℤ) ^ i.val • D.map (SimplexCategory.δ i)) = 0
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_zsmul, neg_one_zsmul, comp_add, comp_neg, eq, add_neg_cancel]⟩

/-- In degree zero the cochain map is the given cone leg. -/
theorem alternatingRowAugmentation_f_zero :
    (alternatingRowAugmentation a).f 0 = a.app ⦋0⦌ :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- In positive degrees the source vanishes. -/
@[simp] theorem alternatingRowAugmentation_f_succ (p : ℕ) :
    (alternatingRowAugmentation a).f (p + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero p)).eq_of_src _ _

/-- A comparison of augmented diagrams of modules, for example a comparison
with sections on coproduct charts, preserves the alternating augmentation. -/
@[reassoc] theorem alternatingRowAugmentation_naturality
    {N : ModuleCat.{0} R} {E : SimplexCategory ⥤ ModuleCat.{0} R}
    (b : (Functor.const SimplexCategory).obj N ⟶ E) (f : M ⟶ N) (g : D ⟶ E)
    (h : a ≫ g = (Functor.const SimplexCategory).map f ≫ b) :
    alternatingRowAugmentation a ≫ (alternatingCofaceMapComplex _).map g =
      (CochainComplex.single₀ _).map f ≫ alternatingRowAugmentation b := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, alternatingRowAugmentation_f_zero,
    alternatingRowAugmentation_f_zero, CochainComplex.single₀_map_f_zero]
  exact NatTrans.congr_app h ⦋0⦌

/-- On a chart the affine augmentation pulls back along the structure map. -/
@[reassoc (attr := simp)] theorem alternatingRowAugmentation_f_zero_π {A : Sm}
    (W : AffineHypercover (Scheme.Spec.obj (op A.obj))) (i : (W.U.obj (op ⦋0⦌)).I) :
    (alternatingRowAugmentation (augmentFamilies G A W)).f 0 ≫
        alternatingProjection G W.U 0 i =
      G.map (componentMap A (W.augmentation.app (op ⦋0⦌)) i) := by
  rw [alternatingRowAugmentation_f_zero]
  exact augmentFamilies_π G W _ i

end Alternating

/-! ## Evaluation commutes with the diagram of products -/

section Comparison

variable (F : Sm ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
local notation "ev" => HomologicalComplex.eval (ModuleCat R) upN

/-- Evaluation preserves products of complexes, including infinite products. -/
theorem evalFamilies_isIso (q : ℕ) :
    IsIso (onFamiliesComparison F (ev q)) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro V
  exact inferInstanceAs (IsIso (piComparison (ev q) (fun i => F.obj (V.unop.obj i).unop)))

/-- Paper: Theorem 7.3.1, p. 16. The row with coefficient degree `q` is
the alternating complex of the products of the degree-`q` modules. -/
def rowIso (U : SimplicialObject (FormalCoproduct.{0} Aff)) (q : ℕ) :
    (additiveBicomplex (U.rightOp ⋙ onFamilies F)).flip.X q ≅
      (alternatingCofaceMapComplex _).obj (U.rightOp ⋙ onFamilies (F ⋙ ev q)) := by
  have := evalFamilies_isIso F q
  exact (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (ev q)).app (U.rightOp ⋙ onFamilies F) ≪≫
      (alternatingCofaceMapComplex _).mapIso
        (Functor.isoWhiskerLeft U.rightOp (asIso (onFamiliesComparison F (ev q))))

/-- The comparison on each level is the canonical product comparison. -/
theorem rowIso_hom_f (U : SimplicialObject (FormalCoproduct.{0} Aff)) (q p : ℕ) :
    (rowIso F U q).hom.f p = (onFamiliesComparison F (ev q)).app (op (U.obj (op ⦋p⦌))) :=
  Category.id_comp _

/-- Each projection of the comparison is the corresponding cochain projection. -/
@[reassoc (attr := simp)] theorem rowIso_hom_f_π
    (U : SimplicialObject (FormalCoproduct.{0} Aff)) (q p : ℕ) (i : (U.obj (op ⦋p⦌)).I) :
    (rowIso F U q).hom.f p ≫ alternatingProjection (F ⋙ ev q) U p i =
      rowProjection F U q p i := by
  rw [rowIso_hom_f]
  exact piComparison_comp_π (ev q) (fun j => F.obj ((U.obj (op ⦋p⦌)).obj j).unop) i

/-- The inverse comparison also preserves every projection. -/
@[reassoc (attr := simp)] theorem rowIso_inv_f_π
    (U : SimplicialObject (FormalCoproduct.{0} Aff)) (q p : ℕ) (i : (U.obj (op ⦋p⦌)).I) :
    (rowIso F U q).inv.f p ≫ rowProjection F U q p i =
      alternatingProjection (F ⋙ ev q) U p i := by
  rw [← rowIso_hom_f_π, ← Category.assoc, ← HomologicalComplex.comp_f,
    Iso.inv_hom_id, HomologicalComplex.id_f, Category.id_comp]

/-- The evaluated projections jointly detect maps into a row, even for
an infinite set of charts. -/
theorem rowProjection_ext (U : SimplicialObject (FormalCoproduct.{0} Aff))
    (q p : ℕ) {M : ModuleCat.{0} R}
    {f g : M ⟶ ((additiveBicomplex (U.rightOp ⋙ onFamilies F)).flip.X q).X p}
    (h : ∀ i, f ≫ rowProjection F U q p i = g ≫ rowProjection F U q p i) :
    f = g := by
  apply (cancel_mono ((rowIso F U q).hom.f p)).1
  apply alternatingProjection_ext (F ⋙ ev q) U p
  intro i
  rw [Category.assoc, Category.assoc, rowIso_hom_f_π]
  exact h i

/-- Naturality of the comparison for every simplicial map of families. -/
@[reassoc] theorem rowPullback_rowIso_hom (g : U ⟶ V) (q : ℕ) :
    rowPullback F g q ≫ (rowIso F U q).hom =
      (rowIso F V q).hom ≫ alternatingPullback (F ⋙ ev q) g := by
  apply HomologicalComplex.hom_ext
  intro p
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, rowIso_hom_f, rowIso_hom_f,
    rowPullback_f, alternatingPullback_f]
  exact (onFamiliesComparison F (ev q)).naturality (g.app (op ⦋p⦌)).op

/-- Checking a row pullback amounts to checking the alternating pullback
for its one module-valued coefficient functor. -/
theorem quasiIso_rowPullback_iff (g : U ⟶ V) (q : ℕ) :
    QuasiIso (rowPullback F g q) ↔ QuasiIso (alternatingPullback (F ⋙ ev q) g) :=
  quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (rowIso F V q) (rowIso F U q) (rowPullback_rowIso_hom F g q).symm)

/-- Paper: Theorem 7.3.1, p. 16. Invariance of the alternating cochains
of each individual form degree implies invariance of the additive complex.
This applies over any base, with no choice of augmentations. -/
theorem additivePullback_quasiIso_of_forms (g : U ⟶ V)
    (h : ∀ q, QuasiIso (alternatingPullback (F ⋙ ev q) g)) :
    QuasiIso (additivePullback F g) :=
  additivePullback_quasiIso_of_rows F g fun q => (quasiIso_rowPullback_iff F g q).2 (h q)

variable (A : Sm) (W : AffineHypercover (Scheme.Spec.obj (op A.obj)))

/-- Paper: Theorem 7.3.1, p. 16. Under the same comparison the affine
row augmentation is exactly the augmentation of the degree-`q` modules. -/
@[reassoc] theorem rowAugmentation_rowIso_hom (q : ℕ) :
    rowAugmentation (augmentFamilies F A W) q ≫ (rowIso F W.U q).hom =
      alternatingRowAugmentation (augmentFamilies (F ⋙ ev q) A W) := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, rowAugmentation_f_zero, rowIso_hom_f,
    alternatingRowAugmentation_f_zero]
  exact augmentFamilies_comparison F (ev q) A W ⦋0⦌

/-- The row hypothesis of the affine comparison can be checked on products
of modules, using the augmentation of the individual degree. -/
theorem quasiIso_rowAugmentation_iff (q : ℕ) :
    QuasiIso (rowAugmentation (augmentFamilies F A W) q) ↔
      QuasiIso (alternatingRowAugmentation (augmentFamilies (F ⋙ ev q) A W)) := by
  rw [← quasiIso_iff_comp_right _ (rowIso F W.U q).hom, rowAugmentation_rowIso_hom]

/-- Paper: Theorem 7.3.1, p. 16. Descent of the separate terms gives
descent of the complex on the affine base. -/
theorem totalAugmentation_quasiIso_of_forms
    (h : ∀ q, QuasiIso (alternatingRowAugmentation (augmentFamilies (F ⋙ ev q) A W))) :
    QuasiIso (totalAugmentation (augmentFamilies F A W)) :=
  totalAugmentation_quasiIso _ fun q => (quasiIso_rowAugmentation_iff F A W q).2 (h q)

end Comparison

end Masullo.ADII.Descent
