module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Additive
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Completeness
import Masullo.PartI.Chapter3.EtaleDescent.Affine.AdditiveNormalization_Imports

/-! Theorem I.3.2.1.4, p. 84.
Compare the product of normalized affine cochains with alternating cochains of
the product algebra in the coefficient direction of the simple complex.

The comparison on each family is the inverse product comparison followed by
the normalization inclusion. For the total, extend both degrees by zero as in
GB §5. The filtration by the first degree then applies via
`StacksDraft.TotalComplexQuasiIso.quasiIso_total_map`. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology Masullo.ADII.Affine
open scoped Simplicial

section FirstQuadrant

open HomologicalComplex HomologicalComplex₂ Preadditive
open StacksDraft.TotalComplexQuasiIso
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "eN" => ComplexShape.embeddingUpNat
attribute [local instance] ToricPresentation.affineTensorSigns

variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]

local notation "innerExt" =>
  Functor.mapHomologicalComplex (ComplexShape.embeddingUpNat.extendFunctor C) upN

variable (C) in
private def extendBoth :
    HomologicalComplex₂ C upN upN ⥤ HomologicalComplex₂ C upZ upZ :=
  innerExt ⋙ (eN).extendFunctor (CochainComplex C ℤ)

variable (B : HomologicalComplex₂ C upN upN)

private def columnIso (p : ℕ) : ((extendBoth C).obj B).X (p : ℤ) ≅ (B.X p).extend eN :=
  ((innerExt).obj B).extendXIso eN (i := p) rfl

private def entryIso (p q : ℕ) :
    (B.X p).X q ≅ (((extendBoth C).obj B).X (p : ℤ)).X (q : ℤ) :=
  ((B.X p).extendXIso eN (i := q) rfl).symm ≪≫ (eval C upZ (q : ℤ)).mapIso (columnIso B p).symm

private lemma zeroCol (p : ℤ) (hp : p < 0) : IsZero (((extendBoth C).obj B).X p) :=
  CochainComplex.isZero_of_isStrictlyGE (((innerExt).obj B).extend eN) 0 p hp

private lemma zeroEntry (p q : ℤ) (hq : q < 0) :
    IsZero ((((extendBoth C).obj B).X p).X q) := by
  cases p with
  | negSucc k => exact (eval C upZ q).map_isZero (zeroCol B _ (by omega))
  | ofNat k =>
    apply IsZero.of_iso _ ((eval C upZ q).mapIso (columnIso B k))
    exact CochainComplex.isZero_of_isStrictlyGE ((B.X k).extend eN) 0 q hq

-- A horizontal differential and a morphism of bicomplexes both act by the
-- extension of a map of columns. Check their components only once.
@[reassoc] private lemma entry_comp (D : HomologicalComplex₂ C upN upN) (p r q : ℕ)
    (f : B.X p ⟶ D.X r)
    (g : ((extendBoth C).obj B).X (p : ℤ) ⟶ ((extendBoth C).obj D).X (r : ℤ))
    (hg : g = (columnIso B p).hom ≫ extendMap f eN ≫ (columnIso D r).inv) :
    (entryIso B p q).hom ≫ g.f (q : ℤ) = f.f q ≫ (entryIso D r q).hom := by
  rw [hg, comp_f, comp_f, extendMap_f _ eN (i := q) (i' := (q : ℤ)) rfl]
  simp only [entryIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eval_map,
    Category.assoc, ← comp_f_assoc, Iso.inv_hom_id, id_f, Category.id_comp, Iso.inv_hom_id_assoc]

@[reassoc] private lemma entry_d (p q r : ℕ) :
    (entryIso B p q).hom ≫ (((extendBoth C).obj B).X (p : ℤ)).d (q : ℤ) (r : ℤ) =
      (B.X p).d q r ≫ (entryIso B p r).hom := by
  simp only [entryIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eval_map,
    Category.assoc, (columnIso B p).inv.comm]
  rw [extend_d_eq (B.X p) eN (i := q) (j := r) (i' := (q : ℤ)) (j' := (r : ℤ)) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

-- The extra integer summands vanish. On the original antidiagonal use the
-- canonical entry identifications in both directions.
private def fromEntry (n : ℕ) (p q : ℤ) (h : p + q = (n : ℤ)) :
    (((extendBoth C).obj B).X p).X q ⟶ (B.total upN).X n :=
  match p, q, h with
  | .ofNat i, .ofNat j, hij => (entryIso B i j).inv ≫ B.ιTotal upN i j n (by
      change (i : ℤ) + j = n at hij
      exact_mod_cast hij)
  | .negSucc _, _, _ | .ofNat _, .negSucc _, _ => 0

private def antidiagonalIso (n : ℕ) :
    (B.total upN).X n ≅ (((extendBoth C).obj B).total upZ).X (n : ℤ) where
  hom := B.totalDesc fun p q (h : p + q = n) => (entryIso B p q).hom ≫
    ((extendBoth C).obj B).ιTotal upZ p q n (by change (p : ℤ) + q = n; exact_mod_cast h)
  inv := ((extendBoth C).obj B).totalDesc (fromEntry B n)
  hom_inv_id := by
    apply total.hom_ext
    intro p q h
    simp only [ι_totalDesc_assoc, Category.assoc, ι_totalDesc, fromEntry,
      Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply total.hom_ext
    rintro (i | i) (j | j) h
    · simp only [ι_totalDesc_assoc, fromEntry, Category.assoc, ι_totalDesc,
        Iso.inv_hom_id_assoc, Category.comp_id]
      rfl
    · exact (zeroEntry B _ _ (by omega)).eq_of_src _ _
    all_goals exact ((eval C upZ _).map_isZero (zeroCol B _ (by omega))).eq_of_src _ _

@[reassoc] private lemma ι_antidiagonalIso (p q n : ℕ) (h : p + q = n) :
    B.ιTotal upN p q n h ≫ (antidiagonalIso B n).hom = (entryIso B p q).hom ≫
      ((extendBoth C).obj B).ιTotal upZ p q n (by change (p : ℤ) + q = n; exact_mod_cast h) := by
  simp only [antidiagonalIso, ι_totalDesc]

-- Both vertical differentials have sign (−1)^p on the summand indexed by (p, q).
private lemma antidiagonalIso_comm (n : ℕ) :
    (antidiagonalIso B n).hom ≫ (((extendBoth C).obj B).total upZ).d (n : ℤ) (↑(n+1 : ℕ)) =
      (B.total upN).d n (n+1) ≫ (antidiagonalIso B (n+1)).hom := by
  let Z := (extendBoth C).obj B
  apply total.hom_ext
  intro p q (hpq : p + q = n)
  have h₁ : p + 1 + q = n + 1 := by omega
  have h₂ : p + (q + 1) = n + 1 := by omega
  have hd : Z.d (p : ℤ) (↑(p+1 : ℕ)) =
      (columnIso B p).hom ≫ extendMap (B.d p (p+1)) eN ≫ (columnIso B (p+1)).inv :=
    extend_d_eq ((innerExt).obj B) eN (i := p) (j := p+1) rfl rfl
  have hs : ComplexShape.ε₂ upZ upZ upZ ((p : ℤ), (q : ℤ)) =
      ComplexShape.ε₂ upN upN upN (p, q) := Units.ext (Int.coe_negOnePow_natCast p)
  rw [ι_antidiagonalIso_assoc, ← Category.assoc (B.ιTotal ..),
    total_d, comp_add, Z.ι_D₁, Z.ι_D₂,
    Z.d₁_eq upZ (show (upZ).Rel (p : ℤ) (↑(p+1 : ℕ)) from rfl) (q : ℤ) _
      (show (↑(p+1 : ℕ) : ℤ) + q = ↑(n+1 : ℕ) by exact_mod_cast h₁),
    Z.d₂_eq upZ (p : ℤ) (show (upZ).Rel (q : ℤ) (↑(q+1 : ℕ)) from rfl) _
      (show (p : ℤ) + ↑(q+1 : ℕ) = ↑(n+1 : ℕ) by exact_mod_cast h₂), hs,
    total_d, comp_add _ _ _ (B.ιTotal ..), B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q _ h₁,
    B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) _ h₂]
  dsimp only [Z] at hd ⊢
  simp only [show ComplexShape.ε₁ upZ upZ upZ ((p : ℤ), (q : ℤ)) = 1 from rfl,
    show ComplexShape.ε₁ upN upN upN (p, q) = 1 from rfl, one_smul,
    comp_add, add_comp, Linear.comp_units_smul, Linear.units_smul_comp,
    Category.assoc, ι_antidiagonalIso, entry_d_assoc, entry_comp_assoc B B p (p+1) q _ _ hd]

private def extendTotalIsoX : ∀ i : ℤ, ((B.total upN).extend eN).X i ≅
    (((extendBoth C).obj B).total upZ).X i
  | .ofNat n => (B.total upN).extendXIso eN (i := n) rfl ≪≫ antidiagonalIso B n
  | .negSucc k => IsZero.iso
      (CochainComplex.isZero_of_isStrictlyGE ((B.total upN).extend eN) 0 (.negSucc k))
      (isZero_total_X _ 0 (zeroEntry B) (zeroCol B) _ (by omega))

private def extendTotalIso : (B.total upN).extend eN ≅ ((extendBoth C).obj B).total upZ :=
  HomologicalComplex.Hom.isoOfComponents (extendTotalIsoX B) (by
    rintro (n | k) j rfl
    · change (_ ≫ (antidiagonalIso B n).hom) ≫ _ = _ ≫ _ ≫ (antidiagonalIso B (n+1)).hom
      erw [Category.assoc, antidiagonalIso_comm, extend_d_eq (B.total upN) eN (i := n) (j := n+1)
        (i' := (n : ℤ)) (j' := (↑(n+1 : ℕ))) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · exact (CochainComplex.isZero_of_isStrictlyGE ((B.total upN).extend eN) 0 (.negSucc k)).eq_of_src _ _)

variable {B} {D : HomologicalComplex₂ C upN upN} (f : B ⟶ D)

private lemma extendBoth_f (p : ℕ) :
    ((extendBoth C).map f).f (p : ℤ) =
      (columnIso B p).hom ≫ extendMap (f.f p) eN ≫ (columnIso D p).inv :=
  extendMap_f ((innerExt).map f) eN (i := p) rfl

private lemma antidiagonalIso_naturality (n : ℕ) :
    (total.map f upN).f n ≫ (antidiagonalIso D n).hom =
      (antidiagonalIso B n).hom ≫ (total.map ((extendBoth C).map f) upZ).f (n : ℤ) := by
  apply total.hom_ext
  intro p q h
  simp only [ιTotal_map_assoc, ι_antidiagonalIso, ι_antidiagonalIso_assoc, ιTotal_map,
    entry_comp_assoc B D p p q _ _ (extendBoth_f f p)]

private lemma extendTotalIso_naturality :
    extendMap (total.map f upN) eN ≫ (extendTotalIso D).hom =
      (extendTotalIso B).hom ≫ total.map ((extendBoth C).map f) upZ := by
  apply HomologicalComplex.hom_ext
  rintro (n | k)
  · change (extendMap _ eN).f (n : ℤ) ≫ _ ≫ (antidiagonalIso D n).hom =
      (_ ≫ (antidiagonalIso B n).hom) ≫ _
    rw [extendMap_f _ eN (i := n) (i' := (n : ℤ)) rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, antidiagonalIso_naturality]
    rfl
  · exact (CochainComplex.isZero_of_isStrictlyGE ((B.total upN).extend eN) 0 (.negSucc k)).eq_of_src _ _

private lemma quasiIso_firstQuadrant (hf : ∀ p, QuasiIso (f.f p)) :
    QuasiIso (total.map f upN) := by
  have he (p : ℤ) : QuasiIso (((extendBoth C).map f).f p) := by
    cases p with
    | ofNat n =>
      change QuasiIso (((extendBoth C).map f).f (n : ℤ))
      rw [extendBoth_f f n]
      have := (quasiIso_extendMap_iff (f.f n) eN).2 (hf n)
      exact quasiIso_comp _ _
    | negSucc k =>
      have := isIso_of_isZero_of_isZero (((extendBoth C).map f).f (.negSucc k))
        (zeroCol B (.negSucc k) (by omega)) (zeroCol D (.negSucc k) (by omega))
      infer_instance
  have ht := quasiIso_total_map ((extendBoth C).map f) 0
    (zeroEntry B) (zeroCol B) (zeroEntry D) (zeroCol D) he
  apply (quasiIso_extendMap_iff _ eN).1
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (extendTotalIso B)
    (extendTotalIso D) (extendTotalIso_naturality f).symm)).2 ht

end FirstQuadrant

/-- A map of cosimplicial coefficient complexes which is a quasi-isomorphism in
each cosimplicial degree induces a quasi-isomorphism on the simple complexes. -/
theorem quasiIso_additiveTotal_map {R : Type} [CommRing R]
    {D E : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    (f : D ⟶ E) (hf : ∀ a, QuasiIso (f.app a)) : QuasiIso ((additiveTotal R).map f) :=
  quasiIso_firstQuadrant ((alternatingCofaceMapComplex _).map f) (fun p => hf ⦋p⦌)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ
attribute [local instance] cochainProducts

/-- Alternating cochains after forgetting the algebra structure in each degree. -/
@[expose] def alternatingModuleCochains :
    (SimplexCategory ⥤ CommAlgCat.{0} Sh) ⥤ CochainComplex (ModuleCat.{0} Sh) ℕ :=
  (Functor.whiskeringRight _ _ _).obj
    (forget₂ (CommAlgCat.{0} Sh) (AlgCat.{0} Sh) ⋙ forget₂ (AlgCat.{0} Sh) (ModuleCat.{0} Sh)) ⋙
    alternatingCofaceMapComplex (ModuleCat Sh)

/-- Paper: Theorem I.3.2.1.4, p. 84. The canonical projections identify normalization
of a product of common algebras with the product of the normalized cochains. -/
theorem normalizedFamilies_isIso : IsIso (onFamiliesComparison commonFunctor normalization) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro V
  let := Higher.normalization_preservesProducts V.unop.I fun Y i => normalizeMap_apply_val (Pi.π Y i)
  exact inferInstanceAs (IsIso (piComparison normalization
    (fun i => commonFunctor.obj (V.unop.obj i).unop)))

attribute [local instance] normalizedFamilies_isIso

/-- Paper: Theorem I.3.2.1.4, p. 84. Assemble the normalized terms on a family,
then include them into the alternating complex of the product algebra. -/
def coefficientNormalization :
    onFamilies cochains ⟶ onFamilies commonFunctor ⋙ alternatingModuleCochains :=
  (asIso (onFamiliesComparison commonFunctor normalization)).inv ≫
    Functor.whiskerLeft (onFamilies commonFunctor) normalizationInclusion

/-- After the canonical product comparison, the map is exactly the inclusion. -/
theorem coefficientNormalization_comp (V : (FormalCoproduct.{0} Aff)ᵒᵖ) :
    (onFamiliesComparison commonFunctor normalization).app V ≫ coefficientNormalization.app V =
      normalizationInclusion.app ((onFamilies commonFunctor).obj V) := by
  have he := IsIso.hom_inv_id_assoc (onFamiliesComparison commonFunctor normalization)
    (Functor.whiskerLeft (onFamilies commonFunctor) normalizationInclusion)
  exact NatTrans.congr_app he V

/-- Projecting onto one component recovers its ordinary normalization inclusion. -/
theorem coefficientNormalization_π (V : FormalCoproduct.{0} Aff) (i : V.I) :
    coefficientNormalization.app (op V) ≫
        alternatingModuleCochains.map (Pi.π (fun j => common (V.obj j).unop) i) =
      Pi.π (fun j => cochains.obj (V.obj j).unop) i ≫
        normalizationInclusion.app (common (V.obj i).unop) := by
  apply (cancel_epi ((onFamiliesComparison commonFunctor normalization).app (op V))).mp
  erw [← Category.assoc, coefficientNormalization_comp, ← Category.assoc]
  have hπ := piComparison_comp_π normalization (fun j => common (V.obj j).unop) i
  exact (normalizationInclusion.naturality (Pi.π (fun j => common (V.obj j).unop) i)).symm.trans
    (congrArg (· ≫ normalizationInclusion.app (common (V.obj i).unop)) hπ.symm)

/-- The coefficient comparison is a quasi-isomorphism for every small family. -/
theorem quasiIso_coefficientNormalization (V : (FormalCoproduct.{0} Aff)ᵒᵖ) :
    QuasiIso (coefficientNormalization.app V) := by
  have := quasiIso_normalizationInclusion ((onFamilies commonFunctor).obj V)
  exact quasiIso_comp ((asIso (onFamiliesComparison commonFunctor normalization)).inv.app V)
    (normalizationInclusion.app ((onFamilies commonFunctor).obj V))

section Simplicial

variable {U V : SimplicialObject (FormalCoproduct.{0} Aff)}

/-- Paper: Theorem I.3.2.1.4, p. 84. Change the coefficient direction of the simple
complex from normalized affine cochains to alternating cochains on the products. -/
@[expose] def additiveNormalization (U : SimplicialObject (FormalCoproduct.{0} Aff)) :
    additiveSections cochains U ⟶
      (additiveTotal Sh).obj ((U.rightOp ⋙ onFamilies commonFunctor) ⋙ alternatingModuleCochains) :=
  (additiveTotal Sh).map (Functor.whiskerLeft U.rightOp coefficientNormalization)

/-- Paper: Theorem I.3.2.1.4, p. 84. The coefficient inclusion induces a
quasi-isomorphism of simple complexes, without a covering hypothesis. -/
theorem quasiIso_additiveNormalization (U : SimplicialObject (FormalCoproduct.{0} Aff)) :
    QuasiIso (additiveNormalization U) :=
  quasiIso_additiveTotal_map (Functor.whiskerLeft U.rightOp coefficientNormalization)
    (fun a => quasiIso_coefficientNormalization (U.rightOp.obj a))

/-- The comparison commutes with pullback along every simplicial map of families. -/
theorem additiveNormalization_naturality (g : U ⟶ V) :
    additivePullback cochains g ≫ additiveNormalization U =
      additiveNormalization V ≫ (additiveTotal Sh).map
        (Functor.whiskerRight (Functor.whiskerRight g.rightOp (onFamilies commonFunctor))
          alternatingModuleCochains) := by
  unfold additivePullback additiveNormalization
  erw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (additiveTotal Sh).map
  exact NatTrans.ext (funext fun a => coefficientNormalization.naturality (g.rightOp.app a))

/-- Pullbacks can be tested on the alternating simple complexes. -/
theorem quasiIso_additivePullback_iff_alternating (g : U ⟶ V) :
    QuasiIso (additivePullback cochains g) ↔
      QuasiIso ((additiveTotal Sh).map
        (Functor.whiskerRight (Functor.whiskerRight g.rightOp (onFamilies commonFunctor))
          alternatingModuleCochains)) := by
  have := quasiIso_additiveNormalization U
  have := quasiIso_additiveNormalization V
  rw [← quasiIso_iff_comp_right _ (additiveNormalization U), additiveNormalization_naturality,
    quasiIso_iff_comp_left]

end Simplicial

section Augmentation

variable (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))

/-- The affine algebra cone evaluated on alternating cochains. -/
@[expose] def alternatingAugmentation :
    (Functor.const SimplexCategory).obj (alternatingModuleCochains.obj (common A)) ⟶
      (U.U.rightOp ⋙ onFamilies commonFunctor) ⋙ alternatingModuleCochains :=
  (Functor.constComp SimplexCategory (common A) alternatingModuleCochains).inv ≫
    Functor.whiskerRight (affineAugmentation A U) alternatingModuleCochains

/-- The map of coefficient diagrams respects the specified affine cones. -/
theorem coefficientNormalization_augmentation :
    augmentFamilies cochains A U ≫ Functor.whiskerLeft U.U.rightOp coefficientNormalization =
      (Functor.const SimplexCategory).map (normalizationInclusion.app (common A)) ≫
        alternatingAugmentation A U := by
  apply NatTrans.ext
  funext a
  change (augmentFamilies cochains A U).app a ≫ coefficientNormalization.app (op (U.U.obj (op a))) =
    normalizationInclusion.app (common A) ≫ 𝟙 _ ≫
      alternatingModuleCochains.map ((affineAugmentation A U).app a)
  erw [← normalize_affineAugmentation, Category.assoc, coefficientNormalization_comp, Category.id_comp]
  exact normalizationInclusion.naturality _

/-- Paper: Theorem I.3.2.1.4, p. 84. The edge map agrees with the alternating
edge map after including the normalized affine cochains. -/
theorem additiveNormalization_augmentation :
    totalAugmentation (augmentFamilies cochains A U) ≫ additiveNormalization U.U =
      normalizationInclusion.app (common A) ≫ totalAugmentation (alternatingAugmentation A U) :=
  totalAugmentation_naturality _ _ _ _ (coefficientNormalization_augmentation A U)

/-- The two affine edge maps are quasi-isomorphisms under the same conditions. -/
theorem quasiIso_additiveAugmentation_iff_alternating :
    QuasiIso (totalAugmentation (augmentFamilies cochains A U)) ↔
      QuasiIso (totalAugmentation (alternatingAugmentation A U)) := by
  have := quasiIso_additiveNormalization U.U
  have := quasiIso_normalizationInclusion (common A)
  erw [← quasiIso_iff_comp_right _ (additiveNormalization U.U), additiveNormalization_augmentation]
  exact quasiIso_iff_comp_left (normalizationInclusion.app (common A))
    (totalAugmentation (alternatingAugmentation A U))

end Augmentation

end Masullo.ADII.Descent
