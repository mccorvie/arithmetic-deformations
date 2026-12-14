module

public import Masullo.ArithmeticDeformations.II.Sec7g_BarRepresentables
public import Masullo.ArithmeticDeformations.II.Sec7g_AffineBar
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Masullo.ArithmeticDeformations.II.Sec7g_BarYoneda_Imports

/-!
# Yoneda comparison for the affine bar construction

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956).
For the functorial pullbacks in the last paragraph, we identify the product
over chart chains with maps out of the linearized simplicial presheaf.
The comparison takes a natural transformation to its values on the identity
generators at the first vertices. It commutes with both simplex operators and
arbitrary changes of base.

On alternating cochains, the augmentation from maps out of the free restricted
representable is precomposition with the chain augmentation. For an injective
abelian sheaf this gives a quasi-isomorphism for every base.
-/

public section
noncomputable section

namespace Masullo.ADII.Descent.AffineBar.Representables

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D]
  (U : C ⥤ D) (F : Cᵒᵖ ⥤ AddCommGrpCat.{0}) {Y Z : D} {a b : SimplexCategory}

section Summands

/-- Restriction to the summands, followed by given additive equivalences. -/
private def cofanEquiv {A : Type 1} [Category.{0} A] [Preadditive A]
    {S : Type} {P : S → A} {c : Cofan P} (hc : IsColimit c)
    {G : A} {B : S → AddCommGrpCat.{0}} (e : ∀ s, (P s ⟶ G) ≃+ B s) :
    (c.pt ⟶ G) ≃+ (∀ s, B s) where
  toFun h s := e s (c.inj s ≫ h)
  invFun x := Cofan.IsColimit.desc hc fun s ↦ (e s).symm (x s)
  left_inv h := by
    apply Cofan.IsColimit.hom_ext hc
    intro s
    rw [Cofan.IsColimit.fac, AddEquiv.symm_apply_apply]
  right_inv x := by
    funext s
    dsimp only
    rw [Cofan.IsColimit.fac, AddEquiv.apply_symm_apply]
  map_add' h k := by
    funext s
    exact (congrArg (e s) (Preadditive.comp_add _ _ _ _ _ _)).trans (map_add _ _ _)

/-- Compare the pointwise product group with the categorical product. -/
private def productIso {S : Type} (B : S → AddCommGrpCat.{0}) :
    AddCommGrpCat.of (∀ s, B s) ≅ ∏ᶜ B :=
  (AddCommGrpCat.HasLimit.productLimitCone B).isLimit.conePointUniqueUpToIso
    (limit.isLimit (Discrete.functor B))

private theorem productIso_π {S : Type} (B : S → AddCommGrpCat.{0}) (s : S)
    (x : ∀ s, B s) : Pi.π B s ((productIso B).hom x) = x s :=
  ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp
    (AddCommGrpCat.HasLimit.productLimitCone B).isLimit
    (limit.isLimit (Discrete.functor B)) ⟨s⟩) x

/-- The free abelian presheaf on a representable corepresents evaluation. -/
private def freeYonedaEquiv (T : C) :
    (yoneda.obj T ⋙ AddCommGrpCat.free ⟶ F) ≃+ F.obj (op T) where
  toEquiv := ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv (yoneda.obj T) F).trans yonedaEquiv
  map_add' _ _ := rfl

end Summands

/-- Hom from the free presheaf on a level is the product of the values
of the coefficients at the first vertices. -/
def levelYonedaIso (Y : D) (a : SimplexCategory) :
    (preadditiveYoneda.obj F).obj (op (level U Y a ⋙ AddCommGrpCat.free)) ≅
      ((bar U F).obj (op Y)).obj a :=
  (cofanEquiv (isColimitLinearized U AddCommGrpCat.free Y a)
    (B := coeff F) (fun s ↦ freeYonedaEquiv F (s.chain.obj 0))).toAddCommGrpIso ≪≫
      productIso (coeff F)

section Formulas

variable {U}

/-- The coordinate at `s` evaluates on the generator given by the identity
of the first vertex of `s`. -/
theorem levelYonedaIso_π (s : Index U Y a) (h : level U Y a ⋙ AddCommGrpCat.free ⟶ F) :
    π F s ((levelYonedaIso U F Y a).hom h) =
      h.app (op (s.chain.obj 0)) (FreeAddCommGroup.of (Cell.mk s (𝟙 _))) := by
  refine (productIso_π (coeff F) s (fun r : Index U Y a ↦ freeYonedaEquiv F (r.chain.obj 0)
    (Functor.whiskerRight (ι r) AddCommGrpCat.free ≫ h))).trans ?_
  exact congrArg (h.app (op (s.chain.obj 0))) (FreeAddCommGroup.map_of_apply
    (f := (ι s).app (op (s.chain.obj 0))) (𝟙 _))

/-- Evaluation at a general generator is restriction of that coordinate
along the incoming edge. -/
theorem levelYonedaIso_apply {T : C} (s : Index U Y a) (g : T ⟶ s.chain.obj 0)
    (h : level U Y a ⋙ AddCommGrpCat.free ⟶ F) :
    h.app (op T) (FreeAddCommGroup.of (Cell.mk s g)) =
      F.map g.op (π F s ((levelYonedaIso U F Y a).hom h)) := by
  rw [levelYonedaIso_π]
  refine Eq.trans ?_ (h.naturality_apply g.op (FreeAddCommGroup.of (Cell.mk s (𝟙 _))))
  apply congrArg (h.app (op T))
  exact ((FreeAddCommGroup.map_of_apply (f := (level U Y a).map g.op)
    (Cell.mk s (𝟙 _))).trans (congrArg FreeAddCommGroup.of
      (congrArg (Cell.mk s) (Category.comp_id g)))).symm

/-- The inverse transformation is determined on every cell by the
corresponding projection and restriction. -/
theorem levelYonedaIso_inv_apply {T : C} (s : Index U Y a) (g : T ⟶ s.chain.obj 0)
    (x : ((bar U F).obj (op Y)).obj a) :
    ((levelYonedaIso U F Y a).inv x).app (op T) (FreeAddCommGroup.of (Cell.mk s g)) =
      F.map g.op (π F s x) := by
  refine (levelYonedaIso_apply F s g ((levelYonedaIso U F Y a).inv x)).trans ?_
  rw [Iso.inv_hom_id_apply]

end Formulas

/-- Natural transformations from each linearized simplicial level to `F`,
contravariant in the base by precomposition. -/
@[expose] def homCosimplicial : Dᵒᵖ ⥤ CosimplicialObject AddCommGrpCat.{0} :=
  (linearized U AddCommGrpCat.free ⋙ SimplicialObject.Augmented.drop).op ⋙
    (simplicialCosimplicialEquiv _).functor ⋙
    (Functor.whiskeringRight _ _ _).obj (preadditiveYoneda.obj F)

/-- In each degree the Hom group is taken in the category of presheaves. -/
theorem homCosimplicial_obj (Y : D) (a : SimplexCategory) :
    ((homCosimplicial U F).obj (op Y)).obj a =
      AddCommGrpCat.of ((((linearized U AddCommGrpCat.free).obj Y).left.obj (op a)) ⟶ F) := rfl

/-- The simplex action precomposes with the map on free presheaves. -/
theorem homCosimplicial_map (Y : D) (θ : a ⟶ b) :
    ((homCosimplicial U F).obj (op Y)).map θ =
      (preadditiveYoneda.obj F).map
        (Functor.whiskerRight ((simplicial U Y).map θ.op) AddCommGrpCat.free).op := rfl

/-- A change of base acts by precomposition on the linearized levels. -/
theorem homCosimplicial_pullback (f : Y ⟶ Z) (a : SimplexCategory) :
    ((homCosimplicial U F).map f.op).app a =
      (preadditiveYoneda.obj F).map
        (Functor.whiskerRight ((map U f).app (op a)) AddCommGrpCat.free).op := rfl

section Naturality

private theorem levelYonedaIso_simplex (Y : D) (θ : a ⟶ b) :
    ((homCosimplicial U F).obj (op Y)).map θ ≫ (levelYonedaIso U F Y b).hom =
      (levelYonedaIso U F Y a).hom ≫ ((bar U F).obj (op Y)).map θ := by
  apply AffineBar.hom_ext
  intro s
  erw [Category.assoc (levelYonedaIso U F Y a).hom, map_π]
  apply ConcreteCategory.hom_ext
  intro h
  change π F s ((levelYonedaIso U F Y b).hom
    (Functor.whiskerRight ((simplicial U Y).map θ.op) AddCommGrpCat.free ≫ h)) =
      F.map (s.first θ).op (π F (s.restrict θ) ((levelYonedaIso U F Y a).hom h))
  erw [levelYonedaIso_π, ← levelYonedaIso_apply]
  apply congrArg (h.app (op (s.chain.obj 0)))
  exact (FreeAddCommGroup.map_of_apply (f := ((simplicial U Y).map θ.op).app
    (op (s.chain.obj 0))) (Cell.mk s (𝟙 _))).trans (congrArg FreeAddCommGroup.of
      (congrArg (Cell.mk (s.restrict θ)) (Category.id_comp (s.first θ))))

private theorem levelYonedaIso_pullback (f : Y ⟶ Z) (a : SimplexCategory) :
    ((homCosimplicial U F).map f.op).app a ≫ (levelYonedaIso U F Y a).hom =
      (levelYonedaIso U F Z a).hom ≫ ((bar U F).map f.op).app a := by
  apply AffineBar.hom_ext
  intro s
  erw [Category.assoc (levelYonedaIso U F Z a).hom, pullback_π]
  apply ConcreteCategory.hom_ext
  intro h
  change π F s ((levelYonedaIso U F Y a).hom
    (Functor.whiskerRight ((map U f).app (op a)) AddCommGrpCat.free ≫ h)) =
      π F (s.post f) ((levelYonedaIso U F Z a).hom h)
  erw [levelYonedaIso_π, levelYonedaIso_π]
  exact congrArg (h.app (op (s.chain.obj 0))) (FreeAddCommGroup.map_of_apply
    (f := ((map U f).app (op a)).app (op (s.chain.obj 0))) (Cell.mk s (𝟙 _)))

end Naturality

/-- Paper: Theorem 7.3.1, p. 16. The affine bar construction is the
cosimplicial group of maps out of the linearized chart chains, naturally
for arbitrary morphisms of bases. -/
def barYonedaIso : homCosimplicial U F ≅ bar U F :=
  NatIso.ofComponents (fun Y ↦ NatIso.ofComponents (levelYonedaIso U F Y.unop)
    (fun θ ↦ levelYonedaIso_simplex U F Y.unop θ)) (fun f ↦
      NatTrans.ext (funext fun a ↦ levelYonedaIso_pullback U F f.unop a))

theorem barYonedaIso_hom_app (Y : D) (a : SimplexCategory) :
    ((barYonedaIso U F).hom.app (op Y)).app a = (levelYonedaIso U F Y a).hom := by rfl

theorem barYonedaIso_inv_app (Y : D) (a : SimplexCategory) :
    ((barYonedaIso U F).inv.app (op Y)).app a = (levelYonedaIso U F Y a).inv := by rfl

/-- The isomorphism at a base is given by evaluation on identity generators. -/
theorem barYonedaIso_π (s : Index U Y a) (h : level U Y a ⋙ AddCommGrpCat.free ⟶ F) :
    π F s (((barYonedaIso U F).hom.app (op Y)).app a h) =
      h.app (op (s.chain.obj 0)) (FreeAddCommGroup.of (Cell.mk s (𝟙 _))) :=
  levelYonedaIso_π F s h

/-- The comparison intertwines precomposition with pullback along `f`. -/
@[reassoc] theorem barYonedaIso_naturality (f : Y ⟶ Z) :
    (homCosimplicial U F).map f.op ≫ (barYonedaIso U F).hom.app (op Y) =
      (barYonedaIso U F).hom.app (op Z) ≫ (bar U F).map f.op :=
  (barYonedaIso U F).hom.naturality f.op

/-! ## Alternating cochains -/

section HomComplex

variable {A : Type 1} [Category.{0} A] [Preadditive A] (G : A)

/-- Apply `Hom(-, G)` to chain complexes. -/
@[expose] def chainHom : (ChainComplex A ℕ)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{0} ℕ :=
  HomologicalComplex.opFunctor A (.down ℕ) ⋙
    (preadditiveYoneda.obj G).mapHomologicalComplex _

theorem chainHom_X (K : ChainComplex A ℕ) (n : ℕ) :
    ((chainHom G).obj (op K)).X n = AddCommGrpCat.of (K.X n ⟶ G) := rfl

theorem chainHom_d (K : ChainComplex A ℕ) (i j : ℕ) :
    ((chainHom G).obj (op K)).d i j = (preadditiveYoneda.obj G).map (K.d j i).op := rfl

theorem chainHom_map_f {K L : ChainComplex A ℕ} (φ : K ⟶ L) (n : ℕ) :
    ((chainHom G).map φ.op).f n = (preadditiveYoneda.obj G).map (φ.f n).op := rfl

/-- Precomposition with the alternating face sum is the alternating coface sum. -/
private theorem alternatingHom_d (X : SimplicialObject A) (n : ℕ) :
    ((chainHom G).obj (op ((alternatingFaceMapComplex _).obj X))).d n (n + 1) =
      ((alternatingCofaceMapComplex _).obj (X.rightOp ⋙ preadditiveYoneda.obj G)).d n (n + 1) := by
  have h := CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD
    (X.rightOp ⋙ preadditiveYoneda.obj G)) n
  refine Eq.trans ?_ h.symm
  erw [chainHom_d, AlternatingFaceMapComplex.obj_d_eq, op_sum, Functor.map_sum]
  simp only [AlternatingCofaceMapComplex.objD, op_zsmul, Functor.map_zsmul]
  rfl

end HomComplex

/-- The alternating cochains of the Hom cosimplicial group identify with
the Hom complex of the alternating face chains. The degree maps are identities. -/
def alternatingHomIso :
    (chains U AddCommGrpCat.free).op ⋙ chainHom F ≅
      homCosimplicial U F ⋙ alternatingCofaceMapComplex _ :=
  NatIso.ofComponents
    (fun Y ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)
      (fun i j hij ↦ by
        obtain rfl : i + 1 = j := hij
        erw [Category.id_comp, Category.comp_id]
        exact (alternatingHom_d F ((linearized U AddCommGrpCat.free).obj Y.unop).left i).symm))
    (fun _ ↦ HomologicalComplex.hom_ext _ _ fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Paper: Theorem 7.3.1, p. 16. Alternating bar cochains are naturally
isomorphic to the cochains obtained by applying Hom to the chart resolution. -/
def barCochainsIso :
    (chains U AddCommGrpCat.free).op ⋙ chainHom F ≅ bar U F ⋙ alternatingCofaceMapComplex _ :=
  alternatingHomIso U F ≪≫ Functor.isoWhiskerRight (barYonedaIso U F) _

/-- The comparison on cochains uses the same Yoneda isomorphism in each degree. -/
theorem barCochainsIso_hom_f (Y : D) (n : ℕ) :
    ((barCochainsIso U F).hom.app (op Y)).f n = (levelYonedaIso U F Y ⦋n⦌).hom :=
  Category.id_comp _

theorem barCochainsIso_inv_f (Y : D) (n : ℕ) :
    ((barCochainsIso U F).inv.app (op Y)).f n = (levelYonedaIso U F Y ⦋n⦌).inv :=
  Category.comp_id _

/-- Precomposition with the map of resolutions is pullback on bar cochains. -/
@[reassoc] theorem barCochainsIso_naturality (f : Y ⟶ Z) :
    (chainHom F).map ((chains U AddCommGrpCat.free).map f).op ≫
        (barCochainsIso U F).hom.app (op Y) =
      (barCochainsIso U F).hom.app (op Z) ≫
        (alternatingCofaceMapComplex _).map ((bar U F).map f.op) :=
  (barCochainsIso U F).hom.naturality f.op

/-- The cochain differential corresponds to precomposition with the differential
of `chains`. -/
@[reassoc] theorem barCochainsIso_d (Y : D) (n : ℕ) :
    (preadditiveYoneda.obj F).map (((chains U AddCommGrpCat.free).obj Y).d (n + 1) n).op ≫
        (levelYonedaIso U F Y ⦋n + 1⦌).hom =
      (levelYonedaIso U F Y ⦋n⦌).hom ≫
        ((alternatingCofaceMapComplex _).obj ((bar U F).obj (op Y))).d n (n + 1) := by
  have h := ((barCochainsIso U F).hom.app (op Y)).comm n (n + 1)
  rw [barCochainsIso_hom_f, barCochainsIso_hom_f] at h
  exact h.symm

/-! ## Augmentation -/

section Single

open HomologicalComplex

variable {A : Type 1} [Category.{0} A] [Preadditive A] [HasZeroObject A] (G : A)

/-- Hom out of a chain complex concentrated in degree zero is concentrated
in degree zero, with the same Hom group there. -/
private def chainHomSingleAt (P : A) :
    (CochainComplex.single₀ _).obj ((preadditiveYoneda.obj G).obj (op P)) ≅
      (chainHom G).obj (op ((ChainComplex.single₀ _).obj P)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ match n with
      | 0 => Iso.refl _
      | n + 1 => (isZero_single_obj_X (.up ℕ) 0 _ _ (Nat.succ_ne_zero n)).iso
          ((preadditiveYoneda.obj G).map_isZero
            (isZero_single_obj_X (.down ℕ) 0 P _ (Nat.succ_ne_zero n)).op))
    (fun i j _ ↦ by
      erw [chainHom_d, single_obj_d, op_zero, Functor.map_zero, comp_zero,
        single_obj_d, zero_comp])

/-- Identification of the source of precomposition with the augmentation,
natural in the object placed in degree zero. -/
def chainHomSingleIso :
    preadditiveYoneda.obj G ⋙ CochainComplex.single₀ _ ≅
      (ChainComplex.single₀ A).op ⋙ chainHom G :=
  NatIso.ofComponents (fun P ↦ chainHomSingleAt G P.unop) (fun f ↦ by
    apply from_single_hom_ext
    change ((CochainComplex.single₀ _).map ((preadditiveYoneda.obj G).map f)).f 0 ≫ 𝟙 _ =
      𝟙 _ ≫ ((chainHom G).map ((ChainComplex.single₀ A).map f.unop).op).f 0
    erw [Category.id_comp, Category.comp_id, chainHom_map_f,
      ChainComplex.single₀_map_f_zero, CochainComplex.single₀_map_f_zero]
    rfl)

theorem chainHomSingleIso_hom_f_zero (P : A) :
    ((chainHomSingleIso G).hom.app (op P)).f 0 = 𝟙 _ := by rfl

end Single

/-- Sections over the base are natural transformations from the free abelian
presheaf on its restricted representable. -/
@[expose] def restrictedSections : Dᵒᵖ ⥤ AddCommGrpCat.{0} :=
  (Presheaf.restrictedYoneda U ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).op ⋙
    preadditiveYoneda.obj F

theorem restrictedSections_obj (Y : D) :
    (restrictedSections U F).obj (op Y) =
      AddCommGrpCat.of ((Presheaf.restrictedYoneda U).obj Y ⋙ AddCommGrpCat.free ⟶ F) := rfl

theorem restrictedSections_map (f : Y ⟶ Z) :
    (restrictedSections U F).map f.op = (preadditiveYoneda.obj F).map
      (Functor.whiskerRight ((Presheaf.restrictedYoneda U).map f) AddCommGrpCat.free).op := rfl

/-- Paper: Theorem 7.3.1, p. 16. Restriction of sections to the alternating
bar cochains, natural for every change of base. -/
def barAugmentation :
    restrictedSections U F ⋙ CochainComplex.single₀ _ ⟶ bar U F ⋙ alternatingCofaceMapComplex _ :=
  Functor.whiskerLeft
      (Presheaf.restrictedYoneda U ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).op
      (chainHomSingleIso F).hom ≫
    Functor.whiskerRight (NatTrans.op (ε U AddCommGrpCat.free)) (chainHom F) ≫
      (barCochainsIso U F).hom

/-- The augmentation is precomposition with the chain map `ε`, via the
degree-zero identification and the Yoneda comparison. -/
theorem barAugmentation_app (Y : D) :
    (barAugmentation U F).app (op Y) =
      (chainHomSingleIso F).hom.app (op ((Presheaf.restrictedYoneda U).obj Y ⋙
        AddCommGrpCat.free)) ≫
      (chainHom F).map ((ε U AddCommGrpCat.free).app Y).op ≫
        (barCochainsIso U F).hom.app (op Y) := by rfl

/-- Degree zero is precomposition with `ε.f 0` followed by the degree-zero
Yoneda isomorphism. -/
theorem barAugmentation_f_zero (Y : D) :
    ((barAugmentation U F).app (op Y)).f 0 =
      (preadditiveYoneda.obj F).map (((ε U AddCommGrpCat.free).app Y).f 0).op ≫
        (levelYonedaIso U F Y ⦋0⦌).hom := by
  rw [barAugmentation_app, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  erw [chainHomSingleIso_hom_f_zero, Category.id_comp, chainHom_map_f, barCochainsIso_hom_f]

/-- A section evaluates at the structure map of the first chart. -/
theorem barAugmentation_π (s : Index U Y ⦋0⦌)
    (h : (Presheaf.restrictedYoneda U).obj Y ⋙ AddCommGrpCat.free ⟶ F) :
    π F s (((barAugmentation U F).app (op Y)).f 0 h) =
      h.app (op (s.chain.obj 0)) (FreeAddCommGroup.of s.base) := by
  rw [barAugmentation_f_zero]
  refine (levelYonedaIso_π F s (((ε U AddCommGrpCat.free).app Y).f 0 ≫ h)).trans ?_
  apply congrArg (h.app (op (s.chain.obj 0)))
  refine (freeAbelianResolution_π_apply U (Cell.mk s (𝟙 _))).trans ?_
  dsimp only
  rw [U.map_id, Category.id_comp]

/-- Pullback of sections commutes with the map into bar cochains. -/
@[reassoc] theorem barAugmentation_naturality (f : Y ⟶ Z) :
    (CochainComplex.single₀ _).map ((restrictedSections U F).map f.op) ≫
        (barAugmentation U F).app (op Y) =
      (barAugmentation U F).app (op Z) ≫
        (alternatingCofaceMapComplex _).map ((bar U F).map f.op) :=
  (barAugmentation U F).naturality f.op

section Injectives

/-- Applying Hom into an injective object to a quasi-isomorphism of chains
gives a quasi-isomorphism of cochains. -/
private theorem quasiIso_chainHom {A : Type 1} [Category.{0} A] [Abelian A]
    (G : A) [Injective G] {K L : ChainComplex A ℕ} (φ : K ⟶ L) (h : QuasiIso φ) :
    QuasiIso ((chainHom G).map φ.op) := by
  have := (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj G).mp
    inferInstance
  have : (preadditiveYoneda.obj G).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  have := (HomologicalComplex.quasiIso_opFunctor_map_iff φ).mpr h
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    ((HomologicalComplex.opFunctor _ _).map φ.op) (preadditiveYoneda.obj G)

private theorem quasiIso_comp_isos {K L M N : CochainComplex AddCommGrpCat.{0} ℕ}
    (e : K ≅ L) (φ : L ⟶ M) (e' : M ≅ N) (h : QuasiIso φ) :
    QuasiIso (e.hom ≫ φ ≫ e'.hom) := by
  infer_instance

/-- The augmented bar cochains compute sections for any injective presheaf. -/
theorem quasiIso_barAugmentation_of_injective [Injective F] (Y : D) :
    QuasiIso ((barAugmentation U F).app (op Y)) := by
  rw [barAugmentation_app]
  exact quasiIso_comp_isos
    ((chainHomSingleIso F).app (op ((Presheaf.restrictedYoneda U).obj Y ⋙ AddCommGrpCat.free)))
    ((chainHom F).map ((ε U AddCommGrpCat.free).app Y).op) ((barCochainsIso U F).app (op Y))
    (quasiIso_chainHom F _ (quasiIso_ε U AddCommGrpCat.free Y))

/-- Paper: Theorem 7.3.1, p. 16. For an injective abelian sheaf, sections
over the restricted representable in degree zero map quasi-isomorphically
to the alternating cochains on all chart chains over the base. -/
theorem quasiIso_barAugmentation {J : GrothendieckTopology C}
    (I : Sheaf J AddCommGrpCat.{0}) [Injective I] (Y : D) :
    QuasiIso ((barAugmentation U I.obj).app (op Y)) := by
  have : (sheafToPresheaf J AddCommGrpCat.{0}).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction _ _)
  have : Injective I.obj := (sheafToPresheaf J AddCommGrpCat.{0}).injective_obj I
  exact quasiIso_barAugmentation_of_injective U I.obj Y

end Injectives

end Masullo.ADII.Descent.AffineBar.Representables
