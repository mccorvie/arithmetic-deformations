module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Masullo.ArithmeticDeformations.II.Sec7d_SimplexChains_Imports

/-!
# Simplex chains resolving the constant diagram

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–854).
We construct the usual resolution mentioned in the proof, using unnormalized
chains. The representing simplex varies contravariantly and the simplex
at which the diagram is evaluated varies covariantly.

The degreewise linear Yoneda equivalence computes precomposition with the
boundary as the alternating coface sum. For exactness we evaluate at each
simplex separately, where adjoining the initial vertex contracts the
augmented chains.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

variable (R : Type) [CommRing R]

/-- The free linear covariant representables of Δ, simplicial in the representing object. -/
@[expose] def simplexFree : SimplicialObject (SimplexCategory ⥤ ModuleCat.{0} R) :=
  coyoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R)

section Yoneda

variable {R} {a b c : SimplexCategory} {F G : SimplexCategory ⥤ ModuleCat.{0} R}

/-- Postcomposition describes the diagram maps on the standard basis. -/
@[simp] theorem simplexFree_map_mk (R : Type) [CommRing R] (f : a ⟶ b) (g : b ⟶ c) :
    ((simplexFree R).obj (op a)).map g (ModuleCat.freeMk f) =
      ModuleCat.freeMk (f ≫ g) :=
  ModuleCat.free_map_apply _ _

/-- Precomposition describes the simplicial maps on the standard basis. -/
@[simp] theorem simplexFree_app_mk (R : Type) [CommRing R] (f : a ⟶ b) (g : b ⟶ c) :
    ((simplexFree R).map f.op).app c (ModuleCat.freeMk g) =
      ModuleCat.freeMk (f ≫ g) :=
  ModuleCat.free_map_apply _ _

/-- The natural transformation determined by the image of the identity simplex. -/
@[expose] def simplexFreeDesc (x : F.obj a) : (simplexFree R).obj (op a) ⟶ F where
  app b := ModuleCat.freeDesc (R := R) (M := F.obj b) (↾fun f : a ⟶ b ↦ F.map f x)
  naturality b c g := by
    apply ModuleCat.free_hom_ext
    intro f
    erw [ModuleCat.comp_apply, ModuleCat.comp_apply, simplexFree_map_mk,
      ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    exact ConcreteCategory.congr_hom (F.map_comp f g) x

@[simp] theorem simplexFreeDesc_app_mk (x : F.obj a) (f : a ⟶ b) :
    (simplexFreeDesc x).app b (ModuleCat.freeMk f) = F.map f x :=
  ModuleCat.freeDesc_apply _ _

/-- Linear Yoneda for covariant diagrams of modules. -/
@[expose] def simplexFreeHomEquiv (a : SimplexCategory) (F : SimplexCategory ⥤ ModuleCat.{0} R) :
    ((simplexFree R).obj (op a) ⟶ F) ≃ₗ[R] F.obj a where
  toFun φ := φ.app a (ModuleCat.freeMk (𝟙 a))
  invFun x := simplexFreeDesc x
  left_inv φ := by
    apply NatTrans.ext
    funext b
    apply ModuleCat.free_hom_ext
    intro f
    erw [simplexFreeDesc_app_mk, ← φ.naturality_apply, simplexFree_map_mk, Category.id_comp]
    rfl
  right_inv x := (simplexFreeDesc_app_mk x (𝟙 a)).trans (ConcreteCategory.congr_hom (F.map_id a) x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem simplexFreeHomEquiv_apply (φ : (simplexFree R).obj (op a) ⟶ F) :
    simplexFreeHomEquiv a F φ = φ.app a (ModuleCat.freeMk (𝟙 a)) := rfl

theorem simplexFreeHomEquiv_symm_apply (x : F.obj a) :
    (simplexFreeHomEquiv a F).symm x = simplexFreeDesc x := rfl

/-- Naturality of the free extension as the representing simplex varies. -/
@[reassoc] theorem simplexFree_map_desc (f : a ⟶ b) (x : F.obj a) :
    (simplexFree R).map f.op ≫ simplexFreeDesc x = simplexFreeDesc (F.map f x) := by
  apply NatTrans.ext
  funext c
  apply ModuleCat.free_hom_ext
  intro g
  erw [NatTrans.comp_app, ModuleCat.comp_apply, simplexFree_app_mk,
    simplexFreeDesc_app_mk, simplexFreeDesc_app_mk, F.map_comp, ModuleCat.comp_apply]

@[simp] theorem simplexFreeHomEquiv_comp (φ : (simplexFree R).obj (op a) ⟶ F) (ψ : F ⟶ G) :
    simplexFreeHomEquiv a G (φ ≫ ψ) = ψ.app a (simplexFreeHomEquiv a F φ) := rfl

/-- Linear Yoneda turns a lift along an epimorphism of diagrams into a lift at one object. -/
instance simplexFree_projective (R : Type) [CommRing R] (a : SimplexCategory) :
    Projective ((simplexFree R).obj (op a)) where
  factors {E X} f e _ := by
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (e.app a)).mp inferInstance
      (simplexFreeHomEquiv a X f)
    refine ⟨(simplexFreeHomEquiv a E).symm x, (simplexFreeHomEquiv a X).injective ?_⟩
    rw [simplexFreeHomEquiv_comp, LinearEquiv.apply_symm_apply, hx]

end Yoneda

/-- Paper: Theorem 7.2.1, p. 14. The unit module as a constant cosimplicial diagram. -/
@[expose] def simplexUnit : SimplexCategory ⥤ ModuleCat.{0} R :=
  (Functor.const _).obj (ModuleCat.of R R)

/-- Paper: Theorem 7.2.1, p. 14. The resolution before taking chains.
Every simplex maps to the generator of the constant diagram. -/
@[expose] def simplexAugmented : SimplicialObject.Augmented (SimplexCategory ⥤ ModuleCat.{0} R) where
  left := simplexFree R
  right := simplexUnit R
  hom :=
    { app := fun a ↦ simplexFreeDesc (F := simplexUnit R) (a := a.unop) (1 : R)
      naturality := by
        rintro ⟨a⟩ ⟨b⟩ f
        change (simplexFree R).map f.unop.op ≫ simplexFreeDesc (F := simplexUnit R) (a := b)
          (1 : R) = _ ≫ 𝟙 _
        erw [simplexFree_map_desc, Category.comp_id]
        rfl }

/-- Paper: Theorem 7.2.1, p. 14. Unnormalized chains on the standard simplices,
in homological degrees. -/
@[expose] def simplexChainsNat : ChainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℕ :=
  (alternatingFaceMapComplex _).obj (simplexFree R)

/-- Paper: Theorem 7.2.1, p. 14. The cohomologically indexed weight for the
resolution of the constant diagram on Δ. Degree `-n` contains all `n`-simplices. -/
@[expose] def simplexChains : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ :=
  (simplexChainsNat R).extend ComplexShape.embeddingDownNat

/-- Identification in the diagram category, natural in the target simplex. -/
@[expose] def simplexChainsXIso (n : ℕ) :
    (simplexChains R).X (-(n : ℤ)) ≅ (simplexFree R).obj (op ⦋n⦌) :=
  (simplexChainsNat R).extendXIso ComplexShape.embeddingDownNat
    (ComplexShape.embeddingDownNat_f n)

/-- At a simplex `b`, the term is the free module on maps `⦋n⦌ ⟶ b`. -/
@[expose] def simplexChainsXIsoApp (n : ℕ) (b : SimplexCategory) :
    ((simplexChains R).X (-(n : ℤ))).obj b ≅ ModuleCat.of R ((⦋n⦌ ⟶ b) →₀ R) :=
  (simplexChainsXIso R n).app b

/-- The basis element indexed by `f`, in degree `-n`. -/
@[expose] def simplexChainGen {n : ℕ} {b : SimplexCategory} (f : ⦋n⦌ ⟶ b) :
    ((simplexChains R).X (-(n : ℤ))).obj b :=
  (simplexChainsXIso R n).inv.app b (ModuleCat.freeMk f)

@[simp] theorem simplexChainsXIsoApp_gen {n : ℕ} {b : SimplexCategory} (f : ⦋n⦌ ⟶ b) :
    (simplexChainsXIsoApp R n b).hom (simplexChainGen R f) = Finsupp.single f 1 :=
  ConcreteCategory.congr_hom ((simplexChainsXIso R n).app b).inv_hom_id (ModuleCat.freeMk f)

/-- Naturality of the generators in the target simplex. -/
@[simp] theorem simplexChainGen_map {n : ℕ} {b c : SimplexCategory} (f : ⦋n⦌ ⟶ b) (g : b ⟶ c) :
    ((simplexChains R).X (-(n : ℤ))).map g (simplexChainGen R f) =
      simplexChainGen R (f ≫ g) := by
  unfold simplexChainGen
  erw [← (simplexChainsXIso R n).inv.naturality_apply, simplexFree_map_mk]

instance simplexChainsNat_projective (n : ℕ) : Projective ((simplexChainsNat R).X n) :=
  simplexFree_projective R ⦋n⦌

instance simplexChains_projective (i : ℤ) : Projective ((simplexChains R).X i) := by
  unfold simplexChains
  infer_instance

instance simplexChains_isStrictlyLE : (simplexChains R).IsStrictlyLE 0 := by
  unfold simplexChains
  infer_instance

/-- The resolution is K-projective because it is bounded above with projective terms. -/
instance simplexChains_isKProjective : (simplexChains R).IsKProjective :=
  CochainComplex.isKProjective_of_projective _ 0

/-- The differential in the free diagram coordinates. -/
theorem simplexChains_d (n : ℕ) :
    (simplexChains R).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) =
      (simplexChainsXIso R (n + 1)).hom ≫
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (simplexFree R).map (SimplexCategory.δ i).op) ≫
        (simplexChainsXIso R n).inv := by
  refine ((simplexChainsNat R).extend_d_eq ComplexShape.embeddingDownNat
    (ComplexShape.embeddingDownNat_f (n + 1)) (ComplexShape.embeddingDownNat_f n)).trans ?_
  exact congrArg (fun d ↦ (simplexChainsXIso R (n + 1)).hom ≫ d ≫ (simplexChainsXIso R n).inv)
    (AlternatingFaceMapComplex.obj_d_eq (simplexFree R) n)

section Evaluation

variable {R}

private theorem sum_apply {F G : SimplexCategory ⥤ ModuleCat.{0} R} {ι : Type}
    (b : SimplexCategory) (s : Finset ι) (f : ι → (F ⟶ G)) (x : F.obj b) :
    (∑ i ∈ s, f i).app b x = ∑ i ∈ s, (f i).app b x := by
  rw [NatTrans.app_sum]
  exact (congrArg (fun g ↦ g x) (ModuleCat.hom_sum (fun i ↦ (f i).app b) s)).trans
    (LinearMap.sum_apply _ _ _)

end Evaluation

/-- The boundary of a generator is the alternating sum of its faces, retaining
degenerate simplices. -/
theorem simplexChains_d_gen {n : ℕ} {b : SimplexCategory} (f : ⦋n + 1⦌ ⟶ b) :
    ((simplexChains R).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))).app b (simplexChainGen R f) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • simplexChainGen R (SimplexCategory.δ i ≫ f) := by
  rw [simplexChains_d, NatTrans.comp_app, NatTrans.comp_app, ModuleCat.comp_apply]
  have h : (simplexChainsXIso R (n + 1)).hom.app b (simplexChainGen R f) = ModuleCat.freeMk f :=
    simplexChainsXIsoApp_gen R f
  erw [h, ModuleCat.comp_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [NatTrans.app_zsmul]
  change (simplexChainsXIso R n).inv.app b
    ((-1 : ℤ) ^ i.val • ((simplexFree R).map (SimplexCategory.δ i).op).app b
      (ModuleCat.freeMk f)) = _
  erw [map_zsmul, simplexFree_app_mk]
  rfl

section ChainsYoneda

variable {R} {n : ℕ} {F G : SimplexCategory ⥤ ModuleCat.{0} R}

/-- Linear Yoneda in the grading of `simplexChains`. This uses only one
degree of the weight and applies to any coefficient diagram. -/
@[expose] def simplexChainsHomEquiv (n : ℕ) (F : SimplexCategory ⥤ ModuleCat.{0} R) :
    ((simplexChains R).X (-(n : ℤ)) ⟶ F) ≃ₗ[R] F.obj ⦋n⦌ :=
  (Linear.homCongr R (simplexChainsXIso R n) (Iso.refl F)).trans (simplexFreeHomEquiv ⦋n⦌ F)

theorem simplexChainsHomEquiv_apply (φ : (simplexChains R).X (-(n : ℤ)) ⟶ F) :
    simplexChainsHomEquiv n F φ = φ.app ⦋n⦌ (simplexChainGen R (𝟙 ⦋n⦌)) := rfl

/-- Naturality in the coefficient diagram. -/
@[simp] theorem simplexChainsHomEquiv_comp (φ : (simplexChains R).X (-(n : ℤ)) ⟶ F) (ψ : F ⟶ G) :
    simplexChainsHomEquiv n G (φ ≫ ψ) = ψ.app ⦋n⦌ (simplexChainsHomEquiv n F φ) := rfl

/-- The value on any generator is transported from the identity simplex. -/
theorem simplexChainGen_app {b : SimplexCategory} (f : ⦋n⦌ ⟶ b)
    (φ : (simplexChains R).X (-(n : ℤ)) ⟶ F) :
    φ.app b (simplexChainGen R f) = F.map f (simplexChainsHomEquiv n F φ) := by
  rw [simplexChainsHomEquiv_apply, ← φ.naturality_apply, simplexChainGen_map, Category.id_comp]

@[simp] theorem simplexChainsHomEquiv_symm_gen {b : SimplexCategory} (f : ⦋n⦌ ⟶ b)
    (x : F.obj ⦋n⦌) :
    ((simplexChainsHomEquiv n F).symm x).app b (simplexChainGen R f) = F.map f x := by
  rw [simplexChainGen_app, LinearEquiv.apply_symm_apply]

/-- Under linear Yoneda, precomposition with the boundary is the alternating
coface sum. -/
theorem simplexChainsHomEquiv_d (φ : (simplexChains R).X (-(n : ℤ)) ⟶ F) :
    simplexChainsHomEquiv (n + 1) F
        ((simplexChains R).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) ≫ φ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F.map (SimplexCategory.δ i)
        (simplexChainsHomEquiv n F φ) := by
  rw [simplexChainsHomEquiv_apply, NatTrans.comp_app, ModuleCat.comp_apply, simplexChains_d_gen,
    map_sum]
  simp only [Category.comp_id, map_zsmul, simplexChainGen_app]

end ChainsYoneda

/-- Paper: Theorem 7.2.1, p. 14. Augmentation of the usual simplex resolution,
with the constant unit diagram in cohomological degree zero. -/
def simplexChainsAugmentation :
    simplexChains R ⟶ (CochainComplex.singleFunctor _ 0).obj (simplexUnit R) :=
  HomologicalComplex.extendMap (AlternatingFaceMapComplex.ε.app (simplexAugmented R))
      ComplexShape.embeddingDownNat ≫
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat (simplexUnit R) 0 0
      (by simp)).hom

/-- Degree zero of the augmentation in the free diagram coordinates. -/
theorem simplexChainsAugmentation_f_zero :
    (simplexChainsAugmentation R).f 0 =
      (simplexChainsXIso R 0).hom ≫ simplexFreeDesc (F := simplexUnit R) (a := ⦋0⦌) (1 : R) := by
  unfold simplexChainsAugmentation
  erw [HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ _ (i := 0) (by simp),
    HomologicalComplex.extendSingleIso_hom_f, AlternatingFaceMapComplex.ε_app_f_zero]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- All other components of the augmentation vanish. -/
@[simp] theorem simplexChainsAugmentation_f_ne {i : ℤ} (hi : i ≠ 0) :
    (simplexChainsAugmentation R).f i = 0 :=
  (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (simplexUnit R) i hi).eq_of_tgt _ _

/-- In degree zero the augmentation sends every vertex to one. -/
@[simp] theorem simplexChainsAugmentation_gen {b : SimplexCategory} (f : ⦋0⦌ ⟶ b) :
    ((simplexChainsAugmentation R).f 0).app b (simplexChainGen R f) = (1 : R) := by
  have h : (simplexChainsXIso R 0).hom.app b (simplexChainGen R f) = ModuleCat.freeMk f :=
    simplexChainsXIsoApp_gen R f
  erw [simplexChainsAugmentation_f_zero, NatTrans.comp_app, ModuleCat.comp_apply, h]
  exact simplexFreeDesc_app_mk (F := simplexUnit R) (a := ⦋0⦌) (1 : R) f

section Contraction

open SimplicialObject.Augmented

/-- Evaluation recovers the free augmented standard simplex. The point is
identified using the free module on a singleton. -/
private def standardSimplexIso (b : SimplexCategory) :
    ((whiskering _ _).obj (ModuleCat.free R)).obj (SSet.Augmented.stdSimplex.obj b) ≅
    ((whiskering _ _).obj ((evaluation _ _).obj b)).obj (simplexAugmented R) := by
  refine Comma.isoMk (Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{0, 0}.app b) (ModuleCat.free R))
    ((ModuleCat.free R).mapIso Types.terminalIso ≪≫ (ModuleCat.FreeMonoidal.εIso R).symm) ?_
  apply NatTrans.ext
  funext a
  apply ModuleCat.free_hom_ext
  intro x
  change ((ModuleCat.free R).map ((uliftYonedaIsoYoneda.{0, 0}.hom.app b).app a) ≫
      (simplexFreeDesc (F := simplexUnit R) (a := a.unop) (1 : R)).app b) (ModuleCat.freeMk x) =
    (((ModuleCat.free R).map (terminal.from _) ≫ 𝟙 _) ≫
      (ModuleCat.free R).map Types.terminalIso.hom ≫ (ModuleCat.FreeMonoidal.εIso R).inv)
        (ModuleCat.freeMk x)
  erw [ModuleCat.comp_apply, ModuleCat.free_map_apply, simplexFreeDesc_app_mk,
    Category.comp_id, ModuleCat.comp_apply, ModuleCat.free_map_apply,
    ModuleCat.comp_apply, ModuleCat.free_map_apply, ModuleCat.FreeMonoidal.εIso_inv_freeMk]
  rfl

/-- The extra degeneracy is taken separately at each target simplex. -/
private def evaluatedExtraDegeneracy (b : SimplexCategory) :
    ExtraDegeneracy (((whiskering _ _).obj ((evaluation _ _).obj b)).obj (simplexAugmented R)) :=
  ExtraDegeneracy.ofIso (standardSimplexIso R b)
    ((SSet.Augmented.StandardSimplex.extraDegeneracy b).map (ModuleCat.free R))

end Contraction

section Augmentation

open SimplicialObject.Augmented HomologicalComplex

/-- Applying an additive functor commutes with the augmentation, after the
canonical identifications of chains and of the single complex. -/
private theorem map_augmentation {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (X : SimplicialObject.Augmented C) (F : C ⥤ D) [F.Additive] :
    (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X.left ≫
        AlternatingFaceMapComplex.ε.app (((whiskering _ _).obj F).obj X) =
      (F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X) ≫
        (singleMapHomologicalComplex F (.down ℕ) 0).hom.app X.right := by
  apply to_single_hom_ext
  erw [comp_f, comp_f, Functor.mapHomologicalComplex_map_f,
    AlternatingFaceMapComplex.ε_app_f_zero, AlternatingFaceMapComplex.ε_app_f_zero,
    singleMapHomologicalComplex_hom_app_self, ChainComplex.single₀ObjXSelf,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, F.map_id,
    Category.comp_id, Category.comp_id]
  change 𝟙 _ ≫ (F.map (X.hom.app (op ⦋0⦌)) ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.comp_id]

private theorem quasiIso_map_augmentation {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (X : SimplicialObject.Augmented C) (F : C ⥤ D) [F.Additive]
    (ed : ExtraDegeneracy (((whiskering _ _).obj F).obj X)) :
    QuasiIso ((F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X)) := by
  refine (quasiIso_iff_of_arrow_mk_iso _
    (AlternatingFaceMapComplex.ε.app (((whiskering _ _).obj F).obj X)) ?_).mpr
    ed.homotopyEquiv.quasiIso_hom
  exact Arrow.isoMk ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X.left)
    ((singleMapHomologicalComplex F (.down ℕ) 0).app X.right) (map_augmentation X F)

/-- The augmentation in homological grading is a quasi-isomorphism. -/
theorem simplexAugmented_quasiIso :
    QuasiIso (AlternatingFaceMapComplex.ε.app (simplexAugmented R)) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro b
  exact quasiIso_map_augmentation _ _ (evaluatedExtraDegeneracy R b)

end Augmentation

/-- Paper: Theorem 7.2.1, p. 14. The same resolution packaged in Mathlib's
homological grading, before extension to the integers. -/
@[expose] def simplexProjectiveResolution : ProjectiveResolution (simplexUnit R) where
  complex := simplexChainsNat R
  π := AlternatingFaceMapComplex.ε.app (simplexAugmented R)
  quasiIso := simplexAugmented_quasiIso R

/-- Paper: Theorem 7.2.1, p. 14. The simplex chains resolve the constant unit.
Evaluation detects quasi-isomorphisms, and each evaluated standard simplex
contracts by its extra degeneracy. -/
instance simplexChainsAugmentation_quasiIso : QuasiIso (simplexChainsAugmentation R) := by
  let ε := AlternatingFaceMapComplex.ε.app (simplexAugmented R)
  let e := HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat (simplexUnit R)
    0 0 (by simp)
  have hε : QuasiIso (HomologicalComplex.extendMap ε ComplexShape.embeddingDownNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (simplexAugmented_quasiIso R)
  exact (quasiIso_iff_comp_right _ e.hom).mpr hε

end Masullo.ADII.Higher.Weighted
