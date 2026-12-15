module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Diagonal
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! Derived completeness of the normalized diagonal in §I.3.2.1.

The test for completeness at a scalar is invertibility of
`oneSubSmulShift` on a countable product. Alternating cochains, extension
by zero and passage to the derived category preserve those products.
We can therefore test the shift map on a bicosimplicial module before
taking the diagonal. In each row it induces a quasi-isomorphism, so the
diagonal lemma applies. The Dold–Kan projector identifies the normalized
subcomplex used in §I.1.6.4 with the alternating complex up to quasi-isomorphism.
This argument needs completeness only of the row complexes. -/

noncomputable section
namespace Masullo.ADII.Descent
open CategoryTheory Limits Opposite AlgebraicTopology Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section Completeness
variable {R : Type} [CommRing R]

private theorem complete_iso {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    [HasProductsOfShape ℕ C] {X Y : C} (e : X ≅ Y) (r : R) :
    IsDerivedCompleteAt X r ↔ IsDerivedCompleteAt Y r := by
  rw [isDerivedCompleteAt_iff_isIso, isDerivedCompleteAt_iff_isIso,
    ← isIso_comp_right_iff _ (Limits.Pi.map (fun _ : ℕ ↦ e.hom)), oneSubSmulShift_naturality,
    isIso_comp_left_iff]

private theorem complete_map_iff {C D : Type*}
    [Category* C] [Preadditive C] [Linear R C] [HasProductsOfShape ℕ C]
    [Category* D] [Preadditive D] [Linear R D] [HasProductsOfShape ℕ D]
    (F : C ⥤ D) [F.Additive] [F.Linear R] [PreservesLimitsOfShape (Discrete ℕ) F]
    (X : C) (r : R) :
    IsDerivedCompleteAt (F.obj X) r ↔ IsIso (F.map (oneSubSmulShift X r)) := by
  let p := piComparison F (fun _ : ℕ ↦ X)
  have hp : p ≫ oneSubSmulShift (F.obj X) r = F.map (oneSubSmulShift X r) ≫ p := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Category.assoc, piComparison_comp_π, piComparison_comp_π,
      ← F.map_comp, oneSubSmulShift_π, F.map_sub, F.map_smul]
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff p, hp, isIso_comp_right_iff]

private theorem complete_pi {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    [HasProductsOfShape ℕ C] {I : Type} [HasProductsOfShape I C] (X : I → C)
    (r : R) (hX : ∀ i, IsDerivedCompleteAt (X i) r) : IsDerivedCompleteAt (∏ᶜ X) r := by
  let D := Discrete.functor X
  let F := lim (J := Discrete I) (C := C)
  have : F.Additive := by
    constructor
    intro A B f g
    apply limit.hom_ext
    intro i
    simp only [F, lim_map, limMap_π, NatTrans.app_add, Preadditive.comp_add, Preadditive.add_comp]
  have : F.Linear R := by
    constructor
    intro A B f a
    apply limit.hom_ext
    intro i
    simp only [F, lim_map, limMap_π, NatTrans.app_smul, Linear.comp_smul, Linear.smul_comp]
  apply isDerivedCompleteAt_map F D r
  rw [isDerivedCompleteAt_iff_isIso]
  have : ∀ i, IsIso ((oneSubSmulShift D r).app i) := by
    intro i
    let E := (evaluation (Discrete I) C).obj i
    have : E.Linear R := ⟨fun {_ _} _ _ ↦ rfl⟩
    exact (complete_map_iff E D r).mp (hX i.as)
  exact NatIso.isIso_of_isIso_app _

end Completeness

section Cochains
variable {R : Type} [CommRing R]
local notation "ModR" => ModuleCat R
local notation "Alt" => alternatingCofaceMapComplex ModR
local notation "Ext" => ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat ModR

private instance altAdd : (Alt).Additive where
  map_add := by intros; ext n : 1; rfl

private instance altLinear : (Alt).Linear R where
  map_smul f r := by ext n : 1; rfl

private instance extendLinear : (Ext).Linear R where
  map_smul {X Y} f r := by
    ext j : 1
    by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
    · obtain ⟨n, hn⟩ := hj
      change (HomologicalComplex.extendMap (r • f) _).f j = r • (HomologicalComplex.extendMap f _).f j
      rw [HomologicalComplex.extendMap_f _ _ hn, HomologicalComplex.extendMap_f _ _ hn]
      change _ ≫ (r • f.f n) ≫ _ = _
      rw [Linear.smul_comp, Linear.comp_smul]
    · exact (X.isZero_extend_X _ j (fun n hn ↦ hj ⟨n, hn⟩)).eq_of_src _ _

private instance altProducts (I : Type) :
    PreservesLimitsOfShape (Discrete I) (Alt) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n ↦
    inferInstanceAs (PreservesLimitsOfShape (Discrete I) ((evaluation _ ModR).obj ⦋n⦌))

private instance extendProducts (I : Type) :
    PreservesLimitsOfShape (Discrete I) (Ext) := by
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro j
  by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    exact preservesLimitsOfShape_of_natIso
      (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso ModR hn).symm
  · apply Functor.preservesLimitsOfShape_of_isZero
    rw [Functor.isZero_iff]
    exact fun X ↦ X.isZero_extend_X _ j (fun n hn ↦ hj ⟨n, hn⟩)

local notation "DAlt" => (Alt) ⋙ (Ext) ⋙ DerivedCategory.Q

private def diagModules (R : Type) [CommRing R] :
    CosimplicialObject (CosimplicialObject (ModuleCat.{0} R)) ⥤ CosimplicialObject (ModuleCat.{0} R) :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

private instance diagAdd : (diagModules R).Additive where
  map_add := by intros; ext a : 2; rfl

private instance diagLinear : (diagModules R).Linear R where
  map_smul _ _ := by ext a : 2; rfl

private instance diagProducts :
    PreservesLimitsOfShape (Discrete ℕ) (diagModules R) := by
  apply preservesLimitsOfShape_of_evaluation
  intro a
  exact inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
    ((evaluation _ (CosimplicialObject ModR)).obj a ⋙ (evaluation _ ModR).obj a))

private theorem complete_alt_diagonal (X : CosimplicialObject (CosimplicialObject ModR))
    (r : R) (hX : ∀ a, IsDerivedCompleteAt ((DAlt).obj (X.obj a)) r) :
    IsDerivedCompleteAt ((DAlt).obj ((diagModules R).obj X)) r := by
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModR) (I := ℕ)
  apply (complete_map_iff (diagModules R ⋙ (DAlt)) X r).mpr
  rw [Functor.comp_map, Functor.comp_map, Functor.comp_map,
    DerivedCategory.isIso_Q_map_iff_quasiIso, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.quasiIso_extendMap_iff]
  apply quasiIso_diagonal_of_rows (oneSubSmulShift X r)
  intro a
  let E := (evaluation SimplexCategory (CosimplicialObject ModR)).obj a
  have : E.Linear R := ⟨fun {_ _} _ _ ↦ rfl⟩
  have h := (complete_map_iff (E ⋙ (DAlt)) X r).mp (hX a)
  rw [Functor.comp_map, Functor.comp_map, Functor.comp_map,
    DerivedCategory.isIso_Q_map_iff_quasiIso, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.quasiIso_extendMap_iff] at h
  exact h

private def asModules (R : Type) [CommRing R] : CommAlgCat.{0} R ⥤ ModuleCat.{0} R :=
  forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)

private instance asModulesProducts (I : Type) :
    PreservesLimitsOfShape (Discrete I) (asModules R) := by
  have : PreservesLimitsOfShape (Discrete I) (asModules R ⋙ forget ModR) :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete I)
      ((commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙ Under.forget _ ⋙ forget CommRingCat))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget ModR)

private def cosimplicialModules (R : Type) [CommRing R] :
    CosimplicialObject (CommAlgCat.{0} R) ⥤ CosimplicialObject (ModuleCat.{0} R) :=
  (Functor.whiskeringRight _ _ _).obj (asModules R)

private lemma complete_alt_product {I : Type} (X : I → CosimplicialObject (CommAlgCat.{0} R))
    (r : R) (hX : ∀ i, IsDerivedCompleteAt ((DAlt).obj (X i ⋙ asModules R)) r) :
    IsDerivedCompleteAt ((DAlt).obj ((∏ᶜ X) ⋙ asModules R)) r := by
  let F := cosimplicialModules R ⋙ (DAlt)
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModR) (I := I)
  have := Stacks.DerivedProducts.hasProductsOfShape_derivedCategory (A := ModR) (I := I)
  have : PreservesLimitsOfShape (Discrete I) (cosimplicialModules R) := by
    apply preservesLimitsOfShape_of_evaluation
    intro a
    exact inferInstanceAs (PreservesLimitsOfShape (Discrete I)
      ((evaluation _ _).obj a ⋙ asModules R))
  exact (complete_iso (PreservesProduct.iso F X) r).mpr
    (complete_pi (fun i ↦ F.obj (X i)) r hX)

end Cochains

section Normalization
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Sh)
local notation "Qh" => ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
  (ModuleCat Sh) ⋙ DerivedCategory.Q

-- If the projector onto a subcomplex is a quasi-isomorphism, so is the inclusion.
private theorem quasiIso_of_projector {C : Type*} [Category* C] [Abelian C]
    {N L : CochainComplex C ℕ} (i : N ⟶ L) (hi : ∀ n, Mono (i.f n))
    (p : L ⟶ L) (hp : QuasiIso p) (fix : i ≫ p = i)
    (lift : ∀ n, ∃ g : L.X n ⟶ N.X n, g ≫ i.f n = p.f n) : QuasiIso i := by
  choose g hg using lift
  let r : L ⟶ N :=
    { f := g
      comm' := fun n m _ ↦ by
        rw [← cancel_mono (i.f m), Category.assoc, ← i.comm, ← Category.assoc, hg,
          Category.assoc, hg, p.comm] }
  have hr : r ≫ i = p := HomologicalComplex.Hom.ext (funext hg)
  have : Mono i := HomologicalComplex.mono_of_mono_f i hi
  have hir : i ≫ r = 𝟙 _ := by rw [← cancel_mono i, Category.assoc, hr, fix, Category.id_comp]
  apply quasiIso_of_retractArrow (f' := p)
  exact { i := Arrow.homMk i (𝟙 _) (fix.trans (Category.comp_id _).symm)
          r := Arrow.homMk r (𝟙 _) (hr.trans (Category.comp_id _).symm)
          retract := Arrow.hom_ext _ _ hir (Category.id_comp _) }

variable (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)

private def inclusion : normalize D ⟶ (Alt).obj (D ⋙ asModules Sh) where
  f n := ModuleCat.ofHom (normalizedTerm D n).subtype
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    let X := D ⋙ asModules Sh
    have hd : ((Alt).obj X).d n (n + 1) = AlternatingCofaceMapComplex.objD X n :=
      CochainComplex.of_d (fun j ↦ X.obj ⦋j⦌) (AlternatingCofaceMapComplex.objD X) n
    have hn : (normalize D).d n (n + 1) =
        ModuleCat.ofHom (X := (normalize D).X n) (Y := (normalize D).X (n+1)) (differential D n) :=
      CochainComplex.of_d (fun j ↦ ModuleCat.of Sh (normalizedTerm D j))
        (fun j ↦ ModuleCat.ofHom (differential D j)) n
    rw [hd, hn]
    apply ModuleCat.hom_ext
    erw [ModuleCat.hom_comp, ModuleCat.hom_comp, AlternatingCofaceMapComplex.objD,
      ModuleCat.hom_sum]
    rfl

private lemma mem_norm_succ (n : ℕ) (x : D.obj ⦋n + 1⦌) :
    x ∈ normalizedTerm D (n + 1) ↔ ∀ i : Fin (n + 1), D.map (SimplexCategory.σ i) x = 0 := by
  simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]

private theorem inclusion_quasiIso : QuasiIso (inclusion D) := by
  let X := D ⋙ asModules Sh
  obtain ⟨p, hp, hσ, h₀, hfix⟩ := exists_normalization_projector X
  have hmono (n : ℕ) : Mono ((inclusion D).f n) :=
    (ModuleCat.mono_iff_injective _).mpr (normalizedTerm D n).injective_subtype
  apply quasiIso_of_projector _ hmono p hp
  · ext n : 1
    rw [HomologicalComplex.comp_f]
    cases n with
    | zero => exact h₀ _
    | succ n =>
      apply hfix n
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (mem_norm_succ D n _).mp x.property i
  · intro n
    have hm (x : D.obj ⦋n⦌) : (p.f n x : D.obj ⦋n⦌) ∈ normalizedTerm D n := by
      cases n with
      | zero => exact (fun y : D.obj ⦋0⦌ ↦ (show y ∈ normalizedTerm D 0 from Submodule.mem_top)) _
      | succ n =>
        apply (mem_norm_succ D n _).mpr
        intro i
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hσ n i)) x
    exact ⟨ModuleCat.ofHom ((p.f n).hom.codRestrict _ hm), rfl⟩

/-- Paper: Theorem I.1.6.4.3, p. 46. Include the joint kernels of the
codegeneracies into all alternating cochains, naturally in the algebra. -/
public def normalizationInclusion :
    normalization ⟶ (Functor.whiskeringRight _ _ _).obj
      (forget₂ (CommAlgCat.{0} Sh) (AlgCat.{0} Sh) ⋙ forget₂ (AlgCat.{0} Sh) (ModuleCat.{0} Sh)) ⋙
      (Alt) where
  app X := inclusion X
  naturality X Y f := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact normalizeMap_apply_val f n x

/-- Paper: Theorem I.1.6.4.3, p. 46. This map is the literal inclusion on terms. -/
public theorem normalizationInclusion_apply (n : ℕ) (x : normalizedTerm D n) :
    ((normalizationInclusion.app D).f n) x = x.val := by rfl

/-- Paper: Theorem I.1.6.4.3, p. 46. Normalizing does not change cohomology. -/
public theorem quasiIso_normalizationInclusion : QuasiIso (normalizationInclusion.app D) :=
  inclusion_quasiIso D

private theorem complete_normalize_iff (r : Sh) :
    IsDerivedCompleteAt ((Qh).obj (normalize D)) r ↔
      IsDerivedCompleteAt ((Qh).obj ((Alt).obj (D ⋙ asModules Sh))) r := by
  have : IsIso ((Qh).map (inclusion D)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (inclusion_quasiIso D))
  exact complete_iso (asIso ((Qh).map (inclusion D))) r

/-- Arbitrary small products of cosimplicial algebras preserve derived
completeness of the normalized complex, including for the empty family. -/
public theorem complete_normalized_product {I : Type}
    (X : I → SimplexCategory ⥤ CommAlgCat.{0} Sh) (J : Ideal Sh)
    (hX : ∀ i, IsDerivedComplete J ((Qh).obj (normalize (X i)))) :
    IsDerivedComplete J ((Qh).obj (normalize (∏ᶜ X))) := by
  intro r hr
  exact (complete_normalize_iff _ r).mpr (complete_alt_product X r
    fun i ↦ (complete_normalize_iff _ r).mp (hX i r hr))

/-- Derived completeness of the normalized rows of a bicosimplicial algebra
implies derived completeness of its normalized diagonal. No termwise
completeness assumption on the algebras is needed. -/
public theorem complete_normalized_diagonal
    (X : SimplexCategory ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh) (J : Ideal Sh)
    (hX : ∀ a, IsDerivedComplete J ((Qh).obj (normalize (X.obj a)))) :
    IsDerivedComplete J ((Qh).obj (normalize (Functor.diag _ ⋙ Functor.uncurry.obj X))) := by
  intro r hr
  apply (complete_normalize_iff _ r).mpr
  exact complete_alt_diagonal (X ⋙ cosimplicialModules Sh) r
    fun a ↦ (complete_normalize_iff _ r).mp (hX a r hr)

end Normalization
end Masullo.ADII.Descent
