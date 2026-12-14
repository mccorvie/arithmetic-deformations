module

public import Masullo.ArithmeticDeformations.II.Sec7g_Additive
import Masullo.ArithmeticDeformations.II.Sec7g_AdditiveRegular_Imports

/-!
# Regular reduction of additive cochains

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`). For a termwise regular
complex `K`, the two-term resolution of the special fibre gives the short
exact sequence `0 → K → K → K/hK → 0` on underlying integral complexes.
This lets us reduce each arrow of a quasi-isomorphism zigzag between the
diagonal and the simple complexes.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite Masullo.ADII.Affine
open AlgebraicTopology HomologicalComplex
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "t₀" => algebraMap S Sh h
local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] ToricPresentation.affineTensorSigns cochainProducts

section Reduction

local notation "res" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (algebraMap ℤ Sh)) upN
local notation "red" => Functor.mapHomologicalComplex (ModuleCat.extendScalars completedBaseAug) upN

private def reductionSequence (K : CochainComplex (ModuleCat.{0} Sh) ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk ((parameterAction.mapHomologicalComplex upN).app K)
    ((reductionProjection.mapHomologicalComplex upN).app K)
    (HomologicalComplex.Hom.ext (funext fun _ => parameter_reduction_zero _))

private theorem reductionSequence_shortExact (K : CochainComplex (ModuleCat.{0} Sh) ℕ)
    (hK : ∀ n, IsSMulRegular (K.X n) t₀) : (reductionSequence K).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n => reduction_shortExact (K.X n) (hK n)

/-- Paper: Theorem 7.3.1, p. 16. Ordinary reduction modulo `h` preserves
quasi-isomorphisms between termwise `h`-regular complexes. In the map of
short exact sequences the first two components are both `f` on underlying
integral complexes, so no completeness hypothesis is needed. -/
theorem regular_reduction_quasiIso {K L : CochainComplex (ModuleCat.{0} Sh) ℕ} (f : K ⟶ L)
    (hK : ∀ n, IsSMulRegular (K.X n) t₀) (hL : ∀ n, IsSMulRegular (L.X n) t₀)
    (hf : QuasiIso f) : QuasiIso ((red).map f) := by
  let φ : reductionSequence K ⟶ reductionSequence L :=
    { τ₁ := (res).map f
      τ₂ := (res).map f
      τ₃ := (red).map f
      comm₁₂ := (parameterAction.mapHomologicalComplex upN).naturality f
      comm₂₃ := (reductionProjection.mapHomologicalComplex upN).naturality f }
  have hres : QuasiIso ((res).map f) :=
    quasiIso_map_of_preservesHomology f (ModuleCat.restrictScalars (algebraMap ℤ Sh))
  exact HomologySequence.quasiIso_τ₃ φ (reductionSequence_shortExact K hK)
    (reductionSequence_shortExact L hL) hres hres

end Reduction

section Regular

variable {R : Type} [CommRing R] {t : R} {I : Type}

/-- A scalar regular on each factor is regular on the categorical product. -/
theorem module_product_regular (M : I → ModuleCat.{0} R) (hM : ∀ i, IsSMulRegular (M i) t) :
    IsSMulRegular (∏ᶜ M : ModuleCat.{0} R) t := by
  apply ((ModuleCat.piIsoPi M).toLinearEquiv.isSMulRegular_congr t).mpr
  exact fun _ _ he => funext fun i => hM i (congrFun he i)

/-- Regularity passes to a small coproduct by testing the coordinates of
the corresponding direct sum. -/
theorem module_coproduct_regular (M : I → ModuleCat.{0} R) (hM : ∀ i, IsSMulRegular (M i) t) :
    IsSMulRegular (∐ M : ModuleCat.{0} R) t := by
  classical
  apply ((ModuleCat.coprodIsoDirectSum M).toLinearEquiv.isSMulRegular_congr t).mpr
  intro x y he
  apply DFinsupp.ext
  intro i
  exact hM i (congrArg (fun z : DirectSum I (fun j => M j) => z i) he)

/-- Evaluation in a fixed degree preserves products, so the regularity
test applies to products of complexes of any small cardinality. -/
theorem cochain_product_regular (K : I → CochainComplex (ModuleCat.{0} R) ℕ)
    (hK : ∀ i n, IsSMulRegular ((K i).X n) t) (n : ℕ) :
    IsSMulRegular ((∏ᶜ K).X n) t := by
  let ev := HomologicalComplex.eval (ModuleCat.{0} R) upN n
  exact ((PreservesProduct.iso ev K).toLinearEquiv.isSMulRegular_congr t).mpr
    (module_product_regular (fun i => (K i).X n) (fun i => hK i n))

/-- In each total degree the simple complex is a coproduct over the pairs
of indices of that degree. Regularity only needs the terms of the diagram. -/
theorem additiveTotal_regular (D : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
    (hD : ∀ p q, IsSMulRegular ((D.obj ⦋p⦌).X q) t) (n : ℕ) :
    IsSMulRegular (((additiveTotal R).obj D).X n) t :=
  module_coproduct_regular ((additiveBicomplex D).toGradedObject.mapObjFun
    (ComplexShape.π upN upN upN) n) fun i => hD i.val.1 i.val.2

/-- Regularity on all affine coefficients passes to additive sections
over any simplicial family, including empty and infinite levels. -/
theorem additiveSections_regular (F : Sm ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
    (hF : ∀ A n, IsSMulRegular ((F.obj A).X n) t)
    (U : SimplicialObject (FormalCoproduct.{0} Aff)) (n : ℕ) :
    IsSMulRegular ((additiveSections F U).X n) t :=
  additiveTotal_regular (U.rightOp ⋙ onFamilies F)
    (fun p => cochain_product_regular
      (fun i => F.obj ((U.obj (op ⦋p⦌)).obj i).unop) (fun _ => hF _)) n

end Regular

section Families

/-- Paper: Theorem 7.3.1, p. 16. The normalized terms on an affine are
submodules of the regular terms of its common cosimplicial algebra. -/
theorem cochains_h_regular (A : Sm) (n : ℕ) :
    IsSMulRegular ((cochains.obj A).X n) t₀ :=
  IsSMulRegular.submodule (normalizedTerm (common A) n) t₀ (common_h_regular A n)

/-- Paper: Theorem 7.3.1, p. 16. Multiplication by `h` is injective in each
degree of the simple complex formed with products of normalized affine cochains. -/
theorem additiveSections_h_regular (U : SimplicialObject (FormalCoproduct.{0} Aff)) (n : ℕ) :
    IsSMulRegular ((additiveSections cochains U).X n) t₀ :=
  additiveSections_regular cochains cochains_h_regular U n

/-- The algebra product of a family in degree `q` is the diagonal in
degree `q` of the constant simplicial family. -/
theorem commonFamilies_h_regular (V : FormalCoproduct.{0} Aff) (q : ℕ) :
    IsSMulRegular (((onFamilies commonFunctor).obj (op V)).obj ⦋q⦌) t₀ :=
  diagonal_h_regular ((SimplicialObject.const _).obj V) q

/-- Regularity also holds when the algebra products are taken before
normalization in the coefficient direction. -/
theorem normalizedSimple_h_regular (U : SimplicialObject (FormalCoproduct.{0} Aff)) (n : ℕ) :
    IsSMulRegular (((additiveTotal Sh).obj
      (U.rightOp ⋙ onFamilies commonFunctor ⋙ normalization)).X n) t₀ :=
  additiveTotal_regular _ (fun p q => IsSMulRegular.submodule (normalizedTerm _ q) t₀
    (commonFamilies_h_regular (U.obj (op ⦋p⦌)) q)) n

/-- The normalized diagonal is regular for every simplicial family,
independently of any augmentation or matching condition. -/
theorem normalizedDiagonal_h_regular (U : SimplicialObject (FormalCoproduct.{0} Aff)) (n : ℕ) :
    IsSMulRegular ((Affine.normalize (diagonal U)).X n) t₀ :=
  IsSMulRegular.submodule (normalizedTerm (diagonal U) n) t₀ (diagonal_h_regular U n)

local notation "underlyingModules" =>
  forget₂ (CommAlgCat Sh) (AlgCat Sh) ⋙ forget₂ (AlgCat Sh) (ModuleCat Sh)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Sh)

/-- For the unnormalized simple complex, use the algebra product in
each bidegree and the alternating cofaces in both directions. -/
theorem alternatingSimple_h_regular (U : SimplicialObject (FormalCoproduct.{0} Aff)) (n : ℕ) :
    IsSMulRegular (((additiveTotal Sh).obj
      (U.rightOp ⋙ onFamilies commonFunctor ⋙
        (Functor.whiskeringRight _ _ _).obj underlyingModules ⋙ Alt)).X n) t₀ :=
  additiveTotal_regular _ (fun p => commonFamilies_h_regular (U.obj (op ⦋p⦌))) n

/-- The alternating complex of the diagonal has the underlying algebra
product itself in each degree. -/
theorem alternatingDiagonal_h_regular (U : SimplicialObject (FormalCoproduct.{0} Aff)) (n : ℕ) :
    IsSMulRegular (((Alt).obj (diagonal U ⋙ underlyingModules)).X n) t₀ :=
  diagonal_h_regular U n

end Families

end Masullo.ADII.Descent
