module

public import Masullo.ArithmeticDeformations.II.Sec7g_SmoothSatisfies
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Masullo.ArithmeticDeformations.II.Sec7g_SmoothResolution_Imports

/-!
# An injective resolution on the big smooth site

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956, especially
947 and 955). On the affine basis of the big smooth site, resolve the
sheafification of the cochain presheaf and transpose the resolution map.
The common hypercover tests then detect a quasi-isomorphism of presheaves.
The test for complexes of injective sheaves is an explicit hypothesis.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.SmallCharts

open CategoryTheory Limits Opposite Masullo.ADII.Affine

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "ModSh" => (ModuleCat Sh : Type 1)
local notation "upN" => ComplexShape.up ℕ

section Resolution

/-- Extend the complex by zero to ℤ and resolve it with the same lower
bound. Restriction to ℕ then retains all the nonzero terms, and extension
by zero detects the quasi-isomorphism. -/
private theorem resolve_nat {D : Type*} [Category* D] [Abelian D] [EnoughInjectives D]
    (K : CochainComplex D ℕ) :
    ∃ (J : CochainComplex D ℕ) (i : K ⟶ J), QuasiIso i ∧ ∀ q, Injective (J.X q) := by
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, i, hi, hL, hge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let F := e.extendFunctor D
  let j : K ⟶ L.restriction e := F.preimage (i ≫ inv (L.ιStupidTrunc e))
  have hj : HomologicalComplex.extendMap j e = i ≫ inv (L.ιStupidTrunc e) :=
    F.map_preimage _
  refine ⟨L.restriction e, j, ?_, fun q => hL (q : ℤ)⟩
  rw [← HomologicalComplex.quasiIso_extendMap_iff j e, hj]
  infer_instance

/-- Paper: Theorem 7.3.1, p. 16. Every nonnegative presheaf complex has a
map to the underlying complex of injective sheaves which is a quasi-isomorphism
after sheafification. Composing the sheafified map with the invertible
counit recovers the chosen resolution of the sheafification. -/
theorem exists_sheafified_resolution (K : CochainComplex (Cᵒᵖ ⥤ ModSh) ℕ) :
    ∃ (J : CochainComplex (Sheaf etaleTopology ModSh) ℕ)
      (i : K ⟶ ((sheafToPresheaf etaleTopology ModSh).mapHomologicalComplex upN).obj J),
      QuasiIso (((presheafToSheaf etaleTopology ModSh).mapHomologicalComplex upN).map i) ∧
        ∀ q, Injective (J.X q) := by
  let adj := (sheafificationAdjunction etaleTopology ModSh).mapHomologicalComplexAdjunction upN
  obtain ⟨J, j, hj, hJ⟩ :=
    resolve_nat (((presheafToSheaf etaleTopology ModSh).mapHomologicalComplex upN).obj K)
  refine ⟨J, adj.homEquiv K J j, ?_, hJ⟩
  rw [← (adj.homEquiv K J).symm_apply_apply j, adj.homEquiv_counit,
    quasiIso_iff_comp_right] at hj
  exact hj

/-- Paper: Theorem 7.3.1, p. 16. If nonnegative complexes of injective
sheaves satisfy the affine hypercover tests, one such complex receives a
quasi-isomorphism of presheaf complexes from the affine cochains. -/
theorem exists_resolution_cochains
    (htest : ∀ (J : CochainComplex (Sheaf etaleTopology ModSh) ℕ),
      (∀ q, Injective (J.X q)) → ∀ (X : C) (V : AffineHypercover (U.obj X)),
        (test V).Satisfies
          (((sheafToPresheaf etaleTopology ModSh).mapHomologicalComplex upN).obj J)) :
    ∃ (J : CochainComplex (Sheaf etaleTopology ModSh) ℕ)
      (i : presheafComplex cochains ⟶
        ((sheafToPresheaf etaleTopology ModSh).mapHomologicalComplex upN).obj J),
      QuasiIso i ∧ ∀ q, Injective (J.X q) := by
  obtain ⟨J, i, hi, hJ⟩ := exists_sheafified_resolution (presheafComplex cochains)
  exact ⟨J, i, quasiIso_of_common_tests etaleTopology i hi
    (common_tests_cochains (htest J hJ)), hJ⟩

end Resolution

section Scalars

/-- Paper: Theorem 7.3.1, p. 16. The underlying abelian sheaf of an
injective sheaf of modules on the smooth affine site is injective.
Flatness of the completed coefficient ring over ℤ makes the sheafified
extension of scalars preserve monomorphisms. -/
theorem injective_forgetScalars (I : Sheaf etaleTopology ModSh) (hI : Injective I) :
    Injective ((sheafCompose etaleTopology (forget₂ ModSh AddCommGrpCat.{0})).obj I) := by
  let f := algebraMap ℤ Sh
  have hf : f.Flat := by
    let : Module.Flat S Sh := AdicCompletion.flat_of_isNoetherian _
    exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans ℤ S Sh)
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} f hf
  let E := (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence
  have : (Sheaf.composeAndSheafify etaleTopology
      (E.inverse ⋙ ModuleCat.extendScalars.{0,0,0} f)).PreservesMonomorphisms := by
    unfold Sheaf.composeAndSheafify
    infer_instance
  exact (Sheaf.adjunction etaleTopology
    (E.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj f))).map_injective I hI

/-- Forgetting scalars in each degree of a complex of injective module
sheaves gives injective abelian sheaves for the hypercover calculation. -/
theorem injective_forgetScalars_X (J : CochainComplex (Sheaf etaleTopology ModSh) ℕ)
    (hJ : ∀ q, Injective (J.X q)) (q : ℕ) :
    Injective ((sheafCompose etaleTopology (forget₂ ModSh AddCommGrpCat.{0})).obj (J.X q)) :=
  injective_forgetScalars _ (hJ q)

end Scalars

end Masullo.ADII.Descent.SmallCharts
