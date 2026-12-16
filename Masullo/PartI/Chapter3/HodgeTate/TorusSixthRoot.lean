module

public import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot.Base
public import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot.SixthComparison
import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot.SixthFractions
import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot_Imports

/-! ADII §10.2. The comparison at a primitive sixth root for the original envelope.
Its ordinary specialization uses the completed coefficient calculations of §10.5. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine CochainComplex.DerivedTensor Pretriangulated
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

local notation "k" => CyclotomicField 6 ℚ
local notation "L" => LaurentPolynomial (CyclotomicField 6 ℚ)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Complete Remark I.3.1.3.3 (related calculation). Earlier formulation in ADII Theorem 10.2.1, p. 33. On the torus, for every derived cyclotomic
completion `C = C_ℋ(A)` of the nerve, the left side `C ⊗ᴸ_ℋ k` of (10.2.1) is `k[0]`.
Deviation: the isomorphism is stated in `D(ℋ)`, for the underlying `ℋ`-complex of
the `k`-complex `C ⊗ᴸ_ℋ k`. -/
theorem torus_fibre {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    Nonempty (zetaSixFibre C ≅ (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
      zetaSixModule) := by
  exact original_torus_fibre hC

section ComparisonFails

/-- If a two-term complex `X₀ ⟶ X₁` placed in degrees `0, 1` is exact in degree `1`, then
its differential is an epimorphism. -/
private theorem epi_of_double_exactAt {A : Type*} [Category A] [Abelian A] {X₀ X₁ : A}
    (f : X₀ ⟶ X₁) (hrel : (ComplexShape.up ℕ).Rel 0 1)
    (hex : (HomologicalComplex.double f hrel).ExactAt 1) : Epi f := by
  have h01 : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 ((ComplexShape.up ℕ).prev_eq' hrel)
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))] at hex
  have hg : ((HomologicalComplex.double f hrel).sc' 0 1 2).g = 0 :=
    HomologicalComplex.double_d_eq_zero₁ f hrel 1 2 (by norm_num)
  rw [ShortComplex.exact_iff_epi _ hg] at hex
  have hf : ((HomologicalComplex.double f hrel).sc' 0 1 2).f =
      (HomologicalComplex.doubleXIso₀ f hrel).hom ≫ f ≫
        (HomologicalComplex.doubleXIso₁ f hrel h01).inv :=
    HomologicalComplex.double_d f hrel h01
  rw [hf] at hex
  have h1 : Epi (f ≫ (HomologicalComplex.doubleXIso₁ f hrel h01).inv) :=
    epi_of_epi (HomologicalComplex.doubleXIso₀ f hrel).hom _
  have h2 := epi_comp (f ≫ (HomologicalComplex.doubleXIso₁ f hrel h01).inv)
    (HomologicalComplex.doubleXIso₁ f hrel h01).hom
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h2

/-- A complex of `ℋ`-modules which is isomorphic in `D(ℋ)` to a module placed in degree `0`
has no cohomology in degree `1`. -/
private theorem isZero_homology_one_of_single_iso (M : ModuleCat.{0} Habiro)
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (e : (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj M ≅
      DerivedCategory.Q.obj K) : IsZero (K.homology 1) := by
  have h1 : IsZero (((CochainComplex.singleFunctor (ModuleCat.{0} Habiro) 0).obj M).homology 1) :=
    HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 M 1 (by norm_num)
  have e1 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Habiro) 1).app
    ((CochainComplex.singleFunctor (ModuleCat.{0} Habiro) 0).obj M)
  have e2 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Habiro) 1).app K
  have e3 := (DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) 1).mapIso
    (((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Habiro) 0).app M).symm ≪≫ e)
  exact h1.of_iso (e2.symm ≪≫ e3.symm ≪≫ e1)

end ComparisonFails

/-- Paper: Complete Remark I.3.1.3.3 (related calculation). Earlier formulation in ADII Theorem 10.2.1, p. 33. The comparison (10.2.1) fails on the torus: for no
derived cyclotomic completion `C = C_ℋ(A)` is `C ⊗ᴸ_ℋ k` isomorphic to the de Rham
complex of `Spec(A ⊗_ℤ k)/k`, even as complexes of `ℋ`-modules. -/
theorem torus_comparison_fails {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    IsEmpty (zetaSixFibre C ≅
      DerivedCategory.Q.obj (torusDeRham.extend ComplexShape.embeddingUpNat)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e₀⟩ := torus_fibre hC
  have hX : IsZero ((torusDeRham.extend ComplexShape.embeddingUpNat).homology 1) :=
    isZero_homology_one_of_single_iso _ _ (e₀.symm ≪≫ e)
  have hex : torusDeRham.ExactAt 1 :=
    (HomologicalComplex.extend_exactAt_iff torusDeRham ComplexShape.embeddingUpNat
      (j := 1) (j' := 1) rfl).mp ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hX)
  have hepi := epi_of_double_exactAt _ _ hex
  have hsurj : Function.Surjective (KaehlerDifferential.D k L) :=
    (ModuleCat.epi_iff_surjective _).mp hepi
  obtain ⟨φ, hφ⟩ := torus_deRham_H1
  obtain ⟨f, hf⟩ := hsurj ((LaurentPolynomial.T (-1) : L) • KaehlerDifferential.D k L
    (LaurentPolynomial.T 1 : L))
  have hzero : (Submodule.Quotient.mk ((LaurentPolynomial.T (-1) : L) • KaehlerDifferential.D k L
      (LaurentPolynomial.T 1 : L)) :
      Ω[L⁄k] ⧸ LinearMap.range (KaehlerDifferential.D k L).toLinearMap) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨f, hf⟩
  rw [hzero, map_zero] at hφ
  exact zero_ne_one hφ

/-! ### Steps of the proof of Theorem 10.2.1 -/

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33. The scalar `t = Φ₆(q)` is regular on the
actual fractional algebra `B` of a finite toric presentation. -/
theorem fractional_cyclotomic_six_regular {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) :
    IsSMulRegular (U.toAmbient.Bf U.J) (algebraMap S P[e] (Polynomial.cyclotomic 6 ℤ)) := by
  exact fractional_cyclotomic_six_regular_of_embedding U

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33, also used in Proposition 10.3.1, p. 34.
At a root of unity `ζ_m` whose order `m > 1` is not a prime power, every prime-power
cyclotomic denominator is a unit, and `B ⊗_S k_m = P ⊗_S k_m`: the natural map is
bijective. The paper states the case `m = 6` in the proof of Theorem 10.2.1. -/
theorem fractional_baseChange_bijective {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (m : ℕ) [NeZero m] (hm : 1 < m) (hnp : ¬ IsPrimePow m) :
    letI := (evalZeta m).toAlgebra
    letI : Algebra S (U.toAmbient.Bf U.J) :=
      ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])).toAlgebra
    let f : P[e] →ₐ[S] U.toAmbient.Bf U.J :=
      { algebraMap P[e] (U.toAmbient.Bf U.J) with commutes' := fun _ => rfl }
    Function.Bijective
      (Algebra.TensorProduct.map (AlgHom.id (CyclotomicField m ℚ) (CyclotomicField m ℚ)) f) := by
  exact fractional_baseChange_bijective_of_not_isPrimePow U m hm hnp

end Masullo.ADII.Hab
