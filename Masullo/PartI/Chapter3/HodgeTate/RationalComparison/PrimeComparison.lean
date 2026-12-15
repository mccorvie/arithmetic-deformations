module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeNerve
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeDerived
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeCoefficients
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeBockstein
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeEta
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein

/-! Complete I.3.1.3.1. At a prime power the original construction computes
the same rational fibre and Bockstein differential as the two enlargements.
The maps are induced by the inclusions of fraction algebras. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.Original

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" c "]" => algebraMap S Habiro c
local notation "kₘ[" m "]" => CyclotomicField m ℚ
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Complete, Theorem I.3.1.3.1, p. 76. Inclusion of the original fractions
gives an isomorphism at the prime-power point in every cochain degree. -/
theorem prime_fibre (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m] (hm : IsPrimePow m) :
    IsIso (G[m].map ((extended ν).app A)) :=
  extended_fibre_of_coefficients ν m
    (fun U => TaylorNerve.includeEnvelope_isIso_of_isPrimePow U ν hm) A

/-- Paper: Complete, Theorem I.3.1.3.1, p. 76. The ordinary fibre of the original
complex is compared to the fibre of either enlargement for arbitrary choices
of both derived completions. -/
theorem prime_raw_comparison (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m) {C L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C)
    (hL : IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) L) :
    Nonempty (derivedBaseChange (zetaHom m) C ≅ derivedBaseChange (zetaHom m) L) := by
  obtain ⟨e⟩ := habiro_beta_normalization_raw A hm.one_lt C hC
  obtain ⟨d⟩ := (beta_normalization ν A hm.one_lt).choose_spec.1 L hL
  let a := G[m].map ((extended ν).app A)
  have ha : IsIso a := prime_fibre ν A hm
  exact ⟨e.symm ≪≫ DerivedCategory.Q.mapIso (@asIso _ _ _ _ a ha) ≪≫ d⟩

/-- Paper: Complete, Theorem I.3.1.3.1, p. 76, first displayed formula. The
cohomology of the raw fibre of the original envelope at a prime power.
For each completion this gives an isomorphism of modules. -/
theorem prime_raw_homology (A : SmoothZ) {m : ℕ} [NeZero m] (hm : IsPrimePow m)
    {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C) (i : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} kₘ[m]) i).obj
        (derivedBaseChange (zetaHom m) C) ≅
      (deRhamComplexOver kₘ[m] A).X i) := by
  obtain ⟨L, hL⟩ := exists_isCyclotomicCompletion (derivedTotal (enlargedData .ord) A)
  obtain ⟨e⟩ := prime_raw_comparison .ord A hm hC hL
  obtain ⟨d⟩ := rational_rawFibre_homology .ord A hm.one_lt hL i
  exact ⟨(DerivedCategory.homologyFunctor (ModuleCat.{0} kₘ[m]) i).mapIso e ≪≫ d⟩

private theorem after_iso {k : Type} [CommRing k] {X Y : CochainComplex (ModuleCat.{0} k) ℤ}
    (a : X ⟶ Y) (ha : IsIso a) : QuasiIso a := by infer_instance

/-- Paper: Complete, Theorem I.3.1.3.1, pp. 76–78. The Bockstein differential
for the original envelope is the de Rham differential. -/
theorem prime_bockstein (A : SmoothZ) {m : ℕ} [NeZero m] (hm : IsPrimePow m) :
    Nonempty (G[m].obj (bockstein t[cycl m] E[A]
        (habiro_nerve_regular A hm.one_lt (Or.inl rfl))) ≅
      (deRhamComplexOver kₘ[m] A).extend upN) := by
  let e := bocksteinIsoOfQuasiIso t[cycl m]
    (habiro_nerve_regular A hm.one_lt (Or.inl rfl))
    (nerve_regular .ord A hm.one_lt (Or.inl rfl)) (zetaHom m) (zetaHom_flat_factor hm.one_lt)
    ((extended .ord).app A) (after_iso _ (prime_fibre .ord A hm))
  exact ⟨e ≪≫ (beta_normalization .ord A hm.one_lt).choose.symm⟩

/-- Paper: Complete, Theorem I.3.1.3.1, p. 76. The same comparison of fibres
after décalage by either allowed divisor. -/
theorem prime_eta (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m) {c : S} (hc : IsCyclOrQInt m c) :
    QuasiIso (G[m].map (NaturalEta.lift t[c] (habiro_nerve_regular A hm.one_lt hc)
      (nerve_regular ν A hm.one_lt hc) ((extended ν).app A))) := by
  exact eta_of_raw hm.one_lt hc _ _ (habiro_nerve_regular A hm.one_lt (Or.inl rfl))
    (nerve_regular ν A hm.one_lt (Or.inl rfl)) ((extended ν).app A)
      (after_iso _ (prime_fibre ν A hm))


private noncomputable def onQ {k : Type} [CommRing k] {X Y : CochainComplex (ModuleCat.{0} k) ℤ}
    (f : X ⟶ Y) (hf : QuasiIso f) : DerivedCategory.Q.obj X ≅ DerivedCategory.Q.obj Y := by
  have h : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  exact asIso (DerivedCategory.Q.map f)

/-- Paper: Complete, Theorem I.3.1.3.1, p. 76, de Rham formula. For each
completion and derived décalage of the original complex the fibre computes
ordinary de Rham cohomology, for either divisor at prime-power order. -/
theorem prime_deRham (A : SmoothZ) {m : ℕ} [NeZero m] (hm : IsPrimePow m)
    {c : S} (hc : IsCyclOrQInt m c) {C L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C)
    (hL : IsLEta t[c] C L) :
    Nonempty (derivedBaseChange (zetaHom m) L ≅ deRhamOver kₘ[m] A) := by
  obtain ⟨e⟩ := habiro_rational_natural_derived A hm.one_lt hc C L hC hL
  let i := onQ _ (prime_eta .ord A hm hc)
  have hc' : c = qInt m ∨ 1 < m ∧ c = cycl m :=
    hc.elim (fun h => Or.inr ⟨hm.one_lt, h⟩) Or.inl
  obtain ⟨reg, K, D, W, κ, ω, l, r, -, -, h₃, -⟩ := rational_natural .ord m hc'
  have := (h₃ A).1
  have := (h₃ A).2
  let χ := onQ (extendMap (l.app A) upN) inferInstance
  let ψ := onQ (extendMap (r.app A) upN) inferInstance
  let δ := onQ (extendMap (ω A).hom upN) inferInstance
  exact ⟨e.symm ≪≫ i ≪≫ (DerivedCategory.Q.mapIso (κ A)).symm ≪≫ χ ≪≫ ψ.symm ≪≫ δ⟩

end Masullo.ADII.Hab.Original
