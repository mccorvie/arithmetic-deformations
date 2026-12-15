module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Mathlib.Algebra.Category.ModuleCat.Descent
import StacksFrontier.Homology.TorAmplitude.Comparison

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2906–2936).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5596–5636).

`zetaHom_ker` identifies the primitive divisor in `zetaHom_flat_factor`.
We first reduce the nerve modulo this divisor, then extend to the cyclotomic
field. The argument for completion tests the cone on the same quotient. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits HomologicalComplex
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

section FlatExtension

variable {R B T : Type} [CommRing R] [CommRing B] [CommRing T]

private theorem flat_comp_quasiIso (f : R →+* B) (g : B →+* T) (hg : g.Flat)
    {P K : CochainComplex (ModuleCat.{0} R) ℤ} (p : P ⟶ K)
    (hp : QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map p)) :
    QuasiIso (((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex (.up ℤ)).map p) := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have : (ModuleCat.extendScalars g).Additive :=
    Functor.additive_of_preserves_binary_products _
  let e := Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app P) (e.app K) (e.hom.naturality p).symm)).mp
      (quasiIso_map_of_preservesHomology _ (ModuleCat.extendScalars g))

/-- Test the comparison on any K-flat resolution using its naturality square. -/
private theorem comparison_iff_quasiIso (f : R →+* B)
    {P K : CochainComplex (ModuleCat.{0} R) ℤ} (p : P ⟶ K) (hP : P.KFlat) (hp : QuasiIso p) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} f).comparison.app K) ↔
      QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map p) := by
  let L := derivedExtensionScalarsGeneral.{0, 0, 0} f
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map p) := L.functor.map_isIso _
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  change IsIso (L.comparison.app K) ↔ IsIso ((extensionOfScalarsComplexGeneral.{0, 0, 0} f).map p)
  rw [← isIso_comp_left_iff ((DerivedCategory.Q ⋙ L.functor).map p),
    L.comparison.naturality, isIso_comp_left_iff]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. If termwise extension along
`f` computes derived extension for `K`, it still does so after a flat extension.
This applies to the quotient by a termwise regular scalar. -/
theorem isIso_baseChange_comparison_comp_flat (f : R →+* B) (g : B →+* T) (hg : g.Flat)
    (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hc : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} f).comparison.app K)) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (g.comp f)).comparison.app K) := by
  obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution K
  exact (comparison_iff_quasiIso _ p hP hp).mpr
    (flat_comp_quasiIso f g hg p ((comparison_iff_quasiIso f p hP hp).mp hc))

end FlatExtension

section TensorComparison

open MonoidalCategory Pretriangulated

variable {R : Type} [CommRing R]

/-- Resolve the second factor to compute the derived tensor, then use K-flatness
of the first factor to return to the module in degree zero. -/
private theorem tensorSingleIso (P : CochainComplex (ModuleCat.{0} R) ℤ) (hP : P.KFlat)
    (M : ModuleCat.{0} R) :
    Nonempty (((canonicalDerivedTensorProductFunctor R).obj (DerivedCategory.Q.obj P)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj M) ≅
      DerivedCategory.Q.obj (((tensorRight M).mapHomologicalComplex (.up ℤ)).obj P)) := by
  let S := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj M
  obtain ⟨L, p, hL, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution S
  have : QuasiIso ((tensorLeft P).map p) :=
    StacksDraft.TorAmplitude.quasiIso_tensorLeft_map P hP p
  let T := canonicalDerivedTensorProduct R
  exact ⟨((T.tensor.obj (DerivedCategory.Q.obj P)).mapIso (asIso (DerivedCategory.Q.map p))).symm ≪≫
    T.comparison P L hP hL ≪≫ asIso (DerivedCategory.Q.map ((tensorLeft P).map p)) ≪≫
    DerivedCategory.Q.mapIso ((StacksDraft.TorAmplitude.termwiseTensorSingleIso M).app P).symm⟩

/-- After restriction of scalars the ordinary quotient of a K-flat complex
computes the derived tensor with the cyclic module. -/
private theorem tensorQuotientIso (I : Ideal R) (P : CochainComplex (ModuleCat.{0} R) ℤ)
    (hP : P.KFlat) :
    let q := Ideal.Quotient.mk I
    let G := ModuleCat.extendScalars q ⋙ ModuleCat.restrictScalars q
    Nonempty (DerivedCategory.Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj P) ≅
      ((canonicalDerivedTensorProductFunctor R).obj (DerivedCategory.Q.obj P)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R (R ⧸ I)))) := by
  let M := ModuleCat.of R (R ⧸ I)
  obtain ⟨e⟩ := tensorSingleIso P hP M
  exact ⟨DerivedCategory.Q.mapIso
    ((NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight M) (.up ℤ)).app P) ≪≫
    e.symm⟩

/-- Detect vanishing by the zero endomorphism, so that restriction of scalars
can reflect it and flat extension can preserve it. -/
private theorem zero_iff_quasiIso (Y : CochainComplex (ModuleCat.{0} R) ℤ) :
    IsZero (DerivedCategory.Q.obj Y) ↔ QuasiIso (0 : Y ⟶ Y) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_zero,
    isIsoZero_iff_source_target_isZero, and_self]

variable {T : Type} [CommRing T]

private theorem flat_quotient_zero (I : Ideal R) (g : (R ⧸ I) →+* T) (hg : g.Flat)
    (P : CochainComplex (ModuleCat.{0} R) ℤ) (hP : P.KFlat)
    (h : IsZero (((canonicalDerivedTensorProductFunctor R).obj (DerivedCategory.Q.obj P)).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R (R ⧸ I))))) :
    IsZero (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars (g.comp (Ideal.Quotient.mk I))).mapHomologicalComplex
        (.up ℤ)).obj P)) := by
  obtain ⟨e⟩ := tensorQuotientIso I P hP
  let q := Ideal.Quotient.mk I
  let F := (ModuleCat.extendScalars q).mapHomologicalComplex (.up ℤ)
  have hp : QuasiIso (F.map (0 : P ⟶ P)) := by
    apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q)).mp
    rw [Functor.map_zero, Functor.map_zero]
    exact (zero_iff_quasiIso _).mp (h.of_iso e)
  have hz := flat_comp_quasiIso q g hg (0 : P ⟶ P) hp
  rw [Functor.map_zero] at hz
  exact (zero_iff_quasiIso _).mpr hz

/-- Paper: Complete Lemma I.3.1.2.1 and Theorem I.3.1.3.1 (proof), pp. 74, 76.
A derived quotient isomorphism remains an isomorphism under derived base
change along the quotient followed by a flat map. -/
theorem isIso_baseChange_of_quotient (I : Ideal R) (g : (R ⧸ I) →+* T) (hg : g.Flat)
    {X Y : DerivedCategory (ModuleCat.{0} R)} (η : X ⟶ Y)
    (hη : IsIso (((canonicalDerivedTensorProductFunctor R).map η).app
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R (R ⧸ I))))) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (g.comp (Ideal.Quotient.mk I))).functor.map
      η) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle η
  let M := (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R (R ⧸ I))
  let D := canonicalDerivedTensorProduct R
  let F := D.tensor.flip.obj M
  let := D.commShift_left M
  have := D.exact_left M
  have hz : IsZero (F.obj W) :=
    (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hd)).mpr hη
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative W
  let L := derivedExtensionScalarsGeneral.{0, 0, 0} (g.comp (Ideal.Quotient.mk I))
  have hc : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  let c := asIso (L.comparison.app P)
  have hp := flat_quotient_zero I g hg P hP (hz.of_iso (F.mapIso e))
  exact (Triangle.isZero₃_iff_isIso₁ _ (L.functor.map_distinguished _ hd)).mp
    (hp.of_iso (L.functor.mapIso e.symm ≪≫ c))

end TensorComparison

section Specialization

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76, using Lemma 10.4.1.
The comparison to a cyclotomic completion induces an isomorphism on derived
fibres over all the cyclotomic fields of order greater than one. -/
theorem cyclotomicCompletion_zetaHom {K C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion K C) :
    ∃ η : K ⟶ C, ∀ (m : ℕ) [NeZero m], 1 < m →
      IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map η) := by
  obtain ⟨η, hη⟩ := cyclotomicCompletion_quotient hC
  refine ⟨η, fun m _ hm => ?_⟩
  have h := hη (Or.inr ⟨m, hm, rfl⟩) (s := 1) le_rfl
  rw [pow_one] at h
  obtain ⟨g, hg, he⟩ := zetaHom_flat_factor hm
  rw [← he]
  exact isIso_baseChange_of_quotient _ g hg η h

/-- Paper: ADII Theorem 10.5.1, pp. 37–38 (Complete, Theorem I.3.1.3.1,
pp. 76–78). The first conjunct of `beta_normalization`. The ordinary raw fibre
of either enlarged nerve computes the derived fibre of every cyclotomic
completion of its total complex. -/
theorem beta_normalization_raw (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : 1 < m) :
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    let R := G.obj E[ν,A]
    ∀ C, IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C →
      Nonempty (DerivedCategory.Q.obj R ≅ derivedBaseChange (zetaHom m) C) := by
  intro G R C hC
  obtain ⟨η, hη⟩ := cyclotomicCompletion_zetaHom hC
  let L := derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)
  have h₁ : IsIso (L.functor.map η) := hη m hm
  have h₂ : IsIso (L.comparison.app E[ν,A]) := by
    obtain ⟨g, hg, he⟩ := zetaHom_flat_factor hm
    have ht := isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)
    unfold L
    rw [← he]
    apply isIso_baseChange_comparison_comp_flat _ g hg
    exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht E[ν,A]
      (nerve_regular ν A hm (isCyclOrQInt_cycl m))
  let e := asIso (L.comparison.app E[ν,A])
  let e' := asIso (L.functor.map η)
  exact ⟨e.symm ≪≫ e'⟩

end Specialization

end Masullo.ADII.Hab
