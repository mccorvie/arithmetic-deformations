module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Limits
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
public import Masullo.PartII.Chapter3.Comparisons.Classical
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLimit.Projection
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import StacksFrontier.Homology.Perfect.Basic
import StacksFrontier.Homology.Perfect.LargeUniverse
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.RingTheory.Regular.Flat

/-!
# Derived reduction through the chart limit

The Cartier quotient is perfect, by the two-term free resolution as
in `Sec5b_CrystallinePerfect`. The comparison of derived limits from §5.3
therefore applies to diagrams on pairs. Regularity on the terms of the
diagram is sufficient to use ordinary reductions on these pairs.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits PrimeComparison StacksDraft.Perfect
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard diagram_injectives

universe u
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]

local notation "Δ" => SimplexCategory
local notation "U" T:arg => forget₂ (CommAlgCat T) (AlgCat T) ⋙ forget₂ (AlgCat T) (ModuleCat T)

private theorem perfect_free_single (R : Type u) [CommRing R] :
    IsPerfect (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) := by
  let A := ModuleCat.of R R
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj A
  have h (i : ℤ) : Module.Finite R (K.X i) ∧ Module.Projective R (K.X i) := by
    by_cases hi : i = 0
    · subst i
      let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).symm.toLinearEquiv
      exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv' e⟩
    · have : Subsingleton (K.X i) := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 A i hi)
      exact ⟨inferInstance, Module.Projective.of_free⟩
  exact ⟨K, 0, 0, inferInstance, inferInstance, fun i => (h i).1, fun i => (h i).2, ⟨Iso.refl _⟩⟩

variable (J : Ideal R) (d : R)

local notation "q" => Ideal.Quotient.mk J

private theorem perfect_cartier (hJ : J = Ideal.span {d}) (hd : IsRegular d) :
    IsPerfectModule (R := R) (R ⧸ J) := by
  let A := ModuleCat.of R R
  let B := ModuleCat.of R (R ⧸ J)
  let F := HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0
  let f : A ⟶ A := ModuleCat.ofHom (LinearMap.mulLeft R d)
  let g : A ⟶ B := ModuleCat.ofHom J.mkQ
  have hex : Function.Exact f g := by
    intro x
    change Ideal.Quotient.mk J x = 0 ↔ ∃ y, d * y = x
    rw [Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  let S := ShortComplex.mk f g (ModuleCat.hom_ext hex.linearMap_comp_eq_zero)
  have hs : S.ShortExact :=
    ModuleCat.shortComplex_shortExact _ hex hd.left J.mkQ_surjective
  have : Mono S.f := hs.mono_f
  have : Epi S.g := hs.epi_g
  apply isPerfect_of_iso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app B)
  exact (isPerfect_of_distinguished _ (DerivedCategory.triangleOfSES_distinguished (hs.map F))).1
    (perfect_free_single R) (perfect_free_single R)

private theorem single_regular (Y : ModuleCat.{u} R) (h : IsSMulRegular Y d) (k : ℤ) :
    IsSMulRegular (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Y).X k) d := by
  by_cases h₀ : k = 0
  · subst k
    exact ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).toLinearEquiv.isSMulRegular_congr d).mpr h
  · have : Subsingleton (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Y).X k) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Y k h₀)
    exact fun _ _ _ => Subsingleton.elim _ _

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Reduction through a
derived limit for a principal Cartier quotient regular on each vertex. -/
public theorem derivedRow_cartier (hJ : J = Ideal.span {d}) (hd : IsRegular d)
    (D : I ⥤ ModuleCat.{u} R) (h : ∀ i, IsSMulRegular (D.obj i) d) :
    Nonempty ((scalarExtension q).obj (derivedRow D) ≅
      derivedRow (D ⋙ ModuleCat.extendScalars q)) := by
  let L := InjectiveResolution.of D
  let K := InjectiveResolution.of (D ⋙ ModuleCat.extendScalars q)
  have := DiagramLimit.comparison_isIso q D L K (perfect_cartier J d hJ hd)
    (fun i => isIso_quotientComparison_of_regular J d hJ hd _ (single_regular d _ (h i)))
  exact ⟨(scalarExtension q).mapIso (derivedRow_resolution D L).some ≪≫
    asIso (DiagramLimit.comparison q D L K) ≪≫
    (derivedRow_resolution _ K).some.symm⟩

private def quotientIso :
    cartierFibre J ⋙ (U (R ⧸ J)) ≅ (U R) ⋙ ModuleCat.extendScalars q :=
  NatIso.ofComponents
    (fun T => (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T J).toLinearEquiv.toModuleIso)
    (by
      intro T T' f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)

private def mapPairs {A B : Type*} [Category* A] [Category* B]
    (D : I ⥤ Δ ⥤ A) (G : A ⥤ B) :
    Functor.uncurry.obj D ⋙ G ≅
      Functor.uncurry.obj (D ⋙ (Functor.whiskeringRight Δ _ _).obj G) := by
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro X Y f
  erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact G.map_comp ((D.map f.1).app X.2) ((D.obj Y.1).map f.2)

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. For the diagram of
algebras on pairs, the derived Cartier fibre of its derived limit is
computed by taking the derived limit of alternating cochains of the
ordinary Cartier fibres. -/
public theorem derivedDiagram_cartier (hJ : J = Ideal.span {d}) (hd : IsRegular d)
    (D : I ⥤ CosimplicialObject (CommAlgCat.{u} R)) (h : ∀ i a, IsSMulRegular ((D.obj i).obj a) d) :
    Nonempty ((scalarExtension q).obj (derivedRow (Functor.uncurry.obj D ⋙ (U R))) ≅
      derivedDiagram (D ⋙ (Functor.whiskeringRight Δ _ _).obj (cartierFibre J) ⋙
        affineCochains (R ⧸ J))) := by
  let E := Functor.uncurry.obj D
  let Y := D ⋙ (Functor.whiskeringRight Δ _ _).obj (cartierFibre J ⋙ (U (R ⧸ J)))
  obtain ⟨s⟩ := derivedRow_cartier J d hJ hd (E ⋙ (U R)) (fun i => h i.1 i.2)
  refine ⟨s ≪≫ (derivedRowIso (Functor.isoWhiskerLeft E (quotientIso J))).symm ≪≫ ?_⟩
  exact derivedRowIso (mapPairs D (cartierFibre J ⋙ (U (R ⧸ J)))) ≪≫
    (derivedDiagram_cofaces Y).some.symm

end Masullo.ADIV.Interpolation.HodgeTateSpectral
