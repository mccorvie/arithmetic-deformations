module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Precision
public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Reduction
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import StacksFrontier.Homology.Injectives.DerivedCategory.DerivedLimit
import StacksFrontier.Homology.DerivedIndexing.Extend

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Test the vanishing of a derived
A-linear functor on the PD diagram. As in Sec4c_GeneratorChange_Derived,
we use the regular generator triangle and the annihilation of base
scalars on derived reduction. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory Stacks.Injectives AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard charts
universe u

section
variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C]

/-- A triangulated right derived functor with its comparison on K-injectives. -/
public theorem derived_exists [IsGrothendieckAbelian.{u} B] (L : B ⥤ C) [L.Additive] :
    ∃ (R : DerivedCategory B ⥤ DerivedCategory C) (_ : R.CommShift ℤ)
      (_ : R.IsTriangulated)
      (η : L.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ R),
      ∀ K : CochainComplex B ℤ, K.IsKInjective → IsIso (η.app K) := by
  let W := HomotopyCategory.quasiIso B (.up ℤ)
  let H := L.mapHomotopyCategory (.up ℤ) ⋙ Qh
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{_,_,0,_,_,0}
    H (exists_kInjective_resolution_of_grothendieck (C := B))).1
  let R := H.totalRightDerived Qh W
  let α := H.totalRightDerivedUnit Qh W
  exact ⟨R, Functor.IsRightDerivedFunctor.commShift R α W ℤ,
    rightDerivedFunctor_isTriangulated L R α, complexUnit L R α,
    fun K hK => isIso_complexUnit_app L R α K⟩

private def compute (L : B ⥤ C) [L.Additive]
    (R : DerivedCategory B ⥤ DerivedCategory C)
    (η : L.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ R)
    (hi : ∀ K : CochainComplex B ℤ, K.IsKInjective → IsIso (η.app K))
    {X : B} (I : InjectiveResolution X) :
    R.obj ((singleFunctor _ 0).obj X) ≅
      Q.obj (((L.mapHomologicalComplex _).obj I.cocomplex).extend ComplexShape.embeddingUpNat) := by
  have := hi I.cochainComplex inferInstance
  exact R.mapIso (asIso (Q.map I.ι')) ≪≫ (asIso (η.app I.cochainComplex)).symm ≪≫
    Q.mapIso ((Stacks.DerivedIndexing.mapExtendNatIsoSymm L ComplexShape.embeddingUpNat).app
      I.cocomplex)

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A}

private theorem tensor_annihilates (x : A) (hx : x ∈ G.I) (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).map (x • 𝟙 M) = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change TensorProduct.tmul A (1 : A ⧸ G.I) (x • m) = 0
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    show algebraMap A (A ⧸ G.I) x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,
    TensorProduct.zero_tmul]

private theorem reduction_annihilates (x : A) (hx : x ∈ G.I)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (derivedReduction G).map (Q.map (x • 𝟙 K)) = 0 := by
  obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} K
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)
  let L := ModuleCat.extendScalars (Ideal.Quotient.mk G.I)
  have h : (L.mapHomologicalComplex _).map (x • 𝟙 P) = 0 := by
    ext1 n
    exact tensor_annihilates x hx _
  have e : p ≫ (x • 𝟙 K) = (x • 𝟙 P) ≫ p := by
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
  have hi := D.comparison_isIso_of_kFlat P hP
  change D.functor.map (Q.map (x • 𝟙 K)) = 0
  have h₀ : D.functor.map (Q.map (x • 𝟙 P)) = 0 := by
    apply (cancel_mono (D.comparison.app P)).mp
    rw [dsimp% D.comparison.naturality (x • 𝟙 P)]
    change D.comparison.app P ≫ Q.map ((L.mapHomologicalComplex _).map (x • 𝟙 P)) = _
    rw [h, Q.map_zero]
    exact comp_zero.trans zero_comp.symm
  apply (cancel_epi (D.functor.map (Q.map p))).mp
  rw [← D.functor.map_comp, ← Q.map_comp, e, Q.map_comp, D.functor.map_comp, h₀,
    zero_comp, comp_zero]

section
variable {B : Type*} [Category* B] [Abelian B] [Linear A B]

private theorem scalar_zero (L : B ⥤ ModuleCat.{u} A) [L.Additive] [L.Linear A]
    (R : DerivedCategory B ⥤ DerivedCategory (ModuleCat.{u} A))
    (η : L.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ R)
    (hi : ∀ K : CochainComplex B ℤ, K.IsKInjective → IsIso (η.app K))
    (x : A) (hx : x ∈ G.I) {X : B} (I : InjectiveResolution X) :
    (derivedReduction G).map (R.map ((singleFunctor _ 0).map (x • 𝟙 X))) = 0 := by
  let S := CochainComplex.singleFunctor B 0
  let K := I.cochainComplex
  let p := I.ι'
  have h : S.map (x • 𝟙 X) ≫ p = p ≫ (x • 𝟙 K) := by
    rw [Functor.map_smul, S.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id]
  let F := derivedReduction G
  have hK' := hi K inferInstance
  have hz : F.map (R.map (Q.map (x • 𝟙 K))) = 0 := by
    apply (cancel_epi (F.map (η.app K))).mp
    rw [← F.map_comp, ← dsimp% η.naturality (x • 𝟙 K), F.map_comp, Functor.map_smul
      (L.mapHomologicalComplex _), CategoryTheory.Functor.map_id]
    rw [show F.map (Q.map (x • 𝟙 ((L.mapHomologicalComplex _).obj K))) = 0 from
      reduction_annihilates x hx _, zero_comp, comp_zero]
  apply (cancel_mono (F.map (R.map (Q.map p)))).mp
  change F.map (R.map (Q.map (S.map _))) ≫ _ = _
  rw [← F.map_comp, ← R.map_comp, ← Q.map_comp, h, Q.map_comp, R.map_comp, F.map_comp, hz,
    comp_zero, zero_comp]

private theorem transfer [IsGrothendieckAbelian.{u} B]
    (L : B ⥤ ModuleCat.{u} A) [L.Additive] [L.Linear A]
    {X Y : B} (I : InjectiveResolution X) (J : InjectiveResolution Y) (f : X ⟶ Y)
    (h : IsIso f ∨ ∃ (r : A) (_ : r ∈ G.I) (e : (r • 𝟙 X) ≫ f = 0),
      (ShortComplex.mk _ _ e).ShortExact) :
    let V := L.mapHomologicalComplex (.up ℕ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ Q
    (IsZero (V.obj I.cocomplex) → IsZero (V.obj J.cocomplex)) ∧
    (IsZero (V.obj J.cocomplex) → IsZero ((derivedReduction G).obj (V.obj I.cocomplex))) := by
  intro V
  obtain ⟨R, hs, ht, η, hi⟩ := derived_exists.{u} L
  let e := compute L R η hi I
  let d := compute L R η hi J
  let U := singleFunctor B 0 ⋙ R
  rcases h with hf | ⟨r, hr, z, he⟩
  · let u := e.symm ≪≫ U.mapIso (asIso f) ≪≫ d
    exact ⟨fun t => t.of_iso u.symm, fun t =>
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
        (Ideal.Quotient.mk G.I)).functor.map_isZero (t.of_iso u)⟩
  · have hd := R.map_distinguished _ he.singleTriangle_distinguished
    have a : IsZero (U.obj Y) ↔ IsIso (U.map (r • 𝟙 X)) :=
      Triangle.isZero₃_iff_isIso₁ _ hd
    constructor
    · intro t
      have t' : IsZero (U.obj X) := t.of_iso e
      exact (a.mpr (t'.isIso t' _)).of_iso d.symm
    · intro t
      have ht' := a.mp (t.of_iso d)
      have hz : IsZero ((derivedReduction G).obj (U.obj X)) :=
        IsZero.of_epi_eq_zero ((derivedReduction G).map (U.map (r • 𝟙 X)))
          (scalar_zero L R η hi r hr I)
      exact hz.of_iso ((derivedReduction G).mapIso e.symm)

end

section
local notation "Δ" => SimplexCategory
variable {C : Type (u+1)} [Category.{u} C]

private theorem grothendieck [EssentiallySmall.{u} C] :
    IsGrothendieckAbelian.{u} (C ⥤ Δ ⥤ ModuleCat.{u} A) := by
  let : AB5OfSize.{u,u} (C ⥤ Δ ⥤ ModuleCat.{u} A) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (Δ ⥤ ModuleCat.{u} A) := HasSeparator.of_equivalence
    ((opOpEquivalence Δ).congrLeft (E := ModuleCat.{u} A))
  let : HasSeparator (C ⥤ Δ ⥤ ModuleCat.{u} A) := HasSeparator.of_equivalence
    (((opOpEquivalence (SmallModel.{u} C)).trans (equivSmallModel.{u} C).symm).congrLeft
      (E := Δ ⥤ ModuleCat.{u} A))
  have : LocallySmall.{u} (C ⥤ Δ ⥤ ModuleCat.{u} A) :=
    locallySmall_of_faithful ((equivSmallModel.{u} C).congrLeft (E := Δ ⥤ ModuleCat.{u} A)).functor
  exact {}

variable {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

/-- There are simultaneous injective resolutions of the PD diagram,
with the simplex maps and all test restrictions retained. -/
public theorem special_resolution (T : SmoothSite g N) :
    Nonempty (InjectiveResolution (special g)) := by
  have := small_charts T
  have : IsGrothendieckAbelian.{u} (SmoothChart g ⥤ Δ ⥤ ModuleCat.{u} A) := grothendieck
  have : EnoughInjectives (SmoothChart g ⥤ Δ ⥤ ModuleCat.{u} A) :=
    IsGrothendieckAbelian.enoughInjectives
  exact ⟨injectiveResolution _⟩

/-- The vanishing comparison for a linear functor of the diagram.
Ordinary vanishing passes to PD, and PD vanishing gives vanishing
after derived reduction. -/
public theorem transfer_zero (T : SmoothSite g N) (hc : G.IsICrystalline)
    (L : (SmoothChart g ⥤ Δ ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)
    [L.Additive] [L.Linear A] (I : InjectiveResolution (levels T))
    (J : InjectiveResolution (special g)) :
    let V := L.mapHomologicalComplex (.up ℕ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ Q
    (IsZero (V.obj I.cocomplex) → IsZero (V.obj J.cocomplex)) ∧
    (IsZero (V.obj J.cocomplex) → IsZero ((derivedReduction G).obj (V.obj I.cocomplex))) := by
  have := small_charts T
  have : IsGrothendieckAbelian.{u} (SmoothChart g ⥤ Δ ⥤ ModuleCat.{u} A) := grothendieck
  apply transfer L I J (comparison T)
  rcases N.principal with hi | ⟨r, hr, hI⟩
  · exact Or.inl (comparison_iso T hc hi)
  · obtain ⟨e, he⟩ := comparison_exact T hc r hr hI
    exact Or.inr ⟨r, hI ▸ Ideal.subset_span (Set.mem_singleton r), e, he⟩

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
