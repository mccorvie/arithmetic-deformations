module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre.BaseChange
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Lifting additive operators through an injective resolution. We work in
the homotopy category after restriction of scalars, so the scalar rule and
commutation need only hold on the input complex. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory Limits HomologicalComplex CochainComplex
open CategoryTheory.Pretriangulated AlgebraicGeometry GlobalFibre
local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat
attribute [local instance] HasDerivedCategory.standard

section Homotopy

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
local notation "Q₀" => HomotopyCategory.quotient C upZ

private theorem lift_bijective {P I : CochainComplex C ℤ} [I.IsKInjective]
    (u : P ⟶ I) (hu : QuasiIso u) :
    Function.Bijective (fun g : (Q₀).obj I ⟶ (Q₀).obj I => (Q₀).map u ≫ g) := by
  have h := IsKInjective.rightOrthogonal I
  rw [← ObjectProperty.isLocal_trW, ← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h
  exact h ((Q₀).map u) ((HomotopyCategory.quotient_map_mem_quasiIso_iff u).2 hu)

private theorem lift_actions (G : C ⥤ D) [G.Additive] {P I : CochainComplex C ℤ}
    [I.IsKInjective] (u : P ⟶ I) (hu : QuasiIso u) (j : ℤ) :
    let L := G.mapHomologicalComplex upZ
    let M := (L.obj I).homology j
    ∃ T : (P ⟶ P) → (M ⟶ M),
      (∀ a b, T (a + b) = T a + T b) ∧ (∀ a b, T (a ≫ b) = T a ≫ T b) ∧
      ∀ a b, a ≫ u = u ≫ b → T a = homologyMap (L.map b) j := by
  intro L M
  have h := lift_bijective u hu
  have lift (a : P ⟶ P) : ∃ b : I ⟶ I, (Q₀).map u ≫ (Q₀).map b = (Q₀).map a ≫ (Q₀).map u := by
    obtain ⟨g, hg⟩ := h.surjective ((Q₀).map a ≫ (Q₀).map u)
    exact ⟨g.out, by rw [HomotopyCategory.quotient_map_out]; exact hg⟩
  choose l hl using lift
  have eq (a : P ⟶ P) (b : I ⟶ I) (hb : (Q₀).map u ≫ (Q₀).map b = (Q₀).map a ≫ (Q₀).map u) :
      homologyMap (L.map (l a)) j = homologyMap (L.map b) j :=
    (G.mapHomotopy (HomotopyCategory.homotopyOfEq _ _
      (h.injective ((hl a).trans hb.symm)))).homologyMap_eq j
  refine ⟨fun a => homologyMap (L.map (l a)) j, ?_, ?_, ?_⟩
  · intro a b
    rw [← homologyMap_add, ← L.map_add]
    apply eq
    rw [Functor.map_add, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp, hl, hl]
  · intro a b
    rw [← homologyMap_comp, ← L.map_comp]
    apply eq
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hl, Category.assoc, hl,
      Category.assoc]
  · intro a b hab
    apply eq
    rw [← Functor.map_comp, ← Functor.map_comp, hab]

end Homotopy

section Evaluation

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Transport all additive endomorphisms of a nonnegative complex along
a resolution. Evaluation by an additive functor need not be exact.
An operator already acting on the resolution gives its ordinary action
on the cohomology of the evaluated complex. -/
theorem evaluate_actions (G : C ⥤ D) [G.Additive] {P I : CochainComplex C ℕ}
    [∀ n, Injective (I.X n)] (u : P ⟶ I) (hu : QuasiIso u) (j : ℤ) :
    let L := G.mapHomologicalComplex upN
    let M := ((L.obj I).extend extN).homology j
    ∃ T : (P ⟶ P) → (M ⟶ M),
      (∀ a b, T (a + b) = T a + T b) ∧ (∀ a b, T (a ≫ b) = T a ≫ T b) ∧
      ∀ a b, a ≫ u = u ≫ b → T a = homologyMap (extendMap (L.map b) extN) j := by
  intro L M
  obtain ⟨T, hadd, hcomp, hnat⟩ := lift_actions G (extendMap u extN) (by infer_instance) j
  let e := mapHomologicalComplexExtendIso G I extN
  let w := (homologyFunctor D upZ j).mapIso e
  refine ⟨fun a => w.hom ≫ T (extendMap a extN) ≫ w.inv, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro a b
    rw [extendMap_add, hadd, Preadditive.add_comp, Preadditive.comp_add]
  · intro a b
    rw [extendMap_comp, hcomp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · intro a b hab
    have he : extendMap a extN ≫ extendMap u extN = extendMap u extN ≫ extendMap b extN := by
      rw [← extendMap_comp, hab, extendMap_comp]
    rw [hnat _ _ he]
    change homologyMap e.hom j ≫ _ ≫ homologyMap e.inv j = _
    rw [← homologyMap_comp, mapHomologicalComplexExtendIso_inv_naturality,
      homologyMap_comp, ← Category.assoc, ← homologyMap_comp, Iso.hom_inv_id,
      homologyMap_id, Category.id_comp]

end Evaluation

section Scalars

variable {A : Type} [CommRing A] (ι : ℤ →+* A)

private theorem homology_scalar (K : CochainComplex (ModuleCat.{0} A) ℤ) (j : ℤ) (r : A) :
    homologyMap (r • 𝟙 K) j = r • 𝟙 (K.homology j) := by
  have h : homologyMap (r • 𝟙 K) j = r • homologyMap (𝟙 K) j := by
    change ShortComplex.homologyMap
      ((shortComplexFunctor (ModuleCat.{0} A) upZ j).map (r • 𝟙 K)) = _
    rw [show (shortComplexFunctor (ModuleCat.{0} A) upZ j).map (r • 𝟙 K) = r •
      (shortComplexFunctor (ModuleCat.{0} A) upZ j).map (𝟙 K) by rfl]
    apply ShortComplex.homologyMap_smul
  rw [h, homologyMap_id]

private theorem scalar_restrict (K : CochainComplex (ModuleCat.{0} A) ℤ) (j : ℤ) (r : A) :
    let e := (K.sc j).mapHomologyIso (ModuleCat.restrictScalars.{0,0,0} ι)
    homologyMap (((action r ι).mapHomologicalComplex upZ).app K) j ≫ e.hom =
      e.hom ≫ (ModuleCat.restrictScalars.{0,0,0} ι).map (r • 𝟙 (K.homology j)) := by
  intro e
  rw [← homology_scalar]
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor (ModuleCat.{0} A) upZ j).map (r • 𝟙 K)) (ModuleCat.restrictScalars.{0,0,0} ι)

/-- Compare homology after restricting scalars with the restricted
homology module. This one comparison respects every scalar at once. -/
theorem restrict_homology (K : CochainComplex (ModuleCat.{0} A) ℕ) (j : ℤ) :
    let L := ((ModuleCat.restrictScalars.{0,0,0} ι).mapHomologicalComplex upN).obj K
    let M := (K.extend extN).homology j
    ∃ e : (L.extend extN).homology j ≅ (ModuleCat.restrictScalars.{0,0,0} ι).obj M, ∀ r : A,
      homologyMap (extendMap (((action r ι).mapHomologicalComplex upN).app K) extN) j ≫ e.hom =
        e.hom ≫ (ModuleCat.restrictScalars.{0,0,0} ι).map (r • 𝟙 M) := by
  intro L M
  let a := mapHomologicalComplexExtendIso (ModuleCat.restrictScalars.{0,0,0} ι) K extN
  let b := ((K.extend extN).sc j).mapHomologyIso (ModuleCat.restrictScalars.{0,0,0} ι)
  refine ⟨(homologyFunctor (ModuleCat.{0} ℤ) upZ j).mapIso a ≪≫ b, fun r => ?_⟩
  have h := mapHomologicalComplexExtendIso_inv_naturality_functor (ModuleCat.restrictScalars.{0,0,0} ι) K (action r ι) extN
  have he : extendMap (((action r ι).mapHomologicalComplex upN).app K) extN ≫ a.hom =
      a.hom ≫ ((action r ι).mapHomologicalComplex upZ).app (K.extend extN) := by
    rw [← cancel_epi a.inv, Iso.inv_hom_id_assoc, ← Category.assoc, ← h, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  change _ ≫ homologyMap a.hom j ≫ b.hom = (homologyMap a.hom j ≫ b.hom) ≫ _
  rw [← Category.assoc, ← homologyMap_comp, he, homologyMap_comp, Category.assoc,
    scalar_restrict, Category.assoc]

end Scalars

end Masullo.ADII.Scholze.RelativeNerve
