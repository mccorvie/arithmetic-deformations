module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Truncation
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Truncation before the derived limit

Transpose a diagram of nonnegative cochain complexes to a complex in
the category of diagrams. Evaluation is exact, so the cohomology of
the latter complex is the diagram of cohomology modules, with its maps.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u

variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]

/-- Small diagrams of modules admit injective resolutions. -/
public theorem diagram_injectives (I : Type u) [SmallCategory I] (R : Type u) [CommRing R] :
    EnoughInjectives (I ⥤ ModuleCat.{u} R) := by
  let : AB5OfSize.{u,u} (I ⥤ ModuleCat.{u} R) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (I ⥤ ModuleCat.{u} R) := HasSeparator.of_equivalence
    ((opOpEquivalence I).congrLeft (E := ModuleCat.{u} R))
  let : IsGrothendieckAbelian.{u} (I ⥤ ModuleCat.{u} R) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

attribute [local instance] diagram_injectives

variable (K : I ⥤ CochainComplex (ModuleCat.{u} R) ℕ)

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. A chart diagram of
complexes, regarded as a complex in the category of diagrams. -/
@[expose] public def diagramComplex : CochainComplex (I ⥤ ModuleCat.{u} R) ℕ where
  X n := K ⋙ HomologicalComplex.eval _ _ n
  d m n :=
    { app := fun t => (K.obj t).d m n
      naturality := fun _ _ i => (K.map i).comm m n }
  shape m n h := NatTrans.ext (funext fun t => (K.obj t).shape m n h)
  d_comp_d' m n k _ _ := NatTrans.ext (funext fun t => (K.obj t).d_comp_d m n k)

private def evaluationIso (j : ℕ) :
    K ⋙ HomologicalComplex.homologyFunctor _ _ j ≅ (diagramComplex K).homology j := by
  let S := (diagramComplex K).sc j
  let ev := evaluation I (ModuleCat.{u} R)
  refine NatIso.ofComponents (fun t => S.mapHomologyIso (ev.obj t)) ?_
  intro a b i
  change ShortComplex.homologyMap (S.mapNatTrans (ev.map i)) ≫
      (S.mapHomologyIso (ev.obj b)).hom =
    (S.mapHomologyIso (ev.obj a)).hom ≫ (ev.map i).app S.homology
  rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- A nonnegative diagram as a bounded-below derived object on the chart category. -/
@[expose] public def diagramPlus : Plus (I ⥤ ModuleCat.{u} R) :=
  Plus.Q.obj ⟨(diagramComplex K).extend ComplexShape.embeddingUpNat, 0,
    inferInstanceAs (CochainComplex.IsStrictlyGE
      ((diagramComplex K).extend ComplexShape.embeddingUpNat) 0)⟩

private theorem diagramPlus_isGE : (diagramPlus K).IsGE 0 := by
  rw [← Plus.isGE_ι_obj_iff]
  change (Q.obj ((diagramComplex K).extend ComplexShape.embeddingUpNat)).IsGE 0
  infer_instance

private def diagramPlusIso (j : ℕ) :
    (Plus.homologyFunctor _ j).obj (diagramPlus K) ≅
      K ⋙ HomologicalComplex.homologyFunctor _ _ j :=
  (homologyFunctorFactors _ j).app ((diagramComplex K).extend ComplexShape.embeddingUpNat) ≪≫
    (diagramComplex K).extendHomologyIso ComplexShape.embeddingUpNat rfl ≪≫
      (evaluationIso K j).symm

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Derived sections of a
nonnegative diagram of complexes, formed after transposition. -/
@[expose] public def derivedDiagram : DerivedCategory (ModuleCat.{u} R) :=
  Plus.ι.obj ((lim (J := I) (C := ModuleCat.{u} R)).rightDerivedFunctorPlus.obj (diagramPlus K))

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Derived sections of a
single diagram, placed in degree zero. -/
@[expose] public def derivedRow (V : I ⥤ ModuleCat.{u} R) : DerivedCategory (ModuleCat.{u} R) :=
  Plus.ι.obj ((lim (J := I) (C := ModuleCat.{u} R)).rightDerivedFunctorPlus.obj
    ((Plus.singleFunctor _ 0).obj V))

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Derive the limit of
a diagram of nonnegative complexes by filtering before taking sections.
Any natural identification of the cohomology diagrams gives the second
page and any identification of the abutment groups transports the filtration. -/
public theorem diagram_sequence
    (V : ℕ → I ⥤ ModuleCat.{u} R)
    (hV : ∀ j, Nonempty (V j ≅ K ⋙ HomologicalComplex.homologyFunctor _ _ j))
    (M : ℕ → ModuleCat.{u} R)
    (e : ∀ d : ℕ, Nonempty ((homologyFunctor _ d).obj (derivedDiagram K) ≅ M d)) :
    ∃ E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{u} R),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i,j) ≅
        (homologyFunctor _ i).obj (derivedRow (V j)))) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule R (M d), Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i+j = d → ∀ (r : ℤ) (_hr : (d : ℤ) + 2 ≤ r),
          Nonempty ((E.page r (by omega)).X (i,j) ≅
            ModuleCat.of R (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  have := diagramPlus_isGE K
  obtain ⟨E, h₂, hF⟩ := hypercohomology (lim (J := I) (C := ModuleCat.{u} R)) (diagramPlus K) M e
  refine ⟨E, fun i j => ⟨(h₂ i j).some ≪≫ ?_⟩, hF⟩
  exact (Plus.singleFunctor _ 0 ⋙ (lim (J := I) (C := ModuleCat.{u} R)).rightDerivedFunctorPlus ⋙
    Plus.homologyFunctor _ i).mapIso
    (diagramPlusIso K j ≪≫ (hV j).some.symm)

end Masullo.ADIV.Interpolation.HodgeTateSpectral
