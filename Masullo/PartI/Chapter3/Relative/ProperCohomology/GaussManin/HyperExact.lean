module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Hyper
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! Exactness and the criterion for surjectivity of specialization after
derived evaluation. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Limits HomologicalComplex CochainComplex
open CategoryTheory.Pretriangulated DerivedCategory
attribute [local instance] HasDerivedCategory.standard
local notation "extN" => ComplexShape.embeddingUpNat

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private theorem extend_exact {T : ShortComplex (CochainComplex C ℕ)} (hT : T.ShortExact) :
    (T.map ((extN).extendFunctor C)).ShortExact := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    exact ShortComplex.shortExact_of_iso (T.mapNatIso (e.extendFunctorCompEvalIso C (i := i) rfl).symm)
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hT i)
  · have hz (K : CochainComplex C ℕ) : IsZero ((K.extend e).X j) :=
      K.isZero_extend_X e j (fun i hi => hj ⟨i, hi⟩)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz _))
      ⟨fun _ _ _ => (hz _).eq_of_tgt _ _⟩ ⟨fun _ _ _ => (hz _).eq_of_src _ _⟩

private theorem bounded_triangle {T : ShortComplex (CochainComplex C ℕ)} (hT : T.ShortExact) :
    let L := bounded C ⋙ DerivedCategory.Plus.Q
    ∃ δ : L.obj T.X₃ ⟶ (L.obj T.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk (L.map T.f) (L.map T.g) δ ∈ distTriang (DerivedCategory.Plus C) := by
  intro L
  let I := DerivedCategory.Plus.ι (C := C)
  let δ : I.obj (L.obj T.X₃) ⟶ (I.obj (L.obj T.X₁))⟦(1 : ℤ)⟧ :=
    triangleOfSESδ (extend_exact hT)
  let b := I.preimage (δ ≫ (I.commShiftIso 1).inv.app (L.obj T.X₁))
  refine ⟨b, ?_⟩
  change I.mapTriangle.obj (Triangle.mk (L.map T.f) (L.map T.g) b) ∈ distTriang (DerivedCategory C)
  refine isomorphic_distinguished _ (triangleOfSES_distinguished (extend_exact hT)) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    change I.map b ≫ (I.commShiftIso 1).hom.app (L.obj T.X₁) = δ
    erw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

variable (G : C ⥤ D) [G.Additive] [EnoughInjectives C] (j : ℤ)

/-- The long exact sequence at the middle term and the next arrow. -/
theorem hyper_exact {T : ShortComplex (CochainComplex C ℕ)} (hT : T.ShortExact) :
    (T.map (hyper G j)).Exact ∧
      (Mono ((hyper G (j+1)).map T.f) → Epi ((hyper G j).map T.g)) := by
  obtain ⟨δ, hδ⟩ := bounded_triangle hT
  let B := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  have ht := B.map_distinguished _ hδ
  refine ⟨HomologySequence.exact₂ _ ht j, fun h => ?_⟩
  exact (HomologySequence.epi_homologyMap_mor₂_iff _ ht j (j+1) rfl).2
    ((HomologySequence.mono_homologyMap_mor₁_iff _ ht j (j+1) rfl).1 h)

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
