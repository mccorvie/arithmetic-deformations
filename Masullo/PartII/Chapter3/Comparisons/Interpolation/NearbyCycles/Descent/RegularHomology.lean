module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularLift
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology

/-! Complete II.3.8.4.1. A short exact sequence concentrated in degree
zero identifies the first term with the fibre via the canonical lift. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
universe u

open CategoryTheory Limits Preadditive LiftConstants HomologicalComplex CochainComplex
variable {C : Type*} [Category* C] [Abelian C] {m : ℕ}
variable {S T : ShortComplex (CochainComplex C ℤ)}

private theorem identify {A B D E : C} {f : A ⟶ B} {g : B ⟶ D}
    {i : E ⟶ B} (a : A ⟶ E) (w : f ≫ g = 0) (v : i ≫ g = 0)
    (h : (ShortComplex.mk _ _ w).ShortExact) (hi : Mono i) (ha : a ≫ i = f) :
    IsIso a := by
  have : Mono f := h.mono_f
  obtain ⟨b, hb⟩ := h.exact.lift' i v
  change b ≫ f = i at hb
  refine ⟨b, (cancel_mono f).mp ?_, (cancel_mono i).mp ?_⟩
  · rw [Category.assoc, hb, ha, Category.id_comp]
  · rw [Category.assoc, ha, hb, Category.id_comp]

/-- If taking homology at each degree gives short exact sequences,
the first complex is carried quasi-isomorphically onto the fibre. -/
public theorem quasi_of_homology (S : ShortComplex (CochainComplex C ℤ))
    (h : ∀ i, (S.map (homologyFunctor C (.up ℤ) i)).ShortExact) :
    QuasiIso (into S) := by
  let := HasDerivedCategory.standard C
  let t := mappingCocone.triangle S.g
  have ht := DerivedCategory.mappingCocone_triangle_distinguished S.g
  apply (quasiIso_iff _).mpr
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Epi (homologyMap t.mor₂ (i - 1)) := (h (i - 1)).epi_g
  have hδ := homologyMap_homologyδOfTriangle t ht (i - 1) i
  have hi : Mono (homologyMap t.mor₁ i) :=
    (homologyMap_exact₁_of_distTriang t ht (i - 1) i).mono_g
      ((cancel_epi (homologyMap t.mor₂ (i - 1))).mp (hδ.trans (comp_zero.symm)))
  refine identify _ (S.map (homologyFunctor C (.up ℤ) i)).zero
    (homologyMap_comp_eq_zero_of_distTriang t ht i) (h i) hi ?_
  change homologyMap (into S) i ≫ homologyMap (mappingCocone.fst S.g) i =
    homologyMap S.f i
  rw [← homologyMap_comp, into_fst]

/-- On placing a short exact sequence in degree zero, its canonical
map into the fibre is a quasi-isomorphism. -/
public theorem quasi_single (s : ShortComplex C) (h : s.ShortExact) :
    QuasiIso (into (s.map (singleFunctor C 0))) := by
  apply quasi_of_homology
  intro i
  by_cases hi : i = 0
  · subst i
    exact ShortComplex.shortExact_of_iso
      (s.mapNatIso (homologyFunctorSingleIso C (.up ℤ) 0)).symm h
  · refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _
      (isZero_single_obj_homology (.up ℤ) 0 s.X₂ i hi)) ?_ ?_
    · exact ⟨fun _ _ _ ↦ (isZero_single_obj_homology (.up ℤ) 0 s.X₁ i hi).eq_of_tgt _ _⟩
    · exact ⟨fun _ _ _ ↦ (isZero_single_obj_homology (.up ℤ) 0 s.X₃ i hi).eq_of_src _ _⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
