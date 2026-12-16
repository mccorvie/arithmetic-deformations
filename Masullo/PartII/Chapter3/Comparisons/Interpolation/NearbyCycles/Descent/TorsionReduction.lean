module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionCone
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionPart
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Reduction

/-! Complete II.3.8.4.1. On divisible nonnegative complexes the
degreewise torsion functor tests derived reduction of a map. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
open CategoryTheory Limits HomologicalComplex
universe u


open PrimeComparison.FiniteFixed CochainComplex
variable {C : Type*} [Category* C] [Abelian C]
local notation "emb" => ComplexShape.embeddingUpNat

private theorem extend_exact (S : ShortComplex (CochainComplex C ℕ)) (h : S.ShortExact) :
    (S.map ((emb).extendFunctor C)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  cases i with
  | ofNat n =>
    let e := (emb).extendFunctorCompEvalIso C (i := n) (i' := (n : ℤ)) rfl
    exact (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
      (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
      (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm)).2
        ((shortExact_iff_degreewise_shortExact S).1 h n)
  | negSucc n =>
    have hz (K : CochainComplex C ℕ) : IsZero ((K.extend emb).X (.negSucc n)) :=
      K.isZero_extend_X emb _ (fun j ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz S.X₂))
      ⟨fun _ _ _ ↦ (hz S.X₁).eq_of_tgt _ _⟩ ⟨fun _ _ _ ↦ (hz S.X₃).eq_of_src _ _⟩

variable (m : ℕ) {K L : CochainComplex C ℕ}

private theorem square (f : K ⟶ L) : (m • 𝟙 K) ≫ f = f ≫ (m • 𝟙 L) := by
  rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

private def seqMap (f : K ⟶ L) : sequence m K ⟶ sequence m L where
  τ₁ := (part m C).map f
  τ₂ := f
  τ₃ := f
  comm₁₂ := (inclusion m C).naturality f
  comm₂₃ := (square m f).symm

private theorem cone_cast {A B : CochainComplex C ℤ} (f : A ⟶ B) {x : A ⟶ A} {y : B ⟶ B}
    (hx : x = m • 𝟙 A) (hy : y = m • 𝟙 B) (h : x ≫ f = f ≫ y) :
    QuasiIso (mappingCone.map x y f f h) ↔ QuasiIso ((reduction m).map f) := by
  subst x y
  rfl

/-- The map on integral complexes induces an equivalence after derived
reduction exactly when the map on torsion complexes is a quasi-isomorphism. -/
public theorem reduction_iff (f : K ⟶ L) (hk : Divisible m K) (hl : Divisible m L) :
    QuasiIso ((reduction m).map (extendMap f emb)) ↔ QuasiIso ((part m C).map f) := by
  let E := (emb).extendFunctor C
  let u := (E.mapShortComplex.map (seqMap m f))
  have r := cone_iff u (extend_exact _ (sequence_exact m K hk))
    (extend_exact _ (sequence_exact m L hl))
  rw [← quasiIso_extendMap_iff ((part m C).map f) emb]
  refine Iff.trans ?_ r
  have hm (X : CochainComplex C ℕ) : E.map (m • 𝟙 X) = m • 𝟙 (E.obj X) := by
    rw [Functor.map_nsmul, E.map_id]
  exact (cone_cast m (E.map f) (hm K) (hm L) u.comm₂₃.symm).symm

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
