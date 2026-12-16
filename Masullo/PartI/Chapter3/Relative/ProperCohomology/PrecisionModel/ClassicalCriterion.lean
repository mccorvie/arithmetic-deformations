module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Classical
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Zero

/-! Complete I.3.5.5.1, p. 108. The residual primitive calculation in the
ordinary PD presentations over the shared polynomial block. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve AlgebraicTopology
open Affine.ClassicalCech (complete completeMap)
open scoped Simplicial

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E : (smoothAlgebras R).FullSubcategory}
local notation "C(" V "," n ")" =>
  complete (Crystalline.DividedPowerEnvelope.object (RelativeNerve.ordinary F V ⦋n⦌))
local notation "e(" V "," n ")" => RelativeNerve.stagePD F V ⦋n⦌

/-- Alternating insertion on the ordinary factorial PD rings. -/
@[expose] def pdDifferential (V : generators F E) (n : ℕ)
    (x : C(V,n)) : C(V,n+1) :=
  ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val •
    completeMap (ordinaryMap F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ i)) x

/-- Enlarge the finite presentation by relabelling each vertex. -/
@[expose] def pdEnlarge {V W : generators F E} (u : V ⟶ W) (n : ℕ)
    (x : C(V,n)) : C(W,n) :=
  completeMap (ordinaryMap F (𝟙 E) V W (fun _ h => leOfHom u h) (𝟙 ⦋n⦌)) x

private theorem alt_sum {L : Type} [CommRing L] (X : CosimplicialObject (ModuleCat.{0} L))
    (n : ℕ) (x : X.obj ⦋n⦌) :
    ((alternatingCofaceMapComplex _).obj X).d n (n+1) x =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • X.δ i x := by
  have he : ((alternatingCofaceMapComplex _).obj X).d n (n+1) =
      AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
  rw [he]
  change (AlternatingCofaceMapComplex.objD X n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

theorem pdDifferential_stage (V : generators F E) (n : ℕ) (x : (stageComplex F V).X n) :
    pdDifferential F V n (e(V,n) x) = e(V,n+1) ((stageComplex F V).d n (n+1) x) := by
  let X : CosimplicialObject (ModuleCat.{0} Habiro) :=
    stage F V ⋙ habiroFibre ⋙ algebraModules Habiro
  have h (i : Fin (n+2)) :
      completeMap (ordinaryMap F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ i)) (e(V,n) x) =
        e(V,n+1) (X.δ i x) := by
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
      (show (toric F V ⦋n⦌).habiroEnvelope ⧸ fibreIdeal (toric F V ⦋n⦌).habiroEnvelope from x)
    erw [← hz]
    exact stageSpecialize_natural F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ i) z
  let f : X.obj ⦋n+1⦌ →+ C(V,n+1) := (e(V,n+1)).toAddEquiv.toAddMonoidHom
  refine Eq.trans ?_ (congrArg f (alt_sum X n x).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (h i)

theorem pdEnlarge_stage {V W : generators F E} (u : V ⟶ W) (n : ℕ)
    (x : (stageComplex F V).X n) :
    pdEnlarge F u n (e(V,n) x) = e(W,n) ((enlarge F u).f n x) := by
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
    (show (toric F V ⦋n⦌).habiroEnvelope ⧸ fibreIdeal (toric F V ⦋n⦌).habiroEnvelope from x)
  erw [← hz]
  exact stageSpecialize_natural F (𝟙 E) V W (fun _ h => leOfHom u h) (𝟙 ⦋n⦌) z

variable (E)

/-- An ordinary factorial PD calculation at positive degrees only. The
witness may be found at one larger presentation and may clear denominators. -/
@[expose] def ClassicalPrimitives : Prop :=
  ∀ (V : generators F E) (n : ℕ) (x : C(V,n+1)),
    classicalForm F V (n+1) x = 0 → pdDifferential F V (n+1) x = 0 →
      ∃ k : ℤ, k ≠ 0 ∧ ∃ (W : generators F E) (u : V ⟶ W) (y : C(W,n)),
        classicalForm F W n y = 0 ∧ pdDifferential F W n y = k • pdEnlarge F u (n+1) x

/-- The remaining positive-degree equations over the ordinary PD rings
are necessary and sufficient for the first comparison map. -/
theorem first_iff_classical :
    QuasiIso ((finiteComparison F 1).app E) ↔ ClassicalPrimitives F E := by
  rw [first_iff_positive]
  constructor
  · intro h V n x hx hd
    obtain ⟨z, rfl⟩ := (e(V,n+1)).surjective x
    have hz := (classicalForm_apply F V (n+1) z).symm.trans hx
    have he := (e(V,n+2)).injective (((pdDifferential_stage F V (n+1) z).symm.trans hd).trans
      (map_zero _).symm)
    obtain ⟨k, hk, W, u, y, hy, hdy⟩ := h V n z hz he
    refine ⟨k, hk, W, u, e(W,n) y, (classicalForm_apply F W n y).trans hy, ?_⟩
    exact (pdDifferential_stage F W n y).trans ((congrArg (e(W,n+1)) hdy).trans
      ((map_zsmul _ _ _).trans (congrArg (k • ·) (pdEnlarge_stage F u _ z).symm)))
  · intro h V n x hx hd
    obtain ⟨k, hk, W, u, y, hy, hdy⟩ := h V n (e(V,n+1) x)
      ((classicalForm_apply F V _ x).trans hx)
      ((pdDifferential_stage F V _ x).trans ((congrArg (e(V,n+2)) hd).trans (map_zero _)))
    obtain ⟨z, rfl⟩ := (e(W,n)).surjective y
    refine ⟨k, hk, W, u, z, (classicalForm_apply F W n z).symm.trans hy, (e(W,n+1)).injective ?_⟩
    exact (pdDifferential_stage F W n z).symm.trans (hdy.trans
      ((congrArg (k • ·) (pdEnlarge_stage F u _ x)).trans (map_zsmul _ _ _).symm))

end Masullo.ADII.Scholze.RelativeTotal.Precision
