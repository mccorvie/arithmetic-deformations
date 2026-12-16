module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SpecialDiagonal
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.7. Uniqueness of ordinary chart maps on the special fibre. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Chart

open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "D(" R ")" => S ⊗[ℤ] R
local notation "I(" p "," R ")" => Ideal.span {(p : D(R)), algebraMap S D(R) h}
local notation "B(" p "," R ")" => AdicCompletion (I(p,R)) D(R)
local notation "P(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
variable {p d : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {F : ZFrame d R} (C : Chart F p)
local notation "U" => C.T.B ⧸ C.T.J
local notation "π" => Ideal.Quotient.mk C.T.J

private theorem fibre_hausdorff : IsHausdorff (P(p,U)) U := by
  have := C.noeth
  have := C.T.complete
  apply IsHausdorff.of_le_jacobson
  have ht : P(p,C.T.B) ≤ Ring.jacobson C.T.B :=
    le_trans (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      (IsAdicComplete.le_jacobson (Ideal.span {↑p,C.T.q - 1}))
  have he : (P(p,C.T.B)).map π = P(p,U) := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  rw [← he,Ideal.map_le_iff_le_comap]
  rw [← Ideal.jacobson_bot] at ht ⊢
  rw [Ideal.comap_jacobson_of_surjective Ideal.Quotient.mk_surjective]
  exact le_trans ht (Ideal.jacobson_mono bot_le)

private theorem chart_continuity (f : C.T.B →+* U) (hf : f C.T.q = 1) :
    (I(p,R)).map (algebraMap D(R) B(p,R)) ≤
      (P(p,U)).comap (f.comp C.ring.toRingHom) := by
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_map,Ideal.map_span,Set.image_pair,map_natCast]
  have he : (f.comp C.ring.toRingHom).comp (algebraMap D(R) B(p,R))
      (algebraMap S D(R) h) = 0 := by
    change f (C.ring (algebraMap D(R) B(p,R) (algebraMap S D(R) h))) = 0
    rw [← C.coeff,← IsScalarTower.algebraMap_apply]
    change f (C.a (algebraMap S _ (Polynomial.X - 1))) = 0
    rw [map_sub,map_one,map_sub,map_one,C.point.first,map_sub,map_one,hf,sub_self]
  rw [he]
  exact Ideal.span_le.mpr (Set.insert_subset (Ideal.mem_span_singleton_self _)
    (Set.singleton_subset_iff.mpr (Ideal.zero_mem _)))

/-- Agreement on the constant lift determines a specialization map on
the complete single chart, with no delta structure on the target. -/
theorem fibre_ext (f : C.T.B →+* U) (he : f.comp C.a = (π).comp C.a) : f = π := by
  have := C.fibre_hausdorff
  have hπ : π C.T.q = 1 := by
    rw [← sub_eq_zero,← map_one π,← map_sub,Ideal.Quotient.eq_zero_iff_mem,C.base]
    exact Ideal.mem_span_singleton_self _
  have hf : f C.T.q = 1 := by
    rw [← C.point.first,← RingHom.comp_apply,he,RingHom.comp_apply,C.point.first,hπ]
  have ht : f.comp C.ring.toRingHom = (π).comp C.ring.toRingHom := by
    refine AdicCompletion.ringHom_ext (Submodule.fg_span ((Set.finite_singleton _).insert _))
      (C.chart_continuity f hf) (C.chart_continuity π hπ) ?_
    refine RingHom.ext fun x => ?_
    change f (C.ring (algebraMap D(R) B(p,R) x)) = π (C.ring (algebraMap D(R) B(p,R) x))
    rw [← C.coeff]
    exact RingHom.congr_fun he _
  apply RingHom.ext
  intro x
  obtain ⟨x,rfl⟩ := C.ring.surjective x
  exact RingHom.congr_fun ht x

end Masullo.ADII.Scholze.TaylorCrystal.Chart
