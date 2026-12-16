module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FixedDescent
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Right
import Masullo.PartI.Chapter3.Absolute.Frobenius.FramedCompletion
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Regular.Flat

/-! Complete I.3.5.7. Pass from the joint completion
to the iterated completion of the third chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing CategoryTheory MixedTest Relative
open scoped TensorProduct
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (E : MixedTriple F G H p)

local notation "S" => Polynomial ℤ
local notation "D(" R ")" => S ⊗[ℤ] R
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S D(R) h}) D(R)
local notation "J(" R ")" => Ideal.span {(p : D(R)),algebraMap S D(R) h}
local notation "B(" R ")" => AdicCompletion (J(R)) D(R)

local notation "P(" R ")" => AdicCompletion (Ideal.span {(p : Ah(R))}) Ah(R)
local notation "j(" R ")" => algebraMap Ah(R) P(R)
local notation "ι(" R ")" => algebraMap D(R) Ah(R)

private theorem flat_hat (F : ZFrame d R) : Module.Flat S Ah(R) := by
  have : Module.Flat ℤ R := by
    let : Algebra (MvPolynomial (Fin d) ℤ) R := F.x.toRingHom.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
    exact Module.Flat.trans ℤ (MvPolynomial (Fin d) ℤ) R
  have : Module.Flat S D(R) := inferInstance
  have : IsNoetherianRing D(R) := sec9h_chart_noetherian F.lift
  exact Module.Flat.trans S D(R) Ah(R)

theorem complete_joint (H : ZFrame k R) :
    IsAdicComplete ((J(R)).map (j(R).comp ι(R))) P(R) := by
  have : Module.Flat S Ah(R) := flat_hat H
  have hr : RingTheory.Sequence.IsWeaklyRegular Ah(R) [algebraMap S Ah(R) h, (p : Ah(R))] := by
    have hx : RingTheory.Sequence.IsWeaklyRegular Ah(R) ([h, (p : S)].map (algebraMap S Ah(R))) :=
      (FramedCompletion.base_regular ⟨p,Fact.out⟩).of_flat
    simpa only [List.map_cons,List.map_nil,map_natCast] using hx
  have hc : IsAdicComplete (Ideal.span {algebraMap S Ah(R) h}) Ah(R) := by
    have he : Ideal.span {algebraMap S Ah(R) h} =
        (Ideal.span {algebraMap S D(R) h}).map ι(R) := by
      rw [Ideal.map_span,Set.image_singleton,← IsScalarTower.algebraMap_apply]
    rw [he,IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  rw [← Ideal.map_map,IsAdicComplete.map_algebraMap_iff,Ideal.map_span,
    Set.image_insert_eq,Set.image_singleton,map_natCast,← IsScalarTower.algebraMap_apply,
    Ideal.span_insert]
  exact FramedCompletion.complete_sup hr hc

theorem completed_scalar (z : E.test.B) (hz : E.Fixed z) :
    ∃ v, E.completedRight v = z := by
  obtain ⟨C⟩ := chart_exists (p := p) H
  obtain ⟨f,hf,w,hw⟩ := chart_descends E C z hz
  let u := j(R).comp ι(R)
  let v := algebraMap D(R) B(R)
  let I := Ideal.span {(p : E.test.B),E.test.q - 1}
  have : IsAdicComplete ((J(R)).map u) P(R) := complete_joint H
  let a := AdicCompletion.liftOfComplete u (le_refl ((J(R)).map u))
  have ha (x) : a (v x) = u x := AdicCompletion.liftOfComplete_algebraMap _ _ _
  let t := E.completedRight.comp a
  let g := f.comp C.ring.toRingHom
  have ht : t.comp v = E.right.comp ι(R) := by
    apply RingHom.ext; intro x
    change E.completedRight (a (v x)) = _
    rw [ha]
    exact RingHom.congr_fun E.completedRight_spec _
  have hg : g.comp v = E.right.comp ι(R) := RingHom.ext fun x =>
    (congrArg f (C.coeff x).symm).trans (RingHom.congr_fun hf _)
  have aux (b : B(R) →+* E.test.B) (hb : b.comp v = E.right.comp ι(R)) :
      (J(R)).map v ≤ I.comap b := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_map,hb,Ideal.map_span,
      Set.image_insert_eq,Set.image_singleton,map_natCast,RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply]
    change Ideal.span {_, E.right (algebraMap S Ah(R) (Polynomial.X - 1))} ≤ I
    rw [map_sub,map_one,map_sub,map_one,E.bc.second]
  have : IsAdicComplete I E.test.B := E.test.complete
  have htg : t = g := AdicCompletion.ringHom_ext
    (Submodule.fg_span ((Set.finite_singleton _).insert _)) (aux t ht) (aux g hg) (ht.trans hg.symm)
  refine ⟨a (C.ring.symm w),?_⟩
  change t _ = z
  rw [htg]
  exact (congrArg f (C.ring.apply_symm_apply w)).trans hw

end Masullo.ADII.Scholze.TaylorCrystal
