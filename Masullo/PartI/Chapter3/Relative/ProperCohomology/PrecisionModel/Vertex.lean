module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.PD
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD.Stages
public import StacksFrontier.RingTheory.Nilpotent.Ideal
import StacksFrontier.RingTheory.Smooth.Lifting

/-! Degree zero in the relative special PD nerve, Complete I.3.5.5.1,
p. 108. Lift the smooth algebra at a single factorial level, keeping
the common coordinates fixed. Compare ADIV Sec5b_HodgeTateZero_PD. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

open Crystalline DividedPowers Affine.ClassicalCech MvPolynomial
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E : (smoothAlgebras R).FullSubcategory} (V : generators F E)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "T[" n "]" => MvPolynomial (Fin (n+1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" n "]" => RelativeNerve.ordinary F V ⦋n⦌
local notation "D[" n "]" => DividedPowerEnvelope.object (O[n])
local notation "c[" n "]" => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (O[n]))
local notation "ε[" n "]" => evaluation₀ F V ⦋n⦌
local notation "δ[" i "]" => ordinaryMap F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ (i : Fin 2))

private theorem smooth_base :
    letI := ((algebraMap R E.obj).comp F.x.toRingHom).toAlgebra
    Algebra.Smooth A₀ E.obj := by
  let := F.x.toRingHom.toAlgebra
  let := ((algebraMap R E.obj).comp F.x.toRingHom).toAlgebra
  have : Algebra.Etale A₀ R := F.etale
  have : Algebra.Smooth R E.obj := E.property
  have : IsScalarTower A₀ R E.obj := IsScalarTower.of_algebraMap_eq' rfl
  exact Algebra.Smooth.comp A₀ R E.obj

/-- The augmentation of the ordinary envelope at vertex zero,
with the target given its zero PD ideal. -/
theorem exists_vertexAug :
    ∃ π : D[0] ⟶ botDPRing E.obj, ∀ p, π (c[0] p) = ε[0] p := by
  refine (ordinary_lift_unique F V ⦋0⦌ (botDPRing E.obj) (ε[0]) ?_).exists
  exact ((Ideal.map_eq_bot_iff_le_ker _).mpr le_rfl).le.trans bot_le

section
variable {k P₀ M N : Type} [CommRing k] [CommRing P₀] [CommRing M] [CommRing N]
    [Algebra k M] [Algebra.Smooth k M]

private theorem lift_point (b : k →+* P₀) (e : P₀ →+* M) (he : Function.Surjective e)
    (hc : ∀ a, e (b a) = algebraMap k M a) (r : P₀ →+* N) (I : Ideal N)
    (hn : Ideal.IsLocallyNilpotent I) (hi : ∀ p ∈ RingHom.ker e, r p ∈ I) :
    ∃ l : M →+* N, (∀ a, l (e (b a)) = r (b a)) ∧ ∀ p, l (e p) - r p ∈ I := by
  let q := (Ideal.Quotient.mk I).comp r
  have hq : RingHom.ker e ≤ RingHom.ker q := fun p hp =>
    RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hi p hp))
  let t := RingHom.liftOfSurjective e he ⟨q, hq⟩
  have ht (p) : t (e p) = q p := RingHom.liftOfSurjective_comp_apply e he ⟨q, hq⟩ p
  let := (r.comp b).toAlgebra
  let g : M →ₐ[k] N ⧸ I :=
    { t with
      commutes' := fun a => by
        change t (algebraMap k M a) = _
        rw [← hc, ht]
        rfl }
  obtain ⟨f, hf⟩ := main_theorem07K4 k M N _ hn g
  refine ⟨f.toRingHom, fun a => (congrArg f (hc a)).trans (f.commutes a), fun p => ?_⟩
  rw [← Ideal.Quotient.eq]
  exact (DFunLike.congr_fun hf (e p)).trans (ht p)

end

variable {L : DividedPowerRing.{0}}

/-- Smoothness over the common polynomial block supplies a genuine
algebra point of the test ring congruent to the given vertex. -/
theorem lift_vertex (u : D[0] ⟶ L) (hn : Ideal.IsLocallyNilpotent L.ideal) :
    ∃ l : E.obj →+* L, (∀ a : A₀, l (ε[0] (C a)) = u (c[0] (C a))) ∧
      ∀ p : T[0], l (ε[0] p) - u (c[0] p) ∈ L.ideal := by
  let := ((algebraMap R E.obj).comp F.x.toRingHom).toAlgebra
  have : Algebra.Smooth A₀ E.obj := smooth_base F
  refine lift_point (C : A₀ →+* T[0]) (ε[0]) (evaluation₀_surjective F V ⦋0⦌)
    (fun a => eval₂Hom_C _ _ _) (u.toRingHom.comp (c[0])) L.ideal hn ?_
  intro p hp
  exact u.ideal_comp (Ideal.mem_map_of_mem _ ((O[0]).algebraMap.ideal_comp
    (Ideal.mem_map_of_mem _ hp)))


end Masullo.ADII.Scholze.RelativeTotal.Precision
