module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Change
import Mathlib.RingTheory.Unramified.Finite

/-! A completed diagonal with coincident vertices is the underlying algebra.
This always applies in degree zero. For a formally unramified algebra
the equalizer idempotent gives coincidence in every degree. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Presentation

open CategoryTheory Crystalline
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val completeMap_id)
open scoped PiTensorProduct

variable {K : Type} [CommRing K]
local notation "Z₀" => botDPRing K
variable (U : Presentation K) {n : ℕ}
local notation "T" => PiTensorProduct (botDPRing K) (fun _ : Fin (n+1) => Presentation.P U)
local notation "ε" => AffineCris.tensorAugmentation (Presentation.base U) (Presentation.π U) n
local notation "D" => CompatibleTarget.object (envelope U n)
local notation "ι(" t ")" => System.of (pdSystem (DividedPowerRing.dividedPowers t))

private theorem vertex_mod (i j : Fin (n+1)) (x : U.P) :
    U.vertex i x - U.vertex j x ∈ (D).ideal := by
  let v (l : Fin (n+1)) : U.P →ₐ[Z₀] T := PiTensorProduct.singleAlgHom (R := Z₀) (A := fun _ : Fin (n+1) => U.P) l
  have hv (l : Fin (n+1)) : ε (v l x) = U.π x :=
    AlgHom.congr_fun ((AffineCris.exists_tensorAugmentation U.base U.π n).exists.choose_spec l) x
  have h : v i x - v j x ∈ RingHom.ker (ε).toRingHom := by
    change ε (v i x - v j x) = 0
    rw [map_sub, hv, hv, sub_self]
  have he := (U.envelope n).carries (Ideal.mem_map_of_mem (U.envelope n).map h)
  rw [map_sub] at he
  exact he

private theorem kill_idempotent {B : DividedPowerRing.{0}} {x : B}
    (h : IsIdempotentElem x) (hx : x ∈ B.ideal) : ι(B) x = 0 := by
  have he (k : ℕ) : (ι(B) x).val (k+1) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, B.dividedPowers.dpow_mem_pdFiltration hx, by
        rw [smul_eq_mul, B.dividedPowers.factorial_mul_dpow_eq_pow hx, h.pow_succ_eq]⟩
  apply Subtype.ext
  funext k
  exact ((pdSystem B.dividedPowers).compat _ (Nat.le_succ k)).symm.trans
    ((congrArg (Ideal.Quotient.factor _) (he k)).trans (map_zero _))

open Algebra.FormallyUnramified in
/-- The complement of the equalizer idempotent belongs to the PD ideal.
It dies at every factorial precision. -/
theorem vertex_eq_of_unramified [Algebra.FormallyUnramified (botDPRing K) U.P]
    [Algebra.FiniteType (botDPRing K) U.P] (i j : Fin (n+1)) (x : U.P) :
    ι(D) (U.vertex i x) = ι(D) (U.vertex j x) := by
  let := ((U.envelope n).map.comp (algebraMap Z₀ T)).toAlgebra
  let v (l : Fin (n+1)) : U.P →ₐ[Z₀] D :=
    { U.vertex l with commutes' := U.vertex_base l }
  let e := equalizerIdempotent (v i) (v j)
  have hm : 1 - e ∈ (D).ideal := by
    rw [← Ideal.span_singleton_le_iff_mem, span_equalizerIdempotent_one_sub_eq, Ideal.span_le]
    rintro _ ⟨y,rfl⟩
    exact U.vertex_mod i j y
  have he : ι(D) e = 1 := by
    have h := kill_idempotent (isIdempotentElem_equalizerIdempotent (v i) (v j)).one_sub hm
    rw [map_sub, map_one, sub_eq_zero] at h
    exact h.symm
  have eq := congrArg ι(D) (apply_mul_equalizerIdempotent (v i) (v j) x)
  rw [map_mul, map_mul, he, mul_one, mul_one] at eq
  exact eq

private theorem complete_ext {f g : D ⟶ D}
    (he : ∀ (i : Fin (n+1)) x,
      ι(D) (f (U.vertex i x)) = ι(D) (g (U.vertex i x))) :
    completeMap f = completeMap g := by
  have h (k : ℕ) (x : D) :
      Ideal.Quotient.mk ((pdSystem (D).dividedPowers).level (k+1)) (f x) =
        Ideal.Quotient.mk _ (g x) := by
    let q := DividedPowers.DPMorphism.mk'
      (truncatedCompatibleEnvelope_isDPMorphism Z₀ (algebraMap Z₀ T) (RingHom.ker (ε).toRingHom)
        ⟨(k+1).factorial, Nat.factorial_pos _⟩ ⟨k+1, Nat.zero_lt_succ _⟩)
    have hq : f ≫ q = g ≫ q := U.vertex_ext _ _ (fun i y =>
      congrArg (fun z : complete D => z.val (k+1)) (he i y))
    exact ConcreteCategory.congr_hom hq x
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  have hz (k : ℕ) : (completeMap f z).val (k+1) = (completeMap g z).val (k+1) := by
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (z.val (k+1))
    exact (completeMap_val f z _ a ha.symm).trans
      ((h k a).trans (completeMap_val g z _ a ha.symm).symm)
  apply Subtype.ext
  funext k
  exact ((pdSystem (D).dividedPowers).compat _ (Nat.le_succ k)).symm.trans
    ((congrArg (Ideal.Quotient.factor _) (hz k)).trans
      ((pdSystem (D).dividedPowers).compat _ (Nat.le_succ k)))

private theorem augmentation (n : ℕ) :
    ∃ p : (U.envelope n).object ⟶ botDPRing U.base.R, ∀ i x, p (U.vertex i x) = U.π x := by
  let t := (AffineCris.tensorAugmentation U.base U.π n).toRingHom
  obtain ⟨p,hp,-⟩ := U.envelopeLift (botDPRing U.base.R) t (by
    change (RingHom.ker t).map t ≤ ⊥
    refine Ideal.map_le_iff_le_comap.mpr ?_
    exact le_rfl)
  exact ⟨p, fun i x => (RingHom.congr_fun hp (PiTensorProduct.singleAlgHom i x)).trans
    (AlgHom.congr_fun ((AffineCris.exists_tensorAugmentation U.base U.π n).exists.choose_spec i) x)⟩

section
variable (S : CrisBase (botDPRing K)) [Algebra.FiniteType (botDPRing K) S.R]
  [Algebra.Smooth (botDPRing K) S.R]
local notation "W" => diagonal S
local notation "B" => CompatibleTarget.object (envelope W n)

/-- Coincidence in the completion suffices. No equality of vertices in
the uncompleted envelope is assumed. -/
theorem collapse
    (h : ∀ (i : Fin (n+1)) x,
      ι(B) ((W).vertex i x) = ι(B) ((W).vertex (0 : Fin (n+1)) x)) :
    Function.Bijective (fun x : S.R => ι(B) ((W).vertex (0 : Fin (n+1)) x)) := by
  obtain ⟨p,hp⟩ := (W).augmentation n
  let v : botDPRing (W).base.R ⟶ B := DividedPowers.DPMorphism.mk'
    (show (botDPRing (W).base.R).dividedPowers.IsDPMorphism (B).dividedPowers
      ((W).vertex (0 : Fin (n+1))) from
      DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm
        (fun _ hx => (Set.notMem_empty _ hx).elim)
        (fun _ hx => (Set.notMem_empty _ hx).elim))
  have he : completeMap p ≫ completeMap v = 𝟙 _ := by
    rw [← completeMap_comp, ← completeMap_id]
    apply (W).complete_ext
    intro i x
    rw [ConcreteCategory.comp_apply, hp, ConcreteCategory.id_apply]
    exact (h i x).symm
  have hp' (x : S.R) : completeMap p (ι(B) ((W).vertex (0 : Fin (n+1)) x)) =
      ι(botDPRing S.R) x := by
    apply Subtype.ext
    funext k
    exact (completeMap_val p _ k ((W).vertex (0 : Fin (n+1)) x) rfl).trans
      (congrArg (Ideal.Quotient.mk _) (hp _ x))
  constructor
  · intro x y e
    exact (pd_zero (R := S.R)).injective ((hp' x).symm.trans
      ((congrArg (completeMap p) e).trans (hp' y)))
  · intro y
    obtain ⟨x,hx⟩ := (pd_zero (R := S.R)).surjective (completeMap p y)
    refine ⟨x, Eq.trans ?_ ((congrArg (completeMap v) hx).trans (ConcreteCategory.congr_hom he y))⟩
    apply Subtype.ext
    funext k
    exact (completeMap_val v _ k x rfl).symm

end
end Masullo.ADII.Scholze.SpecialComparison.Presentation
