module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Pair

/-! The equalizer in degree zero, Complete I.3.5.5.1, p. 108.
Use a fresh smooth lift at each level. No compatibility between lifts
is assumed. -/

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

open scoped Pointwise
section

variable (D : DividedPowerRing.{0}) {M : Type} [CommRing M] (π : D ⟶ botDPRing M)
local notation "J[" n "]" => System.level (pdSystem (DividedPowerRing.dividedPowers D)) n

private theorem nil_at_level (n : ℕ) (h : J[n] = ⊥) :
    Ideal.IsLocallyNilpotent D.ideal := by
  intro x hx
  refine ⟨n, Ideal.mem_bot.mp ?_⟩
  rw [← h, ← D.dividedPowers.factorial_mul_dpow_eq_pow hx]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨_, D.dividedPowers.dpow_mem_pdFiltration hx, rfl⟩

private theorem aug_ideal (x : D) (hx : x ∈ D.ideal) : π.toRingHom x = 0 :=
  Ideal.mem_bot.mp (π.ideal_comp (Ideal.mem_map_of_mem _ hx))

/-- Augmentation on the factorial completion, evaluated at level one. -/
def completedAug : complete D →+* M :=
  (Ideal.Quotient.lift D.ideal π.toRingHom (aug_ideal D π)).comp (pdResidue D)

theorem completedAug_val (x : complete D) (n : ℕ) (y : D)
    (hy : x.val (n+1) = Ideal.Quotient.mk _ y) :
    completedAug D π x = π y := by
  have h₁ : x.val 1 = Ideal.Quotient.mk _ y := by
    rw [← (pdSystem D.dividedPowers).compat x (Nat.succ_pos n), hy, Ideal.Quotient.factor_mk]
  have h : pdResidue D x = pdResidue D (toPDCompletion D y) := by
    erw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_pdResidue, mem_pdCompletion_ideal_iff]
    exact sub_eq_zero.mpr h₁
  change Ideal.Quotient.lift D.ideal π.toRingHom (aug_ideal D π) (pdResidue D x) = _
  erw [h, pdResidue_toPDCompletion, Ideal.Quotient.lift_mk]

end

private theorem vertex_level_zero (π : D[0] ⟶ botDPRing E.obj)
    (hπ : ∀ p, π (c[0] p) = ε[0] p) (n : ℕ) (x : D[0]) (hx : π x = 0)
    (hd : δ[0] x - δ[1] x ∈ (pdSystem (D[1]).dividedPowers).level n) :
    x ∈ (pdSystem (D[0]).dividedPowers).level n := by
  obtain ⟨γ, hq, _, hγ⟩ := pdProjection_dividedPowers (D[0]) n
  let L := DividedPowerRing.of _ _ γ
  let q : D[0] ⟶ L := DPMorphism.mk' hq
  obtain ⟨f, hc, hf⟩ := lift_vertex F V q (nil_at_level L n hγ)
  have hdp : (botDPRing E.obj).dividedPowers.IsDPMorphism L.dividedPowers f :=
    IsDPMorphism.on_span _ _ («S» := ∅) Ideal.span_empty.symm
      (fun _ h => (Set.notMem_empty _ h).elim) (fun _ h => (Set.notMem_empty _ h).elim)
  let l : botDPRing E.obj ⟶ L := DPMorphism.mk' hdp
  have e (p : T[0]) : (π ≫ l) (c[0] p) = f (ε[0] p) := congrArg l (hπ p)
  obtain ⟨w, hw, hw'⟩ := join_vertices F V (π ≫ l) q
    (fun a => (e _).trans (hc a)) (fun p => by rw [e]; exact hf p)
  have hz : w.toRingHom (δ[0] x - δ[1] x) = 0 := by
    have h : w.toRingHom (δ[0] x - δ[1] x) ∈ (pdSystem L.dividedPowers).level n :=
      pd_le w.isDPMorphism n hd
    exact Ideal.mem_bot.mp (hγ.le h)
  rw [map_sub, sub_eq_zero] at hz
  change (δ[0] ≫ w) x = (δ[1] ≫ w) x at hz
  rw [hw, hw'] at hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact hz.symm.trans ((congrArg l hx).trans (map_zero l.toRingHom))

/-- The equalizer of the two cofaces embeds into E by augmentation.
This holds integrally for each individual finite presentation. -/
theorem vertex_detect (π : D[0] ⟶ botDPRing E.obj)
    (hπ : ∀ p, π (c[0] p) = ε[0] p) (x : complete (D[0]))
    (hx : completedAug (D[0]) π x = 0)
    (hd : completeMap (δ[0]) x = completeMap (δ[1]) x) : x = 0 := by
  have h (n : ℕ) : x.val (n+1) = 0 := by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
    have ha : π y = 0 := (completedAug_val _ π x n y hy.symm).symm.trans hx
    have he := completeMap_val (δ[0]) x (n+1) y hy.symm
    rw [hd] at he
    have hm := Ideal.Quotient.eq.mp (he.symm.trans (completeMap_val (δ[1]) x (n+1) y hy.symm))
    exact hy.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (vertex_level_zero F V π hπ _ y ha hm))
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    exact ((pdSystem (D[0]).dividedPowers).compat x (Nat.zero_le 1)).symm.trans ((congrArg ((pdSystem (D[0]).dividedPowers).step 0)
      (h 0)).trans (map_zero _))
  | succ n => exact h n

end Masullo.ADII.Scholze.RelativeTotal.Precision
