module

public import Masullo.PartIV.Chapter2.FirstOrderDeformations

/-! Complete IV.2.2.3, p. 415. Dual-number comparison for the completed
global disc, with its formulas on coefficients and on the square-zero parameter. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField
open scoped DualNumber TensorProduct

private def joinDualSeries {A : Type*} [CommRing A] (z : DualNumber (PowerSeries A)) :
    PowerSeries (DualNumber A) :=
  PowerSeries.mk fun n => ((PowerSeries.coeff n z.fst, PowerSeries.coeff n z.snd) : DualNumber A)

private theorem coeff_joinDualSeries {A : Type*} [CommRing A]
    (z : DualNumber (PowerSeries A)) (n : ℕ) :
    PowerSeries.coeff n (joinDualSeries z) =
      ((PowerSeries.coeff n z.fst, PowerSeries.coeff n z.snd) : DualNumber A) :=
  PowerSeries.coeff_mk (R := DualNumber A) n _

private def dualNumberPowerSeries (A : Type*) [CommRing A] :
    DualNumber (PowerSeries A) ≃+* PowerSeries (DualNumber A) where
  toFun := joinDualSeries
  invFun s := (PowerSeries.mk fun n => (PowerSeries.coeff n s).fst,
    PowerSeries.mk fun n => (PowerSeries.coeff n s).snd)
  left_inv z := by
    apply TrivSqZeroExt.ext
    · change (PowerSeries.mk fun n => (PowerSeries.coeff n (joinDualSeries z)).fst) = z.fst
      exact PowerSeries.ext fun n => by rw [PowerSeries.coeff_mk, coeff_joinDualSeries]; rfl
    · change (PowerSeries.mk fun n => (PowerSeries.coeff n (joinDualSeries z)).snd) = z.snd
      exact PowerSeries.ext fun n => by rw [PowerSeries.coeff_mk, coeff_joinDualSeries]; rfl
  right_inv s := by
    apply PowerSeries.ext
    intro n
    let z : DualNumber (PowerSeries A) :=
      (PowerSeries.mk fun k => (PowerSeries.coeff k s).fst,
        PowerSeries.mk fun k => (PowerSeries.coeff k s).snd)
    change PowerSeries.coeff n (joinDualSeries z) = PowerSeries.coeff n s
    rw [coeff_joinDualSeries z n]
    apply TrivSqZeroExt.ext
    · change PowerSeries.coeff n (PowerSeries.mk fun k => (PowerSeries.coeff k s).fst) = _
      rw [PowerSeries.coeff_mk]
    · change PowerSeries.coeff n (PowerSeries.mk fun k => (PowerSeries.coeff k s).snd) = _
      rw [PowerSeries.coeff_mk]
  map_add' z w := by
    apply PowerSeries.ext
    intro n
    rw [map_add, coeff_joinDualSeries, coeff_joinDualSeries, coeff_joinDualSeries]
    apply TrivSqZeroExt.ext
    · exact map_add (PowerSeries.coeff n) _ _
    · exact map_add (PowerSeries.coeff n) _ _
  map_mul' z w := by
    apply PowerSeries.ext
    intro n
    rw [coeff_joinDualSeries, PowerSeries.coeff_mul]
    let fst : DualNumber A →+* A := TrivSqZeroExt.fstHom A A A
    let snd : DualNumber A →+ A :=
      { toFun := TrivSqZeroExt.snd, map_zero' := rfl, map_add' := fun _ _ => rfl }
    apply TrivSqZeroExt.ext
    · change PowerSeries.coeff n (z.fst * w.fst) = fst _
      rw [PowerSeries.coeff_mul, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, coeff_joinDualSeries, coeff_joinDualSeries]
      rfl
    · change PowerSeries.coeff n (z.fst * w.snd + z.snd * w.fst) = snd _
      rw [map_sum, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [coeff_joinDualSeries, coeff_joinDualSeries]
      rfl

private def mapDualNumber {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    DualNumber A ≃+* DualNumber B where
  toFun x := (e x.fst, e x.snd)
  invFun x := (e.symm x.fst, e.symm x.snd)
  left_inv x := TrivSqZeroExt.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  right_inv x := TrivSqZeroExt.ext (e.apply_symm_apply _) (e.apply_symm_apply _)
  map_add' x y := TrivSqZeroExt.ext (map_add e _ _) (map_add e _ _)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul e _ _
    · change e (x.fst * y.snd + x.snd * y.fst) = e x.fst * e y.snd + e x.snd * e y.fst
      simp only [map_add, map_mul]

private def powerSeriesMapEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    PowerSeries A ≃+* PowerSeries B :=
  RingEquiv.ofRingHom (PowerSeries.map e.toRingHom) (PowerSeries.map e.symm.toRingHom)
    (by
      rw [← PowerSeries.map_comp, RingEquiv.toRingHom_comp_symm_toRingHom]
      exact RingHom.ext fun s => congrFun PowerSeries.map_id s)
    (by
      rw [← PowerSeries.map_comp, RingEquiv.symm_toRingHom_comp_toRingHom]
      exact RingHom.ext fun s => congrFun PowerSeries.map_id s)

private def globalDiscSelf (R : Type*) [CommRing R] [Algebra (𝓞 ℚ) R] :
    GlobalDisc ℚ ℚ R ≃+* PowerSeries R :=
  (GlobalDisc.ringEquiv ℚ ℚ R).trans
    (powerSeriesMapEquiv (Algebra.TensorProduct.lid (𝓞 ℚ) R).toRingEquiv)

private theorem globalDiscSelf_coeff {R : Type*} [CommRing R] [Algebra (𝓞 ℚ) R]
    (s : GlobalDisc ℚ ℚ R) (n : ℕ) :
    PowerSeries.coeff n (globalDiscSelf R s) =
      Algebra.TensorProduct.lid (𝓞 ℚ) R (PowerSeries.coeff n s) :=
  by
    exact PowerSeries.coeff_map (Algebra.TensorProduct.lid (𝓞 ℚ) R).toRingHom n s

private theorem globalDiscSelf_symm_coeff {R : Type*} [CommRing R] [Algebra (𝓞 ℚ) R]
    (s : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n ((globalDiscSelf R).symm s) = (1 : 𝓞 ℚ) ⊗ₜ[𝓞 ℚ] PowerSeries.coeff n s :=
  by
    exact PowerSeries.coeff_map (Algebra.TensorProduct.lid (𝓞 ℚ) R).symm.toRingHom n s

private theorem coefficientBaseChange {R S : Type*} [CommRing R] [Algebra (𝓞 ℚ) R]
    [CommRing S] [Algebra (𝓞 ℚ) S] (f : R →ₐ[𝓞 ℚ] S) (s : GlobalDisc ℚ ℚ R) (n : ℕ) :
    PowerSeries.coeff n (GlobalDisc.baseChange ℚ ℚ f s) =
      Algebra.TensorProduct.map (AlgHom.id (𝓞 ℚ) (𝓞 ℚ)) f (PowerSeries.coeff n s) :=
  PowerSeries.coeff_map (Algebra.TensorProduct.map (AlgHom.id (𝓞 ℚ) (𝓞 ℚ)) f).toRingHom n s

private theorem coefficientParameter {R : Type*} [CommRing R] [Algebra (𝓞 ℚ) R] (r : R) (n : ℕ) :
    PowerSeries.coeff n (GlobalDisc.fromParam ℚ ℚ R r) =
      if n = 0 then (1 : 𝓞 ℚ) ⊗ₜ[𝓞 ℚ] r else 0 :=
  PowerSeries.coeff_C n _

theorem globalDiscDualNumberWitness :
    IsDualNumberEquiv (GlobalDisc.baseChange ℚ ℚ (dualNumberProj ℚ (𝓞 ℚ)))
      (GlobalDisc.baseChange ℚ ℚ (dualNumberIncl ℚ (𝓞 ℚ)))
      (GlobalDisc.fromParam ℚ ℚ (DualNumber (𝓞 ℚ)) (TrivSqZeroExt.inr (1 : 𝓞 ℚ))) := by
  let e := ((mapDualNumber (globalDiscSelf (𝓞 ℚ))).trans
    (dualNumberPowerSeries (𝓞 ℚ))).trans (globalDiscSelf (DualNumber (𝓞 ℚ))).symm
  refine ⟨⟨e, ?_, ?_, ?_⟩⟩
  · intro z
    apply (globalDiscSelf (𝓞 ℚ)).injective
    apply PowerSeries.ext
    intro n
    rw [globalDiscSelf_coeff, globalDiscSelf_coeff]
    let y : PowerSeries (DualNumber (𝓞 ℚ)) :=
      joinDualSeries (mapDualNumber (globalDiscSelf (𝓞 ℚ)) z)
    change Algebra.TensorProduct.lid (𝓞 ℚ) (𝓞 ℚ) (PowerSeries.coeff n
      (GlobalDisc.baseChange ℚ ℚ (dualNumberProj ℚ (𝓞 ℚ)) ((globalDiscSelf _).symm y))) = _
    refine (congrArg (Algebra.TensorProduct.lid (𝓞 ℚ) (𝓞 ℚ))
      (coefficientBaseChange (dualNumberProj ℚ (𝓞 ℚ)) ((globalDiscSelf _).symm y) n)).trans ?_
    refine (congrArg (fun t => Algebra.TensorProduct.lid (𝓞 ℚ) (𝓞 ℚ)
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 ℚ) (𝓞 ℚ)) (dualNumberProj ℚ (𝓞 ℚ)) t))
      (globalDiscSelf_symm_coeff y n)).trans ?_
    rw [Algebra.TensorProduct.map_tmul, map_one,
      Algebra.TensorProduct.lid_tmul, one_smul]
    dsimp only [y]
    rw [coeff_joinDualSeries]
    change PowerSeries.coeff n (globalDiscSelf (𝓞 ℚ) z.fst) = _
    rw [globalDiscSelf_coeff]
  · intro s
    apply PowerSeries.ext
    intro n
    simp only [e, RingEquiv.trans_apply, globalDiscSelf_symm_coeff, coefficientBaseChange]
    change (1 : 𝓞 ℚ) ⊗ₜ[𝓞 ℚ]
      (PowerSeries.coeff n (joinDualSeries (mapDualNumber (globalDiscSelf (𝓞 ℚ))
        (TrivSqZeroExt.inl s)))) = _
    rw [coeff_joinDualSeries]
    change (1 : 𝓞 ℚ) ⊗ₜ[𝓞 ℚ]
      (((PowerSeries.coeff n (globalDiscSelf (𝓞 ℚ) s)),
        (PowerSeries.coeff n (globalDiscSelf (𝓞 ℚ) 0))) : DualNumber (𝓞 ℚ)) = _
    rw [map_zero, map_zero, globalDiscSelf_coeff]
    let v : (𝓞 ℚ) ⊗[𝓞 ℚ] (𝓞 ℚ) := PowerSeries.coeff n s
    let q := Algebra.TensorProduct.lid (𝓞 ℚ) (𝓞 ℚ) v
    have hv : (1 : 𝓞 ℚ) ⊗ₜ[𝓞 ℚ] q = v :=
      (Algebra.TensorProduct.lid (𝓞 ℚ) (𝓞 ℚ)).symm_apply_apply v
    change (1 : 𝓞 ℚ) ⊗ₜ[𝓞 ℚ] (dualNumberIncl ℚ (𝓞 ℚ) q) =
      Algebra.TensorProduct.map (AlgHom.id (𝓞 ℚ) (𝓞 ℚ)) (dualNumberIncl ℚ (𝓞 ℚ)) v
    rw [← hv, Algebra.TensorProduct.map_tmul, map_one]
  · apply PowerSeries.ext
    intro n
    rw [coefficientParameter]
    let y : PowerSeries (DualNumber (𝓞 ℚ)) :=
      joinDualSeries (mapDualNumber (globalDiscSelf (𝓞 ℚ)) (TrivSqZeroExt.inr 1))
    change PowerSeries.coeff n ((globalDiscSelf _).symm y) = _
    rw [globalDiscSelf_symm_coeff]
    dsimp only [y]
    rw [coeff_joinDualSeries]
    change (1 : 𝓞 ℚ) ⊗ₜ[𝓞 ℚ]
      ((PowerSeries.coeff n (globalDiscSelf (𝓞 ℚ) 0),
        PowerSeries.coeff n (globalDiscSelf (𝓞 ℚ) 1)) : DualNumber (𝓞 ℚ)) = _
    rw [map_zero, map_zero, map_one, PowerSeries.coeff_one]
    split
    · rfl
    · exact TensorProduct.tmul_zero _ _

end Masullo.PartIV.Shtukas
