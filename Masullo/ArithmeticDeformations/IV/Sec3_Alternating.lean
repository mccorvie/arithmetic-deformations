module

public import Masullo.GeneralBases.Completion
public import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeTaylorFormula

/-! Completed coordinate derivatives of polynomial divided power envelopes. -/
noncomputable section
namespace Masullo.ADIV
open Crystalline DividedPowers
open scoped Classical Pointwise
universe u
variable {A : DividedPowerRing.{u}} {ι : Type u} [Fintype ι] {J : Ideal (MvPolynomial ι A)}
  {hJ : A.ideal.map (algebraMap A (MvPolynomial ι A)) ≤ J}
  (E : DividedPowerEnvelope A (algebraMap A (MvPolynomial ι A)) J hJ)
namespace PDCoordinate
attribute [local instance] dpMorphismRingHomClass

private theorem tangent_pow (B : DividedPowerRing.{u}) (k : ℕ) (y : firstOrderExtension B B)
    (hy : y ∈ firstOrderExtensionIdeal B B) :
    (firstOrderDividedPowers B B).dpow (k+1) y =
      (B.dividedPowers.dpow (k+1) y.fst, B.dividedPowers.dpow k y.fst • y.snd) := by
  exact squareZeroDpow_succ B.dividedPowers (firstOrderEquiv B B) (firstOrderExtensionIdeal B B)
    k hy

private theorem tangent_projection (B : DividedPowerRing.{u}) :
    (firstOrderDividedPowers B B).IsDPMorphism B.dividedPowers
      (TrivSqZeroExt.fstHom B B B).toRingHom := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr le_rfl, fun n hn y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (congrArg TrivSqZeroExt.fst (tangent_pow B k y hy)).symm

private theorem directional (v : ι → E.object) :
    ∃ D : DividedPowerDerivation A E.object E.structureMap.toRingHom E.object,
      ∀ i, D (envelopeCoord E i) = v i := by
  let B := E.object
  let C : DividedPowerRing := .of (firstOrderExtension B B) _ (firstOrderDividedPowers B B)
  let j : DPMorphism B.dividedPowers C.dividedPowers := .mk' (firstOrderP₀_isDPMorphism B B)
  let p : DPMorphism C.dividedPowers B.dividedPowers := .mk' (tangent_projection B)
  let w : ι → C := fun i => (envelopeCoord E i, v i)
  have hw (i : ι) : w i - j (envelopeCoord E i) ∈ C.ideal := by
    change envelopeCoord E i - envelopeCoord E i ∈ B.ideal
    rw [sub_self]
    exact Ideal.zero_mem _
  obtain ⟨q, ha, hq⟩ := exists_envelope_dpMorphism E C (j.comp E.structureMap) w
    (envelope_eval₂Hom_map_le_of_sub_mem E C j w hw)
  have he : p.comp q = DPMorphism.id B.dividedPowers := by
    apply envelope_dpMorphism_ext E
    · exact congrArg (p.comp ·) ha
    · intro i
      change p (q (envelopeCoord E i)) = _
      rw [hq]
      rfl
  let g : B →+* firstOrderExtension B B := q.toRingHom
  have hf (x : B) : (g x).fst = x := DFunLike.congr_fun he x
  let D : DividedPowerDerivation A E.object E.structureMap.toRingHom E.object :=
    { toFun := fun x ↦ (g x).snd
      map_add' := fun x y ↦ congrArg TrivSqZeroExt.snd (map_add g x y)
      map_smul' := fun n x ↦ by
        change (g (n • x)).snd = n • (g x).snd
        rw [map_zsmul]; rfl
      map_one_eq_zero' := congrArg TrivSqZeroExt.snd (map_one g)
      leibniz' := fun x y ↦ by
        change (g (x * y)).snd = _
        rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, hf, hf]
        rfl
      map_ringHom' := fun a ↦ congrArg TrivSqZeroExt.snd
        (show g (E.structureMap a) = firstOrderP₀ B B (E.structureMap a) from DFunLike.congr_fun ha a)
      map_dpow' := fun n hn x hx ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        have hmem : g x ∈ firstOrderExtensionIdeal B B := by
          change (g x).fst ∈ B.ideal
          rw [hf]
          exact hx
        have heq : (firstOrderDividedPowers B B).dpow (k+1) (g x) =
            g (B.dividedPowers.dpow (k+1) x) := q.isDPMorphism.dpow_comp _ hx
        rw [tangent_pow B k _ hmem, hf] at heq
        exact (congrArg TrivSqZeroExt.snd heq).symm }
  exact ⟨D, fun i => congrArg TrivSqZeroExt.snd
    (show g (envelopeCoord E i) = (envelopeCoord E i, v i) from hq i)⟩

private theorem partial_spec (i : ι) :
    ∃ D : DividedPowerDerivation A E.object E.structureMap.toRingHom E.object,
      ∀ x, D x = envelopeDelta E i x := by
  obtain ⟨D, h⟩ := directional E (fun j => if j = i then 1 else 0)
  refine ⟨D, fun x => ?_⟩
  have e := envelopeTaylor_derivation E E.object (.id _) E.object D x
  change D x = ∑ j, envelopeDelta E j x • D (envelopeCoord E j) at e
  simpa only [h, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using e

private theorem weight_word {B : DividedPowerRing.{u}} {f : A →+* B}
    (D : DividedPowerDerivation A B f B) (l : List (ℕ × B)) (hl : ∀ p ∈ l, p.2 ∈ B.ideal) :
    D (l.map fun p => B.dividedPowers.dpow p.1 p.2).prod ∈
      B.dividedPowers.pdFiltration ((l.map Prod.fst).sum - 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨k, x⟩
    have hx : x ∈ B.ideal := hl _ List.mem_cons_self
    have ht : ∀ p ∈ l, p.2 ∈ B.ideal := fun p hp => hl _ (List.mem_cons_of_mem _ hp)
    have he := B.dividedPowers.list_prod_dpow_mem_pdFiltration l ht le_rfl
    have hd := ih ht
    simp only [List.map_cons, List.sum_cons, List.prod_cons, D.leibniz, smul_eq_mul]
    apply Ideal.add_mem
    · exact B.dividedPowers.pdFiltration_antitone (show k + (l.map Prod.fst).sum - 1 ≤
        k + ((l.map Prod.fst).sum - 1) by omega)
        (B.dividedPowers.pdFiltration_mul_le _ _
          (Ideal.mul_mem_mul (B.dividedPowers.dpow_mem_pdFiltration hx) hd))
    · by_cases hk : k = 0
      · rw [hk, B.dividedPowers.dpow_zero hx, D.toDerivation.map_one_eq_zero, mul_zero]
        exact Ideal.zero_mem _
      rw [D.map_dpow k (Nat.pos_of_ne_zero hk) _ hx, smul_eq_mul, ← mul_assoc]
      apply Ideal.mul_mem_right
      exact B.dividedPowers.pdFiltration_antitone (show k + (l.map Prod.fst).sum - 1 ≤
        (l.map Prod.fst).sum + (k - 1) by omega)
        (B.dividedPowers.pdFiltration_mul_le _ _
          (Ideal.mul_mem_mul he (B.dividedPowers.dpow_mem_pdFiltration hx)))

private theorem weight {B : DividedPowerRing.{u}} {f : A →+* B}
    (D : DividedPowerDerivation A B f B) (n : ℕ) {z : B}
    (hz : z ∈ B.dividedPowers.pdFiltration (n+1)) :
    D z ∈ B.dividedPowers.pdFiltration n := by
  obtain ⟨k, c, l, hl, hn, rfl⟩ := B.dividedPowers.mem_pdFiltration_iff.mp hz
  rw [map_sum]
  apply Ideal.sum_mem
  intro i _
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact B.dividedPowers.pdFiltration_antitone (Nat.le_sub_one_of_lt (hn i))
      (weight_word D _ (hl i))
  exact B.dividedPowers.list_prod_dpow_mem_pdFiltration _ (hl i) ((Nat.le_succ n).trans (hn i))

/-- The discrete coordinate operator obeys the divided power Leibniz rule
and lowers divided power weight by at most one. -/
public theorem delta_spec (i : ι) :
    ∃ D : DividedPowerDerivation A E.object E.structureMap.toRingHom E.object,
      (∀ x, D x = envelopeDelta E i x) ∧
      ∀ n x, x ∈ E.object.dividedPowers.pdFiltration (n+1) →
        D x ∈ E.object.dividedPowers.pdFiltration n := by
  obtain ⟨D, h⟩ := partial_spec E i
  exact ⟨D, h, fun n _ => weight D n⟩

local notation "F" => pdSystem E.object.dividedPowers
private theorem delta_level (i : ι) (n : ℕ) {x : E.object} (hx : x ∈ (F).level (n+1)) :
    envelopeDelta E i x ∈ (F).level n := by
  obtain ⟨D, hD⟩ := partial_spec E i
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [← hD, Nat.cast_smul_eq_nsmul, map_nsmul]
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (Nat.le_succ n)
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨(k : E.object) • D y, Submodule.smul_mem _ _ (weight D n hy), by
      rw [hk, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, mul_smul]⟩

private theorem extend_delta (i : ι) (x : (F).limit) :
    ∃ y : (F).limit, ∀ (n : ℕ) (z : E.object), x.val (n+1) = Ideal.Quotient.mk _ z →
      y.val n = Ideal.Quotient.mk _ (envelopeDelta E i z) := by
  choose a ha using fun n => Ideal.Quotient.mk_surjective (x.val (n+1))
  have hc (n : ℕ) (z : E.object) (h : x.val (n+1) = Ideal.Quotient.mk _ z) :
      Ideal.Quotient.mk ((F).level n) (envelopeDelta E i (a n)) =
        Ideal.Quotient.mk _ (envelopeDelta E i z) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    exact delta_level E i n (Ideal.Quotient.eq.mp ((ha n).trans h))
  refine ⟨⟨fun n => Ideal.Quotient.mk _ (envelopeDelta E i (a n)), ?_⟩, hc⟩
  unfold System.limit
  rw [TauCeti.mem_ringTowerLimit]
  intro n
  exact (hc n (a (n+1)) (by rw [← (F).compat x (Nat.le_succ (n+1)), ← ha (n+1),
    Ideal.Quotient.factor_mk])).symm

/-- The partial derivative in a polynomial coordinate, extended to the factorial
completion. At precision n only the input at precision n+1 is needed. -/
public def deriv (i : ι) : (F).limit →+ (F).limit where
  toFun x := (extend_delta E i x).choose
  map_zero' := by
    apply Subtype.ext
    funext n
    refine ((extend_delta E i 0).choose_spec n 0 (map_zero _).symm).trans ?_
    rw [map_zero, map_zero]
    rfl
  map_add' x y := by
    apply Subtype.ext
    funext n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val (n+1))
    have h : (x+y).val (n+1) = Ideal.Quotient.mk _ (a+b) := by rw [map_add, ha, hb]; rfl
    refine ((extend_delta E i _).choose_spec n _ h).trans ?_
    rw [map_add, map_add, ← (extend_delta E i x).choose_spec n _ ha.symm,
      ← (extend_delta E i y).choose_spec n _ hb.symm]
    rfl

/-- Evaluate the completed partial derivative on a residue representative. -/
public theorem deriv_val (i : ι) (x : (F).limit) (n : ℕ) (a : E.object)
    (ha : x.val (n+1) = Ideal.Quotient.mk _ a) :
    (deriv E i x).val n = Ideal.Quotient.mk _ (envelopeDelta E i a) :=
  (extend_delta E i x).choose_spec n a ha

/-- Partial derivatives still commute after factorial completion. -/
public theorem deriv_comm (i j : ι) (x : (F).limit) :
    deriv E i (deriv E j x) = deriv E j (deriv E i x) := by
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+2))
  rw [deriv_val E i _ n _ (deriv_val E j x (n+1) a ha.symm),
    deriv_val E j _ n _ (deriv_val E i x (n+1) a ha.symm)]
  exact congrArg (Ideal.Quotient.mk _) (congrFun (envelopeDelta_comm E i j) a)

/-- The extended derivative is linear over the coefficient ring. -/
public theorem deriv_scalar (i : ι) (r : A) (x : (F).limit) :
    deriv E i ((F).of (E.structureMap r) * x) = (F).of (E.structureMap r) * deriv E i x := by
  obtain ⟨D, hD⟩ := partial_spec E i
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  have h : ((F).of (E.structureMap r) * x).val (n+1) = Ideal.Quotient.mk _ (E.structureMap r * a) :=
    by rw [map_mul, ha]; rfl
  erw [deriv_val E i _ n _ h, ← hD, D.leibniz, D.map_ringHom, smul_zero, add_zero, smul_eq_mul,
    hD, map_mul, ← deriv_val E i x n _ ha.symm]
  rfl

variable {κ : Type u} [Fintype κ] {K : Ideal (MvPolynomial κ A)}
  {hK : A.ideal.map (algebraMap A (MvPolynomial κ A)) ≤ K}
  (Q : DividedPowerEnvelope A (algebraMap A (MvPolynomial κ A)) K hK)
  (g : DPMorphism E.object.dividedPowers Q.object.dividedPowers)
  (v : ι → κ)

private theorem rename_delta (ha : g.comp E.structureMap = Q.structureMap)
    (hv : ∀ i, g (envelopeCoord E i) = envelopeCoord Q (v i)) (j : κ) (x : E.object) :
    envelopeDelta Q j (g x) = ∑ i, if v i = j then g (envelopeDelta E i x) else 0 := by
  obtain ⟨D, hD⟩ := partial_spec Q j
  let D' : DividedPowerDerivation A Q.object (g.comp E.structureMap).toRingHom Q.object :=
    ha.symm ▸ D
  have e := envelopeTaylor_derivation E Q.object g Q.object D' x
  have hd (z : Q.object) : D' z = envelopeDelta Q j z := by
    dsimp only [D']
    generalize (g.comp E.structureMap) = a at ha ⊢
    subst a
    exact hD z
  simp only [hd, hv, envelopeDelta_coord, smul_eq_mul, mul_ite, mul_one, mul_zero] at e
  simpa only [eq_comm] using e

/-- Chain rule for renaming variables. All coordinates identified by a
substitution contribute to the same target derivative. -/
public theorem deriv_rename (ha : g.comp E.structureMap = Q.structureMap)
    (hv : ∀ i, g (envelopeCoord E i) = envelopeCoord Q (v i)) (j : κ) (x : (F).limit) :
    deriv Q j (pdMap g.isDPMorphism x) =
      ∑ i, if v i = j then pdMap g.isDPMorphism (deriv E i x) else 0 := by
  let H := pdSystem Q.object.dividedPowers
  apply Subtype.ext
  funext n
  let t := (Pi.evalRingHom (fun k => Q.object ⧸ H.level k) n).comp H.limit.subtype
  have h (k : ℕ) (a : E.object) (y : (F).limit) (hy : y.val k = Ideal.Quotient.mk _ a) :
      (pdMap g.isDPMorphism y).val k = Ideal.Quotient.mk _ (g a) := by
    change Ideal.quotientMap (H.level k) g.toRingHom (pd_le g.isDPMorphism k) (y.val k) = _
    rw [hy, Ideal.quotientMap_mk]
    rfl
  obtain ⟨a, ha'⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  rw [deriv_val Q j _ n _ (h _ _ _ ha'.symm), rename_delta E Q g v ha hv, map_sum]
  change _ = t (∑ i, if v i = j then pdMap g.isDPMorphism (deriv E i x) else 0)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact (h _ _ _ (deriv_val E i x n _ ha'.symm)).symm
  · rw [map_zero, map_zero]

end PDCoordinate

namespace PDCoordinate
section
variable {R : DividedPowerRing.{u}} {σ τ : Type u} [Fintype σ] [Fintype τ] {n m : ℕ}
variable {J : Ideal (MvPolynomial (Fin (n+1) × σ) R)} {hJ : R.ideal.map (algebraMap R (MvPolynomial (Fin (n+1) × σ) R)) ≤ J}
  {J' : Ideal (MvPolynomial (Fin (m+1) × τ) R)} {hJ' : R.ideal.map (algebraMap R (MvPolynomial (Fin (m+1) × τ) R)) ≤ J'}
  (P : DividedPowerEnvelope R (algebraMap R (MvPolynomial (Fin (n+1) × σ) R)) J hJ)
  (Q : DividedPowerEnvelope R (algebraMap R (MvPolynomial (Fin (m+1) × τ) R)) J' hJ')
  (φ : DPMorphism P.object.dividedPowers Q.object.dividedPowers)
  (a : Fin (n+1) → Fin (m+1)) (b : σ → τ)

/-- A substitution of slots preserving the first slot and its complement
acts on derivatives in the first slot by summing over fibres of the variable map. -/
public theorem deriv_first (ha : φ.comp P.structureMap = Q.structureMap)
    (hv : ∀ i, φ (envelopeCoord P i) = envelopeCoord Q (a i.1, b i.2))
    (h₀ : ∀ i, a i = 0 ↔ i = 0) (j : τ) (x : (pdSystem P.object.dividedPowers).limit) :
    deriv Q (0, j) (pdMap φ.isDPMorphism x) =
      ∑ i, if b i = j then pdMap φ.isDPMorphism (deriv P (0, i) x) else 0 := by
  rw [deriv_rename P Q φ (fun i => (a i.1, b i.2)) ha hv, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  simp only [Prod.mk.injEq, h₀, true_and, Fin.succ_ne_zero, false_and, ite_false,
    Finset.sum_const_zero, add_zero]

/-- A substitution omitting slot zero has image constant in those variables. -/
public theorem deriv_skip (ha : φ.comp P.structureMap = Q.structureMap)
    (hv : ∀ i, φ (envelopeCoord P i) = envelopeCoord Q (a i.1, b i.2))
    (h₀ : ∀ i, a i ≠ 0) (j : τ) (x : (pdSystem P.object.dividedPowers).limit) :
    deriv Q (0, j) (pdMap φ.isDPMorphism x) = 0 := by
  rw [deriv_rename P Q φ (fun i => (a i.1, b i.2)) ha hv]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun h => h₀ _ (congrArg Prod.fst h))
end
end PDCoordinate
end Masullo.ADIV
