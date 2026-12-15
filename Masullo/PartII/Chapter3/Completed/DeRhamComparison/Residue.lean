module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Alternating
public import Masullo.Foundations.Completion.Colon
public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient
public import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Finiteness.Ideal

/-! Residue and smooth section of a factorially completed polynomial envelope. -/
noncomputable section
namespace Masullo.ADIV.PDCoordinate
open Crystalline DividedPowers
open scoped Classical Pointwise
attribute [local instance] dpMorphismRingHomClass
universe u

section
variable {R P B T : Type u} [CommRing R] [CommRing P] [CommRing B] [CommRing T]
    [Algebra R P] [Algebra R B] [Algebra.FormallySmooth R B]
    (π : P →ₐ[R] B) (g : P →+* T) (F : System T)

private theorem factor_eval {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hmn : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  apply Ideal.Quotient.eq.mpr
  have ha : a.val m - a.val n ∈ (I ^ m • ⊤ : Ideal R) := SModEq.sub_mem.mp (a.property hmn)
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top, neg_sub] using
    (I ^ m • (⊤ : Ideal R)).neg_mem ha

private theorem lift_level (hπ : Function.Surjective π) (hg : ∀ n, ∃ k : ℕ,
    RingHom.ker π ^ k ≤ (F.level n).comap g) (h : RingHom.ker π ≤ (F.level 1).comap g) :
    ∃ s : B →+* F.limit, (∀ r, s (algebraMap R B r) = F.of (g (algebraMap R P r))) ∧
      ∀ z : P, (s (π z)).val 1 = Ideal.Quotient.mk _ (g z) := by
  let I := RingHom.ker π
  let e := (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  obtain ⟨σ, hσ⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq e
  let a (m : ℕ) := ((AdicCompletion.evalₐ I m).restrictScalars R).comp σ
  choose k hk using hg
  let t (n m : ℕ) (h : I ^ m ≤ (F.level n).comap g) : B →+* T ⧸ F.level n :=
    (Ideal.quotientMap _ g h).comp (a m).toRingHom
  have ht (n m l : ℕ) (hm : I ^ m ≤ (F.level n).comap g)
      (hl : I ^ l ≤ (F.level n).comap g) (h : m ≤ l) (b : B) :
      t n l hl b = t n m hm b := by
    have he : Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (a l b) = a m b :=
      factor_eval I h (σ b)
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (a l b)
    change Ideal.quotientMap _ g hl (a l b) = Ideal.quotientMap _ g hm (a m b)
    rw [← he, ← hz, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  let v (n : ℕ) := t n (k n) (hk n)
  have hv (n m : ℕ) (hm : I ^ m ≤ (F.level n).comap g) (b : B) : v n b = t n m hm b := by
    rcases le_total (k n) m with h|h
    · exact (ht _ _ _ _ _ h _).symm
    · exact ht _ _ _ _ _ h _
  have hlim (b : B) : (fun n => v n b) ∈ F.limit := by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    have hm : I ^ k (n+1) ≤ (F.level n).comap g :=
      (hk _).trans (Ideal.comap_mono (F.anti (Nat.le_succ n)))
    rw [hv n _ hm b]
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (a (k (n+1)) b)
    change Ideal.Quotient.factor (F.anti (Nat.le_succ n)) (Ideal.quotientMap _ g (hk _) (a (k (n+1)) b)) =
      Ideal.quotientMap _ g hm (a (k (n+1)) b)
    rw [← hz, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk]
  let s : B →+* F.limit :=
    { toFun := fun b => ⟨fun n => v n b, hlim b⟩
      map_zero' := Subtype.ext (funext fun n => map_zero (v n))
      map_one' := Subtype.ext (funext fun n => map_one (v n))
      map_add' := fun x y => Subtype.ext (funext fun n => map_add (v n) x y)
      map_mul' := fun x y => Subtype.ext (funext fun n => map_mul (v n) x y) }
  refine ⟨s, ?_, ?_⟩
  · intro r
    apply Subtype.ext
    funext n
    change Ideal.quotientMap _ g (hk n) (a (k n) (algebraMap R B r)) = Ideal.Quotient.mk _ (g (algebraMap R P r))
    rw [AlgHom.commutes]
    exact Ideal.quotientMap_mk
  · intro z
    have h' : I ^ 1 ≤ (F.level 1).comap g := by rwa [pow_one]
    refine (hv 1 1 h' (π z)).trans ?_
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (a 1 (π z))
    have he : Ideal.Quotient.mk I w = Ideal.Quotient.mk I z := by
      have he' : AdicCompletion.evalOneₐ I (σ (π z)) = e (π z) := DFunLike.congr_fun hσ _
      rw [← AdicCompletion.factorₐ_evalₐ_one] at he'
      change Ideal.Quotient.factor (show I ^ 1 ≤ I by simp) (a 1 (π z)) = _ at he'
      rw [← hw, Ideal.Quotient.factor_mk] at he'
      exact he'.trans ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm_apply_apply
        (Ideal.Quotient.mk I z))
    change Ideal.quotientMap _ g h' (a 1 _) = _
    rw [← hw, Ideal.quotientMap_mk, Ideal.Quotient.eq, ← map_sub]
    exact h (Ideal.Quotient.eq.mp he)

end

section
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {ι : Type u} [Fintype ι] (π : MvPolynomial ι R →ₐ[R] B)
    {hJ : (botDPRing R).ideal.map (algebraMap R (MvPolynomial ι R)) ≤ RingHom.ker π}
    (E : DividedPowerEnvelope (botDPRing R) (algebraMap R (MvPolynomial ι R)) (RingHom.ker π) hJ)
local notation "F" => pdSystem E.object.dividedPowers

private theorem first_level : (F).level 1 = E.object.ideal := by
  change (Nat.factorial 1 : E.object) • E.object.dividedPowers.pdFiltration 1 = _
  rw [E.object.dividedPowers.pdFiltration_one, Nat.factorial_one, Nat.cast_one, one_smul]

/-- Smoothness gives a section of residue via the adic completion of the
polynomial algebra. Finite generation applies to the polynomial kernel. -/
public theorem smooth_section [Algebra.Smooth R B] (hπ : Function.Surjective π) :
    ∃ s : B →+* (F).limit,
      (∀ r, s (algebraMap R B r) = (F).of (E.structureMap r)) ∧
        ∀ z, (s (π z)).val 1 = Ideal.Quotient.mk _ (E.algebraMap.toRingHom z) := by
  let g := E.algebraMap.toRingHom
  have h : RingHom.ker π ≤ E.object.ideal.comap g :=
    Ideal.map_le_iff_le_comap.mp E.algebraMap.ideal_comp
  have hg (n : ℕ) : ∃ k : ℕ, RingHom.ker π ^ k ≤ ((F).level n).comap g := by
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_
      (Algebra.FinitePresentation.ker_fG_of_surjective π hπ)
    intro x hx
    have hx' : g x ∈ E.object.ideal := h hx
    refine ⟨n, ?_⟩
    rw [Ideal.mem_comap, map_pow, ← E.object.dividedPowers.factorial_mul_dpow_eq_pow hx']
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, E.object.dividedPowers.dpow_mem_pdFiltration hx', rfl⟩
  obtain ⟨s,hs,he⟩ := lift_level π g (F) hπ hg (by rw [first_level]; exact h)
  refine ⟨s, fun r => (hs r).trans (congrArg (F).of (RingHom.congr_fun E.algebraMap_comp r)),
    he⟩

private theorem residue_discrete (hπ : Function.Surjective π) :
    ∃ q : E.object →+* B, RingHom.ker q = E.object.ideal ∧
      (∀ z, q (E.algebraMap.toRingHom z) = π z) ∧ ∀ r, q (E.structureMap r) = algebraMap R B r := by
  obtain ⟨-,p,hp,hs,-,hk,-⟩ := dividedPowerEnvelope_factorization _ _ _ _ E
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  refine ⟨e.toAlgHom.toRingHom.comp p, ?_, fun z => congrArg e (RingHom.congr_fun hp z),
    fun r => (congrArg e (RingHom.congr_fun hs r)).trans (π.commutes r)⟩
  rw [← hk]
  ext x
  exact (show e (p x) = 0 ↔ p x = 0 from map_eq_zero_iff _ e.injective)

/-- Residue evaluated at any polynomial representative, together with the
chain rule against a derivation out of the residue algebra. -/
public theorem residue (hπ : Function.Surjective π) (L : Type u) [AddCommGroup L] [Module B L]
    (d : B →+ L) (hd : ∀ x y, d (x * y) = x • d y + y • d x)
    (hr : ∀ r, d (algebraMap R B r) = 0) :
    ∃ ε : (F).limit →+* B,
      (∀ r, ε ((F).of (E.structureMap r)) = algebraMap R B r) ∧
      (∀ x z, x.val 1 = Ideal.Quotient.mk ((F).level 1) (E.algebraMap.toRingHom z) → ε x = π z) ∧
      RingHom.ker ε = completedPDIdeal E.object.dividedPowers ∧
      ∀ x, d (ε x) = ∑ i, ε (deriv (A := botDPRing R) (ι := ι) E i x) • d (π (MvPolynomial.X i)) := by
  obtain ⟨q,hk,hq,ha⟩ := residue_discrete π E hπ
  let ε := (Ideal.Quotient.lift ((F).level 1) q (by rw [first_level, ← hk]; exact fun _ => RingHom.mem_ker.mp)).comp
    ((Pi.evalRingHom _ 1).comp (F).limit.subtype)
  have he (x : (F).limit) (z : E.object) (hz : x.val 1 = Ideal.Quotient.mk _ z) : ε x = q z := by
    change Ideal.Quotient.lift _ q (by rw [first_level π E, ← hk]; exact fun _ => RingHom.mem_ker.mp) (x.val 1) = _
    rw [hz, Ideal.Quotient.lift_mk]
  refine ⟨ε, ha, fun x z hz => (he x _ hz).trans (hq z), ?_, ?_⟩
  · ext x
    rw [mem_completedPDIdeal_iff, RingHom.mem_ker]
    constructor
    · intro hx n
      obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
      refine ⟨y, ?_, by rw [← (F).compat x (Nat.le_succ n), ← hy, Ideal.Quotient.factor_mk]⟩
      rw [← hk, RingHom.mem_ker, ← hx]
      exact (he x y (by rw [← (F).compat x (Nat.succ_pos n), ← hy, Ideal.Quotient.factor_mk])).symm
    · intro h
      obtain ⟨y,hy,he'⟩ := h 1
      rw [he x _ he'.symm]
      exact RingHom.mem_ker.mp (hk.symm ▸ hy)
  · intro x
    have hp : E.object.dividedPowers.IsDPMorphism (dividedPowersBot B) q := by
      apply (DividedPowers.isDPMorphism_iff _ _ _).mpr
      have hk0 (z) (hz : z ∈ E.object.ideal) : q z = 0 := RingHom.mem_ker.mp (hk.symm ▸ hz)
      refine ⟨Ideal.map_le_iff_le_comap.mpr (fun z hz => Ideal.mem_bot.mpr (hk0 z hz)),
        fun k h z hz => ?_⟩
      rw [hk0 z hz, (dividedPowersBot B).dpow_eval_zero h]
      exact (hk0 _ (E.object.dividedPowers.dpow_mem h hz)).symm
    let : Module (botDPRing B) L := inferInstanceAs (Module B L)
    let D : DividedPowerDerivation R (botDPRing B) (q.comp E.structureMap.toRingHom) L :=
      { toFun := d
        map_add' := map_add d
        map_smul' := map_zsmul d
        map_one_eq_zero' := by change d 1 = 0; simpa only [map_one] using hr 1
        leibniz' := hd
        map_ringHom' := fun r => (congrArg d (ha r)).trans (hr r)
        map_dpow' := fun k h z hz => by
          obtain rfl : z = 0 := Ideal.mem_bot.mp hz
          change d _ = _ • d 0
          rw [(botDPRing B).dividedPowers.dpow_eval_zero h.ne', map_zero, smul_zero]; exact map_zero d }
    obtain ⟨a,ha'⟩ := Ideal.Quotient.mk_surjective (x.val 2)
    have ha0 : x.val 1 = Ideal.Quotient.mk _ a := by
      rw [← (F).compat x (show 1 ≤ 2 by decide), ← ha', Ideal.Quotient.factor_mk]
    rw [he x a ha0]
    refine (envelopeTaylor_derivation (A := botDPRing R) (ι := ι) E (botDPRing B) (.mk' hp) L D a).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [he _ _ (deriv_val (A := botDPRing R) (ι := ι) E i x 1 a ha'.symm), ← hq (MvPolynomial.X i)]
    rfl
end
end Masullo.ADIV.PDCoordinate
