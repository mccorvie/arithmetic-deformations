module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Base
public import Masullo.PartII.Chapter1.Adams.Fractions
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Reduction of the joint completion in the toric comparison.
We adapt the filtration argument of §II.3.6 to an arbitrary finitely generated
ideal with p-regular quotient, including the ideal of the Adams envelope. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison
universe u

section
variable {S : Type u} [CommRing S]

private theorem toric_sup_pow_le (P J : Ideal S) (n : ℕ) :
    (P ⊔ J) ^ (n + 1) ≤ P ^ (n + 1) ⊔ (P ⊔ J) ^ n * J := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (P ⊔ J) ^ (n + 1) * P ⊔ (P ⊔ J) ^ (n + 1) * J := by
        rw [← Ideal.mul_sup, pow_succ]
      _ ≤ (P ^ (n + 1) ⊔ (P ⊔ J) ^ n * J) * P ⊔ (P ⊔ J) ^ (n + 1) * J :=
        sup_le_sup_right (Ideal.mul_mono_left ih) _
      _ ≤ _ := by
        rw [Ideal.sup_mul, ← pow_succ, mul_right_comm]
        have he : (P ⊔ J) ^ n * P ≤ (P ⊔ J) ^ (n + 1) := by
          rw [pow_succ]; exact Ideal.mul_mono_right le_sup_left
        exact sup_le (sup_le le_sup_left ((Ideal.mul_mono_left he).trans le_sup_right))
          le_sup_right


private theorem toric_filtration_bound (p : ℕ) (J : Ideal S)
    (hr : IsLeftRegular (p : S ⧸ J)) (n : ℕ) :
    let K := Ideal.span {(p : S)} ⊔ J
    K ^ (n + 1) ⊓ J ≤ K ^ n * J := by
  intro K x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    (toric_sup_pow_le (Ideal.span {(p : S)}) J n hx.1)
  have haJ : a ∈ J := (J.add_mem_iff_left (Ideal.mul_le_right hb)).mp hx.2
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨z, rfl⟩ := ha
  have hz : z ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hr.pow (n+1)
    simpa only [map_mul, map_pow, map_natCast, mul_zero] using
      Ideal.Quotient.eq_zero_iff_mem.mpr haJ
  exact add_mem (Ideal.mul_mem_mul
    (Ideal.pow_le_pow_right n.le_succ (Ideal.pow_mem_pow
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (p : S)) : (p : S) ∈ K) _)) hz) hb

open AdicCompletion in
private theorem toric_exact (K J : Ideal S)
    (hb : ∀ n : ℕ, K ^ (n+1) ⊓ J ≤ K ^ n * J) :
    Function.Exact (AdicCompletion.map K J.subtype) (AdicCompletion.map K J.mkQ) := by
  refine LinearMap.exact_of_comp_eq_zero_of_ker_le_range ?_ ?_
  · rw [AdicCompletion.map_comp, (LinearMap.exact_subtype_mkQ J).linearMap_comp_eq_zero, AdicCompletion.map_zero]
  · intro x hx
    have hres (n : ℕ) : ∃ j : J, Submodule.Quotient.mk (p := K ^ n • (⊤ : Ideal S)) (j : S) = x.val n := by
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      have he := congrArg (fun z : AdicCompletion K (S ⧸ J) => z.val n) hx
      simp only [AdicCompletion.map_val_apply, ← ha, LinearMap.reduceModIdeal_apply,
        AdicCompletion.val_zero, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at he
      have hmap : Submodule.map J.mkQ (K ^ n • (⊤ : Ideal S)) = K ^ n • (⊤ : Submodule S (S ⧸ J)) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr J.mkQ_surjective]
      obtain ⟨b, hb, hba⟩ := hmap.ge he
      refine ⟨⟨a - b, (Submodule.Quotient.eq _).mp hba.symm⟩, ?_⟩
      rw [Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).mpr hb, sub_zero, ha]
    choose j hj using hres
    have hcompat {m n : ℕ} (hle : m ≤ n) :
        Submodule.Quotient.mk (p := K ^ m • (⊤ : Ideal S)) ((j n : J) : S) = x.val m := by
      have h := congrArg (AdicCompletion.transitionMap K S hle) (hj n)
      simpa only [← Submodule.mkQ_apply, Submodule.factor_mk, x.property] using h
    let a := AdicCauchySequence.mk K J (fun n => j (n+1)) (by
      intro n
      apply SModEq.sub_mem.mpr
      have he : (K ^ n • (⊤ : Submodule S J)).map J.subtype = K ^ n * J := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
        rfl
      have hm : (j (n+1) : S) - j (n+2) ∈ K ^ (n+1) := by
        have h := (hj (n+1)).trans (hcompat (Nat.le_succ (n+1))).symm
        simpa only [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top] using h
      obtain ⟨y, hy, h⟩ := he.ge (hb n ⟨hm, J.sub_mem (j _).property (j _).property⟩)
      exact (J.injective_subtype (show J.subtype y = J.subtype (j (n+1) - j (n+2))
        from h)) ▸ hy)
    refine ⟨AdicCompletion.mk K J a, AdicCompletion.ext fun n => ?_⟩
    simpa only [AdicCompletion.map_val_apply, AdicCompletion.mk_apply_coe, a,
      AdicCauchySequence.mk_coe, Submodule.mkQ_apply, LinearMap.reduceModIdeal_apply,
      Submodule.subtype_apply] using hcompat n.le_succ

private theorem toric_ideal_range (I J : Ideal S) (hJ : J.FG) :
    (AdicCompletion.map I J.subtype).range = J.map (algebraMap S (AdicCompletion I S)) := by
  let : Module.Finite S J := Module.Finite.iff_fg.mpr hJ
  let D := J.map (algebraMap S (AdicCompletion I S))
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I J y
    induction z using TensorProduct.inductionOn with
    | tmul r j =>
      rw [AdicCompletion.ofTensorProduct_tmul, map_smul, AdicCompletion.map_of]
      exact D.mul_mem_left _ (Ideal.mem_map_of_mem (algebraMap S (AdicCompletion I S)) j.property)
    | add _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact ⟨AdicCompletion.of I J ⟨x, hx⟩, AdicCompletion.map_of ..⟩

open AdicCompletion in
private theorem toric_quotient_exact (I J : Ideal S) (hJ : J.FG)
    (hex : Function.Exact (map I J.subtype) (map I J.mkQ)) :
    ∃ e : AdicCompletion (I.map (Ideal.Quotient.mk J)) (S ⧸ J) ≃+*
        AdicCompletion I S ⧸ J.map (algebraMap S (AdicCompletion I S)),
      ∀ a : S, e (of _ _ (Ideal.Quotient.mk J a)) = Ideal.Quotient.mk _ (of I S a) := by
  let π := Ideal.Quotient.mk J
  let K := I.map π
  let f := Algebra.ofId S (S ⧸ J)
  have hle : I ≤ K.comap f := Ideal.le_comap_map
  let F := mapₐ f hle
  have hmem (n) (x : S ⧸ J) : x ∈ I ^ n • (⊤ : Submodule S (S ⧸ J)) ↔ x ∈ K ^ n := by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]
    rfl
  have hcoord (y : AdicCompletion I S) (n : ℕ) (b : S ⧸ J) :
      evalₐ K n (F y) = Ideal.Quotient.mk _ b ↔
        (map I J.mkQ y).val n = Submodule.Quotient.mk b := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n y)
    have ha' := congrArg (Ideal.Quotient.factor (show I^n ≤ I^n • (⊤ : Ideal S) by
      rw [smul_eq_mul, Ideal.mul_top])) ha
    rw [factor_evalₐ_eq_eval, Ideal.Quotient.factor_mk] at ha'
    change Submodule.Quotient.mk a = y.val n at ha'
    rw [show F y = mapₐ f hle y from rfl, evalₐ_mapₐ, ← ha, Ideal.quotientMap_mk,
      map_val_apply, ← ha', LinearMap.reduceModIdeal_apply, Ideal.Quotient.eq, Submodule.Quotient.eq]
    exact (hmem n _).symm
  have hsur : Function.Surjective F := by
    intro y
    apply AdicCompletion.induction_on K (S ⧸ J) y
    intro a
    let a' := AdicCauchySequence.mk I (S ⧸ J) a fun n =>
      SModEq.sub_mem.mpr ((hmem n _).mpr (by
        simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using a.property n.le_succ))
    obtain ⟨x, hx⟩ := map_surjective I J.mkQ_surjective (mk I _ a')
    refine ⟨x, ext_evalₐ fun n => ?_⟩
    rw [evalₐ_mk]
    apply (hcoord x n _).mpr
    rw [hx]
    rfl
  have hker : RingHom.ker F.toRingHom = J.map (algebraMap S (AdicCompletion I S)) := by
    rw [← toric_ideal_range I J hJ]
    ext x
    change F x = 0 ↔ x ∈ Set.range (map I J.subtype)
    rw [← hex x]
    constructor
    · intro hx
      apply AdicCompletion.ext
      intro n
      apply (hcoord x n 0).mp
      rw [hx, _root_.map_zero, _root_.map_zero]
    · intro hx
      apply ext_evalₐ
      intro n
      rw [_root_.map_zero, ← _root_.map_zero (Ideal.Quotient.mk _)]
      apply (hcoord x n 0).mpr
      rw [hx]
      rfl
  let e := (Ideal.quotientEquivAlgOfEq S hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsur)
  refine ⟨e.symm.toRingEquiv, fun a => e.symm_apply_eq.mpr ?_⟩
  change of K _ (π a) = e (Ideal.Quotient.mk _ (of I S a))
  exact (e.commutes a).symm

/-- Paper: Theorem II.3.7.1.2, p. 203. Reduction by J after joint completion at
(p,J) agrees with completing the reduction at p. The ideal J need only be
finitely generated and p must act injectively on the reduction. -/
theorem toric_quotient_completion (p : ℕ) (H J : Ideal S)
    (hH : H = Ideal.span {(p : S)} ⊔ J) (hJ : J.FG)
    (hr : IsLeftRegular (p : S ⧸ J)) :
    ∃ e : (AdicCompletion H S ⧸ J.map (algebraMap S (AdicCompletion H S))) ≃+*
        AdicCompletion (Ideal.span {(p : S ⧸ J)}) (S ⧸ J),
      ∀ x, e (Ideal.Quotient.mk _ (algebraMap S _ x)) =
        algebraMap (S ⧸ J) _ (Ideal.Quotient.mk J x) := by
  have he : H.map (Ideal.Quotient.mk J) = Ideal.span {(p : S ⧸ J)} := by
    rw [hH, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_span,
      Set.image_singleton, map_natCast]
  rw [← he]
  obtain ⟨e, h⟩ := toric_quotient_exact H J hJ
    (toric_exact H J (by rw [hH]; exact toric_filtration_bound p J hr))
  exact ⟨e.symm, fun x => e.symm_apply_eq.mpr (h x).symm⟩

end

section

variable {E M D : Type u} [CommRing E] [CommRing M] [CommRing D]

/-- Transport the joint completion calculation along specified models of
both the completed algebra and its ordinary fibre. -/
theorem toric_quotient_transport (p : ℕ) (H J : Ideal E)
    (hH : H = Ideal.span {(p : E)} ⊔ J) (hJ : J.FG)
    (e : E ⧸ J ≃+* D) (hr : IsLeftRegular (p : D))
    (f : AdicCompletion H E ≃+* M) (K : Ideal M)
    (hK : K = J.map (f.toRingHom.comp (algebraMap E _))) :
    ∃ t : (M ⧸ K) ≃+* AdicCompletion (Ideal.span {(p : D)}) D,
      ∀ x, t (Ideal.Quotient.mk K (f (algebraMap E _ x))) =
        algebraMap D _ (e (Ideal.Quotient.mk J x)) := by
  have hr' : IsLeftRegular (p : E ⧸ J) := by
    intro x y h
    apply e.injective
    apply hr
    simpa only [map_mul, map_natCast] using congrArg e h
  obtain ⟨g, hg⟩ := toric_quotient_completion p H J hH hJ hr'
  let d : (E ⧸ J) ≃ₐ[ℤ] D := AlgEquiv.ofCommutes e (fun z => by
    simp only [algebraMap_int_eq, eq_intCast, map_intCast])
  have hd : (Ideal.span {(p : E ⧸ J)}).map d = Ideal.span {(p : D)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let L := J.map (algebraMap E (AdicCompletion H E))
  have hL : K = L.map f.toRingHom := hK.trans (Ideal.map_map _ _).symm
  let u := Ideal.quotientEquiv L K f hL
  refine ⟨(u.symm.trans g).trans (AdicCompletion.congrₐ d hd).toRingEquiv, fun x => ?_⟩
  have he : u.symm (Ideal.Quotient.mk K (f (algebraMap E _ x))) =
      Ideal.Quotient.mk L (algebraMap E _ x) :=
    u.symm_apply_eq.mpr (Ideal.quotientEquiv_mk _ _ _ _ _).symm
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, he, hg]
  exact AdicCompletion.congrₐ_of d hd _

end

section

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)
local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => G.I.map (algebraMap A B)

include N in
/-- Paper: Theorem II.3.7.1.2, p. 203. The coefficient isomorphism on the crystalline
fibre, with the ordinary reduction map on representatives. -/
theorem toricBase_completion :
    ∃ σ : AdicCompletion (Ideal.span {(p.val : A₀)}) A₀ ≃+* (B ⧸ IB),
      σ.toRingHom.comp (algebraMap A₀ _) =
        Ideal.quotientMap IB (algebraMap A B) Ideal.le_comap_map := by
  have : IsAddTorsionFree A₀ := N.torsionFree
  have hr : IsLeftRegular (p.val : A₀) := by
    apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
    intro x hx
    rw [← nsmul_eq_mul] at hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp hx
  let f := (completedBaseEquiv G p).symm
  obtain ⟨t, ht⟩ := toric_quotient_transport p.val _ G.I rfl G.locallyPrincipal.fg
    (RingEquiv.refl A₀) hr f.toRingEquiv IB (congrArg G.I.map f.toAlgHom.comp_algebraMap.symm)
  refine ⟨t.symm, ?_⟩
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  apply t.symm_apply_eq.mpr
  rw [RingHom.comp_apply, Ideal.quotientMap_mk,
    ← f.commutes x]
  exact (ht x).symm

end

end Masullo.ADIV.PrimeComparison
