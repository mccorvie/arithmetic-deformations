module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Constants
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.Algebra.Regular.NatCast
import Mathlib.RingTheory.Smooth.Flat

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
The first square from the crystalline cofaces to the completed de Rham complex. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline CategoryTheory MvPolynomial
open scoped TensorProduct Simplicial Pointwise

universe u

section Extension

variable (p : ℕ) {S E M : Type u} [CommRing S] [CommRing E] [Algebra S E]
    [AddCommGroup M] [Module S M]
local notation:max "I" T:arg => Ideal.span {(p : T)}
local notation "P" => AdicCompletion (I E) E
local notation "Q" => AdicCompletion (I S) M

/-- Extend an S-linear map while changing from the intrinsic p-adic
topology on the source ring to completion over S on the target. -/
private theorem extend_linear (g : E →ₗ[S] M) :
    ∃ b : P →ₗ[S] Q, ∀ x, b (AdicCompletion.of (I E) E x) = AdicCompletion.of (I S) M (g x) := by
  have hi : I E = (I S).map (algebraMap S E) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let e (n : ℕ) :=
    Submodule.quotEquivOfEqRestrictScalars ((I S)^n • ⊤ : Submodule S E)
      ((I E)^n • ⊤ : Submodule E E)
      (by rw [hi, ← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
        Submodule.restrictScalars_top])
  let f (n : ℕ) := (e n).symm.toLinearMap.comp
    ((AdicCompletion.eval (I E) E n).restrictScalars S)
  have h {m n : ℕ} (hm : m ≤ n) :
      (AdicCompletion.transitionMap (I S) E hm).comp (f n) = f m := by
    apply LinearMap.ext
    intro y
    change AdicCompletion.transitionMap (I S) E hm ((e n).symm (y.val n)) = (e m).symm (y.val m)
    rw [← y.property hm]
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (y.val n)
    rw [← hz]
    simp only [e, Submodule.mkQ_apply, AdicCompletion.transitionMap_mk,
      Submodule.quotEquivOfEqRestrictScalars_symm_mk]
  let l := AdicCompletion.lift (I S) f h
  refine ⟨((AdicCompletion.map (I S) g).restrictScalars S).comp l, fun x => ?_⟩
  have hl : l (AdicCompletion.of (I E) E x) = AdicCompletion.of (I S) E x :=
    AdicCompletion.ext fun n =>
      Submodule.quotEquivOfEqRestrictScalars_symm_mk _ _ _ _
  change AdicCompletion.map (I S) g (l _) = _
  rw [hl, AdicCompletion.map_of]

private theorem linear_surjective (g : E →ₗ[S] M) (hg : Function.Surjective g)
    (a : P →ₗ[S] Q)
    (ha : ∀ x, a (AdicCompletion.of (I E) E x) = AdicCompletion.of (I S) M (g x)) :
    Function.Surjective a := by
  have : IsAdicComplete (I S) P := (IsAdicComplete.span_natCast_iff (S := E) p).mpr
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  have : IsAdicComplete (I S) Q := AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  apply (TauCeti.IsDerivedComplete.of_isAdicComplete («I» := I S) (M := P)).surjective_of_le_range_sup_smul
    TauCeti.IsDerivedComplete.of_isAdicComplete (Ideal.mem_span_singleton_self (p : S))
  have h : LinearMap.range (AdicCompletion.of (I S) M) ≤ LinearMap.range a := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨x, rfl⟩ := hg m
    exact ⟨_, ha x⟩
  have ht := AdicCompletion.range_of_sup_smul_top_eq_top (Submodule.fg_span_singleton (p : S)) M
  rw [Submodule.ideal_span_singleton_smul] at ht
  exact ht.ge.trans (sup_le_sup h le_rfl)

private theorem linear_ext {a b : P →ₗ[S] Q}
    (h : ∀ x, a (AdicCompletion.of (I E) E x) = b (AdicCompletion.of (I E) E x)) : a = b := by
  apply LinearMap.ext
  intro y
  apply AdicCompletion.ext
  intro n
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (y.val n)
  have hs : y - AdicCompletion.of (I E) E x ∈ (I E)^n • (⊤ : Submodule E P) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, sub_eq_zero]
    exact hx.symm
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hs
  obtain ⟨z, _, hz⟩ := hs
  have he : y = (p : S)^n • z + AdicCompletion.of (I E) E x := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hz ⊢
    exact eq_add_of_sub_eq hz.symm
  change AdicCompletion.eval (I S) M n (a y) = AdicCompletion.eval (I S) M n (b y)
  have hc (t : Q) : AdicCompletion.eval (I S) M n ((p : S)^n • t) = 0 := by
    apply AdicCompletion.pow_smul_top_le_ker_eval
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨t, Submodule.mem_top, rfl⟩
  rw [he, map_add, map_add b, map_smul, map_smul b, map_add, map_add, h, hc, hc]

private theorem linear_ext_complete [IsAdicComplete (I S) M] {a b : P →ₗ[S] M}
    (h : ∀ x, a (AdicCompletion.of (I E) E x) = b (AdicCompletion.of (I E) E x)) : a = b := by
  let l := AdicCompletion.of (I S) M
  have he : l.comp a = l.comp b := linear_ext p (fun z => congrArg l (h z))
  exact LinearMap.ext fun y => AdicCompletion.of_injective (I S) M (DFunLike.congr_fun he y)

private theorem closed_representative {N : Type u} [AddCommGroup N] [Module S N]
    (f : M →ₗ[S] N) (y : Q)
    (hy : ∃ t, AdicCompletion.map (I S) f y = (p : S) • t) :
    ∃ m, (∃ t, f m = (p : S) • t) ∧ ∃ t, y = AdicCompletion.of (I S) M m + (p : S) • t := by
  have ht := AdicCompletion.range_of_sup_smul_top_eq_top (Submodule.fg_span_singleton (p : S)) M
  rw [Submodule.ideal_span_singleton_smul] at ht
  obtain ⟨_, ⟨m, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.mp (ht.ge (Submodule.mem_top : y ∈ _))
  obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
  refine ⟨m, ?_, v, rfl⟩
  obtain ⟨t, ht⟩ := hy
  rw [map_add, AdicCompletion.map_of, LinearMap.map_smul_of_tower] at ht
  have hc := AdicCompletion.comap_of_smul_top_le (Submodule.fg_span_singleton (p : S)) N
  rw [Submodule.ideal_span_singleton_smul, Submodule.ideal_span_singleton_smul] at hc
  have hm : f m ∈ (p : S) • (⊤ : Submodule S N) := by
    apply hc
    rw [Submodule.mem_comap, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨t - AdicCompletion.map (I S) f v, Submodule.mem_top, by
      rw [smul_sub, ← ht, add_sub_cancel_right]⟩
  obtain ⟨a, _, ha⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
  exact ⟨a, ha.symm⟩

end Extension


section Forms

private theorem d_zero {S L : Type u} [CommRing S] [CommRing L] [Algebra S L] (z : L) :
    ((KaehlerDifferential.deRhamComplex S L).d 0 1).hom
        ((exteriorPower.zeroEquiv L (KaehlerDifferential S L)).symm z) =
      (exteriorPower.oneEquiv L (KaehlerDifferential S L)).symm (KaehlerDifferential.D S L z) := by
  let b : Fin 1 → L := fun _ => z
  have hz : (exteriorPower.zeroEquiv L (KaehlerDifferential S L)).symm z =
      b 0 • exteriorPower.ιMulti L 0 (fun i => KaehlerDifferential.D S L (b i.succ)) := by
    apply (exteriorPower.zeroEquiv L (KaehlerDifferential S L)).symm_apply_eq.mpr
    rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  rw [hz, KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D]
  apply Eq.symm
  apply (exteriorPower.oneEquiv L (KaehlerDifferential S L)).symm_apply_eq.mpr
  rw [exteriorPower.oneEquiv_ιMulti]

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u}
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C)
    {L : Type u} [CommRing L] [Algebra s.A L]

local notation "S" => DividedPowerRing.carrier s.A
local notation:max "Δ" h:arg => completedPDChart s f h
local notation:max "K" h:arg => Functor.obj (affineCochains S) (Δ h)
local notation:max "E" n:arg => tensorPowerEnvelope s f n
local notation:max "R" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "ιE" n:arg => AdicCompletion.of (Ideal.span {(s.p : R n)}) (R n)
local notation:max "δ" i:arg => SimplexCategory.δ (n := 0) (i : Fin 2)
local notation:max "d" i:arg => envelopeReindexAlgHom s f (δ i)
local notation:max "v" h:arg n:arg => tensorPowerEnvelopeMap s f h n
local notation "I" => Ideal.span {(s.p : S)}
local notation "Ω" => KaehlerDifferential s.A L
local notation "DR" => KaehlerDifferential.deRhamComplex S L
local notation "H" => Functor.obj (Functor.mapHomologicalComplex
  (principalModuleCompletion (s.p : S)) (ComplexShape.up ℕ)) DR

attribute [local instance] tensorPowerEnvelopeAlgebra

private theorem coface_of (hf : Function.Surjective f) (i : Fin 2) (z : (E 0).object) :
    ((Δ hf).map (δ i)).hom (ιE 0 z) = ιE 1 (d i z) :=
  adicCompletionRingMap_of (envelopeReindex s f (δ i)).val.toRingHom (map_pAdicIdeal_le s.p _) z

private theorem diff_of (hf : Function.Surjective f) (z : (E 0).object) :
    ((K hf).d 0 1).hom (ιE 0 z) = ιE 1 (d 0 z - d 1 z) := by
  have h := (affineCochains_d_apply (Δ hf) 0 (ιE 0 z)).trans (diagonalDifferential_apply (Δ hf) 0 (ιE 0 z))
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg] at h
  rw [coface_of, coface_of] at h
  exact h.trans (map_sub (ιE 1) _ _).symm

variable [Algebra.Smooth s.A L]

private theorem lift_closed (hf : Function.Surjective f)
    (x : ι → L) (hgen : Algebra.adjoin s.A (Set.range x) = ⊤)
    (g : (E 0).object →ₐ[s.A] L)
    (hg : ∀ i : Fin 1 × ι, g ((E 0).algebraMap.toRingHom (X i)) = x i.2)
    (a : (K hf).X 0 ⟶ (H).X 0)
    (ha : ∀ z, a (ιE 0 z) = AdicCompletion.of I _ ((exteriorPower.zeroEquiv L Ω).symm (g z)))
    (y : (H).X 0) (hy : ∃ t, ((H).d 0 1) y = (s.p : S) • t) :
    ∃ z, (∃ t, ((K hf).d 0 1) z = (s.p : S) • t) ∧ ∃ t, y = a z + (s.p : S) • t := by
  let f₀ : ↥(⋀[L]^0 Ω) →ₗ[S] ↥(⋀[L]^1 Ω) := ((DR).d 0 1).hom
  obtain ⟨m, ⟨t, ht⟩, w₀, hv⟩ := closed_representative s.p f₀ y hy
  let z₀ := exteriorPower.zeroEquiv L Ω
  let z₁ := exteriorPower.oneEquiv L Ω
  have hm : KaehlerDifferential.D S L (z₀ m) = (s.p : S) • z₁ t := by
    have h := d_zero («S» := S) (z₀ m)
    change f₀ (z₀.symm (z₀ m)) = z₁.symm _ at h
    rw [z₀.symm_apply_apply, ht] at h
    exact (z₁.apply_symm_apply _).symm.trans ((congrArg z₁ h.symm).trans
      (map_smul (z₁.restrictScalars S) _ _))
  obtain ⟨z, hz, hd⟩ := crystallineClosedLift s f x hgen g hg (z₀ m) ⟨_, hm⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hd)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hz)
  refine ⟨ιE 0 z, ⟨ιE 1 w, ?_⟩, w₀ - AdicCompletion.of I _ (z₀.symm r), ?_⟩
  · change ((K hf).d 0 1).hom (ιE 0 z) = _
    rw [diff_of, hw, ← nsmul_eq_mul, map_nsmul]
    exact (Nat.cast_smul_eq_nsmul S s.p (ιE 1 w)).symm
  · have hr' : z₀.symm (g z) = m + (s.p : S) • z₀.symm r := by
      rw [sub_eq_iff_eq_add.mp hr, add_comm, map_add, LinearEquiv.symm_apply_apply,
        ← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]
    rw [ha]
    change y = AdicCompletion.of I _ (z₀.symm (g z)) +
      (s.p : S) • (w₀ - AdicCompletion.of I _ (z₀.symm r))
    rw [hr', map_add, map_smul, smul_sub, hv, add_assoc, add_comm (_ • _) (_ - _),
      sub_add_cancel]

private theorem split_zero (hf : Function.Surjective f) (e : L →ₐ[s.A] s.C)
    (x : ι → L) (hx : f = e.comp (aeval x))
    (g : (E 0).object →ₐ[s.A] L)
    (hg : ∀ i : Fin 1 × ι, g ((E 0).algebraMap.toRingHom (X i)) = x i.2)
    (a : (K hf).X 0 ⟶ (H).X 0)
    (ha : ∀ z, a (ιE 0 z) = AdicCompletion.of I _ ((exteriorPower.zeroEquiv L Ω).symm (g z)))
    (hc : IsAdicComplete I ((Δ hf).obj ⦋0⦌))
    (hp : IsSMulRegular ((Δ hf).obj ⦋0⦌) (s.p : S)) :
    ∃ (u : (K hf).X 1 ⟶ (K hf).X 0) (l : (H).X 0 ⟶ (K hf).X 0),
      (K hf).d 0 1 ≫ u + a ≫ l = 𝟙 _ := by
  let T := (Δ hf).obj ⦋0⦌
  let r : (E 0).object →ₐ[s.A] T :=
    { algebraMap (R 0) (AdicCompletion (Ideal.span {(s.p : R 0)}) (R 0)) with commutes' := fun _ => rfl }
  have ht : IsAdicComplete (Ideal.span {(s.p : T)}) T :=
    (IsAdicComplete.span_natCast_iff («R» := S) s.p).mp hc
  have hreg : IsSMulRegular T (s.p : T) := by
    rw [← map_natCast (algebraMap S T), isSMulRegular_algebraMap_iff]
    exact hp
  have hr (n : ℕ) : IsSMulRegular T (n.factorial : T) :=
    hreg.factorial_of_mem_factorialDvdPowIdeal
      (TauCeti.span_natCast_le_factorialDvdPowIdeal T s.p (Ideal.mem_span_singleton_self _)) n
  obtain ⟨w, b, hb⟩ := crystallineInterpolation s f hf e x hx g hg r hr
  obtain ⟨k, hk⟩ := extend_linear s.p b.toLinearMap
  let η := (AdicCompletion.ofLinearEquiv I T).symm
  let t := w.toLinearMap.comp ((exteriorPower.zeroEquiv L Ω).restrictScalars S).toLinearMap
  let u := η.toLinearMap.comp k
  let l := η.toLinearMap.comp ((AdicCompletion.map I t).restrictScalars S)
  refine ⟨ModuleCat.ofHom u, ModuleCat.ofHom l, ?_⟩
  apply ModuleCat.hom_ext
  have htc : IsAdicComplete I T := hc
  apply linear_ext_complete s.p («S» := S) («E» := R 0) (M := T)
  intro z
  change η (k (((K hf).d 0 1).hom (ιE 0 z))) +
    η (AdicCompletion.map I t (a (ιE 0 z))) = ιE 0 z
  rw [diff_of, hk, ha, AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of,
    AdicCompletion.ofLinearEquiv_symm_of]
  change b (d 0 z - d 1 z) + w ((exteriorPower.zeroEquiv L Ω)
    ((exteriorPower.zeroEquiv L Ω).symm (g z))) = r z
  rw [LinearEquiv.apply_symm_apply, hb]

private theorem completed_pair (hf : Function.Surjective f) (e : L →ₐ[s.A] s.C)
    (he : RingHom.ker e.toRingHom ≤ TauCeti.factorialDvdPowIdeal L)
    (x : ι → L) (hx : f = e.comp (aeval x)) (hgen : Algebra.adjoin s.A (Set.range x) = ⊤)
    (hr : ∀ n : ℕ, IsSMulRegular s.A (n.factorial : s.A))
    (hc : IsAdicComplete I ((Δ hf).obj ⦋0⦌))
    (hp : IsSMulRegular ((Δ hf).obj ⦋0⦌) (s.p : S)) :
    ∃ (a : (K hf).X 0 ⟶ (H).X 0) (b : (K hf).X 1 ⟶ (H).X 1),
      Function.Surjective a ∧ Function.Surjective b ∧
      (K hf).d 0 1 ≫ b = a ≫ (H).d 0 1 ∧
      (∀ y, (∃ t, ((H).d 0 1) y = (s.p : S) • t) →
        ∃ z, (∃ t, ((K hf).d 0 1) z = (s.p : S) • t) ∧ ∃ t, y = a z + (s.p : S) • t) ∧
      (∃ (u : (K hf).X 1 ⟶ (K hf).X 0) (l : (H).X 0 ⟶ (K hf).X 0),
        (K hf).d 0 1 ≫ u + a ≫ l = 𝟙 _) ∧
      (∀ i : Fin 1 × ι, a (v hf 0 (X i)) =
        AdicCompletion.of I _ ((exteriorPower.zeroEquiv L Ω).symm (x i.2))) ∧
      ∀ i : Fin 2 × ι, b (v hf 1 (X i)) =
        AdicCompletion.of I _ ((exteriorPower.oneEquiv L Ω).symm
          (if i.1 = 0 then 0 else KaehlerDifferential.D S L (x i.2))) := by
  obtain ⟨g, k, hg, hk, hd, hs⟩ := crystallineFirstOrder s f e he x hx hr
  obtain ⟨hgs, hks⟩ := hs hgen
  let g₀ := ((exteriorPower.zeroEquiv L Ω).symm.restrictScalars S).toLinearMap.comp g.toLinearMap
  let g₁ := ((exteriorPower.oneEquiv L Ω).symm.restrictScalars S).toLinearMap.comp k
  obtain ⟨a, ha⟩ := extend_linear s.p g₀
  obtain ⟨b, hb⟩ := extend_linear s.p g₁
  refine ⟨ModuleCat.ofHom a, ModuleCat.ofHom b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact linear_surjective s.p g₀ ((exteriorPower.zeroEquiv L Ω).symm.surjective.comp hgs) a ha
  · exact linear_surjective s.p g₁ ((exteriorPower.oneEquiv L Ω).symm.surjective.comp hks) b hb
  · apply ModuleCat.hom_ext
    apply linear_ext s.p («E» := (E 0).object.carrier) (M := ↥(⋀[L]^1 Ω))
    intro z
    change b (((K hf).d 0 1).hom (ιE 0 z)) =
      AdicCompletion.map I ((DR).d 0 1).hom (a (ιE 0 z))
    rw [diff_of, hb, ha]
    refine Eq.trans ?_ (AdicCompletion.map_of I ((DR).d 0 1).hom (g₀ z)).symm
    exact congrArg (AdicCompletion.of I _) (show
      (exteriorPower.oneEquiv L Ω).symm (k (d 0 z - d 1 z)) =
        ((DR).d 0 1).hom ((exteriorPower.zeroEquiv L Ω).symm (g z)) by rw [hd, d_zero])
  · exact lift_closed s f hf x hgen g hg (ModuleCat.ofHom a) ha
  · exact split_zero s f hf e x hx g hg (ModuleCat.ofHom a) ha hc hp
  · intro i
    exact (ha ((E 0).algebraMap.toRingHom (X i))).trans
      (congrArg (fun y => AdicCompletion.of I _ ((exteriorPower.zeroEquiv L Ω).symm y)) (hg i))
  · intro i
    exact (hb ((E 1).algebraMap.toRingHom (X i))).trans
      (congrArg (fun y => AdicCompletion.of I _ ((exteriorPower.oneEquiv L Ω).symm y)) (hk i))

end Forms


section Crystalline

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {p : Nat.Primes}
    (N : Normalization G) (W : CrystallineFibre G R p) (V : Chart G R)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "I" => Ideal.span {(p.val : S)}
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "L" => TensorProduct A₀ S R
local notation "Ω" => KaehlerDifferential S L
local notation "H" => Functor.obj (Functor.mapHomologicalComplex
  (principalModuleCompletion (p.val : S)) (ComplexShape.up ℕ))
  (KaehlerDifferential.deRhamComplex S L)
local notation "𝓢" => CrystallineFibre.situation N W
local notation "ε" => CrystallineFibre.presentation N W V
local notation "surj" => CrystallineFibre.presentation_surjective N W V
local notation "K" => Functor.obj (affineCochains S) (CrystallineFibre.diagram N W V)
local notation:max "v" n:arg => tensorPowerEnvelopeMap 𝓢 ε surj n
local notation:max "x" t:arg => (1 ⊗ₜ[A₀] (Subtype.val t) : L)

private theorem crystalline_pair (D : MarkedDiagram N V p) (hD : D.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    ∃ (a : (K).X 0 ⟶ (H).X 0) (b : (K).X 1 ⟶ (H).X 1),
      Function.Surjective a ∧ Function.Surjective b ∧
      (K).d 0 1 ≫ b = a ≫ (H).d 0 1 ∧
      (∀ y, (∃ t, ((H).d 0 1) y = (p.val : S) • t) →
        ∃ z, (∃ t, ((K).d 0 1) z = (p.val : S) • t) ∧ ∃ t, y = a z + (p.val : S) • t) ∧
      (∃ (u : (K).X 1 ⟶ (K).X 0) (l : (H).X 0 ⟶ (K).X 0),
        (K).d 0 1 ≫ u + a ≫ l = 𝟙 _) ∧
      (∀ i : Fin 1 × V.generators, a (v 0 (X i)) =
        AdicCompletion.of I _ ((exteriorPower.zeroEquiv L Ω).symm (x i.2))) ∧
      ∀ i : Fin 2 × V.generators, b (v 1 (X i)) =
        AdicCompletion.of I _ ((exteriorPower.oneEquiv L Ω).symm
          (if i.1 = 0 then 0 else KaehlerDifferential.D S L (x i.2))) := by
  let := (ρ).toAlgebra
  obtain ⟨w, hw, hw'⟩ := crystallineLift_fibre p N W
  let J := Ideal.span {(p.val : L)}
  let : Algebra (𝓢).A L := inferInstanceAs (Algebra S L)
  let e : L →ₐ[(𝓢).A] (𝓢).C :=
    { w.toRingHom.comp (Ideal.Quotient.mk J) with commutes' := hw }
  have he : RingHom.ker e.toRingHom ≤ TauCeti.factorialDvdPowIdeal L := by
    intro z hz
    have hz' : z ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
      (w.injective (show w (Ideal.Quotient.mk J z) = w 0 from
        (show w (Ideal.Quotient.mk J z) = 0 from hz).trans (map_zero w).symm))
    have hJ : J = (I).map (algebraMap S L) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [hJ] at hz'
    exact Ideal.map_le_iff_le_comap.mpr
      (W.powers.le_factorialDvdPowIdeal.trans
        (TauCeti.factorialDvdPowIdeal_le_comap (algebraMap S L))) hz'
  let c : V.generators → L := fun t => x t
  have hx : ε = e.comp (aeval c) := by
    ext t
    rw [AlgHom.comp_apply, aeval_X]
    exact (aeval_X (R := (𝓢).A) (S₁ := (𝓢).C)
      (fun y : V.generators => Ideal.Quotient.mk (Ideal.span {(p.val : R)}) y.val) t).trans
        (hw' t.val).symm
  have : Algebra.Smooth (𝓢).A L := crystallineLift_smooth p V
  have hr (n : ℕ) : IsSMulRegular S (n.factorial : S) :=
    (crystallineBase_regular p N).isSMulRegular.natCast_of_coprime_isUnit
      (crystallineBase_isUnit p N) (Nat.factorial_ne_zero _)
  have hgen : Algebra.adjoin S (Set.range c) = ⊤ := by
    have h : Set.range c = ((1 : S) ⊗ₜ[A₀] ·) '' (V.generators : Set R) := by
      ext z
      exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, hz⟩ => ⟨⟨t, ht⟩, hz⟩⟩
    rw [h]
    exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ V.generate
  obtain ⟨hc, hp⟩ := crystallineChart_terms W D hD ⦋0⦌
  exact completed_pair 𝓢 ε surj e he c hx hgen hr hc hp


variable {N V} (D : MarkedDiagram N V p)
local notation "F" => D.algebras ⋙ cartierFibre IB
local notation "C₀" => Functor.obj (affineCochains S) F
local notation:max "π" a:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (D.algebras.obj a)) IB)

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. The maps in degrees zero and one
from the actual IB-fibre to the completed de Rham complex are surjective
and commute with the first differential. Each zero-form closed modulo p
has a closed preimage modulo p. The identity in degree zero
factors as the sum of a map through the differential and a map through
the comparison, giving injectivity on cycles even after reduction
modulo p. The original polynomial coordinates evaluate at the ordinary
lift in degree zero. In degree one the second vertex contributes its
differential and the first vertex contributes zero. -/
theorem crystallineDifferential (hD : D.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    ∃ (a : (C₀).X 0 ⟶ (H).X 0) (b : (C₀).X 1 ⟶ (H).X 1),
      Function.Surjective a ∧ Function.Surjective b ∧
      (C₀).d 0 1 ≫ b = a ≫ (H).d 0 1 ∧
      (∀ y, (∃ t, ((H).d 0 1) y = (p.val : S) • t) →
        ∃ z, (∃ t, ((C₀).d 0 1) z = (p.val : S) • t) ∧ ∃ t, y = a z + (p.val : S) • t) ∧
      (∃ (u : (C₀).X 1 ⟶ (C₀).X 0) (l : (H).X 0 ⟶ (C₀).X 0),
        (C₀).d 0 1 ≫ u + a ≫ l = 𝟙 _) ∧
      (∀ i : Fin 1 × V.generators, a (π ⦋0⦌ (D.polynomialMap hD ⦋0⦌ (X i))) =
        AdicCompletion.of I _ ((exteriorPower.zeroEquiv L Ω).symm (x i.2))) ∧
      ∀ i : Fin 2 × V.generators, b (π ⦋1⦌ (D.polynomialMap hD ⦋1⦌ (X i))) =
        AdicCompletion.of I _ ((exteriorPower.oneEquiv L Ω).symm
          (if i.1 = 0 then 0 else KaehlerDifferential.D S L (x i.2))) := by
  let := (ρ).toAlgebra
  obtain ⟨W⟩ := crystallineFibre_exists (R := R) N p
  obtain ⟨a, b, has, hbs, hd, hclosed, ⟨u, t, hu⟩, ha, hb⟩ := crystalline_pair N W V D hD
  let i := (affineCochains S).mapIso (crystallineDiagramIso W D hD)
  let l := i.hom
  have hs (n : ℕ) : Function.Surjective (l.f n) := by
    intro y
    obtain ⟨z, hz⟩ := (crystallineChartEquiv W D hD ⦋n⦌).surjective y
    exact ⟨z, (crystallineDiagramIso_apply W D hD ⦋n⦌ z).trans hz⟩
  refine ⟨l.f 0 ≫ a, l.f 1 ≫ b, has.comp (hs 0), hbs.comp (hs 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← l.comm, Category.assoc, hd, Category.assoc]
  · intro y hy
    obtain ⟨z, ⟨w, hw⟩, v', hv⟩ := hclosed y hy
    obtain ⟨z', rfl⟩ := hs 0 z
    obtain ⟨w', rfl⟩ := hs 1 w
    refine ⟨z', ⟨w', ?_⟩, v', hv⟩
    apply (ConcreteCategory.isIso_iff_bijective (l.f 1)).mp (by infer_instance) |>.injective
    rw [map_smul]
    exact (ConcreteCategory.congr_hom (l.comm 0 1).symm z').trans hw
  · refine ⟨l.f 1 ≫ u ≫ i.inv.f 0, t ≫ i.inv.f 0, ?_⟩
    have hl : l.f 0 ≫ i.inv.f 0 = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f]
      exact (congrArg (fun φ => HomologicalComplex.Hom.f φ 0) i.hom_inv_id).trans rfl
    rw [← Category.assoc, ← l.comm, Category.assoc, Category.assoc, ← Preadditive.comp_add,
      ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, hu, Category.id_comp, hl]
  · intro i
    exact (congrArg a ((crystallineDiagramIso_apply W D hD ⦋0⦌ _).trans
      (crystallineChartEquiv_variable W D hD ⦋0⦌ i))).trans (ha i)
  · intro i
    exact (congrArg b ((crystallineDiagramIso_apply W D hD ⦋1⦌ _).trans
      (crystallineChartEquiv_variable W D hD ⦋1⦌ i))).trans (hb i)

end Crystalline

end Masullo.ADIV.PrimeComparison
