module

public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent
public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.Bounded
import Mathlib.RingTheory.Flat.Stability
import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
import StacksFrontier.RingTheory.AdicCompletion.Flat.FlatCompletion
import StacksFrontier.RingTheory.Tor.Balancing.TorShift
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.DeltaRing.TensorProduct

/-!
# The pushouts for perfect-prism base change

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1814).
Complete, Equation (II.3.8.4.2), p. 210 (`2:eq:p-etale-scalar`, lines 17471–17482).
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory TauCeti
open scoped Simplicial

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
local instance laurentBasePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (T : PerfectTarget p N B') (D : MarkedDiagram N V p)

section Flat

private theorem flat_over_completion {S : Type u} [CommRing S] [IsNoetherianRing A]
    (I : Ideal A) (g : AdicCompletion I A →+* S)
    (hf : (g.comp (algebraMap A (AdicCompletion I A))).Flat)
    (hc : IsAdicComplete (I.map (g.comp (algebraMap A (AdicCompletion I A)))) S) :
    g.Flat := by
  let j := algebraMap A (AdicCompletion I A)
  let := g.toAlgebra
  let := (g.comp j).toAlgebra
  have : Module.Flat A S := hf
  have : IsAdicComplete I S := (IsAdicComplete.map_algebraMap_iff _ S).mp hc
  have : Module.Flat (ULift.{u} A) (ULift.{u} S) := by
    rw [Module.Flat.ulift_left_iff, Module.Flat.ulift_right_iff]
    infer_instance
  have hfg := I.fg_of_isNoetherianRing
  have := (AdicCompletion.isNoetherianRing_and_flat_of_flat_quotient I hfg inferInstance
    (Module.Flat.quotient_smul_top (P := S) I)
    (Tor_iso_Tor'.tor_flat_isZero (ULift.{u} A)
      (ModuleCat.of (ULift.{u} A) (ULift.{u} S))
      (ModuleCat.of (ULift.{u} A) (ULift.{u} (A ⧸ I))) 0)).2
  let e : S ≃ₗ[AdicCompletion I A] AdicCompletion I S :=
    { __ := AdicCompletion.ofLinearEquiv I S
      map_smul' := by
        intro r x
        apply Subtype.ext
        funext n
        obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg n r
        have h := Ideal.mem_map_of_mem g ha
        rw [Ideal.map_map, map_sub] at h
        rw [← AdicCompletion.ker_evalₐ_eq_map_powTC hfg, RingHom.mem_ker, map_sub,
          sub_eq_zero] at ha
        change (AdicCompletion.of I S (r • x)).val n =
          (r • AdicCompletion.of I S x).val n
        rw [AdicCompletion.smul_eval, AdicCompletion.val_smul_eq_evalₐ_smul,
          ha.trans (AdicCompletion.evalₐ_of I n a)]
        change Submodule.Quotient.mk (g r * x) =
          (Submodule.Quotient.mk (g (j a) * x) : S ⧸ (I ^ n • (⊤ : Submodule A S)))
        rw [Submodule.Quotient.eq, ← sub_mul, Ideal.smul_top_eq_map]
        exact Ideal.mul_mem_right x _ h }
  exact Module.Flat.of_linearEquiv e

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. A Čech–Alexander chart is flat over
the completed base B, hence its ordinary scalar extension is flat over B'. -/
theorem cechAlexander_flat_completedBase (hD : D.IsCechAlexander) (a : SimplexCategory) :
    Module.Flat (CompletedBase G p) (D.algebras.obj a) := by
  let := N.noetherian
  let e := completedBaseEquiv G p
  let f := algebraMap (CompletedBase G p) (D.algebras.obj a)
  let g := f.comp e.symm.toRingHom
  let I := Ideal.span {(p.val : A)} ⊔ G.I
  have he : g.comp (algebraMap A (AdicCompletion I A)) =
      f.comp (algebraMap A (CompletedBase G p)) :=
    RingHom.ext fun x => congrArg f (e.symm.commutes x)
  obtain ⟨hc, hf⟩ := cechAlexander_complete_flat D hD a
  have hg := flat_over_completion I g (he.symm ▸ hf) (he.symm ▸ hc)
  have h : g.comp e.toRingHom = f := RingHom.ext fun x => congrArg f (e.symm_apply_apply x)
  have hf' : f.Flat := h ▸ (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hg
  exact RingHom.flat_algebraMap_iff.mp hf'

end Flat

section Coefficients

open DeltaRing

private theorem regular_of_frobenius {S : Type*} [CommRing S] {l : ℕ} [hl : Fact l.Prime]
    [DeltaRing l S] (hf : Function.Injective (DeltaRing.frobenius l S)) :
    IsRegular (l : S) := by
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro x hx
  apply hf
  rw [map_zero, frobenius_apply]
  have h := congrArg (delta l) hx
  rw [delta_zero, delta_mul, delta_natCast_self] at h
  have he : (l : S) * (l : S) ^ (l-1) = (l : S)^l := by
    rw [← pow_succ', Nat.sub_add_cancel hl.out.pos]
  have hz : (l : S) ^ (l-1) * x ^ l = 0 := by
    have h₁ := dvd_pow_self (l : S) (show l-1 ≠ 0 by have := hl.out.two_le; omega)
    have h₂ := dvd_pow_self x hl.out.ne_zero
    have h₃ := mul_dvd_mul h₁ h₂
    rwa [hx, zero_dvd_iff] at h₃
  rw [mul_sub, mul_one, mul_comm (x ^ l), hz, sub_zero, mul_sub, mul_one, he, sub_mul] at h
  rw [← h]
  abel

private theorem target_delta :
    letI := (completedBase_delta N p).choose
    letI := T.delta
    IsDeltaMap p.val (algebraMap (CompletedBase G p) B') := by
  let := (completedBase_delta N p).choose
  let := T.delta
  have hr : IsRegular (p.val : B') := regular_of_frobenius T.perfect.injective
  apply (isDeltaMap_iff_comp_frobenius hr _).mpr
  apply RingHom.ext
  intro b
  rw [RingHom.comp_apply, RingHom.comp_apply, T.over]
  apply congrArg (algebraMap (CompletedBase G p) B')
  let := G.completedDeltaRing p (N.bounded p)
  let e := completedBaseEquiv G p
  change DeltaRing.frobenius p.val _ b = e.symm (DeltaRing.frobenius p.val _ (e b))
  rw [frobenius_apply, frobenius_apply, map_add, map_pow, map_mul, map_natCast,
    e.symm_apply_apply, (completedBase_delta N p).choose_spec]

end Coefficients

section Tensor

open scoped TensorProduct
open DeltaRing

variable {l : ℕ} [Fact l.Prime] {B S C Z : Type u} [CommRing B] [CommRing S] [CommRing C]
    [CommRing Z] [Algebra B S] [Algebra B C] [Algebra C Z]
    [DeltaRing l B] [DeltaRing l S] [DeltaRing l C] [DeltaRing l Z]
    (u : IsDeltaMap l (algebraMap B C)) (v : IsDeltaMap l (algebraMap B S))
    (e : C) (Q : Prism l Z)

local notation "U" => C ⊗[B] S
local notation "H" => Ideal.span {(l : U)} ⊔ Ideal.span {algebraMap C U e}
local notation "W" => AdicCompletion H U
local notation "j" => algebraMap U W
local notation "i" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := B) (A := C) (B := S))

private theorem tensor_ext (hb : Q.IsBounded) (he : Q.ideal = Ideal.span {algebraMap C Z e})
    {f g : W →ₐ[C] Z} (h : ∀ x, f (j (i x)) = g (j (i x))) : f = g := by
  have hc := boundedPrism_complete Q hb ⟨_, he⟩
  let K := Ideal.span {(l : Z)} ⊔ Q.ideal
  have left (k : W →ₐ[C] Z) (x : C) :
      k (j (algebraMap C U x)) = algebraMap C Z x := by
    rw [← IsScalarTower.algebraMap_apply C U W, k.commutes]
  have hk (k : W →ₐ[C] Z) : (H).map j ≤ K.comap k.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_sup, Ideal.map_span,
      Ideal.map_span, Set.image_singleton, Set.image_singleton, map_natCast,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, left, ← he]
  have hfg : (H).FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have eq : f.toRingHom.comp j = g.toRingHom.comp j :=
    Algebra.TensorProduct.ringHom_ext
      (RingHom.ext fun x => (left f x).trans (left g x).symm) (RingHom.ext h)
  exact AlgHom.ext fun x => RingHom.congr_fun
    (AdicCompletion.ringHom_ext hfg (hk f) (hk g) eq) x

private theorem tensor_lift (hb : Q.IsBounded) (he : Q.ideal = Ideal.span {algebraMap C Z e})
    (hZ : IsDeltaMap l (algebraMap C Z)) (g : S →+* Z)
    (hg : ∀ b : B, g (algebraMap B S b) = algebraMap C Z (algebraMap B C b))
    (hd : IsDeltaMap l g) :
    letI := DeltaRing.tensorProduct l u v
    letI := DeltaRing.adicCompletion (show (l : U) ∈ H from
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    ∃ k : W →ₐ[C] Z, (∀ x, k (j (i x)) = g x) ∧ IsDeltaMap l k.toRingHom := by
  let := DeltaRing.tensorProduct l u v
  let := ((algebraMap C Z).comp (algebraMap B C)).toAlgebra
  let f : C →ₐ[B] Z := { toRingHom := algebraMap C Z, commutes' := fun _ => rfl }
  let g' : S →ₐ[B] Z := { toRingHom := g, commutes' := hg }
  let t := Algebra.TensorProduct.productMap f g'
  have ht : IsDeltaMap l t.toRingHom :=
    isDeltaMap_productMap u v (f := f) (g := g') hZ hd
  have hL (x : C) : t (algebraMap C U x) = algebraMap C Z x :=
    Algebra.TensorProduct.productMap_left_apply f g' x
  have hc := boundedPrism_complete Q hb ⟨_, he⟩
  have hmap : (H).map t.toRingHom ≤ Ideal.span {(l : Z)} ⊔ Q.ideal := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, map_natCast, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hL, he]
  have hp : (l : U) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  let := DeltaRing.adicCompletion hp
  have hfg : (H).FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  obtain ⟨k, ⟨hk, hk'⟩, _⟩ := deltaCompletionLift hfg hp t.toRingHom ht hmap
  refine ⟨{ toRingHom := k, commutes' := fun x => ?_ }, fun x => ?_, hk⟩
  · rw [IsScalarTower.algebraMap_apply C U W]
    exact (RingHom.congr_fun hk' _).trans (hL x)
  · exact (RingHom.congr_fun hk' _).trans (Algebra.TensorProduct.productMap_right_apply f g' x)

end Tensor

section BaseChange

open scoped TensorProduct
open DeltaRing

variable (a : SimplexCategory)

local notation "B" => CompletedBase G p
local notation "S" => D.algebras.obj a
local notation "U" => B' ⊗[B] S
local notation "H" => Ideal.span {(p.val : U)} ⊔ Ideal.span {algebraMap B' U T.e}
local notation "W" => AdicCompletion H U
local notation "j" => algebraMap U W
local notation "i" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight : S →ₐ[B] U)
local notation "Z" => CommAlgCat.of B' W

private theorem chart_delta :
    letI := (completedBase_delta N p).choose
    letI := (D.point a).delta
    IsDeltaMap p.val (algebraMap B S) := by
  let := (completedBase_delta N p).choose
  let := (D.point a).delta
  exact ⟨fun x => (congrArg (algebraMap B S) ((completedBase_delta N p).choose_spec x)).trans
    ((D.point a).base_delta x).symm⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The completed scalar extension of a
Čech–Alexander chart is a bounded prism over the perfect target. -/
def PerfectTarget.completedStage (hD : D.IsCechAlexander) : T.Stage Z := by
  let := (completedBase_delta N p).choose
  let := T.delta
  let := (D.point a).delta
  have h₁ : IsDeltaMap p.val (algebraMap B B') := target_delta T
  have h₂ : IsDeltaMap p.val (algebraMap B S) := chart_delta D a
  let := DeltaRing.tensorProduct p.val h₁ h₂
  have hf : IsDeltaMap p.val (algebraMap B' U) := isDeltaMap_includeLeft_tensorProduct h₁ h₂
  have := cechAlexander_flat_completedBase D hD a
  have hp : (p.val : U) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  let δ := DeltaRing.adicCompletion hp
  have hδ : IsDeltaMap p.val j :=
    ⟨fun x => (delta_adicCompletion_algebraMap hp x).symm⟩
  have h := boundedPrism_completedFlat T.prism T.e T.bounded T.generated hf
  refine ⟨δ, h.choose, h.choose_spec.1, h.choose_spec.2, fun b => ?_⟩
  exact ((hδ.comp hf).map_delta b).symm

private theorem completedStage_delta (hD : D.IsCechAlexander) (x : S) :
    j (i ((D.point a).delta.delta x)) = (T.completedStage D a hD).delta.delta (j (i x)) := by
  let := (completedBase_delta N p).choose
  let := T.delta
  let := (D.point a).delta
  have h₁ : IsDeltaMap p.val (algebraMap B B') := target_delta T
  have h₂ : IsDeltaMap p.val (algebraMap B S) := chart_delta D a
  let := DeltaRing.tensorProduct p.val h₁ h₂
  have hf : IsDeltaMap p.val i := isDeltaMap_includeRight_tensorProduct h₁ h₂
  have hp : (p.val : U) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  let := DeltaRing.adicCompletion hp
  have hδ : IsDeltaMap p.val j :=
    ⟨fun y => (delta_adicCompletion_algebraMap hp y).symm⟩
  exact (hδ.comp hf).map_delta x

private theorem completedStage_ext (Q : CommAlgCat.{u} B') (Y : T.Stage Q)
    {f g : Z ⟶ Q} (h : ∀ x : S, f.hom (j (i x)) = g.hom (j (i x))) : f = g := by
  let := (completedBase_delta N p).choose
  let := T.delta
  let := (D.point a).delta
  let := Y.delta
  exact CommAlgCat.hom_ext (tensor_ext T.e Y.prism Y.bounded Y.ideal_eq h)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The completed tensor product represents
the degreewise bounded-prism pushout. Its structure map is the completed
right inclusion of the original chart. -/
@[expose] def PerfectTarget.completedPushout (hD : D.IsCechAlexander) : LaurentPushout T D a where
  obj := Z
  stage := T.completedStage D a hD
  fromChart := (j).comp i
  base b := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes]
    rfl
  delta x := by exact completedStage_delta T D a hD x
  universal Q Y g hb hd := by
    let := (completedBase_delta N p).choose
    let := T.delta
    let := (D.point a).delta
    let := Y.delta
    have h₁ : IsDeltaMap p.val (algebraMap B B') := target_delta T
    have h₂ : IsDeltaMap p.val (algebraMap B S) := chart_delta D a
    have hY : IsDeltaMap p.val (algebraMap B' Q) := ⟨fun b => (Y.over b).symm⟩
    obtain ⟨k, hk, hδ⟩ := tensor_lift h₁ h₂ T.e Y.prism Y.bounded Y.ideal_eq hY g hb ⟨hd⟩
    let := DeltaRing.tensorProduct p.val h₁ h₂
    let := DeltaRing.adicCompletion (show (p.val : U) ∈ H from
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    refine ⟨CommAlgCat.ofHom k, ⟨RingHom.ext hk, hδ.map_delta⟩, fun f hf => ?_⟩
    exact completedStage_ext T D a Q Y (fun x => (RingHom.congr_fun hf.1 x).trans (hk x).symm)

end BaseChange

section Uniqueness

variable {T D} {a : SimplexCategory}

/-- A ring-map uniqueness principle for the pushout, without assuming δ
compatibility of either map. Compare with the completed tensor product,
where uniqueness follows by density in the joint adic topology. -/
theorem LaurentPushout.hom_ext (P : LaurentPushout T D a) (hD : D.IsCechAlexander)
    {Q : CommAlgCat.{u} B'} (Y : T.Stage Q) {f g : P.obj ⟶ Q}
    (h : ∀ x, f.hom (P.fromChart x) = g.hom (P.fromChart x)) : f = g := by
  let E := T.completedPushout D a hD
  obtain ⟨r, ⟨hr, hrδ⟩, _⟩ := E.universal P.obj P.stage P.fromChart P.base P.delta
  obtain ⟨s, ⟨hs, hsδ⟩, _⟩ := P.universal E.obj E.stage E.fromChart E.base E.delta
  have hid : s ≫ r = 𝟙 P.obj := by
    apply (P.universal P.obj P.stage P.fromChart P.base P.delta).unique
    · refine ⟨RingHom.ext fun x => ?_, fun x => ?_⟩
      · exact (congrArg r.hom (RingHom.congr_fun hs x)).trans (RingHom.congr_fun hr x)
      · exact (congrArg r.hom (hsδ x)).trans (hrδ _)
    · exact ⟨rfl, fun _ => rfl⟩
  have heq : r ≫ f = r ≫ g := by
    apply completedStage_ext T D a Q Y
    intro x
    exact (congrArg f.hom (RingHom.congr_fun hr x)).trans
      ((h x).trans (congrArg g.hom (RingHom.congr_fun hr x)).symm)
  simpa only [← Category.assoc, hid, Category.id_comp] using congrArg (s ≫ ·) heq

variable (T D)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Complete precisely the seven unlocalized
fields of a Laurent chart. Even when δ compatibility of the given arrows
has not been supplied, the output preserves the given cosimplicial diagram
and each of its bounded-prism pushouts. -/
theorem laurentChart_of_pushouts (hD : D.IsCechAlexander)
    (charts : CosimplicialObject (CommAlgCat.{u} B'))
    (stage : ∀ a, T.Stage (charts.obj a))
    (fromChart : ∀ a, D.algebras.obj a →+* charts.obj a)
    (base : ∀ a (b : CompletedBase G p),
      fromChart a (algebraMap _ _ b) = algebraMap B' _ (algebraMap _ B' b))
    (delta : ∀ a (x : D.algebras.obj a),
      fromChart a ((D.point a).delta.delta x) = (stage a).delta.delta (fromChart a x))
    (substitutes : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (x : D.algebras.obj a),
      (charts.map θ).hom (fromChart a x) = fromChart b ((D.algebras.map θ).hom x))
    (universal : ∀ a (Q : CommAlgCat.{u} B') (Y : T.Stage Q)
      (g : D.algebras.obj a →+* Q),
      (∀ b : CompletedBase G p, g (algebraMap _ _ b) = algebraMap B' Q (algebraMap _ B' b)) →
      (∀ x, g ((D.point a).delta.delta x) = Y.delta.delta (g x)) →
      ∃! k : charts.obj a ⟶ Q, k.hom.toRingHom.comp (fromChart a) = g ∧
        ∀ x, k.hom ((stage a).delta.delta x) = Y.delta.delta (k.hom x)) :
    ∃ L : LaurentChart T D, L.charts = charts ∧
      ∀ a, L.pushout a = ⟨charts.obj a, stage a, fromChart a, base a, delta a, universal a⟩ := by
  let P : ∀ a, LaurentPushout T D a :=
    fun a => ⟨charts.obj a, stage a, fromChart a, base a, delta a, universal a⟩
  refine ⟨LaurentPushout.laurentChart P, ?_, LaurentPushout.laurentChart_pushout P⟩
  rw [LaurentPushout.laurentChart_charts]
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b θ
  have hX : (LaurentPushout.charts P).map θ = charts.map θ := by
    apply (P a).hom_ext hD (stage b)
    intro x
    exact (LaurentPushout.map_apply P θ x).trans (substitutes θ x).symm
  change (LaurentPushout.charts P).map θ = 𝟙 (charts.obj a) ≫ charts.map θ ≫ 𝟙 (charts.obj b)
  rw [Category.id_comp, Category.comp_id]
  exact hX

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The full Laurent chart on the completed
tensor products, constructed directly from the Čech–Alexander hypothesis. -/
def PerfectTarget.laurentChart (hD : D.IsCechAlexander) : LaurentChart T D :=
  LaurentPushout.laurentChart (fun a => T.completedPushout D a hD)

/-- The integral diagram of this Laurent chart consists of the completed
tensor products with the substitutions induced from the original charts. -/
theorem PerfectTarget.laurentChart_charts (hD : D.IsCechAlexander) :
    (T.laurentChart D hD).charts = LaurentPushout.charts (fun a => T.completedPushout D a hD) :=
  LaurentPushout.laurentChart_charts _

end Uniqueness

/-- On a perfect target the given commutation with Frobenius gives the
δ-compatibility needed for base change of marked test rings. -/
theorem PerfectTarget.compatible_delta :
    ∃ δ : DeltaRing p.val (CompletedBase G p),
      (∀ b, δ.delta b = (completedBaseEquiv G p).symm
        ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b))) ∧
      ∀ b, T.delta.delta (algebraMap (CompletedBase G p) B' b) =
        algebraMap (CompletedBase G p) B' (δ.delta b) :=
  letI := (completedBase_delta N p).choose
  letI := T.delta
  ⟨_, (completedBase_delta N p).choose_spec, fun b => ((target_delta T).map_delta b).symm⟩

end Masullo.ADIV.PrimeComparison
