module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Residues
public import Masullo.PartII.Chapter3.PrimewiseComparison.Lift
import Masullo.PartII.Chapter3.PrimewiseComparison.Complete
import Masullo.PartII.Chapter3.PrimewiseComparison.SourceCompletion
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.DeltaRing.TensorProduct
import TauCeti.RingTheory.QuotSMulTop

/-! Complete II.3.8.2.1, p. 208. The completed tensor product represents
the transported family of lifts. It agrees modulo p with ordinary scalar
extension, with no flatness hypothesis on the scalar map. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory PrimeComparison TauCeti
open scoped Simplicial TensorProduct

universe u

open DeltaRing
open scoped ChangeOfRings Pointwise

section Completion

variable {S U : Type u} [CommRing S] [CommRing U] [Algebra S U]
local notation:max "m" l:arg B:arg => Ideal.span {((l : ℕ) : B)}

private theorem mem_smul (l : ℕ) (z : U) :
    z ∈ (l : S) • (⊤ : Submodule S U) ↔ z ∈ m l U := by
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map, Ideal.map_span,
    Set.image_singleton, map_natCast]
  rfl

private theorem reduction_iso (l : ℕ) :
    let W := AdicCompletion (m l U) U
    let j := IsScalarTower.toAlgHom S U W
    IsIso ((scalarReduction (l : S)).map (ModuleCat.ofHom j.toLinearMap)) := by
  intro W j
  let π := algebraMap U W
  have h : (m l U).map π = m l W := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (QuotSMulTop.map (l : S) j.toLinearMap)
  constructor
  · apply QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr
    intro x hx
    have he : π x ∈ m l W := (mem_smul (S := S) l (π x)).mp hx
    rw [← h] at he
    apply (mem_smul (S := S) l x).mpr
    have hb := AdicCompletion.quotientMap_algebraMap_bijective_one
      (Submodule.fg_span_singleton (l : U))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hb.injective
      ((Ideal.Quotient.eq_zero_iff_mem.mpr he).trans (map_zero _).symm))
  · apply QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mpr
    apply top_unique
    intro x _
    obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (Submodule.fg_span_singleton (l : U)) 1 x
    rw [pow_one] at ha
    exact Submodule.mem_sup.mpr ⟨π a, ⟨a, rfl⟩, x - π a,
      (mem_smul (S := S) l _).mpr (h ▸ ha), add_sub_cancel _ _⟩

end Completion

section Tensor
variable {l : ℕ} [Fact l.Prime] {T S C Z : Type u}
    [CommRing T] [CommRing S] [CommRing C] [CommRing Z]
    [Algebra T S] [Algebra T C] [Algebra S Z]
    [DeltaRing l T] [DeltaRing l S] [DeltaRing l C] [DeltaRing l Z]
    (hs : IsDeltaMap l (algebraMap T S)) (hc : IsDeltaMap l (algebraMap T C))

local notation "U" => S ⊗[T] C
local notation "J" => Ideal.span {(l : U)}
local notation "W" => AdicCompletion J U
local notation "j" => algebraMap U W
local notation "i" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := T) (A := S) (B := C))

private theorem tensor_lift [IsAdicComplete (Ideal.span {(l : Z)}) Z]
    (hZ : IsDeltaMap l (algebraMap S Z)) (g : C →+* Z)
    (hg : ∀ t, g (algebraMap T C t) = algebraMap S Z (algebraMap T S t))
    (hd : IsDeltaMap l g) :
    letI := DeltaRing.tensorProduct l hs hc
    letI := DeltaRing.adicCompletion (show (l : U) ∈ J from Ideal.mem_span_singleton_self _)
    ∃! k : W →ₐ[S] Z, IsDeltaMap l k.toRingHom ∧ ∀ x, k (j (i x)) = g x := by
  let := DeltaRing.tensorProduct l hs hc
  let := ((algebraMap S Z).comp (algebraMap T S)).toAlgebra
  let f : S →ₐ[T] Z := { toRingHom := algebraMap S Z, commutes' := fun _ => rfl }
  let g' : C →ₐ[T] Z := { toRingHom := g, commutes' := hg }
  let t := Algebra.TensorProduct.productMap f g'
  have ht : IsDeltaMap l t.toRingHom := isDeltaMap_productMap hs hc (f := f) (g := g') hZ hd
  have hL (x : S) : t (algebraMap S U x) = algebraMap S Z x :=
    Algebra.TensorProduct.productMap_left_apply f g' x
  have hR (x : C) : t (i x) = g x := Algebra.TensorProduct.productMap_right_apply f g' x
  have hmap : (J).map t.toRingHom ≤ Ideal.span {(l : Z)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hp : (l : U) ∈ J := Ideal.mem_span_singleton_self _
  let := DeltaRing.adicCompletion hp
  obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := deltaCompletionLift (Submodule.fg_span_singleton _) hp t.toRingHom ht hmap
  let a : W →ₐ[S] Z :=
    { toRingHom := k
      commutes' := fun x => by
        rw [IsScalarTower.algebraMap_apply S U W]
        exact (RingHom.congr_fun hk' _).trans (hL x) }
  refine ⟨a, ⟨hk, fun x => (RingHom.congr_fun hk' _).trans (hR x)⟩, ?_⟩
  rintro b ⟨hb, hx⟩
  have he : b.toRingHom.comp j = t.toRingHom := by
    apply Algebra.TensorProduct.ringHom_ext
    · apply RingHom.ext
      intro s
      change b (j (algebraMap S U s)) = t (algebraMap S U s)
      rw [← IsScalarTower.algebraMap_apply S U W, b.commutes, hL]
    · exact RingHom.ext fun x => (hx x).trans (hR x).symm
  exact AlgHom.ext fun x => RingHom.congr_fun (hu b.toRingHom ⟨hb, he⟩) x

end Tensor

variable {p : Nat.Primes} [Fact p.val.Prime] {T S : Type u} [CommRing T] [CommRing S]
    [DeltaRing p.val T] [DeltaRing p.val S] {H : Ideal T} {K : Ideal S}
    {R : CommAlgCat.{u} (T ⧸ H)} {Y : CommAlgCat.{u} (S ⧸ K)}
    {b : T →+* S} {I : Type u} {v : I → R}

namespace Change

local notation:max "pI" B:arg => Ideal.span {(p.val : B)}
local notation:max "extM" A:arg => Functor.obj (ModuleCat.extendScalars b) (ModuleCat.of T A)

variable (F : Change p b R Y)

/-- Compatibility of a representing ring after scalar extension, including
the mod p test on the underlying linear map. -/
@[expose] def Extended (M : Model p v) (L : Model p (F.u ∘ v)) (i : M.ring →+* L.ring)
    (l : extM M.ring ⟶ ModuleCat.of S L.ring) : Prop :=
  F.Over M.point L.point i ∧ (∀ a, i (M.x a) = L.x a) ∧
  (∀ x : M.ring, l ((1 : S) ⊗ₜ[T,b] x) = i x) ∧ IsIso ((scalarReduction (p.val : S)).map l)

private theorem represent_tensor (M : Model p v)
    (W : CommAlgCat.{u} S) (Z : RelativeMark p Y W)
    (i : M.ring →+* W) (hi : F.Over M.point Z i)
    (l : extM M.ring ⟶ ModuleCat.of S W)
    (hl : ∀ x : M.ring, l ((1 : S) ⊗ₜ[T,b] x) = i x)
    (hr : IsIso ((scalarReduction (p.val : S)).map l))
    (hu : ∀ (Q : CommAlgCat.{u} S) (A : RelativeMark p Y Q) (g : M.ring →+* Q),
      F.Over M.point A g → ∃! f : W ⟶ Q,
        (∀ x, f.hom (Z.delta.delta x) = A.delta.delta (f.hom x)) ∧ ∀ x, f.hom (i x) = g x) :
    ∃ (L : Model p (F.u ∘ v)) (j : M.ring →+* L.ring) (k : extM M.ring ⟶ ModuleCat.of S L.ring),
      F.Extended M L j k := by
  have hx (a) : Ideal.Quotient.mk _ (i (M.x a)) = Z.mark (F.u (v a)) :=
    (hi.2.2 _ _ (M.residue a).symm).symm
  suffices h : ∀ (Q : CommAlgCat.{u} S) (A : RelativeMark p Y Q) (t : I → Q),
      (∀ a, Ideal.Quotient.mk _ (t a) = A.mark (F.u (v a))) →
      ∃! f : W ⟶ Q, Respects Z A f ∧ ∀ a, f.hom (i (M.x a)) = t a from
    ⟨⟨W, Z, i ∘ M.x, hx, h⟩, i, l, hi, fun _ => rfl, hl, hr⟩
  intro Q A t ht
  obtain ⟨g, ⟨hg, hgt⟩, hg'⟩ := F.transfer M A t ht
  obtain ⟨f, ⟨hf, hfi⟩, hf'⟩ := hu Q A g hg
  have hfg : f.hom.toRingHom.comp i = g := RingHom.ext hfi
  refine ⟨f, ⟨F.descend hi f hf (hfg.symm ▸ hg), fun a => (hfi _).trans (hgt a)⟩, ?_⟩
  rintro k ⟨hk, hkt⟩
  exact hf' k ⟨hk.1, RingHom.congr_fun (hg' _ ⟨hi.post hk, hkt⟩)⟩

/-- Boundedness gives actual completeness at the prime for a relative
mark over the crystalline prism. -/
theorem complete {Q : CommAlgCat.{u} S} (A : RelativeMark p Y Q) (hK : K = pI S) :
    IsAdicComplete (pI Q) Q := by
  let := A.delta
  have he : A.prism.ideal = pI Q := by
    rw [A.ideal_eq, hK, Ideal.map_span, Set.image_singleton, map_natCast]
  have h := boundedPrism_complete A.prism A.bounded ⟨_, he⟩
  rwa [he, sup_idem] at h

private theorem flat_completion [IsNoetherianRing S] {U : Type u} [CommRing U] [Algebra S U]
    [Module.Flat S U] (n : ℕ) :
    Module.Flat S (AdicCompletion (Ideal.span {(n : U)}) U) := by
  have hf := adicCompletion_flat_of_flatAt (U := U) (Ideal.span {(n : S)}) fun q _ _ =>
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat S U)).comp
      (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat U (Localization.AtPrime q)))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hf

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For a flat term the
p-completion of its tensor product represents the base changed lifts.
The structural map of this prism is the completion map on modules. -/
theorem tensor [IsNoetherianRing S] (P : Prism p.val S) (hb : P.IsBounded)
    (hP : P.ideal = K) (hK : K = pI S) (M : Model p v) (hM : Module.Flat T M.ring) :
    ∃ (L : Model p (F.u ∘ v)) (j : M.ring →+* L.ring) (k : extM M.ring ⟶ ModuleCat.of S L.ring),
      F.Extended M L j k := by
  let := b.toAlgebra
  let := M.point.delta
  let U := S ⊗[T] M.ring
  let J := pI U
  let W := AdicCompletion J U
  let j := algebraMap U W
  let i := (Algebra.TensorProduct.includeRight (R := T) (A := S) (B := M.ring)).toRingHom
  have hs : IsDeltaMap p.val (algebraMap T S) := F.delta
  have hc : IsDeltaMap p.val (algebraMap T M.ring) := ⟨fun a => (M.point.delta_base a).symm⟩
  let := DeltaRing.tensorProduct p.val hs hc
  have hp : (p.val : U) ∈ J := Ideal.mem_span_singleton_self _
  let d := DeltaRing.adicCompletion hp
  let : DeltaRing p.val W := d
  have hj : IsDeltaMap p.val j := ⟨fun x => (delta_adicCompletion_algebraMap hp x).symm⟩
  have hd : IsDeltaMap p.val (algebraMap S W) := by
    rw [IsScalarTower.algebraMap_eq S U W]
    exact hj.comp (isDeltaMap_includeLeft_tensorProduct hs hc)
  have hi : IsDeltaMap p.val (j.comp i) := hj.comp (isDeltaMap_includeRight_tensorProduct hs hc)
  have hf : Module.Flat S U := Module.Flat.baseChange _ _ _
  have hw : Module.Flat S W := flat_completion p.val
  have hwc : IsAdicComplete (pI W ⊔ P.ideal.map (algebraMap S W)) W := by
    rw [hP, hK, Ideal.map_span, Set.image_singleton, map_natCast, sup_idem]
    have h : IsAdicComplete (J.map j) W :=
      (IsAdicComplete.map_algebraMap_iff J W).mpr (AdicCompletion.isAdicComplete
        (Submodule.fg_span_singleton _))
    simpa only [J, Ideal.map_span, Set.image_singleton, map_natCast] using h
  obtain ⟨Q, hQ, he⟩ := boundedPrism_of_flat_deltaMap P hb (algebraMap S W)
    (RingHom.flat_algebraMap_iff.mpr hw) hd hwc
  have hbase (t) : j (i (algebraMap T M.ring t)) = algebraMap S W (b t) := by
    rw [IsScalarTower.algebraMap_apply S U W]
    exact congrArg j (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := S)
      («B» := M.ring) (R := T) t).symm
  obtain ⟨Z, hz, hi'⟩ := F.point M.point (CommAlgCat.of S W) Q hQ (he.trans
    (congrArg (fun J => Ideal.map (algebraMap S W) J) hP)) hd (j.comp i) hbase hi.map_delta
  let l : extM M.ring ⟶ ModuleCat.of S W :=
    ModuleCat.ofHom (X := U) (Y := W) (IsScalarTower.toAlgHom S U W).toLinearMap
  have hl : IsIso ((scalarReduction (p.val : S)).map l) := reduction_iso (U := U) (S := S) p.val
  apply F.represent_tensor M (CommAlgCat.of S W) Z (j.comp i) hi' l (fun _ => rfl) hl
  intro E A g hg
  let := A.delta
  have := complete A hK
  have hA : IsDeltaMap p.val (algebraMap S E) := ⟨fun x => (A.delta_base x).symm⟩
  obtain ⟨a, ⟨ha, hax⟩, hu⟩ := tensor_lift hs hc hA g hg.1 ⟨hg.2.1⟩
  rw [hz]
  exact ⟨CommAlgCat.ofHom a, ⟨ha.map_delta, hax⟩,
    fun z h => CommAlgCat.hom_ext (hu z.hom ⟨⟨h.1⟩, h.2⟩)⟩

end Change
end Masullo.ADIV.Interpolation.CrystallinePullback
