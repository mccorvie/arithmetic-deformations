module

public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.DeltaRing.TensorProduct
import TauCeti.RingTheory.Ideal.Maps

/-! ADII Theorem 9.2.1, p. 24 and Complete Theorem I.3.5.3.1, p. 102.
Maps from a completed tensor product of δ-rings. We work with ring maps
and agreement on the base, so the target needs no auxiliary algebra structure. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti TauCeti.DeltaRing
open scoped TensorProduct

section Extension

variable {p : ℕ} {U T : Type*} [CommRing U] [CommRing T] [DeltaRing p U] [DeltaRing p T]
  {I : Ideal U} {J : Ideal T}

/-- The canonical map into the completion is a δ-map. -/
theorem delta_of (hp : (p : U) ∈ I) :
    letI := DeltaRing.adicCompletion hp
    IsDeltaMap p (algebraMap U (AdicCompletion I U)) := by
  let := DeltaRing.adicCompletion hp
  exact ⟨fun x => (delta_adicCompletion_algebraMap hp x).symm⟩

/-- A map out of the completion preserving the ideals commutes with δ if it
does on the dense subring. Approximation to order n+1 suffices at order n. -/
theorem delta_ext [IsHausdorff J T] (hI : I.FG) (hp : (p : U) ∈ I)
    (f : AdicCompletion I U →+* T)
    (hmap : I.map (algebraMap U _) ≤ J.comap f)
    (hf : IsDeltaMap p (f.comp (algebraMap U _))) :
    letI := DeltaRing.adicCompletion hp
    IsDeltaMap p f := by
  let := DeltaRing.adicCompletion hp
  let i := algebraMap U (AdicCompletion I U)
  have hp' : (p : AdicCompletion I U) ∈ I.map i := by
    rw [← map_natCast i]
    exact Ideal.mem_map_of_mem i hp
  have hpT : (p : T) ∈ J := by
    rw [← map_natCast f]
    exact hmap hp'
  refine ⟨congrFun (IsHausdorff.funext' J (f := fun x => f (delta p x))
    (g := fun x => delta p (f x)) fun n x => ?_)⟩
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hI (n + 1) x
  rw [Ideal.map_pow] at ha
  have h₁ := Ideal.map_mem_pow_of_le_comap f hmap (delta_sub_delta_mem_pow hp' ha)
  have h₂ := Ideal.map_mem_pow_of_le_comap f hmap ha
  rw [map_sub, ← (delta_of hp).map_delta] at h₁
  rw [map_sub] at h₂
  have he : f (algebraMap U _ (delta p a)) = delta p (f (algebraMap U _ a)) := hf.map_delta a
  rw [he] at h₁
  exact (Ideal.Quotient.eq.mpr h₁).trans
    (Ideal.Quotient.eq.mpr (delta_sub_delta_mem_pow hpT h₂)).symm

/-- Extension to a complete target commutes with δ, including in the
presence of p-torsion. -/
theorem delta_lift [IsAdicComplete J T] (hI : I.FG) (hp : (p : U) ∈ I)
    {f : U →+* T} (hf : IsDeltaMap p f) (hmap : I.map f ≤ J) :
    letI := DeltaRing.adicCompletion hp
    IsDeltaMap p (AdicCompletion.liftOfComplete f hmap) := by
  apply delta_ext hI hp _ (AdicCompletion.map_le_comap_liftOfComplete f hmap)
  have he : (AdicCompletion.liftOfComplete f hmap).comp (algebraMap U _) = f :=
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap f hmap)
  rwa [he]

end Extension

section Tensor

variable (R : Type*) [CommRing R] (p : ℕ) {A : Type*} [CommRing A] [Algebra R A]
  (ξ : A) (B : Type*) [CommRing B] [Algebra R B]

local notation "U" => A ⊗[R] B
local notation "i₁" => Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)
local notation "i₂" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B))

/-- The extension of (p,ξ) to the ordinary tensor product. -/
@[expose] def tensorIdeal : Ideal U := Ideal.span {(p : U), i₁ ξ}

local notation "I" => tensorIdeal R p ξ B
local notation "D" => AdicCompletion I U

/-- Coefficient map into the completed tensor. -/
@[expose] def left : A →+* D := (algebraMap U D).comp i₁

/-- The second factor map into the completed tensor. -/
@[expose] def right : B →+* D := (algebraMap U D).comp i₂

/-- The two factor maps agree on all scalars. -/
theorem balance :
    (left R p ξ B).comp (algebraMap R A) = (right R p ξ B).comp (algebraMap R B) := by
  rw [left, right, RingHom.comp_assoc, RingHom.comp_assoc,
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]

private theorem map_tensorIdeal {T : Type*} [CommRing T] (f : U →+* T) :
    (I).map f = Ideal.span {(p : T), f (i₁ ξ)} := by
  rw [tensorIdeal, Ideal.map_span, Set.image_pair, map_natCast]

/-- The completed tensor is complete for the extended ideal. -/
theorem complete : IsAdicComplete (Ideal.span {(p : D), left R p ξ B ξ}) D := by
  have hc : IsAdicComplete I D := AdicCompletion.isAdicComplete (Submodule.fg_span (Set.toFinite _))
  have hm := (IsAdicComplete.map_algebraMap_iff (S := D) I D).mpr hc
  have he : (I).map (algebraMap U D) = Ideal.span {(p : D), left R p ξ B ξ} := by
    exact map_tensorIdeal R p ξ B _
  rwa [he] at hm

variable {T : Type*} [CommRing T]

/-- Equality on the two factors detects equality on the whole completion,
with continuity following from the prescribed coefficient map. -/
theorem hom_ext (a : A →+* T) [IsHausdorff (Ideal.span {(p : T), a ξ}) T]
    {f g : D →+* T} (hf : f.comp (left R p ξ B) = a) (hg : g.comp (left R p ξ B) = a)
    (hr : f.comp (right R p ξ B) = g.comp (right R p ξ B)) : f = g := by
  have hmap (k : D →+* T) (hk : k.comp (left R p ξ B) = a) :
      (I).map (algebraMap U D) ≤ (Ideal.span {(p : T), a ξ}).comap k := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, map_tensorIdeal, ← hk]
    exact le_rfl
  apply AdicCompletion.ringHom_ext (Submodule.fg_span (Set.toFinite _)) (hmap f hf) (hmap g hg)
  exact Algebra.TensorProduct.ringHom_ext (hf.trans hg.symm) hr

variable [Fact p.Prime] [DeltaRing p R] [DeltaRing p A] [DeltaRing p B]

/-- The δ-structure obtained first on the tensor and then by completion. -/
@[expose, instance_reducible] def tensorDelta (hA : IsDeltaMap p (algebraMap R A))
    (hB : IsDeltaMap p (algebraMap R B)) : DeltaRing p D :=
  letI := DeltaRing.tensorProduct p hA hB
  DeltaRing.adicCompletion (show (p : U) ∈ I from Ideal.subset_span (Set.mem_insert _ _))

/-- Both maps into the completed tensor are δ-maps. -/
theorem delta_factors (hA : IsDeltaMap p (algebraMap R A))
    (hB : IsDeltaMap p (algebraMap R B)) :
    letI := tensorDelta R p ξ B hA hB
    IsDeltaMap p (left R p ξ B) ∧ IsDeltaMap p (right R p ξ B) := by
  let := DeltaRing.tensorProduct p hA hB
  let := tensorDelta R p ξ B hA hB
  have hd := delta_of (show (p : U) ∈ I from Ideal.subset_span (Set.mem_insert _ _))
  exact ⟨hd.comp (isDeltaMap_includeLeft_tensorProduct hA hB),
    hd.comp (isDeltaMap_includeRight_tensorProduct hA hB)⟩

/-- Compatible δ-maps from the factors into a (p,ξ)-complete target
extend uniquely to the (p,ξ)-completed tensor product. -/
theorem tensor_universal (hA : IsDeltaMap p (algebraMap R A))
    (hB : IsDeltaMap p (algebraMap R B)) [DeltaRing p T]
    (a : A →+* T) (b : B →+* T) (ha : IsDeltaMap p a) (hb : IsDeltaMap p b)
    (hab : a.comp (algebraMap R A) = b.comp (algebraMap R B))
    [IsAdicComplete (Ideal.span {(p : T), a ξ}) T] :
    letI := tensorDelta R p ξ B hA hB
    ∃! f : D →+* T, IsDeltaMap p f ∧ f.comp (left R p ξ B) = a ∧
      f.comp (right R p ξ B) = b := by
  let := DeltaRing.tensorProduct p hA hB
  let := tensorDelta R p ξ B hA hB
  let := (a.comp (algebraMap R A)).toAlgebra
  let l : A →ₐ[R] T := { a with commutes' := fun _ => rfl }
  let r : B →ₐ[R] T := { b with commutes' := fun x => RingHom.congr_fun hab.symm x }
  let m := (Algebra.TensorProduct.productMap l r).toRingHom
  have hm : IsDeltaMap p m := isDeltaMap_productMap hA hB (f := l) (g := r) ha hb
  have hl (x : A) : m (i₁ x) = a x := (congrArg (l x * ·) (map_one r)).trans (mul_one _)
  have hr (y : B) : m (i₂ y) = b y := (congrArg (· * r y) (map_one l)).trans (one_mul _)
  have hi : (I).map m ≤ Ideal.span {(p : T), a ξ} := by
    rw [tensorIdeal, Ideal.map_span, Set.image_pair, map_natCast, hl]
  let F := AdicCompletion.liftOfComplete m hi
  have hF : IsDeltaMap p F := delta_lift (Submodule.fg_span (Set.toFinite _))
    (Ideal.subset_span (Set.mem_insert _ _)) hm hi
  have h₁ : F.comp (left R p ξ B) = a :=
    RingHom.ext fun x => (AdicCompletion.liftOfComplete_algebraMap m hi (i₁ x)).trans (hl x)
  have h₂ : F.comp (right R p ξ B) = b :=
    RingHom.ext fun y => (AdicCompletion.liftOfComplete_algebraMap m hi (i₂ y)).trans (hr y)
  exact ⟨F, ⟨hF, h₁, h₂⟩, fun g hg =>
    hom_ext R p ξ B a hg.2.1 h₁ (hg.2.2.trans h₂.symm)⟩

end Tensor
end Masullo.ADII.Scholze.PeriodEnvelope
