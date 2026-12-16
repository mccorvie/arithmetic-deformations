module

public import TauCeti.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.Maps

/-! Invariance under completing before a change of scalars in II.3.8.4.1. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open scoped TensorProduct

universe u

local notation:max "m(" R "," p ")" => Ideal.span {((p : ℕ) : R)}
local notation:max "hat(" R "," p ")" => AdicCompletion m(R,p) R

variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]

/-- A ring map inducing an equivalence on tests against p-adically complete rings. -/
@[expose] public def CompleteTests (p : ℕ) (f : R →+* S) : Prop :=
  ∀ (D : Type u) [CommRing D] [IsAdicComplete m(D,p) D] (g : R →+* D),
    ∃! k : S →+* D, k.comp f = g

variable (p : ℕ)

private theorem maps_prime (g : R →+* S) :
    Ideal.map g m(R,p) ≤ m(S,p) := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

public theorem completion_tests :
    CompleteTests p (algebraMap R hat(R,p)) := by
  intro D _ _ g
  let e := AdicCompletion.liftOfComplete g (maps_prime p g)
  have he : e.comp (algebraMap R hat(R,p)) = g :=
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap g _)
  refine ⟨e, he, fun k hk => AdicCompletion.ringHom_ext (J := m(D,p))
    (Submodule.fg_span_singleton _) ?_ ?_ (hk.trans he.symm)⟩
  all_goals
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact maps_prime _ _

/-- Before extending scalars to a second ring one can replace the first
ring by a ring with the same complete tests. -/
public theorem tensor_tests [Algebra B C] [Algebra B R] [Algebra B S]
    (f : R →ₐ[B] S) (hf : CompleteTests p f.toRingHom) :
    CompleteTests p (Algebra.TensorProduct.map (AlgHom.id B C) f).toRingHom := by
  intro D _ _ g
  let c := g.comp (algebraMap C (C ⊗[B] R))
  let := c.toAlgebra
  let := (c.comp (algebraMap B C)).toAlgebra
  let : IsScalarTower B C D := IsScalarTower.of_algebraMap_eq' rfl
  let g' : C ⊗[B] R →ₐ[C] D := { g with commutes' := fun _ => rfl }
  let i := Algebra.TensorProduct.includeRight (R := B) (A := C) (B := R)
  let j := Algebra.TensorProduct.includeRight (R := B) (A := C) (B := S)
  let F := Algebra.TensorProduct.map (AlgHom.id B C) f
  have he (x : R) : F (i x) = j (f x) := by
    change F (1 ⊗ₜ[B] x) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hc (x : C) : F (algebraMap C (C ⊗[B] R) x) = algebraMap C (C ⊗[B] S) x := by
    change F (x ⊗ₜ[B] 1) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  obtain ⟨k, hk, hu⟩ := hf D (g.comp i.toRingHom)
  have hk' (x : B) : k (algebraMap B S x) = algebraMap B D x := by
    rw [← f.commutes]
    exact (RingHom.congr_fun hk _).trans (((g'.restrictScalars B).comp i).commutes x)
  let k' : S →ₐ[B] D := { k with commutes' := hk' }
  let w := AlgHom.liftEquiv B C S D k'
  have hw (x : S) : w (j x) = k x :=
    (AlgHom.liftEquiv_tmul k' 1 x).trans (one_smul _ _)
  let F' : C ⊗[B] R →ₐ[C] C ⊗[B] S := { toRingHom := F.toRingHom, commutes' := hc }
  have h : w.comp F' = g' := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro r
    exact (congrArg w (he r)).trans ((hw _).trans (RingHom.congr_fun hk r))
  refine ⟨w.toRingHom, congrArg AlgHom.toRingHom h, fun z hz => ?_⟩
  have hz' (x : C ⊗[B] R) : z (F x) = g x := RingHom.congr_fun hz x
  have hzc (x : C) : z (algebraMap C (C ⊗[B] S) x) = algebraMap C D x :=
    (congrArg z (hc x).symm).trans (hz' _)
  let z' : C ⊗[B] S →ₐ[C] D := { z with commutes' := hzc }
  have hzj : z.comp j.toRingHom = k :=
    hu _ (RingHom.ext fun r => (congrArg z (he r).symm).trans (hz' (i r)))
  have ez : z' = w := Algebra.TensorProduct.ext_ring
    (AlgHom.ext fun s => (RingHom.congr_fun hzj s).trans (hw s).symm)
  exact congrArg AlgHom.toRingHom ez


variable {p}

public theorem CompleteTests.ext {f : R →+* S} (hf : CompleteTests p f)
    {D : Type u} [CommRing D] [IsAdicComplete m(D,p) D]
    {a b : S →+* D} (h : a.comp f = b.comp f) : a = b :=
  (hf D (b.comp f)).unique h rfl

private theorem hat_complete (R : Type u) [CommRing R] (p : ℕ) :
    IsAdicComplete m(hat(R,p),p) hat(R,p) := by
  have h : IsAdicComplete (Ideal.map (algebraMap R hat(R,p)) m(R,p)) hat(R,p) := (IsAdicComplete.map_algebraMap_iff m(R,p) hat(R,p)).mpr
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h

/-- The two orders of scalar extension and completion have the same
completed ring, with specified behaviour on the original elements. -/
public theorem CompleteTests.equiv {f : R →+* S} (hf : CompleteTests p f) :
    ∃ e : hat(R,p) ≃+* hat(S,p), ∀ r,
      e (algebraMap R hat(R,p) r) = algebraMap S hat(S,p) (f r) := by
  have := hat_complete R p
  have := hat_complete S p
  let i := algebraMap R hat(R,p)
  let j := algebraMap S hat(S,p)
  obtain ⟨a, ha, _⟩ := completion_tests p hat(S,p) (j.comp f)
  obtain ⟨b, hb, _⟩ := hf hat(R,p) i
  obtain ⟨c, hc, _⟩ := completion_tests p hat(R,p) b
  have hx (r : R) : a (i r) = j (f r) := RingHom.congr_fun ha r
  have hy (s : S) : c (j s) = b s := RingHom.congr_fun hc s
  have hz (r : R) : b (f r) = i r := RingHom.congr_fun hb r
  have hca : c.comp a = RingHom.id _ := by
    apply (completion_tests p).ext
    refine RingHom.ext fun r => ?_
    change c (a (i r)) = i r
    rw [hx, hy, hz]
  have hac : a.comp c = RingHom.id _ := by
    apply (completion_tests p).ext
    apply hf.ext
    refine RingHom.ext fun r => ?_
    change a (c (j (f r))) = j (f r)
    rw [hy, hz, hx]
  exact ⟨{ a with invFun := c, left_inv := RingHom.congr_fun hca, right_inv := RingHom.congr_fun hac }, hx⟩

end Masullo.ADIV.Interpolation.NearbyCycles
