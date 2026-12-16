module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Natural

/-! Pullback of completed forms does not depend on presentations of smooth algebras. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open scoped TensorProduct
universe u

variable {k S R T U : Type u} [CommRing k] [CommRing S] [CommRing R] [CommRing T] [CommRing U]
    [Algebra k S] [Algebra k R] [Algebra k T] [Algebra k U] (n : ℕ)

local notation "F" X:arg => ⋀[X]^n (KaehlerDifferential k X)

private theorem on_forms (ρ : R →ₐ[k] T) (f g : F R →ₗ[k] F T)
    (hf : ∀ t x, f (t • x) = ρ t • f x) (hg : ∀ t x, g (t • x) = ρ t • g x)
    (h : ∀ v : Fin n → R, f (exteriorPower.ιMulti R n
      (fun i => KaehlerDifferential.D k R (v i))) = g (exteriorPower.ιMulti R n
      (fun i => KaehlerDifferential.D k R (v i)))) :
    f = g := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ Submodule.span R (exteriorPower.ιMulti R n ''
      {a | Set.range a ⊆ Set.range (KaehlerDifferential.D k R)}) := by
    rw [exteriorPower.ιMulti_span_of_span _ _ _ (KaehlerDifferential.span_range_derivation _ _)]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    choose w hw using fun i => hv (Set.mem_range_self i)
    rw [show v = (fun i => KaehlerDifferential.D k R (w i)) from (funext hw).symm]
    exact h w
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [hf, hg, ha]

/-- Ordinary exterior pullback preserves the identity. -/
public theorem pullForms_id :
    pullForms (AlgHom.id k R) n = LinearMap.id := by
  apply on_forms n (AlgHom.id k R) _ _ (pullForms_smul _ _) (fun _ _ => rfl)
  intro v
  rw [pullForms_apply]
  rfl

/-- Ordinary exterior pullback preserves composition. -/
public theorem pullForms_comp (ρ : R →ₐ[k] T) (σ : T →ₐ[k] U) :
    pullForms (σ.comp ρ) n = (pullForms σ n).comp (pullForms ρ n) := by
  apply on_forms n (σ.comp ρ) _ _ (pullForms_smul _ _) (fun t x => ?_)
  · intro v
    rw [LinearMap.comp_apply, pullForms_apply, pullForms_apply, pullForms_apply]
    rfl
  · rw [LinearMap.comp_apply, pullForms_smul, pullForms_smul]
    rfl

/-- Restriction on completed forms preserves the identity. -/
public theorem restrict_id (s : S) :
    restrict (AlgHom.id k R) n (Ideal.span {s}) = LinearMap.id := by
  apply completedTensor_ext s
  intro x
  rw [restrict_apply, pullForms_id]
  rfl

/-- Restriction on completed forms preserves composition. -/
public theorem restrict_comp (s : S) (ρ : R →ₐ[k] T) (σ : T →ₐ[k] U) :
    restrict (σ.comp ρ) n (Ideal.span {s}) =
      (restrict σ n (Ideal.span {s})).comp (restrict ρ n (Ideal.span {s})) := by
  apply completedTensor_ext s
  intro x
  rw [LinearMap.comp_apply, restrict_apply, restrict_apply, restrict_apply, pullForms_comp]
  rfl

end Masullo.ADIV.PrimeComparison.HodgeTateCup
