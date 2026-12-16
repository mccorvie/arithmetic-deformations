module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcDetect
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericFunctor

/-! Complete II.3.8.4.1. A singleton arc cover sees the entire punctured
generic ring on a complete source with p-root closed image. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
universe u


open TauCeti CategoryTheory

variable {p : ℕ} [Fact p.Prime] {R S : CommRingCat.{u}}
local notation "W" => Localization.Away (p : R)
local notation "j" => algebraMap R (W)

/-- Injectivity also holds with the completions used by the generic site. -/
public theorem punctured [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsAdicComplete (Ideal.span {(p : S)}) S]
    (hc : (⊥ : Subalgebra R (W)).IsPRootClosed p)
    (hk : ∀ z : R, j z = 0 → (p : R) * z = 0)
    (f : R ⟶ S) (ha : IsArcAt p f.hom) :
    Function.Injective ((Big.punctured p).map f).hom := by
  obtain ⟨i, hi⟩ := Big.punctured_complete p R
  obtain ⟨v, hv⟩ := Big.punctured_complete p S
  let g := ((Big.punctured p).map f).hom
  let k := v.symm.toRingHom.comp (g.comp i.toRingHom)
  have h : Function.Injective k := by
    apply injective hc hk f.hom ha
    intro x
    change v.symm (g (i (j x))) = _
    rw [hi, ← v.symm_apply_apply (algebraMap S (Localization.Away (p : S)) (f.hom x)), hv]
    exact congrArg v.symm (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      ((Big.toPunctured p).naturality f).symm) x)
  intro a b he
  obtain ⟨a, rfl⟩ := i.surjective a
  obtain ⟨b, rfl⟩ := i.surjective b
  exact congrArg i (h (congrArg v.symm he))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
