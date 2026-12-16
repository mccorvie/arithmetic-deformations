module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularCone
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionCone
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Reduction

/-! Complete II.3.8.4.1. Detect equivalences modulo m on an actual
square of integral complexes with regular presentations. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
universe u

open CategoryTheory Limits Preadditive LiftConstants HomologicalComplex CochainComplex
variable {C : Type*} [Category* C] [Abelian C] {m : ℕ}
open CochainComplex.mappingCone
variable {K L M N : CochainComplex C ℤ}
open PrimeComparison.FiniteFixed

/-- A commuting square with regular vertical presentations identifies
the derived reduction test with the ordinary quasi-isomorphism test. -/
public theorem reduction_iff (f : K ⟶ L) (g : M ⟶ N) (a : K ⟶ M) (b : L ⟶ N)
    (h : f ≫ b = a ≫ g) (ha : Presents m a) (hb : Presents m b) :
    QuasiIso ((reduction m).map f) ↔ QuasiIso g := by
  let S := ShortComplex.mk _ _ ha.zero
  let T := ShortComplex.mk _ _ hb.zero
  let u : S ⟶ T := {
    τ₁ := f
    τ₂ := f
    τ₃ := g
    comm₁₂ := by
      change f ≫ (m • 𝟙 _) = (m • 𝟙 _) ≫ f
      rw [comp_nsmul, nsmul_comp, Category.id_comp, Category.comp_id]
    comm₂₃ := h }
  have : QuasiIso (descShortComplex S) := quasiIso_descShortComplex ha.exact
  have : QuasiIso (descShortComplex T) := quasiIso_descShortComplex hb.exact
  have eq : (reduction m).map f ≫ descShortComplex T = descShortComplex S ≫ g :=
    map_descShortComplex S T u
  rw [← quasiIso_iff_comp_right _ (descShortComplex T), eq, quasiIso_iff_comp_left]


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
