module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD.Colimit
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-! Complete (I.3.5.4.1–2), p. 106. A moving label can evaluate to a
base element. We check that its variable remains distinct from all base
scalars *after* reduction, for a nonzero smooth algebra. Rationalization
is used only to test equality of polynomial coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory Crystalline
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E : (smoothAlgebras R).FullSubcategory}
local notation "A₀" => MvPolynomial (Fin d) ℤ

open Limits MvPolynomial
open scoped TensorProduct

section

open DividedPowers
open scoped Pointwise

private theorem separated {T : Type} [CommRing T] [Algebra ℚ T] [IsDomain T]
    [IsNoetherianRing T] {I : Ideal T} (hI : I ≠ ⊤) (γ : DividedPowers I)
    {D : DividedPowerRing.{0}} (g : D ⟶ DividedPowerRing.of T I γ)
    (x y : D) (hxy : (pdSystem D.dividedPowers).of x = (pdSystem D.dividedPowers).of y) :
    g.toRingHom x = g.toRingHom y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  suffices g.toRingHom (x - y) ∈ (⨅ n : ℕ, I ^ n) by
    rwa [Ideal.iInf_pow_eq_bot_of_isDomain I hI, Ideal.mem_bot] at this
  apply Ideal.mem_iInf.mpr
  intro n
  have hx : x - y ∈ (pdSystem D.dividedPowers).level n :=
    Ideal.Quotient.eq.mp (congrArg (fun z : (pdSystem D.dividedPowers).limit => z.val n) hxy)
  have hg : g.toRingHom (x - y) ∈ (pdSystem γ).level n := pd_le g.isDPMorphism n hx
  change g.toRingHom (x - y) ∈ ((n.factorial : T) • γ.pdFiltration n : Ideal T) at hg
  rw [γ.pdFiltration_eq_pow] at hg
  exact Submodule.smul_le_self_of_tower _ _ hg

private theorem detect {B T : Type} [CommRing B] [IsDomain B] [CharZero B]
    [IsNoetherianRing B] [CommRing T] [Module.Flat ℤ T] [Nontrivial T]
    (ε : B →+* T) (D : DividedPowerRing.{0}) (k : B →+* D)
    (lift : ∀ (L : DividedPowerRing.{0}) (p : B →+* L), (RingHom.ker ε).map p ≤ L.ideal →
      ∃! g : D ⟶ L, ∀ x, g (k x) = p x) :
    Function.Injective ((pdSystem D.dividedPowers).of.comp k) := by
  classical
  let M := Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)
  have hM : M ≤ nonZeroDivisors B :=
    map_le_nonZeroDivisors_of_injective (algebraMap ℤ B) Int.cast_injective le_rfl
  let : Algebra B (ℚ ⊗[ℤ] B) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization M (ℚ ⊗[ℤ] B) := inferInstance
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (ℚ ⊗[ℤ] B) hM
  have := IsLocalization.isNoetherianRing M (ℚ ⊗[ℤ] B) inferInstance
  have : Nontrivial (ℚ ⊗[ℤ] T) := (Module.Flat.tensorProduct_mk_injective ℤ T ℚ).nontrivial
  let i := algebraMap B (ℚ ⊗[ℤ] B)
  let I := RingHom.ker (rationalMap ε).toRingHom
  let γ := RatAlgebra.dividedPowers I
  have hi : (RingHom.ker ε).map i ≤ I := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => RingHom.mem_ker.mpr ?_
    change rationalMap ε ((1 : ℚ) ⊗ₜ[ℤ] x) = 0
    rw [rationalMap, Algebra.TensorProduct.map_tmul]
    change _ ⊗ₜ[ℤ] ε x = _
    rw [RingHom.mem_ker.mp hx, TensorProduct.tmul_zero]
  obtain ⟨g, hg, _⟩ := lift (.of _ I γ) i hi
  intro x y he
  exact IsLocalization.injective (ℚ ⊗[ℤ] B) hM ((hg x).symm.trans
    ((separated (RingHom.ker_ne_top _) γ g (k x) (k y) he).trans (hg y)))

end

/-- Over a nonzero smooth algebra the relative polynomial ring still
embeds in its factorially completed PD envelope. -/
theorem pdCoefficient_injective [Nontrivial E.obj] (V : generators F E) (a : SimplexCategory) :
    Function.Injective (pdCoefficient F V a) := by
  have := smooth_int F E
  exact detect (evaluation₀ F V a) (ordinary F V a).object
    (ordinary F V a).algebraMap.toRingHom (ordinary_lift_unique F V a)

/-- Distinct polynomials at a fixed stage stay distinct after all
enlargements of the finite generating set. -/
theorem pdInclusion_coefficient_injective [Nontrivial E.obj] (V : generators F E)
    (a : SimplexCategory) :
    Function.Injective (fun p => pdInclusion F V a (pdCoefficient F V a p)) := by
  let := generators_filtered F E
  let hc := isColimitOfPreserves (forget CommRingCat) (colimit.isColimit (pdStages F E a))
  intro p q he
  obtain ⟨W, u, v, hu⟩ : ∃ (W : generators F E) (u v : V ⟶ W),
      (pdStages F E a).map u (pdCoefficient F V a p) =
        (pdStages F E a).map v (pdCoefficient F V a q) :=
    (Types.FilteredColimit.isColimit_eq_iff _ hc).mp he
  rw [Subsingleton.elim v u] at hu
  let w : ∀ x ∈ V.val, x ∈ W.val := fun _ hx => leOfHom u hx
  have hr := (pdCoefficient_injective F W a)
    ((completeMap_coefficient F (𝟙 E) V W w (𝟙 a) p).symm.trans
      (hu.trans (completeMap_coefficient F (𝟙 E) V W w (𝟙 a) q)))
  refine rename_injective (R := A₀) (fun jv : Fin (a.len + 1) × ↥V.val =>
    (jv.1, (⟨jv.2.val, leOfHom u jv.2.property⟩ : W.val))) ?_ hr
  intro x y hxy
  exact Prod.ext (congrArg (Prod.fst : Fin (a.len + 1) × ↥W.val → _) hxy)
    (Subtype.ext (congrArg (fun z : Fin (a.len + 1) × ↥W.val => z.2.val) hxy))

/-- For nonzero E, even a moving label with a base value stays distinct
from the entire completed base in the reduced finite envelope. -/
theorem stageSpecialize_Y_ne_base [Nontrivial E.obj] (V : generators F E) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : V.val) (t : (baseSystem d).limit) :
    stageSpecialize F V a (coefficient F V a (Y F V a j v)) ≠
      stageSpecialize F V a (stageBase F V a t) := by
  rw [stageSpecialize_Y, stageSpecialize_stageBase]
  intro he
  have hm := congrArg MvPolynomial.vars (pdCoefficient_injective F V a he)
  rw [vars_X, vars_C] at hm
  exact (Finset.singleton_nonempty _).ne_empty hm

/-- Both the vertex and the label are detected in the ordinary special
fibre, without any independence assumption on the labels. -/
theorem stageSpecialize_Y_eq_iff [Nontrivial E.obj] (V : generators F E) (a : SimplexCategory)
    (j k : Fin (a.len + 1)) (v w : V.val) :
    stageSpecialize F V a (coefficient F V a (Y F V a j v)) =
      stageSpecialize F V a (coefficient F V a (Y F V a k w)) ↔ j = k ∧ v = w := by
  rw [stageSpecialize_Y, stageSpecialize_Y, (pdCoefficient_injective F V a).eq_iff,
    X_injective.eq_iff, Prod.mk.injEq]

end Masullo.ADII.Scholze.RelativeNerve
