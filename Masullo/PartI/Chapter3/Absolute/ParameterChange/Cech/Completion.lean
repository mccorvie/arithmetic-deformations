module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Action
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Extension of semilinearity from the polynomial base to its completion. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech
open CategoryTheory Masullo.ADII.Affine ToricPresentation
open scoped Pointwise
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span {(h : S)}
local notation "Sh" => AdicCompletion Ih S
local notation "ι" => algebraMap S Sh

private theorem qPow_h (b : ℤ) : ι h ∣ qPow b (ι h) := by
  let J := Ideal.span {ι h}
  let π := Ideal.Quotient.mk J
  obtain ⟨u, hu⟩ := qPow_X b
  have hπ : Units.map π.toMonoidHom u.unit = 1 := by
    apply Units.ext
    change π (ι Polynomial.X) = 1
    rw [← sub_eq_zero, ← map_one π, ← map_sub, ← map_one ι, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have he : Units.map π.toMonoidHom (u.unit ^ b) = 1 := by rw [map_zpow, hπ, one_zpow]
  change π (qPow b (ι h)) = 0
  erw [show ι h = ι Polynomial.X - 1 from (map_sub ι Polynomial.X 1).trans (by rw [map_one]),
    map_sub, map_one, hu,
    map_sub, map_one, sub_eq_zero]
  exact congrArg Units.val he

private theorem approximate (s : Sh) (m : ℕ) :
    ∃ r : S, ∃ z : Sh, s = ι r + ι (h ^ m) * z := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval Ih S m s)
  have hm : s - ι r ∈ (Ih ^ m • ⊤ : Submodule S Sh) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (hr.symm.trans (AdicCompletion.eval_of Ih S m r).symm)
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hm
  obtain ⟨z, _, hz⟩ := hm
  exact ⟨r, z, by rw [← Algebra.smul_def, hz, add_sub_cancel]⟩

variable (b : ℤ) (M : ModuleCat.{0} S)
local notation "N" => AdicCompletion Ih M
local notation "W" => ModuleCat.restrictScalars (qPow b)
local notation "V" => ModuleCat.restrictScalars (RingHom.comp (qPow b) ι)

private theorem semilinear (f : N →+ N)
    (hf : ∀ (r : S) (x : N), f (ι r • x) = qPow b (ι r) • f x) (s : Sh) (x : N) :
    f (s • x) = qPow b s • f x := by
  have : IsAdicComplete Ih N :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  apply (IsHausdorff.eq_iff_smodEq (I := Ih)).mpr
  intro m
  obtain ⟨r, z, rfl⟩ := approximate s m
  obtain ⟨a, ha⟩ := qPow_h b
  have hp : qPow b (ι (h ^ m)) = ι (h ^ m) * a ^ m := by
    rw [map_pow, map_pow, ha, mul_pow]
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨a ^ m • (f (z • x) - qPow b z • f x), Submodule.mem_top, ?_⟩
  rw [add_smul, mul_smul, map_add, hf, hf, hp, map_add, map_mul, hp, add_smul, mul_smul,
    add_sub_add_left_eq_sub, mul_smul, mul_smul, ← smul_sub, ← smul_sub]
  exact (algebraMap_smul Sh (h ^ m) (a ^ m • (f (z • x) - qPow b z • f x))).symm

/-- Transport a map with polynomial scalar restriction across the
bijective completion unit. The resulting map respects all scalars in Ŝ. -/
def completeMap (hc : Function.Bijective (AdicCompletion.of Ih M))
    (f : M ⟶ (V).obj (hCompletion.obj M)) :
    hCompletion.obj M ⟶ (W).obj (hCompletion.obj M) := by
  let e := LinearEquiv.ofBijective _ hc
  let g : N →+ N := f.hom.toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom
  have hg (r : S) (x : N) : g (ι r • x) = qPow b (ι r) • g x := by
    rw [algebraMap_smul]
    change f (e.symm (r • x)) = (r • f (e.symm x) : (V).obj (hCompletion.obj M))
    rw [map_smul, map_smul]
  exact ModuleCat.ofHom (X := hCompletion.obj M) (Y := (W).obj (hCompletion.obj M))
    { toFun := g
      map_add' := map_add g
      map_smul' := semilinear b M g hg }

theorem completeMap_of (hc : Function.Bijective (AdicCompletion.of Ih M))
    (f : M ⟶ (V).obj (hCompletion.obj M)) (x : M) :
    completeMap b M hc f (AdicCompletion.of Ih M x) = f x := by
  let e := LinearEquiv.ofBijective _ hc
  exact congrArg f (e.symm_apply_apply x)

end Masullo.ADII.Scholze.QPowerCech
