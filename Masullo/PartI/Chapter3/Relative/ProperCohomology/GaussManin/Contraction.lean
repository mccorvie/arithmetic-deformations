module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Kernel
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! Complete I.3.5.5.2, p. 109. Contraction after projection identifies
the first graded piece of the base filtration with the relative complex
in the frame basis. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal Limits MvPolynomial
open Affine.ClassicalCech (complete completeMap)
open scoped Simplicial
open KaehlerDifferential
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
variable {E E' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," n "]" =>
  MvPolynomial (Fin (n + 1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" V "," n "]" => DividedPowerEnvelope.object (ordinary F V ⦋n⦌)
local notation "Ω[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential ℤ ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X[" E "," n "]" =>
  (Functor.obj (Functor.obj (specialNerve F) E) ⦋n⦌ : CommAlgCat R)

open exteriorPower (ιMulti)
variable (E) (n : ℕ)
local notation "Ωr[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))

section

variable {B M N : Type} [CommRing B] [AddCommGroup M] [Module B M]
  [AddCommGroup N] [Module B N] (p : M →ₗ[B] N) (u : M →ₗ[B] B)

private def contract : (⋀[B]^(n+1) M) →ₗ[B] (⋀[B]^n N) :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.alternatizeUncurryFin (u.smulRight ((ιMulti B n).compLinearMap p)))

private theorem contract_wedge (b : M) (hb : p b = 0) (y : ⋀[B]^n M) :
    contract n p u (leftWedge n b y) = u b • exteriorPower.map n p y := by
  suffices h : (contract n p u).comp (leftWedge n b) = u b • exteriorPower.map n p from
    LinearMap.congr_fun h y
  refine LinearMap.ext_on (exteriorPower.ιMulti_span B n M) ?_
  rintro _ ⟨v,rfl⟩
  rw [LinearMap.comp_apply, contract, leftWedge_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Finset.sum_eq_zero, add_zero]
  · rw [Fin.val_zero, pow_zero, one_smul, LinearMap.smulRight_apply,
      smul_apply, AlternatingMap.compLinearMap_apply, Fin.cons_zero,
      LinearMap.smul_apply, exteriorPower.map_apply_ιMulti]
    rfl
  · intro j _
    rw [LinearMap.smulRight_apply, smul_apply, AlternatingMap.compLinearMap_apply]
    refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ ?_)
    have : NeZero n := ⟨Nat.ne_of_gt (Fin.pos j)⟩
    apply AlternatingMap.map_coord_zero _ 0
    simp only [Fin.removeNth, Fin.succ_succAbove_zero, Fin.cons_zero, hb]

end

/-- Choose duals to the base frame in the split transitivity sequence.
Only their values on the frame matter on the first filtered piece. -/
private def dual (i : Fin d) : Ω[E.obj⁄ℤ] →ₗ[E.obj] E.obj :=
  (frame_split F E).choose_spec.choose i

/-- Coefficient of a leading base differential after forgetting all other
base differentials. The restriction to one-base forms is canonical. -/
def component (i : Fin d) : Ω[E,n+1] →ₗ[E.obj] Ωr[E,n] :=
  contract n (KaehlerDifferential.map ℤ R E.obj E.obj) (dual F E i)

theorem component_dt (i j : Fin d) (z : Ω[E,n]) :
    component F E n i (dt F n E j z) = if j = i then project n E z else 0 := by
  have hz : KaehlerDifferential.map ℤ R E.obj E.obj (D ℤ E.obj (scalar F E (X j))) = 0 := by
    rw [map_D, Algebra.algebraMap_self, RingHom.id_apply, scalar, RingHom.comp_apply,
      Derivation.map_algebraMap]
  refine (contract_wedge n _ (dual F E i) _ hz z).trans ?_
  rw [dual, (frame_split F E).choose_spec.choose_spec.2.1 i j]
  split
  · exact one_smul _ _
  · exact zero_smul _ _

theorem component_baseWedge (i : Fin d) (w : Fin d → Ω[E,n]) :
    component F E n i (baseWedge F E n w) = project n E (w i) := by
  rw [baseWedge_apply, map_sum]
  simp only [component_dt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]


/-- Paper: Complete I.3.5.5.2, p. 109. In positive degree F² comprises
sums of leading base differentials wedged with one-base forms. -/
@[expose] def second : Submodule E.obj Ω[E,n+1] :=
  Submodule.map (baseWedge F E n)
    (LinearMap.ker (LinearMap.pi fun i : Fin d => (project n E).comp (LinearMap.proj i)))

theorem mem_second (x : Ω[E,n+1]) : x ∈ second F E n ↔
    project (n+1) E x = 0 ∧ ∀ i, component F E n i x = 0 := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨project_baseWedge F E n w, fun i =>
      (component_baseWedge F E n i w).trans (congrFun (LinearMap.mem_ker.mp hw) i)⟩
  · rintro ⟨hx,h⟩
    obtain ⟨w,rfl⟩ := (project_kernel F E n x).mp hx
    exact ⟨w, LinearMap.mem_ker.mpr (funext fun i =>
      (component_baseWedge F E n i w).symm.trans (h i)), rfl⟩

/-- The ordinary differential descends under the absolute-to-relative projection. -/
theorem project_d (x : Ω[E,n]) :
    project (n+1) E (deRhamDifferential (A := ℤ) n x) =
      deRhamDifferential (A := R) n (project n E x) := by
  suffices h : (project (n+1) E).restrictScalars ℤ ∘ₗ deRhamDifferential (A := ℤ) n =
      (deRhamDifferential (A := R) (B := E.obj) n).restrictScalars ℤ ∘ₗ
        (project n E).restrictScalars ℤ from LinearMap.congr_fun h x
  refine LinearMap.ext_on (span_range_smul_ιMulti_eq_top (R := ℤ)
    (D ℤ E.obj) (span_range_derivation ℤ E.obj) n) ?_
  rintro _ ⟨a,rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, project,
    deRhamDifferential_smul_ιMulti_D, map_smul, exteriorPower.map_apply_ιMulti,
    Function.comp_def, map_D, Algebra.algebraMap_self, RingHom.id_apply]

/-- The component of a one-base form is independent of all choices of duals
and the shifted differential is the negative of the relative differential. -/
theorem component_d (i : Fin d) (x : Ω[E,n+1]) (hx : project (n+1) E x = 0) :
    component F E (n+1) i (deRhamDifferential (A := ℤ) (n+1) x) =
      -deRhamDifferential (A := R) n (component F E n i x) := by
  obtain ⟨w,rfl⟩ := (project_kernel F E n x).mp hx
  rw [d_baseWedge, map_neg, component_baseWedge, component_baseWedge, project_d]

theorem d_second (x : Ω[E,n+1]) (hx : x ∈ second F E n) :
    deRhamDifferential (A := ℤ) (n+1) x ∈ second F E (n+1) := by
  obtain ⟨h,k⟩ := (mem_second F E n x).mp hx
  apply (mem_second F E (n+1) _).mpr
  constructor
  · rw [project_d, h, map_zero]
  · intro i
    rw [component_d F E n i _ h, k, map_zero, neg_zero]

/-- Every list of relative forms is represented by the components of a
one-base form. Together with mem_second this describes F¹/F². -/
theorem components_onto (w : Fin d → Ωr[E,n]) :
    ∃ x : Ω[E,n+1], project (n+1) E x = 0 ∧ ∀ i, component F E n i x = w i := by
  choose v hv using fun i => project_surjective E n (w i)
  exact ⟨_,project_baseWedge F E n v,fun i => (component_baseWedge F E n i v).trans (hv i)⟩

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
