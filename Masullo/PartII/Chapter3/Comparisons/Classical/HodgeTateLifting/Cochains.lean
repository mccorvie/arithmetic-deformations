module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.AdicCompletion.Basic
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Separated
import Mathlib.RingTheory.AdicCompletion.Functoriality
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Lifting in two adjacent degrees. All completeness assumptions are on the
source and cochains. We derive separatedness of cohomology from the
lifting of cocycles one degree earlier. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex

universe u

variable {S : Type u} [CommRing S] (K : CochainComplex (ModuleCat.{u} S) ℕ)
    (a : S) (n : ℕ) {M L : Type u} [AddCommGroup M] [Module S M]
    [AddCommGroup L] [Module S L]

local notation "H" i:arg => ModuleCat.carrier (K.homology i)
local notation "Q" i:arg => ModuleCat.carrier (K.opcycles i)
local notation:max "π" i:arg => ModuleCat.Hom.hom (K.pOpcycles i)
local notation:max "ι" i:arg => ModuleCat.Hom.hom (K.homologyι i)
local notation:max "d" i:arg => ModuleCat.Hom.hom (K.d i (i+1))
local notation:max "δ" i:arg => ModuleCat.Hom.hom (K.fromOpcycles i (i+1))
local notation "Ia" => Ideal.span {(a : S)}

/-- Every cocycle in the termwise reduction is represented by an image,
up to a boundary and a multiple of the parameter. -/
@[expose] def SpansClosed (f : M →ₗ[S] H n) : Prop :=
  ∀ (x : K.X n) (y : K.X (n+1)), d n x = a • y →
    ∃ (u : M) (w : K.X n), π n x = ι n (f u) + a • π n w

/-- A class which becomes a boundary after termwise reduction came from
a multiple of the parameter in the source. -/
@[expose] def IndependentClosed (f : M →ₗ[S] H n) : Prop :=
  ∀ (u : M) (w : K.X n), ι n (f u) = a • π n w → ∃ v, u = a • v

section Exactness

private theorem exact_projection : Function.Exact (d n) (π (n+1)) := by
  let t := ShortComplex.mk _ _ (K.d_pOpcycles n (n+1))
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (t.exact_of_g_is_cokernel (K.opcyclesIsCokernel n (n+1) (ComplexShape.prev_eq' _ rfl)))

private theorem exact_inclusion : Function.Exact (ι n) (δ n) := by
  let t := ShortComplex.mk _ _ (K.homologyι_comp_fromOpcycles n (n+1))
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (t.exact_of_f_is_kernel (K.homologyIsKernel n (n+1) (ComplexShape.next_eq' _ rfl)))

private theorem representative_exists : Function.Surjective (π n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private theorem differential_project (x : K.X n) : δ n (π n x) = d n x :=
  ConcreteCategory.congr_hom (K.p_fromOpcycles n (n+1)) x

private theorem closed_image (c : H n) : δ n (ι n c) = 0 :=
  (exact_inclusion K n _).mpr ⟨_,rfl⟩

/-- Spanning on the whole closed fibre rules out parameter torsion in
cochains modulo boundaries one degree later. -/
theorem regular_of_spansClosed (f : M →ₗ[S] H n)
    (hr : IsSMulRegular (K.X (n+1)) a) (hs : SpansClosed K a n f) :
    IsSMulRegular (Q (n+1)) a := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro z hz
  obtain ⟨y,rfl⟩ := representative_exists K (n+1) z
  obtain ⟨x,hx⟩ := (exact_projection K n (a • y)).mp (by rw [map_smul, hz])
  obtain ⟨u,w,he⟩ := hs x y hx
  have hw : d n w = y := by
    apply hr
    change a • d n w = a • y
    rw [← hx, ← differential_project K n x, he, map_add, closed_image, zero_add, map_smul,
      differential_project]
  exact (exact_projection K n _).mpr ⟨w,hw⟩

private theorem divide_class (hr : a = 0 ∨ IsSMulRegular (K.X (n+1)) a)
    (x : H n) (w : Q n) (h : ι n x = a • w) : ∃ y, x = a • y := by
  have hi : Function.Injective (ι n) := (ModuleCat.mono_iff_injective _).mp inferInstance
  rcases hr with rfl | hr
  · exact ⟨0,hi (by rw [h, zero_smul, zero_smul, map_zero])⟩
  have hw : δ n w = 0 := by
    apply hr
    change a • δ n w = a • (0 : K.X (n+1))
    rw [← map_smul, ← h, closed_image, smul_zero]
  obtain ⟨y,hy⟩ := (exact_inclusion K n _).mp hw
  exact ⟨y,hi (by rw [map_smul, hy, h])⟩

end Exactness

section Lift

private theorem lift_injective (f : M →ₗ[S] H n) [IsHausdorff Ia M]
    (hr : a = 0 ∨ IsSMulRegular (Q n) a)
    (hf : IndependentClosed K a n f) : Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have step (u : M) (hu : ι n (f u) = 0) : ∃ v, u = a • v ∧ ι n (f v) = 0 := by
    obtain ⟨v,rfl⟩ := hf u 0 (by rw [hu,map_zero,smul_zero])
    rcases hr with rfl | hr
    · exact ⟨0, by rw [zero_smul, zero_smul], by rw [map_zero,map_zero]⟩
    rw [map_smul, map_smul] at hu
    exact ⟨v,rfl,hr (hu.trans (smul_zero a).symm)⟩
  have pow (k : ℕ) : ∃ v, x = a ^ k • v ∧ ι n (f v) = 0 := by
    induction k with
    | zero => exact ⟨x, by rw [pow_zero, one_smul], by rw [hx, map_zero]⟩
    | succ k ih =>
      obtain ⟨u,hu,h⟩ := ih
      obtain ⟨v,rfl,hv⟩ := step u h
      exact ⟨v, by rw [hu, pow_succ, mul_smul], hv⟩
  apply (IsHausdorff.eq_iff_smodEq (I := Ia)).mpr
  intro k
  obtain ⟨v,hv,_⟩ := pow k
  rw [SModEq.zero, hv]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial

private theorem lift_surjective (f : M →ₗ[S] H n) [IsAdicComplete Ia M]
    [IsHausdorff Ia (Q n)] (hr : a = 0 ∨ IsSMulRegular (K.X (n+1)) a)
    (hf : SpansClosed K a n f) : Function.Surjective f := by
  have : IsHausdorff Ia (H n) := IsHausdorff.of_injective Ia (ι n)
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  apply surjective_of_mkQ_comp_surjective (I := Ia)
  intro z
  obtain ⟨c,rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨x,hx⟩ := representative_exists K n (ι n c)
  obtain ⟨u,w,hw⟩ := hf x 0 (by rw [← differential_project,hx,closed_image,smul_zero])
  obtain ⟨y,hy⟩ := divide_class K a n hr (c - f u) (π n w)
    (by rw [map_sub, ← hx, hw, add_sub_cancel_left])
  refine ⟨u, Eq.symm ?_⟩
  rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, hy]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)

/-- The lifting step. The preceding degree needs only spanning. In the
zero-parameter case the reduced hypotheses already give the result. -/
theorem bijective_of_closed (g : L →ₗ[S] H n) (f : M →ₗ[S] H (n+1))
    [IsAdicComplete Ia M] [IsAdicComplete Ia (K.X n)] [IsHausdorff Ia (K.X (n+1))]
    (hr : a = 0 ∨ IsSMulRegular (K.X (n+1)) a ∧ IsSMulRegular (K.X (n+2)) a)
    (hg : SpansClosed K a n g)
    (hs : SpansClosed K a (n+1) f) (hi : IndependentClosed K a (n+1) f) :
    Function.Bijective f := by
  rcases hr with rfl | ⟨hr,hr'⟩
  · exact ⟨lift_injective K 0 _ f (.inl rfl) hi, lift_surjective K 0 _ f (.inl rfl) hs⟩
  have hq := regular_of_spansClosed K a n g hr hg
  have := HodgeTateForms.separated_cokernel a _ _ (exact_projection K n)
    (representative_exists K (n+1)) hq
  exact ⟨lift_injective K a _ f (.inr hq) hi, lift_surjective K a _ f (.inr hr') hs⟩

end Lift

section Converse

/-- If the comparison is bijective, its reduction detects relations
modulo boundaries by cancellation in the next cochain group. -/
theorem independentClosed_of_bijective (f : M →ₗ[S] H n)
    (hr : a = 0 ∨ IsSMulRegular (K.X (n+1)) a)
    (hf : Function.Bijective f) : IndependentClosed K a n f := by
  intro u w hw
  obtain ⟨y,hy⟩ := divide_class K a n hr (f u) (π n w) hw
  obtain ⟨v,rfl⟩ := hf.2 y
  exact ⟨v,hf.1 (hy.trans (map_smul f _ _).symm)⟩

/-- Torsion-freeness of the next source removes the obstruction to
lifting a cocycle in the reduced complex when both comparisons are isomorphisms. -/
theorem spansClosed_of_bijective (f : M →ₗ[S] H n) (g : L →ₗ[S] H (n+1))
    (hr : a = 0 ∨ IsSMulRegular (K.X (n+2)) a ∧ IsSMulRegular L a)
    (hf : Function.Surjective f) (hg : Function.Bijective g) : SpansClosed K a n f := by
  intro x y hx
  have lift : ∃ w : K.X n, d n (x - a • w) = 0 := by
    rcases hr with rfl | ⟨hr,hl⟩
    · exact ⟨0,by rw [zero_smul, sub_zero, hx, zero_smul]⟩
    have hy : δ (n+1) (π (n+1) y) = 0 := by
      apply hr
      change a • δ (n+1) (π (n+1) y) = a • (0 : K.X (n+2))
      rw [← map_smul, ← map_smul, ← hx, (exact_projection K n _).mpr ⟨x,rfl⟩,
        map_zero, smul_zero]
    obtain ⟨z,hz⟩ := (exact_inclusion K (n+1) _).mp hy
    obtain ⟨u,rfl⟩ := hg.2 z
    have hi : Function.Injective (ι (n+1)) := (ModuleCat.mono_iff_injective _).mp inferInstance
    have hu : u = 0 := by
      apply hl
      apply hg.1
      apply hi
      change ι (n+1) (g (a • u)) = ι (n+1) (g (a • 0))
      rw [map_smul, map_smul, hz, ← map_smul, ← hx, (exact_projection K n _).mpr ⟨x,rfl⟩,
        smul_zero, map_zero, map_zero]
    rw [hu,map_zero,map_zero] at hz
    obtain ⟨w,hw⟩ := (exact_projection K n y).mp hz.symm
    exact ⟨w,by rw [map_sub,map_smul,hw,hx,sub_self]⟩
  obtain ⟨w,hw⟩ := lift
  obtain ⟨c,hc⟩ := (exact_inclusion K n (π n (x - a • w))).mp
    ((differential_project K n _).trans hw)
  obtain ⟨u,rfl⟩ := hf c
  exact ⟨u,w,by rw [hc, map_sub, map_smul, sub_add_cancel]⟩

end Converse

end Masullo.ADIV.PrimeComparison.HodgeTateCup
