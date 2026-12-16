module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Exterior
import Mathlib.RingTheory.AdicCompletion.Functoriality
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete I.3.5.5.1. Lift primitives on the special fibre.
We use surjectivity onto the kernel, whose intrinsic adic topology is
separated by the injection into the ambient complete module. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory HomologicalComplex Limits
variable {T : Type} [CommRing T] (t : T)
local notation "J" => Ideal.span (Singleton.singleton t : Set T)

section
variable {M N P : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
  [AddCommGroup P] [Module T P]

private theorem injectivity [IsHausdorff (J) M]
    (f : M →ₗ[T] N) (hr : IsSMulRegular N t)
    (hi : ∀ x, f x = 0 → ∃ y, t • y = x) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  apply IsHausdorff.haus (inferInstance : IsHausdorff (J) M)
  intro n
  rw [SModEq.zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  induction n generalizing x with
  | zero => exact ⟨x, Submodule.mem_top, by rw [pow_zero]; exact one_smul T x⟩
  | succ n ih =>
    obtain ⟨y, rfl⟩ := hi x hx
    have hy : f y = 0 := hr ((map_smul f t y).symm.trans (hx.trans (smul_zero t).symm))
    obtain ⟨z, -, hz⟩ := ih y hy
    refine ⟨z, Submodule.mem_top, ?_⟩
    change t ^ (n+1) • z = t • y
    rw [pow_succ', mul_smul]
    exact congrArg (t • ·) hz

private theorem lift_cycle [IsPrecomplete (J) M] [IsHausdorff (J) N]
    (f : M →ₗ[T] N) (g : N →ₗ[T] P) (hg : ∀ x, g (f x) = 0) (hr : IsSMulRegular P t)
    (he : ∀ x, g x = 0 → ∃ y z, f y - x = t • z)
    (x : N) (hx : g x = 0) : ∃ y, f y = x := by
  let q := f.codRestrict (LinearMap.ker g) hg
  suffices h : Function.Surjective q by
    obtain ⟨y,hy⟩ := h ⟨x,hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  apply surjective_of_mkQ_comp_surjective (I := J)
  intro u
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y,z,hz⟩ := he a.val a.property
  have hk : g z = 0 := by
    apply hr
    beta_reduce
    rw [← map_smul, ← hz, map_sub, hg, LinearMap.mem_ker.mp a.property, sub_zero, smul_zero]
  refine ⟨y, SModEq.sub_mem.mpr ?_⟩
  rw [Submodule.ideal_span_singleton_smul]
  exact ⟨⟨z,hk⟩, Submodule.mem_top, Subtype.ext hz.symm⟩

end

local notation "single" => CochainComplex.single₀

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A completed column
is resolved by its augmentation if closed elements admit primitives
modulo the parameter, with injectivity in the augmented degree. -/
theorem column_lift {M : ModuleCat.{0} T} {K : CochainComplex (ModuleCat.{0} T) ℕ}
    (f : (single _).obj M ⟶ K)
    (hm : IsAdicComplete (J) M) (hk : ∀ n, IsAdicComplete (J) (K.X n))
    (hr : ∀ n, IsSMulRegular (K.X n) t)
    (hi : ∀ x : M, f.f 0 x = 0 → ∃ y : M, t • y = x)
    (hz : ∀ x, K.d 0 1 x = 0 → ∃ y : M, ∃ z, f.f 0 y - x = t • z)
    (hs : ∀ n x, K.d (n+1) (n+2) x = 0 → ∃ y z, K.d n (n+1) y - x = t • z) :
    QuasiIso f := by
  have h : f.f 0 ≫ K.d 0 1 = 0 := (f.comm 0 1).trans (by
    rw [show ((single _).obj M).d 0 1 = 0 from rfl, zero_comp])
  apply (augmented_iff f).mpr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact lift_cycle (M := M) t (f.f 0).hom (K.d 0 1).hom (fun x => ConcreteCategory.congr_hom h x) (hr 1) hz
  · exact injectivity (M := M) t (f.f 0).hom (hr 0) hi
  · exact fun n => lift_cycle t (K.d n (n+1)).hom (K.d (n+1) (n+2)).hom
      (fun x => ConcreteCategory.congr_hom (K.d_comp_d n (n+1) (n+2)) x) (hr _) (hs n)

end Masullo.ADII.Scholze.RelativeTotal.Framed
