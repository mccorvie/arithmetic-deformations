module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Kernel
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Fractions
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Degree-zero injectivity and localization for the precision
induction. No quasi-isomorphism in another degree is needed. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

open HomologicalComplex
local notation "pr(" n ")" => ComplexShape.prev (ComplexShape.up ℕ) n
local notation "nx(" n ")" => ComplexShape.next (ComplexShape.up ℕ) n
section

variable {B : Type} [CommRing B] {X Y : CochainComplex (ModuleCat.{0} B) ℕ} (u : X ⟶ Y)

/-- The termwise vanishing criterion in degree zero. -/
theorem kernelAtZero_iff :
    KernelExactAt u 0 ↔ ∀ x : X.X 0, u.f 0 x = 0 → X.d 0 1 x = 0 → x = 0 := by
  have hn : nx(0) = 1 := (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
  constructor
  · intro h x hx hd
    obtain ⟨y, _, hy⟩ := h x hx (by rw [hn]; exact hd)
    rw [X.shape _ _ (by simp)] at hy
    exact hy.symm
  · intro h x hx hd
    rw [hn] at hd
    exact ⟨0, map_zero _, (map_zero _).trans (h _ hx hd).symm⟩

/-- Exactness at zero of the kernel is equivalent to a monomorphism on H⁰. -/
theorem kernelAtZero_iff_mono :
    KernelExactAt u 0 ↔ Mono (homologyMap u 0) := by
  have hm (z : X.cycles 0) :
      Y.iCycles 0 (cyclesMap u 0 z) = u.f 0 (X.iCycles 0 z) :=
    ConcreteCategory.congr_hom (cyclesMap_i u 0) z
  have hi := (ModuleCat.mono_iff_injective (X.iCycles 0)).mp inferInstance
  constructor
  · intro h
    have ht : Mono (cyclesMap u 0) := by
      apply (ModuleCat.mono_iff_injective _).mpr
      intro a b hab
      apply hi
      apply sub_eq_zero.mp
      apply (kernelAtZero_iff u).mp h
      · rw [map_sub, ← hm, ← hm, hab, sub_self]
      · have hzero (z : X.cycles 0) : X.d 0 1 (X.iCycles 0 z) = 0 :=
          ConcreteCategory.congr_hom (X.iCycles_d 0 1) z
        rw [map_sub, hzero, hzero, sub_zero]
    exact mono_of_mono_fac (CochainComplex.isoHomologyπ₀_inv_naturality u)
  · intro h x hx hd
    have ht : Mono (cyclesMap u 0) := mono_of_mono_fac (homologyπ_naturality u 0).symm
    let t : (X.sc 0).moduleCatLeftHomologyData.K := ⟨x, hd⟩
    let z : X.cycles 0 := (X.sc 0).moduleCatCyclesIso.inv t
    have hz : X.iCycles 0 z = x :=
      ConcreteCategory.congr_hom (X.sc 0).moduleCatCyclesIso_inv_iCycles t
    have he : z = 0 := by
      apply (ModuleCat.mono_iff_injective _).mp ht
      apply (ModuleCat.mono_iff_injective (Y.iCycles 0)).mp inferInstance
      rw [hm, hz, hx, map_zero, map_zero]
    exact ⟨0, map_zero _, (map_zero _).trans ((map_zero _).symm.trans
      ((congrArg (X.iCycles 0) he.symm).trans hz))⟩

end

open RelFrame.Precision (gen map_gen)
section
variable {P T : Type} [CommRing P] [CommRing T] (s : P →+* T)
    (X : CochainComplex (ModuleCat.{0} P) ℕ) {Y : CochainComplex (ModuleCat.{0} T) ℕ}
local notation "extX" => Functor.obj (Functor.mapHomologicalComplex (ModuleCat.extendScalars s)
  (ComplexShape.up ℕ)) X

/-- Degree-zero detection survives rationalization. The original source
can have torsion, including in its first differential. -/
theorem rational_mono_zero (q : ℚ →+* T)
    (hs : letI := s.toAlgebra; IsLocalization (Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ)) T)
    (u : extX ⟶ Y)
    (h : ∀ x : X.X 0, u.f 0 (gen s _ x) = 0 → X.d 0 1 x = 0 → x = 0) :
    Mono (homologyMap u 0) := by
  rw [← kernelAtZero_iff_mono, kernelAtZero_iff]
  intro x hx hd
  obtain ⟨k, hk, z, hz⟩ := rat_denominator _ s hs x
  have hzero : gen s _ (X.d 0 1 z) = 0 := by
    have he : (extX).d 0 1 (gen s _ z) = gen s _ (X.d 0 1 z) := map_gen s _ z
    rw [← he, ← hz, map_zsmul, hd, smul_zero]
  obtain ⟨l, hl, he⟩ := rat_zero _ s hs _ hzero
  have h₀ := h (l • z) (by rw [map_zsmul, ← hz, map_zsmul, map_zsmul, hx, smul_zero, smul_zero])
    ((map_zsmul _ _ _).trans he)
  let : Module ℚ ↥((extX).X 0) := Module.compHom _ q
  apply smul_right_injective _ (Int.cast_ne_zero.mpr (mul_ne_zero hl hk) : ((l*k : ℤ) : ℚ) ≠ 0)
  dsimp only
  rw [Int.cast_smul_eq_zsmul, mul_smul, hz, ← map_zsmul, h₀, map_zero, smul_zero]

end

end Masullo.ADII.Scholze.RelativeTotal.Precision
