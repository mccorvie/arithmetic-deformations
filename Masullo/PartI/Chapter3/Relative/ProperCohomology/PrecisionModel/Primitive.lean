module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Kernel
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Fractions

/-! A criterion on integral representatives of the special fibre.
No torsion-freeness is needed to pass between the two formulations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Limits HomologicalComplex
local notation "pr(" n ")" => ComplexShape.prev (ComplexShape.up ℕ) n
local notation "nx(" n ")" => ComplexShape.next (ComplexShape.up ℕ) n

open RelFrame.Precision (gen map_gen)

variable {P T : Type} [CommRing P] [CommRing T] (s : P →+* T)
    (X : CochainComplex (ModuleCat.{0} P) ℕ) {Y : CochainComplex (ModuleCat.{0} T) ℕ}
local notation "extX" => Functor.obj
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars s) (ComplexShape.up ℕ)) X

/-- Every integral cycle with vanishing evaluation has a nonzero
integer multiple with a primitive of vanishing evaluation. -/
@[expose] def HasPrimitives (u : extX ⟶ Y) : Prop :=
  ∀ (n : ℕ) (x : X.X n), u.f n (gen s _ x) = 0 → X.d n nx(n) x = 0 →
    ∃ k : ℤ, k ≠ 0 ∧ ∃ y : X.X pr(n), u.f _ (gen s _ y) = 0 ∧ X.d pr(n) n y = k • x

private theorem int_unit (q : ℚ →+* T) (k : ℤ) (hk : k ≠ 0) : IsUnit (k : T) := by
  rw [← map_intCast q]
  exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)).map q

private theorem divide_cycle (q : ℚ →+* T) {Z : CochainComplex (ModuleCat.{0} T) ℕ}
    (u : Z ⟶ Y) (n : ℕ) (x : Z.X n)
    (k : ℤ) (hk : k ≠ 0) (y : Z.X pr(n)) (hy : u.f _ y = 0) (hd : Z.d pr(n) n y = k • x) :
    ∃ z : Z.X pr(n), u.f _ z = 0 ∧ Z.d pr(n) n z = x := by
  obtain ⟨z, hz⟩ := (int_unit q k hk).smul_bijective.2 y
  change (k : T) • z = y at hz
  refine ⟨z, (int_unit q k hk).smul_left_cancel.mp ?_, (int_unit q k hk).smul_left_cancel.mp ?_⟩
  · rw [← map_smul, hz, hy, smul_zero]
  · rw [← map_smul, hz, hd, Int.cast_smul_eq_zsmul]

theorem kernel_iff_primitives (q : ℚ →+* T)
    (hs : letI := s.toAlgebra; IsLocalization (Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ)) T)
    (u : extX ⟶ Y) : KernelExact u ↔ HasPrimitives s X u := by
  have hd (i j : ℕ) (z : X.X i) : (extX).d i j (gen s _ z) = gen s _ (X.d i j z) :=
    map_gen s _ z
  constructor
  · intro h n x hx hx'
    obtain ⟨y, hy, hy'⟩ := h n _ hx (by rw [hd, hx', map_zero])
    obtain ⟨k, hk, z, hz⟩ := rat_denominator _ s hs y
    have hzero : gen s _ (X.d pr(n) n z - k • x) = 0 := by
      rw [map_sub, ← hd, ← hz, map_zsmul, hy', map_zsmul, sub_self]
    obtain ⟨l, hl, he⟩ := rat_zero _ s hs _ hzero
    rw [smul_sub, sub_eq_zero, ← mul_smul] at he
    exact ⟨l*k, mul_ne_zero hl hk, l • z,
      by rw [map_zsmul, ← hz, map_zsmul, map_zsmul, hy, smul_zero, smul_zero],
      (map_zsmul _ _ _).trans he⟩
  · intro h n x hx hx'
    obtain ⟨k, hk, z, hz⟩ := rat_denominator _ s hs x
    have hzero : gen s _ (X.d n nx(n) z) = 0 := by
      rw [← hd, ← hz, map_zsmul, hx', smul_zero]
    obtain ⟨l, hl, he⟩ := rat_zero _ s hs _ hzero
    obtain ⟨r, hr, y, hy, hy'⟩ := h n (l • z)
      (by rw [map_zsmul, ← hz, map_zsmul, map_zsmul, hx, smul_zero, smul_zero])
      ((map_zsmul _ _ _).trans he)
    refine divide_cycle q u n x (r*(l*k)) (mul_ne_zero hr (mul_ne_zero hl hk))
      (gen s _ y) hy ?_
    rw [hd, hy', map_zsmul, map_zsmul, ← hz, mul_smul, mul_smul]

end Masullo.ADII.Scholze.RelativeTotal.Precision
