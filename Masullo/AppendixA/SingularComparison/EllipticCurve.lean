module

public import Masullo.AppendixA.SingularComparison.FreeDeRhamCriterion
public import Mathlib.AlgebraicGeometry.Gluing
import Masullo.AppendixA.SingularComparison.EllipticCurve_Imports

/-! Complete, Appendix A.

ADI v1, §7.5 "The comparison with singular cohomology", Part 1b, pp. 97–98 (TeX lines
7200–7283): Definition 7.5.5 (`def:i7-elliptic-betti`, display (7.5.4) `eq:i7-elliptic-model`)
and Lemma 7.5.6 (`lem:i7-elliptic-betti`, display (7.5.5) `eq:i7-elliptic-coboundary`), together
with the joint non-vacuity witness for §7.5 Part 1.

Conventions are in the header of `Sec7f`. The elliptic curve `E` over `B = ℤ[1/2]` is constructed
explicitly as the colimit (gluing) of the two affine charts `Spec(B[x, y]/(y² − x³ + x))` and
`Spec(B[u, v]/(v² − u + u³))` along their principal open overlap `D(x) ≃ D(u)` with transition
`u = x⁻¹`, `v = x⁻² y`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADI.Globalization
open Masullo.ADII.Scholze (relDeRhamCoh)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "D₂" => PowerSeries (Localization.Away (((2 : ℕ+) : ℕ) : ℤ))
local notation "L₂" => LaurentSeries (Localization.Away (((2 : ℕ+) : ℕ) : ℤ))

/-! ### Definition 7.5.5: the double cover for the elliptic example -/

section EllipticDef

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). The first affine chart ring
`B[x, y]/(y² − (x³ − x))` over `B = ℤ[1/2]`. -/
@[expose] def ellipticR1 : Type :=
  MvPolynomial (Fin 2) B₂ ⧸
    Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
      (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0)}

instance instCommRingEllipticR1Sec7f2 : CommRing ellipticR1 :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 2) B₂ ⧸ _))

instance instAlgebraEllipticR1Sec7f2 : Algebra B₂ ellipticR1 :=
  inferInstanceAs (Algebra B₂ (MvPolynomial (Fin 2) B₂ ⧸ _))

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). The second affine chart ring
`B[u, v]/(v² − (u − u³))` over `B = ℤ[1/2]`. -/
@[expose] def ellipticR2 : Type :=
  MvPolynomial (Fin 2) B₂ ⧸
    Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
      (MvPolynomial.X 0 - MvPolynomial.X 0 ^ 3)}

instance instCommRingEllipticR2Sec7f2 : CommRing ellipticR2 :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 2) B₂ ⧸ _))

instance instAlgebraEllipticR2Sec7f2 : Algebra B₂ ellipticR2 :=
  inferInstanceAs (Algebra B₂ (MvPolynomial (Fin 2) B₂ ⧸ _))

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). Coordinate `x` on the first chart. -/
@[expose] def ellipticX : ellipticR1 :=
  Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). Coordinate `y` on the first chart. -/
@[expose] def ellipticY : ellipticR1 :=
  Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). Coordinate `u` on the second chart. -/
@[expose] def ellipticU : ellipticR2 :=
  Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). Coordinate `v` on the second chart. -/
@[expose] def ellipticV : ellipticR2 :=
  Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))

section Sec7f2GlueIso

private theorem sec7f2_ellipticR1_rel :
    ellipticY ^ 2 = ellipticX ^ 3 - ellipticX := by
  have h0 : Ideal.Quotient.mk
      (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
        (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0)})
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
        (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_pow, map_sub, map_pow] at h0
  exact sub_eq_zero.mp h0

private theorem sec7f2_ellipticR2_rel :
    ellipticV ^ 2 = ellipticU - ellipticU ^ 3 := by
  have h0 : Ideal.Quotient.mk
      (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
        (MvPolynomial.X 0 - MvPolynomial.X 0 ^ 3)})
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
        (MvPolynomial.X 0 - MvPolynomial.X 0 ^ 3)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_pow, map_sub, map_pow] at h0
  exact sub_eq_zero.mp h0

private theorem sec7f2_ellipticR1_algHom_ext {A : Type*} [CommRing A] [Algebra B₂ A]
    {f g : ellipticR1 →ₐ[B₂] A} (hx : f ellipticX = g ellipticX)
    (hy : f ellipticY = g ellipticY) : f = g := by
  apply AlgHom.toRingHom_injective
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro b
    exact (f.commutes b).trans (g.commutes b).symm
  · intro i
    fin_cases i
    · exact hx
    · exact hy

private theorem sec7f2_ellipticR2_algHom_ext {A : Type*} [CommRing A] [Algebra B₂ A]
    {f g : ellipticR2 →ₐ[B₂] A} (hu : f ellipticU = g ellipticU)
    (hv : f ellipticV = g ellipticV) : f = g := by
  apply AlgHom.toRingHom_injective
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro b
    exact (f.commutes b).trans (g.commutes b).symm
  · intro i
    fin_cases i
    · exact hu
    · exact hv

private theorem sec7f2_locR1_algHom_ext {A : Type*} [CommRing A] [Algebra B₂ A]
    {f g : Localization.Away ellipticX →ₐ[B₂] A}
    (hx : f (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) =
      g (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX))
    (hy : f (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) =
      g (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers ellipticX)
  have h := sec7f2_ellipticR1_algHom_ext
    (f := f.comp (IsScalarTower.toAlgHom B₂ ellipticR1 (Localization.Away ellipticX)))
    (g := g.comp (IsScalarTower.toAlgHom B₂ ellipticR1 (Localization.Away ellipticX)))
    hx hy
  exact congrArg AlgHom.toRingHom h

private theorem sec7f2_locR2_algHom_ext {A : Type*} [CommRing A] [Algebra B₂ A]
    {f g : Localization.Away ellipticU →ₐ[B₂] A}
    (hu : f (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU) =
      g (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU))
    (hv : f (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV) =
      g (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers ellipticU)
  have h := sec7f2_ellipticR2_algHom_ext
    (f := f.comp (IsScalarTower.toAlgHom B₂ ellipticR2 (Localization.Away ellipticU)))
    (g := g.comp (IsScalarTower.toAlgHom B₂ ellipticR2 (Localization.Away ellipticU)))
    hu hv
  exact congrArg AlgHom.toRingHom h

private def sec7f2_glueFwdR1 : ellipticR1 →ₐ[B₂] Localization.Away ellipticU :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval ![IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU,
      IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ^ 2 *
        algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      suffices h0 : (MvPolynomial.aeval
          ![IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU,
            IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ^ 2 *
              algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV])
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
            (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0)) = 0 by
        rw [h0, zero_mul]
      simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      set u : Localization.Away ellipticU :=
        algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU
      set v : Localization.Away ellipticU :=
        algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV
      set u' : Localization.Away ellipticU :=
        IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU
      have hu : u' * u = 1 := by
        rw [mul_comm]
        exact IsLocalization.Away.mul_invSelf ellipticU
      have hv : v ^ 2 = u - u ^ 3 := by
        simpa [u, v, map_pow, map_sub] using
          congrArg (algebraMap ellipticR2 (Localization.Away ellipticU)) sec7f2_ellipticR2_rel
      calc (u' ^ 2 * v) ^ 2 - (u' ^ 3 - u')
          = u' ^ 4 * v ^ 2 - u' ^ 3 + u' := by ring
        _ = u' ^ 4 * (u - u ^ 3) - u' ^ 3 + u' := by rw [hv]
        _ = u' ^ 3 * (u' * u) - u' * (u' * u) ^ 3 - u' ^ 3 + u' := by ring
        _ = 0 := by rw [hu]; ring)

private theorem sec7f2_glueFwdR1_X :
    sec7f2_glueFwdR1 ellipticX =
      IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU := by
  change (MvPolynomial.aeval
    ![IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU,
      IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ^ 2 *
        algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV])
    (MvPolynomial.X 0) = _
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero]

private theorem sec7f2_glueFwdR1_Y :
    sec7f2_glueFwdR1 ellipticY =
      IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ^ 2 *
        algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV := by
  change (MvPolynomial.aeval
    ![IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU,
      IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ^ 2 *
        algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV])
    (MvPolynomial.X 1) = _
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private def sec7f2_glueBwdR2 : ellipticR2 →ₐ[B₂] Localization.Away ellipticX :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval ![IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX,
      IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ 2 *
        algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      suffices h0 : (MvPolynomial.aeval
          ![IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX,
            IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ 2 *
              algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY])
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
            (MvPolynomial.X 0 - MvPolynomial.X 0 ^ 3)) = 0 by
        rw [h0, zero_mul]
      simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      set x : Localization.Away ellipticX :=
        algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
      set y : Localization.Away ellipticX :=
        algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY
      set x' : Localization.Away ellipticX :=
        IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX
      have hx : x' * x = 1 := by
        rw [mul_comm]
        exact IsLocalization.Away.mul_invSelf ellipticX
      have hy : y ^ 2 = x ^ 3 - x := by
        simpa [x, y, map_pow, map_sub] using
          congrArg (algebraMap ellipticR1 (Localization.Away ellipticX)) sec7f2_ellipticR1_rel
      calc (x' ^ 2 * y) ^ 2 - (x' - x' ^ 3)
          = x' ^ 4 * y ^ 2 - x' + x' ^ 3 := by ring
        _ = x' ^ 4 * (x ^ 3 - x) - x' + x' ^ 3 := by rw [hy]
        _ = x' * (x' * x) ^ 3 - x' ^ 3 * (x' * x) - x' + x' ^ 3 := by ring
        _ = 0 := by rw [hx]; ring)

private theorem sec7f2_glueBwdR2_U :
    sec7f2_glueBwdR2 ellipticU =
      IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX := by
  change (MvPolynomial.aeval
    ![IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX,
      IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ 2 *
        algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY])
    (MvPolynomial.X 0) = _
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero]

private theorem sec7f2_glueBwdR2_V :
    sec7f2_glueBwdR2 ellipticV =
      IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ 2 *
        algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY := by
  change (MvPolynomial.aeval
    ![IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX,
      IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ 2 *
        algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY])
    (MvPolynomial.X 1) = _
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private theorem sec7f2_glueFwdR1_X_isUnit : IsUnit (sec7f2_glueFwdR1.toRingHom ellipticX) := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sec7f2_glueFwdR1_X]
  exact IsUnit.of_mul_eq_one (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU)
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf ellipticU)

private theorem sec7f2_glueBwdR2_U_isUnit : IsUnit (sec7f2_glueBwdR2.toRingHom ellipticU) := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sec7f2_glueBwdR2_U]
  exact IsUnit.of_mul_eq_one (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX)
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf ellipticX)

private def sec7f2_glueFwd : Localization.Away ellipticX →ₐ[B₂] Localization.Away ellipticU where
  toRingHom := IsLocalization.Away.lift ellipticX (g := sec7f2_glueFwdR1.toRingHom)
    sec7f2_glueFwdR1_X_isUnit
  commutes' b := by
    rw [IsScalarTower.algebraMap_apply B₂ ellipticR1 (Localization.Away ellipticX)]
    change IsLocalization.Away.lift ellipticX (g := sec7f2_glueFwdR1.toRingHom)
      sec7f2_glueFwdR1_X_isUnit _ = _
    rw [IsLocalization.Away.lift_eq]
    exact sec7f2_glueFwdR1.commutes b

private def sec7f2_glueBwd : Localization.Away ellipticU →ₐ[B₂] Localization.Away ellipticX where
  toRingHom := IsLocalization.Away.lift ellipticU (g := sec7f2_glueBwdR2.toRingHom)
    sec7f2_glueBwdR2_U_isUnit
  commutes' b := by
    rw [IsScalarTower.algebraMap_apply B₂ ellipticR2 (Localization.Away ellipticU)]
    change IsLocalization.Away.lift ellipticU (g := sec7f2_glueBwdR2.toRingHom)
      sec7f2_glueBwdR2_U_isUnit _ = _
    rw [IsLocalization.Away.lift_eq]
    exact sec7f2_glueBwdR2.commutes b

private theorem sec7f2_glueFwd_X :
    sec7f2_glueFwd (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) =
      IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU := by
  change IsLocalization.Away.lift ellipticX (g := sec7f2_glueFwdR1.toRingHom)
    sec7f2_glueFwdR1_X_isUnit _ = _
  rw [IsLocalization.Away.lift_eq]
  exact sec7f2_glueFwdR1_X

private theorem sec7f2_glueFwd_Y :
    sec7f2_glueFwd (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) =
      IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ^ 2 *
        algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV := by
  change IsLocalization.Away.lift ellipticX (g := sec7f2_glueFwdR1.toRingHom)
    sec7f2_glueFwdR1_X_isUnit _ = _
  rw [IsLocalization.Away.lift_eq]
  exact sec7f2_glueFwdR1_Y

private theorem sec7f2_glueBwd_U :
    sec7f2_glueBwd (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU) =
      IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX := by
  change IsLocalization.Away.lift ellipticU (g := sec7f2_glueBwdR2.toRingHom)
    sec7f2_glueBwdR2_U_isUnit _ = _
  rw [IsLocalization.Away.lift_eq]
  exact sec7f2_glueBwdR2_U

private theorem sec7f2_glueBwd_V :
    sec7f2_glueBwd (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV) =
      IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ 2 *
        algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY := by
  change IsLocalization.Away.lift ellipticU (g := sec7f2_glueBwdR2.toRingHom)
    sec7f2_glueBwdR2_U_isUnit _ = _
  rw [IsLocalization.Away.lift_eq]
  exact sec7f2_glueBwdR2_V

private theorem sec7f2_glueBwd_invU :
    sec7f2_glueBwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU) =
      algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX := by
  have h1 : sec7f2_glueBwd (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU) *
      sec7f2_glueBwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [sec7f2_glueBwd_U] at h1
  have hx : algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX *
      IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX = 1 :=
    IsLocalization.Away.mul_invSelf ellipticX
  calc sec7f2_glueBwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU)
      = 1 * sec7f2_glueBwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU) :=
        (one_mul _).symm
    _ = (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX *
          IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX) *
          sec7f2_glueBwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU) := by
        rw [hx]
    _ = algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX *
          (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX *
            sec7f2_glueBwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU)) := by
        rw [mul_assoc]
    _ = algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX := by
        rw [h1, mul_one]

private theorem sec7f2_glueFwd_invX :
    sec7f2_glueFwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX) =
      algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU := by
  have h1 : sec7f2_glueFwd (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) *
      sec7f2_glueFwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [sec7f2_glueFwd_X] at h1
  have hu : algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU *
      IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU = 1 :=
    IsLocalization.Away.mul_invSelf ellipticU
  calc sec7f2_glueFwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX)
      = 1 * sec7f2_glueFwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX) :=
        (one_mul _).symm
    _ = (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU *
          IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU) *
          sec7f2_glueFwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX) := by
        rw [hu]
    _ = algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU *
          (IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU *
            sec7f2_glueFwd (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX)) := by
        rw [mul_assoc]
    _ = algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU := by
        rw [h1, mul_one]

private def sec7f2_glueEquiv : Localization.Away ellipticX ≃ₐ[B₂] Localization.Away ellipticU :=
  AlgEquiv.ofAlgHom sec7f2_glueFwd sec7f2_glueBwd
    (sec7f2_locR2_algHom_ext
      (by simp only [AlgHom.comp_apply, AlgHom.id_apply, sec7f2_glueBwd_U, sec7f2_glueFwd_invX])
      (by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, sec7f2_glueBwd_V, map_mul, map_pow,
          sec7f2_glueFwd_invX, sec7f2_glueFwd_Y]
        have hu : algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU *
            IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU = 1 :=
          IsLocalization.Away.mul_invSelf ellipticU
        calc algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU ^ 2 *
              (IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ^ 2 *
                algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV)
            = (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU *
                IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU) ^ 2 *
                algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV := by ring
          _ = algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV := by rw [hu]; ring))
    (sec7f2_locR1_algHom_ext
      (by simp only [AlgHom.comp_apply, AlgHom.id_apply, sec7f2_glueFwd_X, sec7f2_glueBwd_invU])
      (by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, sec7f2_glueFwd_Y, map_mul, map_pow,
          sec7f2_glueBwd_invU, sec7f2_glueBwd_V]
        have hx : algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX *
            IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX = 1 :=
          IsLocalization.Away.mul_invSelf ellipticX
        calc algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX ^ 2 *
              (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ 2 *
                algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY)
            = (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX *
                IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX) ^ 2 *
                algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY := by ring
          _ = algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY := by rw [hx]; ring))

end Sec7f2GlueIso

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). The unique `B`-algebra isomorphism
`R₁[1/x] ≃ R₂[1/u]` sending `x ↦ u⁻¹` and `y ↦ u⁻² v` (equivalently `u = x⁻¹`, `v = x⁻² y`). -/
theorem exists_ellipticGlueIso :
    ∃! e : Localization.Away ellipticX ≃ₐ[B₂] Localization.Away ellipticU,
      e (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) =
        IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ∧
      e (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) =
        IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ^ 2 *
          algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV := by
  refine ⟨sec7f2_glueEquiv, ⟨sec7f2_glueFwd_X, sec7f2_glueFwd_Y⟩, ?_⟩
  intro e ⟨hx, hy⟩
  exact AlgEquiv.coe_toAlgHom_injective (sec7f2_locR1_algHom_ext
    (hx.trans sec7f2_glueFwd_X.symm) (hy.trans sec7f2_glueFwd_Y.symm))

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). The gluing isomorphism `R₁[1/x] ≃ R₂[1/u]`. -/
def ellipticGlueIso : Localization.Away ellipticX ≃ₐ[B₂] Localization.Away ellipticU :=
  exists_ellipticGlueIso.exists.choose

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). Characterizing lemma for `ellipticGlueIso`. -/
theorem ellipticGlueIso_spec :
    ellipticGlueIso (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) =
        IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ∧
      ellipticGlueIso (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) =
        IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU ^ 2 *
          algebraMap ellipticR2 (Localization.Away ellipticU) ellipticV :=
  exists_ellipticGlueIso.exists.choose_spec

/-- Paper: Complete Definition A.7.5.5, p. 587. Open immersion of the overlap `D(x)` into the first chart. -/
@[expose] def ellipticι1 :
    Spec (CommRingCat.of (Localization.Away ellipticX)) ⟶ Spec (CommRingCat.of ellipticR1) :=
  Spec.map (CommRingCat.ofHom (algebraMap ellipticR1 (Localization.Away ellipticX)))

/-- Paper: Complete Definition A.7.5.5, p. 587. Open immersion of the overlap `D(x) ≃ D(u)` into the
second chart. -/
@[expose] def ellipticι2 :
    Spec (CommRingCat.of (Localization.Away ellipticX)) ⟶ Spec (CommRingCat.of ellipticR2) :=
  Spec.map (CommRingCat.ofHom
    (ellipticGlueIso.symm.toRingHom.comp (algebraMap ellipticR2 (Localization.Away ellipticU))))

/-- Paper: Complete Definition A.7.5.5, p. 587. Both chart inclusions of the overlap are open immersions. -/
theorem ellipticι_isOpenImmersion :
    IsOpenImmersion ellipticι1 ∧ IsOpenImmersion ellipticι2 := by
  refine ⟨AlgebraicGeometry.IsOpenImmersion.of_isLocalization ellipticX, ?_⟩
  have hcomp : ellipticι2 =
      Spec.map (CommRingCat.ofHom ellipticGlueIso.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ellipticR2 (Localization.Away ellipticU))) := by
    rw [← Spec.map_comp]
    rfl
  rw [hcomp]
  have : IsIso (Spec.map (CommRingCat.ofHom ellipticGlueIso.symm.toRingHom)) := by
    refine ⟨⟨Spec.map (CommRingCat.ofHom ellipticGlueIso.toRingHom), ?_, ?_⟩⟩
    · rw [← Spec.map_comp, ← Spec.map_id]
      congr 1; ext x; exact ellipticGlueIso.symm_apply_apply x
    · rw [← Spec.map_comp, ← Spec.map_id]
      congr 1; ext x; exact ellipticGlueIso.apply_symm_apply x
  have : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap ellipticR2 (Localization.Away ellipticU)))) :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization ellipticU
  infer_instance

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). The wide-span gluing diagram of the two
affine charts along their overlap. -/
@[expose] def ellipticSpan : WidePushoutShape Bool ⥤ Scheme.{0} :=
  WidePushoutShape.wideSpan (Spec (CommRingCat.of (Localization.Away ellipticX)))
    (fun b ↦ if b then Spec (CommRingCat.of ellipticR1) else Spec (CommRingCat.of ellipticR2))
    (fun b ↦ by cases b with | true => exact ellipticι1 | false => exact ellipticι2)

local instance instEllipticSpanOpenSec7f2 :
    ∀ {i j : WidePushoutShape Bool} (f : i ⟶ j), IsOpenImmersion (ellipticSpan.map f)
  | _, _, .id i => by
      change IsOpenImmersion (ellipticSpan.map (𝟙 i))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
  | _, _, .init true => ellipticι_isOpenImmersion.1
  | _, _, .init false => ellipticι_isOpenImmersion.2

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). The elliptic curve `E` over `B = ℤ[1/2]`
obtained by gluing the two affine charts `y² = x³ − x` and `v² = u − u³` along `u = x⁻¹`,
`v = x⁻² y`. -/
@[expose] def ellipticCurve : Scheme.{0} :=
  Limits.colimit ellipticSpan

/-- Paper: Complete Definition A.7.5.5, p. 587. The gluing maps commute with the structure morphisms to
`Spec B`. -/
theorem ellipticSpan_toB :
    ellipticι1 ≫ Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR1)) =
      Spec.map (CommRingCat.ofHom (algebraMap B₂ (Localization.Away ellipticX))) ∧
    ellipticι2 ≫ Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR2)) =
      Spec.map (CommRingCat.ofHom (algebraMap B₂ (Localization.Away ellipticX))) := by
  constructor
  · rw [ellipticι1, ← Spec.map_comp]
    congr 1
  · rw [ellipticι2, ← Spec.map_comp]
    congr 1
    ext b
    change ellipticGlueIso.symm
      (algebraMap ellipticR2 (Localization.Away ellipticU) (algebraMap B₂ ellipticR2 b)) =
      algebraMap B₂ (Localization.Away ellipticX) b
    rw [← IsScalarTower.algebraMap_apply B₂ ellipticR2 (Localization.Away ellipticU) b]
    exact ellipticGlueIso.symm.commutes b

/-- Paper: Complete Definition A.7.5.5, p. 587, display (A.7.5.4). The structure morphism `E → Spec ℤ[1/2]`. -/
@[expose] def ellipticMap : ellipticCurve ⟶ Spec (CommRingCat.of B₂) :=
  Limits.colimit.desc ellipticSpan
    (WidePushoutShape.mkCocone
      (Spec.map (CommRingCat.ofHom (algebraMap B₂ (Localization.Away ellipticX))))
      (fun b ↦ match b with
        | true => Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR1))
        | false => Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR2)))
      (fun b ↦ match b with
        | true => ellipticSpan_toB.1
        | false => ellipticSpan_toB.2))

section Sec7f2DoubleCover

open HomogeneousLocalization Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

private def sec7f2_polyToMv0 :
    Polynomial B₂ →+* MvPolynomial {j : Fin 2 // j ≠ 0} B₂ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X ⟨1, by decide⟩)

private def sec7f2_mv0ToPoly :
    MvPolynomial {j : Fin 2 // j ≠ 0} B₂ →+* Polynomial B₂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)

private def sec7f2_polyEquivMv0 :
    Polynomial B₂ ≃+* MvPolynomial {j : Fin 2 // j ≠ 0} B₂ where
  toFun := sec7f2_polyToMv0
  invFun := sec7f2_mv0ToPoly
  left_inv p := by
    have h : sec7f2_mv0ToPoly.comp sec7f2_polyToMv0 = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_polyToMv0, sec7f2_mv0ToPoly,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.eval₂Hom_C]
      · simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_polyToMv0, sec7f2_mv0ToPoly,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, MvPolynomial.eval₂Hom_X']
    exact RingHom.congr_fun h p
  right_inv p := by
    have h : sec7f2_polyToMv0.comp sec7f2_mv0ToPoly = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_polyToMv0, sec7f2_mv0ToPoly,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.eval₂Hom_C]
      · rintro ⟨j, hj⟩
        fin_cases j
        · exact (hj rfl).elim
        · simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_polyToMv0, sec7f2_mv0ToPoly,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, MvPolynomial.eval₂Hom_X']
          rfl
    exact RingHom.congr_fun h p
  map_mul' := sec7f2_polyToMv0.map_mul
  map_add' := sec7f2_polyToMv0.map_add

private def sec7f2_polyToMv1 :
    Polynomial B₂ →+* MvPolynomial {j : Fin 2 // j ≠ 1} B₂ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X ⟨0, by decide⟩)

private def sec7f2_mv1ToPoly :
    MvPolynomial {j : Fin 2 // j ≠ 1} B₂ →+* Polynomial B₂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)

private def sec7f2_polyEquivMv1 :
    Polynomial B₂ ≃+* MvPolynomial {j : Fin 2 // j ≠ 1} B₂ where
  toFun := sec7f2_polyToMv1
  invFun := sec7f2_mv1ToPoly
  left_inv p := by
    have h : sec7f2_mv1ToPoly.comp sec7f2_polyToMv1 = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_polyToMv1, sec7f2_mv1ToPoly,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.eval₂Hom_C]
      · simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_polyToMv1, sec7f2_mv1ToPoly,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, MvPolynomial.eval₂Hom_X']
    exact RingHom.congr_fun h p
  right_inv p := by
    have h : sec7f2_polyToMv1.comp sec7f2_mv1ToPoly = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_polyToMv1, sec7f2_mv1ToPoly,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.eval₂Hom_C]
      · rintro ⟨j, hj⟩
        fin_cases j
        · simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_polyToMv1, sec7f2_mv1ToPoly,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, MvPolynomial.eval₂Hom_X']
          rfl
        · exact (hj rfl).elim
    exact RingHom.congr_fun h p
  map_mul' := sec7f2_polyToMv1.map_mul
  map_add' := sec7f2_polyToMv1.map_add

private def sec7f2_polyEquivAway0 :
    Polynomial B₂ ≃+*
      Away (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X (0 : Fin 2)) :=
  sec7f2_polyEquivMv0.trans (chartEquiv B₂ 1 0)

private def sec7f2_polyEquivAway1 :
    Polynomial B₂ ≃+*
      Away (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X (1 : Fin 2)) :=
  sec7f2_polyEquivMv1.trans (chartEquiv B₂ 1 1)

private theorem sec7f2_polyEquivAway0_C (b : B₂) :
    sec7f2_polyEquivAway0 (Polynomial.C b) = coeffToAway B₂ 1 0 b := by
  change chartEquiv B₂ 1 0 (sec7f2_polyToMv0 (Polynomial.C b)) = _
  simp only [sec7f2_polyToMv0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, chartEquiv_apply,
    chartHom_C]

private theorem sec7f2_polyEquivAway0_X :
    sec7f2_polyEquivAway0 Polynomial.X = chartCoord B₂ 1 0 ⟨1, by decide⟩ := by
  change chartEquiv B₂ 1 0 (sec7f2_polyToMv0 Polynomial.X) = _
  simp only [sec7f2_polyToMv0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, chartEquiv_apply,
    chartHom_X]

private theorem sec7f2_polyEquivAway1_C (b : B₂) :
    sec7f2_polyEquivAway1 (Polynomial.C b) = coeffToAway B₂ 1 1 b := by
  change chartEquiv B₂ 1 1 (sec7f2_polyToMv1 (Polynomial.C b)) = _
  simp only [sec7f2_polyToMv1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, chartEquiv_apply,
    chartHom_C]

private theorem sec7f2_polyEquivAway1_X :
    sec7f2_polyEquivAway1 Polynomial.X = chartCoord B₂ 1 1 ⟨0, by decide⟩ := by
  change chartEquiv B₂ 1 1 (sec7f2_polyToMv1 Polynomial.X) = _
  simp only [sec7f2_polyToMv1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, chartEquiv_apply,
    chartHom_X]

private def sec7f2_poly1 : Polynomial (Polynomial B₂) :=
  Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 - Polynomial.X)

private theorem sec7f2_poly1_monic : sec7f2_poly1.Monic :=
  Polynomial.monic_X_pow_sub_C _ (by decide)

private def sec7f2_poly2 : Polynomial (Polynomial B₂) :=
  Polynomial.X ^ 2 - Polynomial.C (Polynomial.X - Polynomial.X ^ 3)

private theorem sec7f2_poly2_monic : sec7f2_poly2.Monic :=
  Polynomial.monic_X_pow_sub_C _ (by decide)

private def sec7f2_polyToR1 : Polynomial B₂ →+* ellipticR1 :=
  Polynomial.eval₂RingHom (algebraMap B₂ ellipticR1) ellipticX

private def sec7f2_polyToR2 : Polynomial B₂ →+* ellipticR2 :=
  Polynomial.eval₂RingHom (algebraMap B₂ ellipticR2) ellipticU

private def sec7f2_R1ToAdjoinRoot : ellipticR1 →+* AdjoinRoot sec7f2_poly1 :=
  Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom ((AdjoinRoot.of sec7f2_poly1).comp Polynomial.C)
      ![AdjoinRoot.of sec7f2_poly1 Polynomial.X, AdjoinRoot.root sec7f2_poly1])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      suffices h0 : (MvPolynomial.eval₂Hom ((AdjoinRoot.of sec7f2_poly1).comp Polynomial.C)
          ![AdjoinRoot.of sec7f2_poly1 Polynomial.X, AdjoinRoot.root sec7f2_poly1])
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
            (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0)) = 0 by
        rw [h0, zero_mul]
      simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hroot : Polynomial.eval₂ (AdjoinRoot.of sec7f2_poly1)
          (AdjoinRoot.root sec7f2_poly1)
          (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 - Polynomial.X)) = 0 :=
        AdjoinRoot.eval₂_root sec7f2_poly1
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        map_sub, map_pow] at hroot
      exact hroot)

private theorem sec7f2_R1ToAdjoinRoot_C (b : B₂) :
    sec7f2_R1ToAdjoinRoot (algebraMap B₂ ellipticR1 b) =
      AdjoinRoot.of sec7f2_poly1 (Polynomial.C b) := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C b)) = _
  rw [Ideal.Quotient.lift_mk]
  simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

private theorem sec7f2_R1ToAdjoinRoot_X :
    sec7f2_R1ToAdjoinRoot ellipticX = AdjoinRoot.of sec7f2_poly1 Polynomial.X := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = _
  rw [Ideal.Quotient.lift_mk]
  simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]

private theorem sec7f2_R1ToAdjoinRoot_Y :
    sec7f2_R1ToAdjoinRoot ellipticY = AdjoinRoot.root sec7f2_poly1 := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = _
  rw [Ideal.Quotient.lift_mk]
  simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one]

private def sec7f2_adjoinRootToR1 : AdjoinRoot sec7f2_poly1 →+* ellipticR1 :=
  AdjoinRoot.lift sec7f2_polyToR1 ellipticY (by
    rw [sec7f2_poly1, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      map_sub, map_pow]
    simp only [sec7f2_polyToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      sec7f2_ellipticR1_rel, sub_self])

private def sec7f2_R1EquivAdjoinRoot : ellipticR1 ≃+* AdjoinRoot sec7f2_poly1 where
  toFun := sec7f2_R1ToAdjoinRoot
  invFun := sec7f2_adjoinRootToR1
  left_inv z := by
    have h : sec7f2_adjoinRootToR1.comp sec7f2_R1ToAdjoinRoot = RingHom.id _ := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro b
        change sec7f2_adjoinRootToR1 (sec7f2_R1ToAdjoinRoot (algebraMap B₂ ellipticR1 b)) =
          algebraMap B₂ ellipticR1 b
        rw [sec7f2_R1ToAdjoinRoot_C, sec7f2_adjoinRootToR1, AdjoinRoot.lift_of]
        simp only [sec7f2_polyToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · intro i
        fin_cases i
        · change sec7f2_adjoinRootToR1 (sec7f2_R1ToAdjoinRoot ellipticX) = ellipticX
          rw [sec7f2_R1ToAdjoinRoot_X, sec7f2_adjoinRootToR1, AdjoinRoot.lift_of]
          simp only [sec7f2_polyToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        · change sec7f2_adjoinRootToR1 (sec7f2_R1ToAdjoinRoot ellipticY) = ellipticY
          rw [sec7f2_R1ToAdjoinRoot_Y, sec7f2_adjoinRootToR1, AdjoinRoot.lift_root]
    exact RingHom.congr_fun h z
  right_inv z := by
    have h : sec7f2_R1ToAdjoinRoot.comp sec7f2_adjoinRootToR1 = RingHom.id _ := by
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro b
          simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_adjoinRootToR1,
            AdjoinRoot.lift_of, sec7f2_polyToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          exact sec7f2_R1ToAdjoinRoot_C b
        · simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_adjoinRootToR1,
            AdjoinRoot.lift_of, sec7f2_polyToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          exact sec7f2_R1ToAdjoinRoot_X
      · simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_adjoinRootToR1, AdjoinRoot.lift_root]
        exact sec7f2_R1ToAdjoinRoot_Y
    exact RingHom.congr_fun h z
  map_mul' := sec7f2_R1ToAdjoinRoot.map_mul
  map_add' := sec7f2_R1ToAdjoinRoot.map_add

private theorem sec7f2_R1EquivAdjoinRoot_comp :
    sec7f2_R1EquivAdjoinRoot.toRingHom.comp sec7f2_polyToR1 = AdjoinRoot.of sec7f2_poly1 := by
  apply Polynomial.ringHom_ext
  · intro b
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      sec7f2_polyToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact sec7f2_R1ToAdjoinRoot_C b
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      sec7f2_polyToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact sec7f2_R1ToAdjoinRoot_X

private def sec7f2_R2ToAdjoinRoot : ellipticR2 →+* AdjoinRoot sec7f2_poly2 :=
  Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom ((AdjoinRoot.of sec7f2_poly2).comp Polynomial.C)
      ![AdjoinRoot.of sec7f2_poly2 Polynomial.X, AdjoinRoot.root sec7f2_poly2])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      suffices h0 : (MvPolynomial.eval₂Hom ((AdjoinRoot.of sec7f2_poly2).comp Polynomial.C)
          ![AdjoinRoot.of sec7f2_poly2 Polynomial.X, AdjoinRoot.root sec7f2_poly2])
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
            (MvPolynomial.X 0 - MvPolynomial.X 0 ^ 3)) = 0 by
        rw [h0, zero_mul]
      simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hroot : Polynomial.eval₂ (AdjoinRoot.of sec7f2_poly2)
          (AdjoinRoot.root sec7f2_poly2)
          (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X - Polynomial.X ^ 3)) = 0 :=
        AdjoinRoot.eval₂_root sec7f2_poly2
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        map_sub, map_pow] at hroot
      exact hroot)

private theorem sec7f2_R2ToAdjoinRoot_C (b : B₂) :
    sec7f2_R2ToAdjoinRoot (algebraMap B₂ ellipticR2 b) =
      AdjoinRoot.of sec7f2_poly2 (Polynomial.C b) := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C b)) = _
  rw [Ideal.Quotient.lift_mk]
  simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

private theorem sec7f2_R2ToAdjoinRoot_U :
    sec7f2_R2ToAdjoinRoot ellipticU = AdjoinRoot.of sec7f2_poly2 Polynomial.X := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = _
  rw [Ideal.Quotient.lift_mk]
  simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]

private theorem sec7f2_R2ToAdjoinRoot_V :
    sec7f2_R2ToAdjoinRoot ellipticV = AdjoinRoot.root sec7f2_poly2 := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = _
  rw [Ideal.Quotient.lift_mk]
  simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one]

private def sec7f2_adjoinRootToR2 : AdjoinRoot sec7f2_poly2 →+* ellipticR2 :=
  AdjoinRoot.lift sec7f2_polyToR2 ellipticV (by
    rw [sec7f2_poly2, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      map_sub, map_pow]
    simp only [sec7f2_polyToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      sec7f2_ellipticR2_rel, sub_self])

private def sec7f2_R2EquivAdjoinRoot : ellipticR2 ≃+* AdjoinRoot sec7f2_poly2 where
  toFun := sec7f2_R2ToAdjoinRoot
  invFun := sec7f2_adjoinRootToR2
  left_inv z := by
    have h : sec7f2_adjoinRootToR2.comp sec7f2_R2ToAdjoinRoot = RingHom.id _ := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro b
        change sec7f2_adjoinRootToR2 (sec7f2_R2ToAdjoinRoot (algebraMap B₂ ellipticR2 b)) =
          algebraMap B₂ ellipticR2 b
        rw [sec7f2_R2ToAdjoinRoot_C, sec7f2_adjoinRootToR2, AdjoinRoot.lift_of]
        simp only [sec7f2_polyToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · intro i
        fin_cases i
        · change sec7f2_adjoinRootToR2 (sec7f2_R2ToAdjoinRoot ellipticU) = ellipticU
          rw [sec7f2_R2ToAdjoinRoot_U, sec7f2_adjoinRootToR2, AdjoinRoot.lift_of]
          simp only [sec7f2_polyToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        · change sec7f2_adjoinRootToR2 (sec7f2_R2ToAdjoinRoot ellipticV) = ellipticV
          rw [sec7f2_R2ToAdjoinRoot_V, sec7f2_adjoinRootToR2, AdjoinRoot.lift_root]
    exact RingHom.congr_fun h z
  right_inv z := by
    have h : sec7f2_R2ToAdjoinRoot.comp sec7f2_adjoinRootToR2 = RingHom.id _ := by
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro b
          simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_adjoinRootToR2,
            AdjoinRoot.lift_of, sec7f2_polyToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          exact sec7f2_R2ToAdjoinRoot_C b
        · simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_adjoinRootToR2,
            AdjoinRoot.lift_of, sec7f2_polyToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          exact sec7f2_R2ToAdjoinRoot_U
      · simp only [RingHom.comp_apply, RingHom.id_apply, sec7f2_adjoinRootToR2, AdjoinRoot.lift_root]
        exact sec7f2_R2ToAdjoinRoot_V
    exact RingHom.congr_fun h z
  map_mul' := sec7f2_R2ToAdjoinRoot.map_mul
  map_add' := sec7f2_R2ToAdjoinRoot.map_add

private theorem sec7f2_R2EquivAdjoinRoot_comp :
    sec7f2_R2EquivAdjoinRoot.toRingHom.comp sec7f2_polyToR2 = AdjoinRoot.of sec7f2_poly2 := by
  apply Polynomial.ringHom_ext
  · intro b
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      sec7f2_polyToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact sec7f2_R2ToAdjoinRoot_C b
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      sec7f2_polyToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact sec7f2_R2ToAdjoinRoot_U

private theorem sec7f2_polyToR1_finite_flat :
    sec7f2_polyToR1.Finite ∧ sec7f2_polyToR1.Flat := by
  let _ : Algebra (Polynomial B₂) ellipticR1 := sec7f2_polyToR1.toAlgebra
  let e : ellipticR1 ≃ₗ[Polynomial B₂] AdjoinRoot sec7f2_poly1 :=
    { sec7f2_R1EquivAdjoinRoot.toAddEquiv with
      map_smul' := fun p x ↦ by
        rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
        change sec7f2_R1EquivAdjoinRoot (sec7f2_polyToR1 p * x) =
          AdjoinRoot.of sec7f2_poly1 p * sec7f2_R1EquivAdjoinRoot x
        rw [map_mul]
        exact congrArg (· * _) (RingHom.congr_fun sec7f2_R1EquivAdjoinRoot_comp p) }
  let pb := AdjoinRoot.powerBasis' sec7f2_poly1_monic
  have hfinA : Module.Finite (Polynomial B₂) (AdjoinRoot sec7f2_poly1) := pb.finite
  have hfreeA : Module.Free (Polynomial B₂) (AdjoinRoot sec7f2_poly1) :=
    Module.Free.of_basis pb.basis
  have hfin : Module.Finite (Polynomial B₂) ellipticR1 := Module.Finite.equiv e.symm
  have hfree : Module.Free (Polynomial B₂) ellipticR1 := Module.Free.of_equiv e.symm
  have hflat : Module.Flat (Polynomial B₂) ellipticR1 := inferInstance
  exact ⟨hfin, hflat⟩

private theorem sec7f2_polyToR2_finite_flat :
    sec7f2_polyToR2.Finite ∧ sec7f2_polyToR2.Flat := by
  let _ : Algebra (Polynomial B₂) ellipticR2 := sec7f2_polyToR2.toAlgebra
  let e : ellipticR2 ≃ₗ[Polynomial B₂] AdjoinRoot sec7f2_poly2 :=
    { sec7f2_R2EquivAdjoinRoot.toAddEquiv with
      map_smul' := fun p x ↦ by
        rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
        change sec7f2_R2EquivAdjoinRoot (sec7f2_polyToR2 p * x) =
          AdjoinRoot.of sec7f2_poly2 p * sec7f2_R2EquivAdjoinRoot x
        rw [map_mul]
        exact congrArg (· * _) (RingHom.congr_fun sec7f2_R2EquivAdjoinRoot_comp p) }
  let pb := AdjoinRoot.powerBasis' sec7f2_poly2_monic
  have hfinA : Module.Finite (Polynomial B₂) (AdjoinRoot sec7f2_poly2) := pb.finite
  have hfreeA : Module.Free (Polynomial B₂) (AdjoinRoot sec7f2_poly2) :=
    Module.Free.of_basis pb.basis
  have hfin : Module.Finite (Polynomial B₂) ellipticR2 := Module.Finite.equiv e.symm
  have hfree : Module.Free (Polynomial B₂) ellipticR2 := Module.Free.of_equiv e.symm
  have hflat : Module.Flat (Polynomial B₂) ellipticR2 := inferInstance
  exact ⟨hfin, hflat⟩

private def sec7f2_away0ToR1 :
    Away (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X (0 : Fin 2)) →+*
      ellipticR1 :=
  sec7f2_polyToR1.comp sec7f2_polyEquivAway0.symm.toRingHom

private def sec7f2_away1ToR2 :
    Away (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X (1 : Fin 2)) →+*
      ellipticR2 :=
  sec7f2_polyToR2.comp sec7f2_polyEquivAway1.symm.toRingHom

private theorem sec7f2_away0ToR1_finite_flat :
    sec7f2_away0ToR1.Finite ∧ sec7f2_away0ToR1.Flat :=
  ⟨sec7f2_polyToR1_finite_flat.1.comp
      (RingHom.Finite.of_surjective _ sec7f2_polyEquivAway0.symm.surjective),
    RingHom.Flat.comp
      (RingHom.Flat.of_bijective sec7f2_polyEquivAway0.symm.bijective)
      sec7f2_polyToR1_finite_flat.2⟩

private theorem sec7f2_away1ToR2_finite_flat :
    sec7f2_away1ToR2.Finite ∧ sec7f2_away1ToR2.Flat :=
  ⟨sec7f2_polyToR2_finite_flat.1.comp
      (RingHom.Finite.of_surjective _ sec7f2_polyEquivAway1.symm.surjective),
    RingHom.Flat.comp
      (RingHom.Flat.of_bijective sec7f2_polyEquivAway1.symm.bijective)
      sec7f2_polyToR2_finite_flat.2⟩

private theorem sec7f2_away0ToR1_coeff (b : B₂) :
    sec7f2_away0ToR1 (coeffToAway B₂ 1 0 b) = algebraMap B₂ ellipticR1 b := by
  rw [← sec7f2_polyEquivAway0_C]
  simp only [sec7f2_away0ToR1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, sec7f2_polyToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem sec7f2_away0ToR1_coord :
    sec7f2_away0ToR1 (chartCoord B₂ 1 0 ⟨1, by decide⟩) = ellipticX := by
  rw [← sec7f2_polyEquivAway0_X]
  simp only [sec7f2_away0ToR1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, sec7f2_polyToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem sec7f2_away1ToR2_coeff (b : B₂) :
    sec7f2_away1ToR2 (coeffToAway B₂ 1 1 b) = algebraMap B₂ ellipticR2 b := by
  rw [← sec7f2_polyEquivAway1_C]
  simp only [sec7f2_away1ToR2, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, sec7f2_polyToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem sec7f2_away1ToR2_coord :
    sec7f2_away1ToR2 (chartCoord B₂ 1 1 ⟨0, by decide⟩) = ellipticU := by
  rw [← sec7f2_polyEquivAway1_X]
  simp only [sec7f2_away1ToR2, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, sec7f2_polyToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private def sec7f2_overlapEval : MvPolynomial (Fin 2) B₂ →+* Localization.Away ellipticX :=
  MvPolynomial.eval₂Hom (algebraMap B₂ (Localization.Away ellipticX))
    ![1, algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX]

private theorem sec7f2_overlapEval_prod_isUnit :
    IsUnit (sec7f2_overlapEval (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))) := by
  simp only [map_mul, sec7f2_overlapEval, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  exact IsLocalization.Away.algebraMap_isUnit ellipticX

private def sec7f2_away01ToLocX :
    Away (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) →+*
      Localization.Away ellipticX :=
  (Localization.awayLift sec7f2_overlapEval
    (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))
    sec7f2_overlapEval_prod_isUnit).comp
    (algebraMap
      (Away (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)))
      (Localization (Submonoid.powers
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) B₂))))

private theorem sec7f2_away01ToLocX_val_mul
    (z : Away (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)))
    (k : ℕ) (a : MvPolynomial (Fin 2) B₂)
    (hz : z.val = Localization.mk a
      (⟨(MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ k, ⟨k, rfl⟩⟩ :
        Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
          MvPolynomial (Fin 2) B₂))) :
    sec7f2_away01ToLocX z *
      sec7f2_overlapEval ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ k) =
      sec7f2_overlapEval a := by
  set θ := Localization.awayLift sec7f2_overlapEval
    (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) sec7f2_overlapEval_prod_isUnit
  have key : z.val * algebraMap (MvPolynomial (Fin 2) B₂) _
      ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ k) =
      algebraMap (MvPolynomial (Fin 2) B₂) _ a := by
    rw [hz, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  have h2 := congrArg θ key
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h2
  change θ z.val * _ = _
  exact h2

private theorem sec7f2_away01_comp_awayMap0 :
    sec7f2_away01ToLocX.comp
      (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (X_mem_one B₂ 1 1)
        (rfl : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) =
          MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))) =
      (algebraMap ellipticR1 (Localization.Away ellipticX)).comp sec7f2_away0ToR1 := by
  have hpoly :
      (sec7f2_away01ToLocX.comp
        (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (X_mem_one B₂ 1 1) rfl)).comp sec7f2_polyEquivAway0.toRingHom =
      ((algebraMap ellipticR1 (Localization.Away ellipticX)).comp sec7f2_away0ToR1).comp
        sec7f2_polyEquivAway0.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        sec7f2_polyEquivAway0_C, sec7f2_away0ToR1_coeff]
      rw [coeffToAway_eq_mk]
      have hmul := sec7f2_away01ToLocX_val_mul
        (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (X_mem_one B₂ 1 1) rfl
          (Away.mk (polyGrading B₂ 1) (X_mem_one B₂ 1 0) 0 (MvPolynomial.C b) (C_mem_zero B₂ 1 b)))
        0 (MvPolynomial.C b) (by
          rw [Away.mk, HomogeneousLocalization.val_awayMap_mk]
          simp only [pow_zero, mul_one])
      simp only [pow_zero, map_one, mul_one, sec7f2_overlapEval, MvPolynomial.eval₂Hom_C] at hmul
      rw [hmul, ← IsScalarTower.algebraMap_apply B₂ ellipticR1 (Localization.Away ellipticX)]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        sec7f2_polyEquivAway0_X, sec7f2_away0ToR1_coord]
      have hmul := sec7f2_away01ToLocX_val_mul
        (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (X_mem_one B₂ 1 1) rfl (chartCoord B₂ 1 0 ⟨1, by decide⟩))
        1 (MvPolynomial.X (1 : Fin 2) * MvPolynomial.X (1 : Fin 2)) (by
          rw [chartCoord, Away.mk, HomogeneousLocalization.val_awayMap_mk]
          simp only [pow_one])
      simp only [pow_one, map_mul, sec7f2_overlapEval, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hmul
      set x := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
      have hx : IsUnit x := IsLocalization.Away.algebraMap_isUnit ellipticX
      exact hx.mul_right_cancel hmul
  ext z
  obtain ⟨p, rfl⟩ := sec7f2_polyEquivAway0.surjective z
  exact RingHom.congr_fun hpoly p

private theorem sec7f2_away01_comp_awayMap1 :
    sec7f2_away01ToLocX.comp
      (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (X_mem_one B₂ 1 0)
        (mul_comm (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)))) =
      (ellipticGlueIso.symm.toRingHom.comp
        (algebraMap ellipticR2 (Localization.Away ellipticU))).comp sec7f2_away1ToR2 := by
  have hpoly :
      (sec7f2_away01ToLocX.comp
        (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (X_mem_one B₂ 1 0) (mul_comm _ _))).comp sec7f2_polyEquivAway1.toRingHom =
      ((ellipticGlueIso.symm.toRingHom.comp
        (algebraMap ellipticR2 (Localization.Away ellipticU))).comp sec7f2_away1ToR2).comp
        sec7f2_polyEquivAway1.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        sec7f2_polyEquivAway1_C, sec7f2_away1ToR2_coeff]
      rw [coeffToAway_eq_mk]
      have hmul := sec7f2_away01ToLocX_val_mul
        (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (X_mem_one B₂ 1 0) (mul_comm _ _)
          (Away.mk (polyGrading B₂ 1) (X_mem_one B₂ 1 1) 0 (MvPolynomial.C b) (C_mem_zero B₂ 1 b)))
        0 (MvPolynomial.C b) (by
          rw [Away.mk, HomogeneousLocalization.val_awayMap_mk]
          simp only [pow_zero, mul_one])
      simp only [pow_zero, map_one, mul_one, sec7f2_overlapEval, MvPolynomial.eval₂Hom_C] at hmul
      rw [hmul, ← IsScalarTower.algebraMap_apply B₂ ellipticR2 (Localization.Away ellipticU)]
      exact (ellipticGlueIso.symm.commutes b).symm
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        sec7f2_polyEquivAway1_X, sec7f2_away1ToR2_coord]
      have hmul := sec7f2_away01ToLocX_val_mul
        (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (X_mem_one B₂ 1 0) (mul_comm _ _) (chartCoord B₂ 1 1 ⟨0, by decide⟩))
        1 (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (0 : Fin 2)) (by
          rw [chartCoord, Away.mk, HomogeneousLocalization.val_awayMap_mk]
          simp only [pow_one])
      simp only [pow_one, map_mul, sec7f2_overlapEval, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hmul
      have hu : ellipticGlueIso.symm (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU) =
          IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX := by
        apply ellipticGlueIso.injective
        rw [ellipticGlueIso.apply_symm_apply]
        have hx1 := ellipticGlueIso_spec.1
        have h1 : ellipticGlueIso (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) *
            ellipticGlueIso (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX) = 1 := by
          rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
        rw [hx1] at h1
        have hu1 : algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU *
            IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU = 1 :=
          IsLocalization.Away.mul_invSelf ellipticU
        calc algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU
            = algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU *
                (IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU *
                  ellipticGlueIso (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX)) := by
              rw [h1, mul_one]
          _ = (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU *
                IsLocalization.Away.invSelf (S := Localization.Away ellipticU) ellipticU) *
                ellipticGlueIso (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX) := by
              rw [mul_assoc]
          _ = ellipticGlueIso (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX) := by
              rw [hu1, one_mul]
      change _ = ellipticGlueIso.symm (algebraMap ellipticR2 (Localization.Away ellipticU) ellipticU)
      rw [hu]
      set x := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
      have hx : IsUnit x := IsLocalization.Away.algebraMap_isUnit ellipticX
      apply hx.mul_right_cancel
      rw [hmul, mul_comm, IsLocalization.Away.mul_invSelf]
  ext z
  obtain ⟨p, rfl⟩ := sec7f2_polyEquivAway1.surjective z
  exact RingHom.congr_fun hpoly p

private theorem sec7f2_ellipticCurve_hom_ext {Z : Scheme.{0}}
    {f g : Limits.colimit ellipticSpan ⟶ Z}
    (ht : Limits.colimit.ι ellipticSpan (some true) ≫ f =
      Limits.colimit.ι ellipticSpan (some true) ≫ g)
    (hf : Limits.colimit.ι ellipticSpan (some false) ≫ f =
      Limits.colimit.ι ellipticSpan (some false) ≫ g) : f = g := by
  apply Limits.colimit.hom_ext
  intro j
  cases j with
  | none =>
    have hw : ellipticSpan.map (.init true) ≫ Limits.colimit.ι ellipticSpan (some true) =
        Limits.colimit.ι ellipticSpan none :=
      Limits.colimit.w ellipticSpan (.init true)
    rw [← hw, Category.assoc, Category.assoc, ht]
  | some b =>
    cases b with
    | true => exact ht
    | false => exact hf

private def sec7f2_f1 :
    Spec (CommRingCat.of ellipticR1) ⟶
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (MvPolynomial.X (0 : Fin 2))).toScheme :=
  Spec.map (CommRingCat.ofHom sec7f2_away0ToR1) ≫
    (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
      (MvPolynomial.X (0 : Fin 2)) (X_mem_one B₂ 1 0) Nat.one_pos).inv

private def sec7f2_f2 :
    Spec (CommRingCat.of ellipticR2) ⟶
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (MvPolynomial.X (1 : Fin 2))).toScheme :=
  Spec.map (CommRingCat.ofHom sec7f2_away1ToR2) ≫
    (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
      (MvPolynomial.X (1 : Fin 2)) (X_mem_one B₂ 1 1) Nat.one_pos).inv

private theorem sec7f2_doubleCover_glue :
    ellipticι1 ≫ (sec7f2_f1 ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (MvPolynomial.X (0 : Fin 2))).ι) =
    ellipticι2 ≫ (sec7f2_f2 ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (MvPolynomial.X (1 : Fin 2))).ι) := by
  have h1 : sec7f2_f1 ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (MvPolynomial.X (0 : Fin 2))).ι =
      Spec.map (CommRingCat.ofHom sec7f2_away0ToR1) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (MvPolynomial.X 0) (X_mem_one B₂ 1 0) Nat.one_pos := by
    rw [sec7f2_f1, Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  have h2 : sec7f2_f2 ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (MvPolynomial.X (1 : Fin 2))).ι =
      Spec.map (CommRingCat.ofHom sec7f2_away1ToR2) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (MvPolynomial.X 1) (X_mem_one B₂ 1 1) Nat.one_pos := by
    rw [sec7f2_f2, Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  rw [h1, h2, ellipticι1, ellipticι2, ← Category.assoc, ← Spec.map_comp,
    ← Category.assoc, ← Spec.map_comp]
  have hc1 : CommRingCat.ofHom sec7f2_away0ToR1 ≫
      CommRingCat.ofHom (algebraMap ellipticR1 (Localization.Away ellipticX)) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap
        (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (X_mem_one B₂ 1 1)
        (rfl : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) =
          MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))) ≫
      CommRingCat.ofHom sec7f2_away01ToLocX :=
    CommRingCat.hom_ext sec7f2_away01_comp_awayMap0.symm
  have hc2 : CommRingCat.ofHom sec7f2_away1ToR2 ≫
      CommRingCat.ofHom (ellipticGlueIso.symm.toRingHom.comp
        (algebraMap ellipticR2 (Localization.Away ellipticU))) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap
        (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (X_mem_one B₂ 1 0)
        (mul_comm (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)))) ≫
      CommRingCat.ofHom sec7f2_away01ToLocX :=
    CommRingCat.hom_ext sec7f2_away01_comp_awayMap1.symm
  rw [hc1, hc2, Spec.map_comp, Category.assoc, Spec.map_comp, Category.assoc]
  rw [Proj.SpecMap_awayMap_awayι (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
    (X_mem_one B₂ 1 0) Nat.one_pos (X_mem_one B₂ 1 1) rfl]
  rw [Proj.SpecMap_awayMap_awayι (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
    (X_mem_one B₂ 1 1) Nat.one_pos (X_mem_one B₂ 1 0)
    (mul_comm (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)))]

private def sec7f2_doubleCoverCocone : Cocone ellipticSpan :=
  WidePushoutShape.mkCocone
    (ellipticι1 ≫ sec7f2_f1 ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
      (MvPolynomial.X (0 : Fin 2))).ι)
    (fun b ↦ match b with
      | true => sec7f2_f1 ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (MvPolynomial.X (0 : Fin 2))).ι
      | false => sec7f2_f2 ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (MvPolynomial.X (1 : Fin 2))).ι)
    (fun b ↦ match b with
      | true => rfl
      | false => sec7f2_doubleCover_glue.symm)

private def sec7f2_doubleCover : ellipticCurve ⟶ (projLineB 2).left :=
  Limits.colimit.desc ellipticSpan sec7f2_doubleCoverCocone

private theorem sec7f2_doubleCover_ι_true :
    Limits.colimit.ι ellipticSpan (some true) ≫ sec7f2_doubleCover =
      sec7f2_f1 ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (MvPolynomial.X (0 : Fin 2))).ι :=
  Limits.colimit.ι_desc sec7f2_doubleCoverCocone (some true)

private theorem sec7f2_doubleCover_ι_false :
    Limits.colimit.ι ellipticSpan (some false) ≫ sec7f2_doubleCover =
      sec7f2_f2 ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
        (MvPolynomial.X (1 : Fin 2))).ι :=
  Limits.colimit.ι_desc sec7f2_doubleCoverCocone (some false)

private theorem sec7f2_basicOpen_ι_projLineB_hom (i : Fin 2) :
    ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X i)).ι :
        _ ⟶ (projLineB 2).left) ≫ (projLineB 2).hom =
    Proj.basicOpenToSpec (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X i) ≫
      Spec.map (CommRingCat.ofHom (coeffToAway B₂ 1 i)) := by
  let iso := Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
    (MvPolynomial.X i) (X_mem_one B₂ 1 i) Nat.one_pos
  have h1 : iso.inv ≫
      (((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X i)).ι :
        _ ⟶ (projLineB 2).left) ≫ (projLineB 2).hom) =
      Spec.map (CommRingCat.ofHom (coeffToAway B₂ 1 i)) := by
    change (iso.inv ≫ (Proj.basicOpen _ _).ι) ≫
      Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap B₂ _)) = _
    rw [Proj.basicOpenIsoSpec_inv_ι, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    congr 1
  rw [Iso.inv_comp_eq] at h1
  exact h1

private theorem sec7f2_comp_basicOpen_ι_projLineB_hom {W : Scheme.{0}} (i : Fin 2)
    (g : W ⟶ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
      (MvPolynomial.X i)).toScheme) :
    (g ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X i)).ι) ≫
      (projLineB 2).hom =
    (g ≫ Proj.basicOpenToSpec (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X i)) ≫
      Spec.map (CommRingCat.ofHom (coeffToAway B₂ 1 i)) :=
  (Category.assoc g
      ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X i)).ι :
        _ ⟶ (projLineB 2).left)
      (projLineB 2).hom).trans
    ((congrArg (g ≫ ·) (sec7f2_basicOpen_ι_projLineB_hom i)).trans (Category.assoc _ _ _).symm)

private theorem sec7f2_ι_comp_over {b : Bool} (π' : ellipticCurve ⟶ (projLineB 2).left)
    (hπ' : π' ≫ (projLineB 2).hom = ellipticMap) :
    (Limits.colimit.ι ellipticSpan (some b) ≫ π') ≫ (projLineB 2).hom =
      Limits.colimit.ι ellipticSpan (some b) ≫ ellipticMap :=
  (Category.assoc (Limits.colimit.ι ellipticSpan (some b))
      (π' : Limits.colimit ellipticSpan ⟶ (projLineB 2).left) (projLineB 2).hom).trans
    (congrArg (Limits.colimit.ι ellipticSpan (some b) ≫ ·) hπ')

private theorem sec7f2_doubleCover_hom :
    sec7f2_doubleCover ≫ (projLineB 2).hom = ellipticMap := by
  apply sec7f2_ellipticCurve_hom_ext
  · refine (Category.assoc (Limits.colimit.ι ellipticSpan (some true))
        (sec7f2_doubleCover : Limits.colimit ellipticSpan ⟶ (projLineB 2).left)
        (projLineB 2).hom).symm.trans ?_
    refine (congrArg (· ≫ (projLineB 2).hom) sec7f2_doubleCover_ι_true).trans ?_
    refine (sec7f2_comp_basicOpen_ι_projLineB_hom 0 sec7f2_f1).trans ?_
    have hspec : sec7f2_f1 ≫ Proj.basicOpenToSpec (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (MvPolynomial.X 0) =
        Spec.map (CommRingCat.ofHom sec7f2_away0ToR1) := by
      rw [sec7f2_f1, Category.assoc,
        ← Proj.basicOpenIsoSpec_hom (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (MvPolynomial.X 0) (X_mem_one B₂ 1 0) Nat.one_pos,
        Iso.inv_hom_id, Category.comp_id]
    rw [hspec, ← Spec.map_comp]
    have hring : Spec.map (CommRingCat.ofHom (coeffToAway B₂ 1 0) ≫
        CommRingCat.ofHom sec7f2_away0ToR1) =
        Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR1)) := by
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext sec7f2_away0ToR1_coeff)
    rw [ellipticMap, Limits.colimit.ι_desc]
    exact hring
  · refine (Category.assoc (Limits.colimit.ι ellipticSpan (some false))
        (sec7f2_doubleCover : Limits.colimit ellipticSpan ⟶ (projLineB 2).left)
        (projLineB 2).hom).symm.trans ?_
    refine (congrArg (· ≫ (projLineB 2).hom) sec7f2_doubleCover_ι_false).trans ?_
    refine (sec7f2_comp_basicOpen_ι_projLineB_hom 1 sec7f2_f2).trans ?_
    have hspec : sec7f2_f2 ≫ Proj.basicOpenToSpec (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (MvPolynomial.X 1) =
        Spec.map (CommRingCat.ofHom sec7f2_away1ToR2) := by
      rw [sec7f2_f2, Category.assoc,
        ← Proj.basicOpenIsoSpec_hom (MvPolynomial.homogeneousSubmodule (Fin 2) B₂)
          (MvPolynomial.X 1) (X_mem_one B₂ 1 1) Nat.one_pos,
        Iso.inv_hom_id, Category.comp_id]
    rw [hspec, ← Spec.map_comp]
    have hring : Spec.map (CommRingCat.ofHom (coeffToAway B₂ 1 1) ≫
        CommRingCat.ofHom sec7f2_away1ToR2) =
        Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR2)) := by
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext sec7f2_away1ToR2_coeff)
    rw [ellipticMap, Limits.colimit.ι_desc]
    exact hring

end Sec7f2DoubleCover

/-- Paper: Complete Definition A.7.5.5, p. 587 ("the double cover of `ℙ¹_B` given on its two affine charts
by (7.5.4)"). There is a unique `B`-morphism `E → ℙ¹_B` which on the first chart factors through
`D₊(x₀) ≅ Spec (B[x₀, x₁]_{x₀})₀` by sending `x₁/x₀ ↦ x` and on the second chart factors through
`D₊(x₁) ≅ Spec (B[x₀, x₁]_{x₁})₀` by sending `x₀/x₁ ↦ u`; on both charts it is finite flat. -/
theorem exists_ellipticDoubleCover :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) B₂
    letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
    ∃! π : ellipticCurve ⟶ (projLineB 2).left,
      π ≫ (projLineB 2).hom = ellipticMap ∧
      (∃ f₁ : Spec (CommRingCat.of ellipticR1) ⟶
          (Proj.basicOpen 𝒜 (MvPolynomial.X 0)).toScheme,
        Limits.colimit.ι ellipticSpan (some true) ≫ π = f₁ ≫ (Proj.basicOpen 𝒜 _).ι ∧
        (∀ y : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)),
          y.val = Localization.mk (MvPolynomial.X (1 : Fin 2))
            ⟨MvPolynomial.X (0 : Fin 2), Submonoid.mem_powers _⟩ →
          (Scheme.Spec.preimage (f₁ ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 0))).unop.hom y =
            ellipticX) ∧
        IsFinite f₁ ∧ Flat f₁) ∧
      (∃ f₂ : Spec (CommRingCat.of ellipticR2) ⟶
          (Proj.basicOpen 𝒜 (MvPolynomial.X 1)).toScheme,
        Limits.colimit.ι ellipticSpan (some false) ≫ π = f₂ ≫ (Proj.basicOpen 𝒜 _).ι ∧
        (∀ y : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (1 : Fin 2)),
          y.val = Localization.mk (MvPolynomial.X (0 : Fin 2))
            ⟨MvPolynomial.X (1 : Fin 2), Submonoid.mem_powers _⟩ →
          (Scheme.Spec.preimage (f₂ ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 1))).unop.hom y =
            ellipticU) ∧
        IsFinite f₂ ∧ Flat f₂) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) B₂
  let _ : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  refine ⟨sec7f2_doubleCover, ⟨sec7f2_doubleCover_hom, ?_, ?_⟩, ?_⟩
  · refine ⟨sec7f2_f1, sec7f2_doubleCover_ι_true, ?_, ?_, ?_⟩
    · intro y hy
      have hspec : sec7f2_f1 ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 0) =
          Spec.map (CommRingCat.ofHom sec7f2_away0ToR1) := by
        rw [sec7f2_f1, Category.assoc,
          ← Proj.basicOpenIsoSpec_hom 𝒜 (MvPolynomial.X 0)
            (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one B₂ 1 0) Nat.one_pos,
          Iso.inv_hom_id, Category.comp_id]
      have hpre : (Scheme.Spec.preimage (sec7f2_f1 ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 0))).unop =
          CommRingCat.ofHom sec7f2_away0ToR1 := by
        rw [hspec]
        exact congrArg Quiver.Hom.unop
          (Scheme.Spec.preimage_map (f := (CommRingCat.ofHom sec7f2_away0ToR1).op))
      rw [hpre]
      have hy' : y = Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord B₂ 1 0 ⟨1, by decide⟩ := by
        rw [HomogeneousLocalization.ext_iff_val, hy,
          Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord, HomogeneousLocalization.Away.val_mk]
        simp only [pow_one]
      rw [hy']
      exact sec7f2_away0ToR1_coord
    · have : IsFinite (Spec.map (CommRingCat.ofHom sec7f2_away0ToR1)) :=
        (IsFinite.SpecMap_iff _).mpr sec7f2_away0ToR1_finite_flat.1
      exact MorphismProperty.comp_mem _ _ _ this inferInstance
    · have : Flat (Spec.map (CommRingCat.ofHom sec7f2_away0ToR1)) :=
        Flat.SpecMap_iff.mpr sec7f2_away0ToR1_finite_flat.2
      exact MorphismProperty.comp_mem _ _ _ this inferInstance
  · refine ⟨sec7f2_f2, sec7f2_doubleCover_ι_false, ?_, ?_, ?_⟩
    · intro y hy
      have hspec : sec7f2_f2 ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 1) =
          Spec.map (CommRingCat.ofHom sec7f2_away1ToR2) := by
        rw [sec7f2_f2, Category.assoc,
          ← Proj.basicOpenIsoSpec_hom 𝒜 (MvPolynomial.X 1)
            (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one B₂ 1 1) Nat.one_pos,
          Iso.inv_hom_id, Category.comp_id]
      have hpre : (Scheme.Spec.preimage (sec7f2_f2 ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 1))).unop =
          CommRingCat.ofHom sec7f2_away1ToR2 := by
        rw [hspec]
        exact congrArg Quiver.Hom.unop
          (Scheme.Spec.preimage_map (f := (CommRingCat.ofHom sec7f2_away1ToR2).op))
      rw [hpre]
      have hy' : y = Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord B₂ 1 1 ⟨0, by decide⟩ := by
        rw [HomogeneousLocalization.ext_iff_val, hy,
          Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord, HomogeneousLocalization.Away.val_mk]
        simp only [pow_one]
      rw [hy']
      exact sec7f2_away1ToR2_coord
    · have : IsFinite (Spec.map (CommRingCat.ofHom sec7f2_away1ToR2)) :=
        (IsFinite.SpecMap_iff _).mpr sec7f2_away1ToR2_finite_flat.1
      exact MorphismProperty.comp_mem _ _ _ this inferInstance
    · have : Flat (Spec.map (CommRingCat.ofHom sec7f2_away1ToR2)) :=
        Flat.SpecMap_iff.mpr sec7f2_away1ToR2_finite_flat.2
      exact MorphismProperty.comp_mem _ _ _ this inferInstance
  · rintro π' ⟨hπ'_hom, ⟨f₁', hf₁', hf₁'_X, -, -⟩, ⟨f₂', hf₂', hf₂'_U, -, -⟩⟩
    have hf₁_eq : f₁' = sec7f2_f1 := by
      let iso0 := Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 0)
        (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one B₂ 1 0) Nat.one_pos
      rw [← cancel_mono iso0.hom]
      have hspec1 : sec7f2_f1 ≫ iso0.hom = Spec.map (CommRingCat.ofHom sec7f2_away0ToR1) := by
        rw [sec7f2_f1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hspec1]
      set φ₁' : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)) →+* ellipticR1 :=
        (Scheme.Spec.preimage (f₁' ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 0))).unop.hom
      have hf₁'_spec : f₁' ≫ iso0.hom = Spec.map (CommRingCat.ofHom φ₁') := by
        change f₁' ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 0) = _
        exact (Scheme.Spec.map_preimage (f₁' ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 0))).symm
      rw [hf₁'_spec]
      congr 1
      apply CommRingCat.hom_ext
      have hpoly : φ₁'.comp sec7f2_polyEquivAway0.toRingHom =
          sec7f2_away0ToR1.comp sec7f2_polyEquivAway0.toRingHom := by
        apply Polynomial.ringHom_ext
        · intro b
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            sec7f2_polyEquivAway0_C, sec7f2_away0ToR1_coeff]
          have hcomp : Spec.map (CommRingCat.ofHom
              (φ₁'.comp (Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway B₂ 1 0))) =
              Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR1)) := by
            have hof : CommRingCat.ofHom
                (φ₁'.comp (Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway B₂ 1 0)) =
                CommRingCat.ofHom (Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway B₂ 1 0) ≫
                  CommRingCat.ofHom φ₁' := rfl
            rw [hof, Spec.map_comp, ← hf₁'_spec]
            refine (sec7f2_comp_basicOpen_ι_projLineB_hom 0 f₁').symm.trans ?_
            refine (congrArg (· ≫ (projLineB 2).hom) hf₁'.symm).trans ?_
            exact (sec7f2_ι_comp_over (b := true) π' hπ'_hom).trans
              (Limits.colimit.ι_desc (F := ellipticSpan) _ (some true))
          have hring := Scheme.Spec.map_injective hcomp
          exact congrArg (fun f ↦ f.unop.hom b) hring
        · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            sec7f2_polyEquivAway0_X, sec7f2_away0ToR1_coord]
          exact hf₁'_X (Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord B₂ 1 0 ⟨1, by decide⟩)
            (by
              rw [Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord,
                HomogeneousLocalization.Away.val_mk]
              simp only [pow_one])
      ext z
      obtain ⟨p, rfl⟩ := sec7f2_polyEquivAway0.surjective z
      exact RingHom.congr_fun hpoly p
    have hf₂_eq : f₂' = sec7f2_f2 := by
      let iso1 := Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 1)
        (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one B₂ 1 1) Nat.one_pos
      rw [← cancel_mono iso1.hom]
      have hspec2 : sec7f2_f2 ≫ iso1.hom = Spec.map (CommRingCat.ofHom sec7f2_away1ToR2) := by
        rw [sec7f2_f2, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hspec2]
      set φ₂' : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (1 : Fin 2)) →+* ellipticR2 :=
        (Scheme.Spec.preimage (f₂' ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 1))).unop.hom
      have hf₂'_spec : f₂' ≫ iso1.hom = Spec.map (CommRingCat.ofHom φ₂') := by
        change f₂' ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 1) = _
        exact (Scheme.Spec.map_preimage (f₂' ≫ Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 1))).symm
      rw [hf₂'_spec]
      congr 1
      apply CommRingCat.hom_ext
      have hpoly : φ₂'.comp sec7f2_polyEquivAway1.toRingHom =
          sec7f2_away1ToR2.comp sec7f2_polyEquivAway1.toRingHom := by
        apply Polynomial.ringHom_ext
        · intro b
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            sec7f2_polyEquivAway1_C, sec7f2_away1ToR2_coeff]
          have hcomp : Spec.map (CommRingCat.ofHom
              (φ₂'.comp (Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway B₂ 1 1))) =
              Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR2)) := by
            have hof : CommRingCat.ofHom
                (φ₂'.comp (Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway B₂ 1 1)) =
                CommRingCat.ofHom (Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway B₂ 1 1) ≫
                  CommRingCat.ofHom φ₂' := rfl
            rw [hof, Spec.map_comp, ← hf₂'_spec]
            refine (sec7f2_comp_basicOpen_ι_projLineB_hom 1 f₂').symm.trans ?_
            refine (congrArg (· ≫ (projLineB 2).hom) hf₂'.symm).trans ?_
            exact (sec7f2_ι_comp_over (b := false) π' hπ'_hom).trans
              (Limits.colimit.ι_desc (F := ellipticSpan) _ (some false))
          have hring := Scheme.Spec.map_injective hcomp
          exact congrArg (fun f ↦ f.unop.hom b) hring
        · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            sec7f2_polyEquivAway1_X, sec7f2_away1ToR2_coord]
          exact hf₂'_U (Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord B₂ 1 1 ⟨0, by decide⟩)
            (by
              rw [Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord,
                HomogeneousLocalization.Away.val_mk]
              simp only [pow_one])
      ext z
      obtain ⟨p, rfl⟩ := sec7f2_polyEquivAway1.surjective z
      exact RingHom.congr_fun hpoly p
    apply sec7f2_ellipticCurve_hom_ext
    · rw [hf₁', hf₁_eq, ← sec7f2_doubleCover_ι_true]
    · rw [hf₂', hf₂_eq, ← sec7f2_doubleCover_ι_false]

end EllipticDef

/-! ### Lemma 7.5.6: the elliptic calculation -/

section EllipticCalc

/-- Paper: Complete Lemma A.7.5.6, p. 587. The Betti ranks of the elliptic curve `E`: `1, 2, 1` in degrees
`0, 1, 2`, and `0` in all other degrees. -/
@[expose] def ellipticBetti : ℤ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ => 0

section Sec7f2Geometry

open HomogeneousLocalization Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra instEllipticSpanOpenSec7f2

private def sec7f2_half : B₂ :=
  IsLocalization.Away.invSelf (S := B₂) (((2 : ℕ+) : ℕ) : ℤ)

private theorem sec7f2_two_mul_half : (2 : B₂) * sec7f2_half = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := B₂) (((2 : ℕ+) : ℕ) : ℤ)
  change algebraMap ℤ B₂ (2 : ℤ) * sec7f2_half = 1 at h
  simpa only [map_ofNat] using h

private theorem sec7f2_nontrivial_B2 : Nontrivial B₂ :=
  (bettiToRat 2).domain_nontrivial

private theorem sec7f2_bezout_R1 :
    algebraMap B₂ ellipticR1 sec7f2_half * (3 * ellipticX ^ 2 - 2) * (3 * ellipticX ^ 2 - 1) -
      (9 * algebraMap B₂ ellipticR1 sec7f2_half ^ 2 * ellipticX * ellipticY) * (2 * ellipticY) =
      1 := by
  set h := algebraMap B₂ ellipticR1 sec7f2_half
  have h2 : (2 : ellipticR1) * h = 1 := by
    have h0 := congrArg (algebraMap B₂ ellipticR1) sec7f2_two_mul_half
    simpa only [h, map_mul, map_ofNat, map_one] using h0
  have hy : ellipticY ^ 2 = ellipticX ^ 3 - ellipticX := sec7f2_ellipticR1_rel
  calc h * (3 * ellipticX ^ 2 - 2) * (3 * ellipticX ^ 2 - 1) -
        9 * h ^ 2 * ellipticX * ellipticY * (2 * ellipticY)
      = h * (9 * ellipticX ^ 4 - 9 * ellipticX ^ 2 + 2) -
          9 * h * (2 * h) * ellipticX * ellipticY ^ 2 := by ring
    _ = h * (9 * ellipticX ^ 4 - 9 * ellipticX ^ 2 + 2) -
          9 * h * 1 * ellipticX * (ellipticX ^ 3 - ellipticX) := by rw [h2, hy]
    _ = 2 * h := by ring
    _ = 1 := h2

private theorem sec7f2_bezout_R2 :
    algebraMap B₂ ellipticR2 sec7f2_half * (3 * ellipticU ^ 2 - 2) * (3 * ellipticU ^ 2 - 1) +
      (9 * algebraMap B₂ ellipticR2 sec7f2_half ^ 2 * ellipticU * ellipticV) * (2 * ellipticV) =
      1 := by
  set h := algebraMap B₂ ellipticR2 sec7f2_half
  have h2 : (2 : ellipticR2) * h = 1 := by
    have h0 := congrArg (algebraMap B₂ ellipticR2) sec7f2_two_mul_half
    simpa only [h, map_mul, map_ofNat, map_one] using h0
  have hv : ellipticV ^ 2 = ellipticU - ellipticU ^ 3 := sec7f2_ellipticR2_rel
  calc h * (3 * ellipticU ^ 2 - 2) * (3 * ellipticU ^ 2 - 1) +
        9 * h ^ 2 * ellipticU * ellipticV * (2 * ellipticV)
      = h * (9 * ellipticU ^ 4 - 9 * ellipticU ^ 2 + 2) +
          9 * h * (2 * h) * ellipticU * ellipticV ^ 2 := by ring
    _ = h * (9 * ellipticU ^ 4 - 9 * ellipticU ^ 2 + 2) +
          9 * h * 1 * ellipticU * (ellipticU - ellipticU ^ 3) := by rw [h2, hv]
    _ = 2 * h := by ring
    _ = 1 := h2

private theorem sec7f2_smooth_away_of_adjoinRoot {A : Type} [CommRing A] [Algebra B₂ A]
    (f : Polynomial (Polynomial B₂)) (hf : f.Monic) (e : A ≃+* AdjoinRoot f)
    (he : ∀ b : B₂, e (algebraMap B₂ A b) = AdjoinRoot.of f (Polynomial.C b))
    (r : A) (hr : e r = AdjoinRoot.mk f (Polynomial.derivative f)) :
    ((algebraMap A (Localization.Away r)).comp (algebraMap B₂ A)).Smooth := by
  let P : StandardEtalePair (Polynomial B₂) :=
    ⟨f, hf, Polynomial.derivative f, 1, 0, 1, by simp only [mul_one, mul_zero, add_zero, pow_one]⟩
  have hPB : (algebraMap B₂ (Polynomial B₂)).Smooth := by
    rw [RingHom.smooth_algebraMap]
    exact ⟨inferInstance, inferInstance⟩
  have hP : (algebraMap (Polynomial B₂) P.Ring).Smooth := by
    rw [RingHom.smooth_algebraMap]
    infer_instance
  have hBP : ((algebraMap (Polynomial B₂) P.Ring).comp (algebraMap B₂ (Polynomial B₂))).Smooth :=
    RingHom.Smooth.comp hPB hP
  have hpow : (Submonoid.powers (AdjoinRoot.mk f (Polynomial.derivative f))).map
      e.symm.toMonoidHom = Submonoid.powers r := by
    ext z
    simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      change r ^ n = e.symm (AdjoinRoot.mk f (Polynomial.derivative f) ^ n)
      rw [map_pow, ← hr, e.symm_apply_apply]
    · rintro ⟨n, rfl⟩
      refine ⟨AdjoinRoot.mk f (Polynomial.derivative f) ^ n, ⟨n, rfl⟩, ?_⟩
      change e.symm (AdjoinRoot.mk f (Polynomial.derivative f) ^ n) = r ^ n
      rw [map_pow, ← hr, e.symm_apply_apply]
  let eLoc : Localization.Away (AdjoinRoot.mk f (Polynomial.derivative f)) ≃+*
      Localization.Away r :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.Away (AdjoinRoot.mk f (Polynomial.derivative f)))
      (Localization.Away r) e.symm hpow
  let eTotal : P.Ring ≃+* Localization.Away r := P.equivAwayAdjoinRoot.toRingEquiv.trans eLoc
  have hcomp : (algebraMap A (Localization.Away r)).comp (algebraMap B₂ A) =
      eTotal.toRingHom.comp
        ((algebraMap (Polynomial B₂) P.Ring).comp (algebraMap B₂ (Polynomial B₂))) := by
    ext b
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, eTotal,
      RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
    change algebraMap A (Localization.Away r) (algebraMap B₂ A b) =
      eLoc (P.equivAwayAdjoinRoot (algebraMap (Polynomial B₂) P.Ring (Polynomial.C b)))
    rw [P.equivAwayAdjoinRoot.commutes,
      IsScalarTower.algebraMap_apply (Polynomial B₂) (AdjoinRoot f)
        (Localization.Away (AdjoinRoot.mk f (Polynomial.derivative f))),
      AdjoinRoot.algebraMap_eq]
    have hloc : eLoc (algebraMap (AdjoinRoot f)
        (Localization.Away (AdjoinRoot.mk f (Polynomial.derivative f)))
        (AdjoinRoot.of f (Polynomial.C b))) =
        algebraMap A (Localization.Away r) (e.symm (AdjoinRoot.of f (Polynomial.C b))) :=
      IsLocalization.ringEquivOfRingEquiv_eq hpow (AdjoinRoot.of f (Polynomial.C b))
    rw [hloc, ← he b, e.symm_apply_apply]
  rw [hcomp]
  exact RingHom.Smooth.comp hBP (RingHom.Smooth.of_bijective eTotal.bijective)

private def sec7f2_poly1y : Polynomial (Polynomial B₂) :=
  Polynomial.X ^ 3 - Polynomial.X - Polynomial.C (Polynomial.X ^ 2)

private theorem sec7f2_poly1y_monic : sec7f2_poly1y.Monic := by
  have h1 : sec7f2_poly1y = Polynomial.X ^ 3 - (Polynomial.X + Polynomial.C (Polynomial.X ^ 2)) := by
    dsimp only [sec7f2_poly1y]; ring
  rw [h1]
  refine (Polynomial.monic_X_pow 3).sub_of_left ?_
  calc (Polynomial.X + Polynomial.C (Polynomial.X ^ 2 : Polynomial B₂)).degree
      ≤ max (Polynomial.X : Polynomial (Polynomial B₂)).degree
          (Polynomial.C (Polynomial.X ^ 2 : Polynomial B₂)).degree := Polynomial.degree_add_le _ _
    _ ≤ max (1 : WithBot ℕ) (0 : WithBot ℕ) :=
        max_le_max Polynomial.degree_X_le Polynomial.degree_C_le
    _ < (3 : WithBot ℕ) := by decide
    _ = ((Polynomial.X : Polynomial (Polynomial B₂)) ^ 3).degree := by
        have : Nontrivial B₂ := sec7f2_nontrivial_B2
        exact (Polynomial.degree_X_pow 3).symm

private def sec7f2_poly2v : Polynomial (Polynomial B₂) :=
  Polynomial.X ^ 3 - Polynomial.X + Polynomial.C (Polynomial.X ^ 2)

private theorem sec7f2_poly2v_monic : sec7f2_poly2v.Monic := by
  have h1 : sec7f2_poly2v = Polynomial.X ^ 3 + (Polynomial.C (Polynomial.X ^ 2) - Polynomial.X) := by
    dsimp only [sec7f2_poly2v]; ring
  rw [h1]
  refine (Polynomial.monic_X_pow 3).add_of_left ?_
  calc (Polynomial.C (Polynomial.X ^ 2 : Polynomial B₂) - Polynomial.X).degree
      ≤ max (Polynomial.C (Polynomial.X ^ 2 : Polynomial B₂)).degree
          (Polynomial.X : Polynomial (Polynomial B₂)).degree := Polynomial.degree_sub_le _ _
    _ ≤ max (0 : WithBot ℕ) (1 : WithBot ℕ) :=
        max_le_max Polynomial.degree_C_le Polynomial.degree_X_le
    _ < (3 : WithBot ℕ) := by decide
    _ = ((Polynomial.X : Polynomial (Polynomial B₂)) ^ 3).degree := by
        have : Nontrivial B₂ := sec7f2_nontrivial_B2
        exact (Polynomial.degree_X_pow 3).symm

private def sec7f2_R1EquivAdjoinRootY : ellipticR1 ≃+* AdjoinRoot sec7f2_poly1y :=
  let fwd : ellipticR1 →+* AdjoinRoot sec7f2_poly1y :=
    Ideal.Quotient.lift _
      (MvPolynomial.eval₂Hom ((AdjoinRoot.of sec7f2_poly1y).comp Polynomial.C)
        ![AdjoinRoot.root sec7f2_poly1y, AdjoinRoot.of sec7f2_poly1y Polynomial.X])
      (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        rw [map_mul]
        suffices h0 : (MvPolynomial.eval₂Hom ((AdjoinRoot.of sec7f2_poly1y).comp Polynomial.C)
            ![AdjoinRoot.root sec7f2_poly1y, AdjoinRoot.of sec7f2_poly1y Polynomial.X])
            ((MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
              (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0)) = 0 by
          rw [h0, zero_mul]
        simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hroot : Polynomial.eval₂ (AdjoinRoot.of sec7f2_poly1y)
            (AdjoinRoot.root sec7f2_poly1y)
            (Polynomial.X ^ 3 - Polynomial.X - Polynomial.C (Polynomial.X ^ 2)) = 0 :=
          AdjoinRoot.eval₂_root sec7f2_poly1y
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C, map_pow] at hroot
        linear_combination -hroot)
  let polyYToR1 : Polynomial B₂ →+* ellipticR1 :=
    Polynomial.eval₂RingHom (algebraMap B₂ ellipticR1) ellipticY
  let bwd : AdjoinRoot sec7f2_poly1y →+* ellipticR1 :=
    AdjoinRoot.lift polyYToR1 ellipticX (by
      rw [sec7f2_poly1y, Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, map_pow]
      simp only [polyYToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        sec7f2_ellipticR1_rel]
      ring)
  { toFun := fwd
    invFun := bwd
    left_inv z := by
      have h : bwd.comp fwd = RingHom.id _ := by
        apply Ideal.Quotient.ringHom_ext
        apply MvPolynomial.ringHom_ext
        · intro b
          change bwd (Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C b))) = _
          rw [Ideal.Quotient.lift_mk]
          simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, bwd, AdjoinRoot.lift_of,
            polyYToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rfl
        · intro i
          fin_cases i
          · change bwd (Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 0))) =
              ellipticX
            rw [Ideal.Quotient.lift_mk]
            simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, bwd, AdjoinRoot.lift_root]
          · change bwd (Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 1))) =
              ellipticY
            rw [Ideal.Quotient.lift_mk]
            simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one,
              bwd, AdjoinRoot.lift_of, polyYToR1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact RingHom.congr_fun h z
    right_inv z := by
      have h : fwd.comp bwd = RingHom.id _ := by
        apply AdjoinRoot.ringHom_ext
        · apply Polynomial.ringHom_ext
          · intro b
            simp only [RingHom.comp_apply, RingHom.id_apply, bwd, AdjoinRoot.lift_of, polyYToR1,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
            change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C b)) = _
            rw [Ideal.Quotient.lift_mk]
            simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
          · simp only [RingHom.comp_apply, RingHom.id_apply, bwd, AdjoinRoot.lift_of, polyYToR1,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
            change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = _
            rw [Ideal.Quotient.lift_mk]
            simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one]
        · simp only [RingHom.comp_apply, RingHom.id_apply, bwd, AdjoinRoot.lift_root]
          change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = _
          rw [Ideal.Quotient.lift_mk]
          simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      exact RingHom.congr_fun h z
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

private def sec7f2_R2EquivAdjoinRootV : ellipticR2 ≃+* AdjoinRoot sec7f2_poly2v :=
  let fwd : ellipticR2 →+* AdjoinRoot sec7f2_poly2v :=
    Ideal.Quotient.lift _
      (MvPolynomial.eval₂Hom ((AdjoinRoot.of sec7f2_poly2v).comp Polynomial.C)
        ![AdjoinRoot.root sec7f2_poly2v, AdjoinRoot.of sec7f2_poly2v Polynomial.X])
      (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        rw [map_mul]
        suffices h0 : (MvPolynomial.eval₂Hom ((AdjoinRoot.of sec7f2_poly2v).comp Polynomial.C)
            ![AdjoinRoot.root sec7f2_poly2v, AdjoinRoot.of sec7f2_poly2v Polynomial.X])
            ((MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
              (MvPolynomial.X 0 - MvPolynomial.X 0 ^ 3)) = 0 by
          rw [h0, zero_mul]
        simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hroot : Polynomial.eval₂ (AdjoinRoot.of sec7f2_poly2v)
            (AdjoinRoot.root sec7f2_poly2v)
            (Polynomial.X ^ 3 - Polynomial.X + Polynomial.C (Polynomial.X ^ 2)) = 0 :=
          AdjoinRoot.eval₂_root sec7f2_poly2v
        rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C, map_pow] at hroot
        linear_combination hroot)
  let polyVToR2 : Polynomial B₂ →+* ellipticR2 :=
    Polynomial.eval₂RingHom (algebraMap B₂ ellipticR2) ellipticV
  let bwd : AdjoinRoot sec7f2_poly2v →+* ellipticR2 :=
    AdjoinRoot.lift polyVToR2 ellipticU (by
      rw [sec7f2_poly2v, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, map_pow]
      simp only [polyVToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        sec7f2_ellipticR2_rel]
      ring)
  { toFun := fwd
    invFun := bwd
    left_inv z := by
      have h : bwd.comp fwd = RingHom.id _ := by
        apply Ideal.Quotient.ringHom_ext
        apply MvPolynomial.ringHom_ext
        · intro b
          change bwd (Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C b))) = _
          rw [Ideal.Quotient.lift_mk]
          simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, bwd, AdjoinRoot.lift_of,
            polyVToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rfl
        · intro i
          fin_cases i
          · change bwd (Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 0))) =
              ellipticU
            rw [Ideal.Quotient.lift_mk]
            simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, bwd, AdjoinRoot.lift_root]
          · change bwd (Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 1))) =
              ellipticV
            rw [Ideal.Quotient.lift_mk]
            simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one,
              bwd, AdjoinRoot.lift_of, polyVToR2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact RingHom.congr_fun h z
    right_inv z := by
      have h : fwd.comp bwd = RingHom.id _ := by
        apply AdjoinRoot.ringHom_ext
        · apply Polynomial.ringHom_ext
          · intro b
            simp only [RingHom.comp_apply, RingHom.id_apply, bwd, AdjoinRoot.lift_of, polyVToR2,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
            change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C b)) = _
            rw [Ideal.Quotient.lift_mk]
            simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
          · simp only [RingHom.comp_apply, RingHom.id_apply, bwd, AdjoinRoot.lift_of, polyVToR2,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
            change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = _
            rw [Ideal.Quotient.lift_mk]
            simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one]
        · simp only [RingHom.comp_apply, RingHom.id_apply, bwd, AdjoinRoot.lift_root]
          change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = _
          rw [Ideal.Quotient.lift_mk]
          simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      exact RingHom.congr_fun h z
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

private theorem sec7f2_R1_smooth : (algebraMap B₂ ellipticR1).Smooth := by
  have hspan : Ideal.span ({2 * ellipticY, 3 * ellipticX ^ 2 - 1} : Set ellipticR1) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hmem : algebraMap B₂ ellipticR1 sec7f2_half * (3 * ellipticX ^ 2 - 2) *
          (3 * ellipticX ^ 2 - 1) -
        (9 * algebraMap B₂ ellipticR1 sec7f2_half ^ 2 * ellipticX * ellipticY) * (2 * ellipticY) ∈
        Ideal.span ({2 * ellipticY, 3 * ellipticX ^ 2 - 1} : Set ellipticR1) :=
      Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    rwa [sec7f2_bezout_R1] at hmem
  refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap B₂ ellipticR1)
    {2 * ellipticY, 3 * ellipticX ^ 2 - 1} hspan ?_
  rintro ⟨r, hr | hr⟩
  · subst hr
    refine sec7f2_smooth_away_of_adjoinRoot sec7f2_poly1 sec7f2_poly1_monic
      sec7f2_R1EquivAdjoinRoot sec7f2_R1ToAdjoinRoot_C (2 * ellipticY) ?_
    have hder : Polynomial.derivative sec7f2_poly1 = 2 * Polynomial.X := by
      simp only [sec7f2_poly1, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_zero, Polynomial.C_ofNat]
    rw [hder, map_mul, map_ofNat, map_mul, map_ofNat]
    exact congrArg (2 * ·) sec7f2_R1ToAdjoinRoot_Y
  · simp only [Set.mem_singleton_iff] at hr
    subst hr
    refine sec7f2_smooth_away_of_adjoinRoot sec7f2_poly1y sec7f2_poly1y_monic
      sec7f2_R1EquivAdjoinRootY ?_ (3 * ellipticX ^ 2 - 1) ?_
    · intro b
      dsimp only [sec7f2_R1EquivAdjoinRootY, RingEquiv.coe_mk, Equiv.coe_fn_mk]
      change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C b)) = _
      rw [Ideal.Quotient.lift_mk]
      simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    · have hder : Polynomial.derivative sec7f2_poly1y = 3 * Polynomial.X ^ 2 - 1 := by
        simp only [sec7f2_poly1y, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
          Polynomial.derivative_C, Nat.cast_ofNat, Nat.reduceSub, sub_zero, Polynomial.C_ofNat]
      have hx : sec7f2_R1EquivAdjoinRootY ellipticX = AdjoinRoot.root sec7f2_poly1y := by
        dsimp only [sec7f2_R1EquivAdjoinRootY, RingEquiv.coe_mk, Equiv.coe_fn_mk]
        change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = _
        rw [Ideal.Quotient.lift_mk]
        simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      rw [hder, map_sub, map_mul, map_pow, map_ofNat, map_one, map_sub, map_mul, map_pow,
        map_ofNat, map_one, hx]
      rfl

private theorem sec7f2_R2_smooth : (algebraMap B₂ ellipticR2).Smooth := by
  have hspan : Ideal.span ({2 * ellipticV, 3 * ellipticU ^ 2 - 1} : Set ellipticR2) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hmem : algebraMap B₂ ellipticR2 sec7f2_half * (3 * ellipticU ^ 2 - 2) *
          (3 * ellipticU ^ 2 - 1) +
        (9 * algebraMap B₂ ellipticR2 sec7f2_half ^ 2 * ellipticU * ellipticV) * (2 * ellipticV) ∈
        Ideal.span ({2 * ellipticV, 3 * ellipticU ^ 2 - 1} : Set ellipticR2) :=
      Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    rwa [sec7f2_bezout_R2] at hmem
  refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap B₂ ellipticR2)
    {2 * ellipticV, 3 * ellipticU ^ 2 - 1} hspan ?_
  rintro ⟨r, hr | hr⟩
  · subst hr
    refine sec7f2_smooth_away_of_adjoinRoot sec7f2_poly2 sec7f2_poly2_monic
      sec7f2_R2EquivAdjoinRoot sec7f2_R2ToAdjoinRoot_C (2 * ellipticV) ?_
    have hder : Polynomial.derivative sec7f2_poly2 = 2 * Polynomial.X := by
      simp only [sec7f2_poly2, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_zero, Polynomial.C_ofNat]
    rw [hder, map_mul, map_ofNat, map_mul, map_ofNat]
    exact congrArg (2 * ·) sec7f2_R2ToAdjoinRoot_V
  · simp only [Set.mem_singleton_iff] at hr
    subst hr
    refine sec7f2_smooth_away_of_adjoinRoot sec7f2_poly2v sec7f2_poly2v_monic
      sec7f2_R2EquivAdjoinRootV ?_ (3 * ellipticU ^ 2 - 1) ?_
    · intro b
      dsimp only [sec7f2_R2EquivAdjoinRootV, RingEquiv.coe_mk, Equiv.coe_fn_mk]
      change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C b)) = _
      rw [Ideal.Quotient.lift_mk]
      simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    · have hder : Polynomial.derivative sec7f2_poly2v = 3 * Polynomial.X ^ 2 - 1 := by
        simp only [sec7f2_poly2v, map_add, map_sub, Polynomial.derivative_X_pow,
          Polynomial.derivative_X, Polynomial.derivative_C, Nat.cast_ofNat, Nat.reduceSub,
          add_zero, Polynomial.C_ofNat]
      have hu : sec7f2_R2EquivAdjoinRootV ellipticU = AdjoinRoot.root sec7f2_poly2v := by
        dsimp only [sec7f2_R2EquivAdjoinRootV, RingEquiv.coe_mk, Equiv.coe_fn_mk]
        change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = _
        rw [Ideal.Quotient.lift_mk]
        simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      rw [hder, map_sub, map_mul, map_pow, map_ofNat, map_one, map_sub, map_mul, map_pow,
        map_ofNat, map_one, hu]
      rfl

private theorem sec7f2_ellipticMap_smooth : Smooth ellipticMap := by
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_openCover
    (Scheme.IsLocallyDirected.openCover ellipticSpan) fun i ↦ ?_
  change Smooth (Limits.colimit.ι ellipticSpan i ≫ ellipticMap)
  cases i with
  | some b =>
    cases b with
    | true =>
      have hdesc : Limits.colimit.ι ellipticSpan (some true) ≫ ellipticMap =
          Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR1)) :=
        Limits.colimit.ι_desc (F := ellipticSpan) _ (some true)
      rw [hdesc]
      exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr sec7f2_R1_smooth
    | false =>
      have hdesc : Limits.colimit.ι ellipticSpan (some false) ≫ ellipticMap =
          Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR2)) :=
        Limits.colimit.ι_desc (F := ellipticSpan) _ (some false)
      rw [hdesc]
      exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr sec7f2_R2_smooth
  | none =>
    have hw : ellipticSpan.map (.init true) ≫ Limits.colimit.ι ellipticSpan (some true) =
        Limits.colimit.ι ellipticSpan none :=
      Limits.colimit.w ellipticSpan (.init true)
    have hcomp : Limits.colimit.ι ellipticSpan none ≫ ellipticMap =
        ellipticSpan.map (.init true) ≫
          (Limits.colimit.ι ellipticSpan (some true) ≫ ellipticMap) :=
      (congrArg (· ≫ (ellipticMap : Limits.colimit ellipticSpan ⟶ _)) hw.symm).trans
        (Category.assoc _ _ _)
    have hdesc : Limits.colimit.ι ellipticSpan (some true) ≫ ellipticMap =
        Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR1)) :=
      Limits.colimit.ι_desc (F := ellipticSpan) _ (some true)
    rw [hcomp, hdesc]
    have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap B₂ ellipticR1))) :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr sec7f2_R1_smooth
    exact MorphismProperty.comp_mem _ _ _ inferInstance this

private theorem sec7f2_projLineB_proper : IsProper (projLineB 2).hom := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) B₂
  have hft : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin 2) B₂) := by
    refine ⟨⟨Finset.univ.image MvPolynomial.X, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact adjoin_range_X_eq_top B₂ 1
  have hp1 : IsProper (Proj.toSpecZero 𝒜) := inferInstance
  have hbij : Function.Bijective (algebraMap B₂ (𝒜 0)) := by
    refine ⟨fun a b h ↦ ?_, fun r₀ ↦ exists_algebraMap_eq B₂ 1 r₀⟩
    have hval := congrArg Subtype.val h
    simp only [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq] at hval
    exact MvPolynomial.C_injective _ _ hval
  let e0 : B₂ ≃+* 𝒜 0 := RingEquiv.ofBijective (algebraMap B₂ (𝒜 0)) hbij
  have hiso : IsIso (Spec.map (CommRingCat.ofHom (algebraMap B₂ (𝒜 0)))) := by
    refine ⟨⟨Spec.map (CommRingCat.ofHom e0.symm.toRingHom), ?_, ?_⟩⟩
    · rw [← Spec.map_comp, ← Spec.map_id]
      congr 1; exact CommRingCat.hom_ext (RingHom.ext fun x ↦ e0.apply_symm_apply x)
    · rw [← Spec.map_comp, ← Spec.map_id]
      congr 1; exact CommRingCat.hom_ext (RingHom.ext fun x ↦ e0.symm_apply_apply x)
  change IsProper (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap B₂ (𝒜 0))))
  infer_instance

private theorem sec7f2_doubleCover_preimage_basicOpen_0 :
    Set.range (Limits.colimit.ι ellipticSpan (some true)) =
      Set.range (sec7f2_doubleCover ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X 0)).ι := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) B₂
  ext z
  simp only [Scheme.Opens.range_ι]
  constructor
  · rintro ⟨p, rfl⟩
    have h1 := congrArg (fun φ : Spec (CommRingCat.of ellipticR1) ⟶ (projLineB 2).left ↦ φ p)
      sec7f2_doubleCover_ι_true
    change sec7f2_doubleCover (Limits.colimit.ι ellipticSpan (some true) p) =
      (Proj.basicOpen 𝒜 (MvPolynomial.X 0)).ι (sec7f2_f1 p) at h1
    change sec7f2_doubleCover (Limits.colimit.ι ellipticSpan (some true) p) ∈
      Proj.basicOpen 𝒜 (MvPolynomial.X 0)
    rw [h1]
    exact (sec7f2_f1 p).2
  · intro hz
    obtain ⟨j, w, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective ellipticSpan z
    cases j with
    | some b =>
      cases b with
      | true => exact ⟨w, rfl⟩
      | false =>
        have h1 : sec7f2_doubleCover (Limits.colimit.ι ellipticSpan (some false) w) =
            Proj.awayι 𝒜 (MvPolynomial.X 1) (X_mem_one B₂ 1 1) Nat.one_pos
              (Spec.map (CommRingCat.ofHom sec7f2_away1ToR2) w) := by
          have hc := congrArg (fun φ : Spec (CommRingCat.of ellipticR2) ⟶ (projLineB 2).left ↦ φ w)
            sec7f2_doubleCover_ι_false
          rw [sec7f2_f2, Category.assoc, Proj.basicOpenIsoSpec_inv_ι] at hc
          exact hc
        change sec7f2_doubleCover (Limits.colimit.ι ellipticSpan (some false) w) ∈
          Proj.basicOpen 𝒜 (MvPolynomial.X 0) at hz
        rw [h1] at hz
        have hpre : Spec.map (CommRingCat.ofHom sec7f2_away1ToR2) w ∈
            Proj.awayι 𝒜 (MvPolynomial.X 1) (X_mem_one B₂ 1 1) Nat.one_pos ⁻¹ᵁ
              Proj.basicOpen 𝒜 (MvPolynomial.X 0) := hz
        rw [Proj.awayι_preimage_basicOpen 𝒜 (X_mem_one B₂ 1 1) Nat.one_pos (X_mem_one B₂ 1 0)
          Nat.one_pos] at hpre
        have helem : Away.isLocalizationElem (X_mem_one B₂ 1 1) (X_mem_one B₂ 1 0) =
            chartCoord B₂ 1 1 ⟨0, by decide⟩ := by
          rw [HomogeneousLocalization.ext_iff_val, Away.isLocalizationElem, chartCoord,
            Away.val_mk, Away.val_mk]
          simp only [pow_one]
        rw [helem] at hpre
        have hwU : w ∈ (PrimeSpectrum.basicOpen ellipticU : Set (PrimeSpectrum ellipticR2)) := by
          change ellipticU ∉ w.asIdeal
          rw [← sec7f2_away1ToR2_coord]
          exact hpre
        have hrangeU : Set.range (Spec.map (CommRingCat.ofHom
            (algebraMap ellipticR2 (Localization.Away ellipticU)))) =
            (PrimeSpectrum.basicOpen ellipticU : Set (PrimeSpectrum ellipticR2)) :=
          PrimeSpectrum.localization_away_comap_range (Localization.Away ellipticU) ellipticU
        rw [← hrangeU] at hwU
        obtain ⟨u, hu⟩ := hwU
        let v := Spec.map (CommRingCat.ofHom ellipticGlueIso.toRingHom) u
        have hv : ellipticι2 v = w := by
          have hcomp : Spec.map (CommRingCat.ofHom ellipticGlueIso.toRingHom) ≫ ellipticι2 =
              Spec.map (CommRingCat.ofHom (algebraMap ellipticR2 (Localization.Away ellipticU))) := by
            rw [ellipticι2, ← Spec.map_comp]
            congr 1; ext x; exact ellipticGlueIso.apply_symm_apply _
          have hpt := congrArg (fun φ : _ ⟶ Spec (CommRingCat.of ellipticR2) ↦ φ u) hcomp
          exact hpt.trans hu
        have hgl : Limits.colimit.ι ellipticSpan (some false) (ellipticι2 v) =
            Limits.colimit.ι ellipticSpan (some true) (ellipticι1 v) := by
          have h1 := Limits.colimit.w ellipticSpan (.init false)
          have h2 := Limits.colimit.w ellipticSpan (.init true)
          exact congrArg (fun φ : Spec (CommRingCat.of (Localization.Away ellipticX)) ⟶
            Limits.colimit ellipticSpan ↦ φ v) (h1.trans h2.symm)
        exact ⟨ellipticι1 v, by rw [← hgl, hv]⟩
    | none =>
      have hw := Limits.colimit.w ellipticSpan (.init true)
      have hpt := congrArg (fun φ : Spec (CommRingCat.of (Localization.Away ellipticX)) ⟶
        Limits.colimit ellipticSpan ↦ φ w) hw
      exact ⟨ellipticι1 w, hpt⟩

private theorem sec7f2_doubleCover_preimage_basicOpen_1 :
    Set.range (Limits.colimit.ι ellipticSpan (some false)) =
      Set.range (sec7f2_doubleCover ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) B₂) (MvPolynomial.X 1)).ι := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) B₂
  ext z
  simp only [Scheme.Opens.range_ι]
  constructor
  · rintro ⟨p, rfl⟩
    have h1 := congrArg (fun φ : Spec (CommRingCat.of ellipticR2) ⟶ (projLineB 2).left ↦ φ p)
      sec7f2_doubleCover_ι_false
    change sec7f2_doubleCover (Limits.colimit.ι ellipticSpan (some false) p) =
      (Proj.basicOpen 𝒜 (MvPolynomial.X 1)).ι (sec7f2_f2 p) at h1
    change sec7f2_doubleCover (Limits.colimit.ι ellipticSpan (some false) p) ∈
      Proj.basicOpen 𝒜 (MvPolynomial.X 1)
    rw [h1]
    exact (sec7f2_f2 p).2
  · intro hz
    obtain ⟨j, w, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective ellipticSpan z
    cases j with
    | some b =>
      cases b with
      | false => exact ⟨w, rfl⟩
      | true =>
        have h1 : sec7f2_doubleCover (Limits.colimit.ι ellipticSpan (some true) w) =
            Proj.awayι 𝒜 (MvPolynomial.X 0) (X_mem_one B₂ 1 0) Nat.one_pos
              (Spec.map (CommRingCat.ofHom sec7f2_away0ToR1) w) := by
          have hc := congrArg (fun φ : Spec (CommRingCat.of ellipticR1) ⟶ (projLineB 2).left ↦ φ w)
            sec7f2_doubleCover_ι_true
          rw [sec7f2_f1, Category.assoc, Proj.basicOpenIsoSpec_inv_ι] at hc
          exact hc
        change sec7f2_doubleCover (Limits.colimit.ι ellipticSpan (some true) w) ∈
          Proj.basicOpen 𝒜 (MvPolynomial.X 1) at hz
        rw [h1] at hz
        have hpre : Spec.map (CommRingCat.ofHom sec7f2_away0ToR1) w ∈
            Proj.awayι 𝒜 (MvPolynomial.X 0) (X_mem_one B₂ 1 0) Nat.one_pos ⁻¹ᵁ
              Proj.basicOpen 𝒜 (MvPolynomial.X 1) := hz
        rw [Proj.awayι_preimage_basicOpen 𝒜 (X_mem_one B₂ 1 0) Nat.one_pos (X_mem_one B₂ 1 1)
          Nat.one_pos] at hpre
        have helem : Away.isLocalizationElem (X_mem_one B₂ 1 0) (X_mem_one B₂ 1 1) =
            chartCoord B₂ 1 0 ⟨1, by decide⟩ := by
          rw [HomogeneousLocalization.ext_iff_val, Away.isLocalizationElem, chartCoord,
            Away.val_mk, Away.val_mk]
          simp only [pow_one]
        rw [helem] at hpre
        have hwX : w ∈ (PrimeSpectrum.basicOpen ellipticX : Set (PrimeSpectrum ellipticR1)) := by
          change ellipticX ∉ w.asIdeal
          rw [← sec7f2_away0ToR1_coord]
          exact hpre
        have hrangeX : Set.range (Spec.map (CommRingCat.ofHom
            (algebraMap ellipticR1 (Localization.Away ellipticX)))) =
            (PrimeSpectrum.basicOpen ellipticX : Set (PrimeSpectrum ellipticR1)) :=
          PrimeSpectrum.localization_away_comap_range (Localization.Away ellipticX) ellipticX
        rw [← hrangeX] at hwX
        obtain ⟨v, hv⟩ := hwX
        have hv' : (ellipticι1 v : ellipticSpan.obj (some true)) = w := hv
        have hgl : Limits.colimit.ι ellipticSpan (some true) (ellipticι1 v) =
            Limits.colimit.ι ellipticSpan (some false) (ellipticι2 v) := by
          have h1 := Limits.colimit.w ellipticSpan (.init true)
          have h2 := Limits.colimit.w ellipticSpan (.init false)
          exact congrArg (fun φ : Spec (CommRingCat.of (Localization.Away ellipticX)) ⟶
            Limits.colimit ellipticSpan ↦ φ v) (h1.trans h2.symm)
        exact ⟨ellipticι2 v, hgl.symm.trans (congrArg (Limits.colimit.ι ellipticSpan (some true)) hv')⟩
    | none =>
      have hw := Limits.colimit.w ellipticSpan (.init false)
      have hpt := congrArg (fun φ : Spec (CommRingCat.of (Localization.Away ellipticX)) ⟶
        Limits.colimit ellipticSpan ↦ φ w) hw
      exact ⟨ellipticι2 w, hpt⟩

private def sec7f2_isFiniteProp : MorphismProperty Scheme.{0} := fun {_ _} f ↦ IsFinite f

private theorem sec7f2_isFiniteProp_hasAffineProperty :
    HasAffineProperty sec7f2_isFiniteProp (affineAnd RingHom.Finite) := by
  rw [HasAffineProperty.affineAnd_iff _ RingHom.finite_respectsIso
    RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan]
  intro X Y f
  exact isFinite_iff f

private theorem sec7f2_doubleCover_isFinite : IsFinite sec7f2_doubleCover := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) B₂
  let f : Limits.colimit ellipticSpan ⟶ Proj 𝒜 := sec7f2_doubleCover
  change sec7f2_isFiniteProp f
  have hloc : IsZariskiLocalAtTarget sec7f2_isFiniteProp :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ sec7f2_isFiniteProp_hasAffineProperty
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := sec7f2_isFiniteProp)
    (fun i : Fin 2 ↦ Proj.basicOpen 𝒜 (MvPolynomial.X i))
    (iSup_basicOpen_X_eq_top B₂ 1) fun i ↦ ?_
  fin_cases i
  · let ι₁ : Spec (CommRingCat.of ellipticR1) ⟶ Limits.colimit ellipticSpan :=
      Limits.colimit.ι ellipticSpan (some true)
    have hι₁ : IsOpenImmersion ι₁ :=
      inferInstanceAs (IsOpenImmersion (Limits.colimit.ι ellipticSpan (some true)))
    have hpre₀ : IsOpenImmersion (f ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 0)).ι := inferInstance
    have hr₀ : Set.range ι₁ = Set.range (f ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 0)).ι :=
      sec7f2_doubleCover_preimage_basicOpen_0
    let e₀ := IsOpenImmersion.isoOfRangeEq ι₁ (f ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 0)).ι hr₀
    have hf1 : IsFinite sec7f2_f1 := by
      have : IsFinite (Spec.map (CommRingCat.ofHom sec7f2_away0ToR1)) :=
        (IsFinite.SpecMap_iff _).mpr sec7f2_away0ToR1_finite_flat.1
      exact MorphismProperty.comp_mem _ _ _ this inferInstance
    have hfac : e₀.hom ≫ (f ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X 0)) = sec7f2_f1 := by
      apply (cancel_mono (Proj.basicOpen 𝒜 (MvPolynomial.X 0)).ι).mp
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
      have hlift : e₀.hom ≫ (f ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 0)).ι = ι₁ :=
        IsOpenImmersion.lift_fac _ _ _
      rw [hlift]
      exact sec7f2_doubleCover_ι_true
    have heq : f ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X 0) = e₀.inv ≫ sec7f2_f1 := by
      rw [← hfac, Iso.inv_hom_id_assoc]
    change IsFinite (f ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X 0))
    rw [heq]
    infer_instance
  · let ι₂ : Spec (CommRingCat.of ellipticR2) ⟶ Limits.colimit ellipticSpan :=
      Limits.colimit.ι ellipticSpan (some false)
    have hι₂ : IsOpenImmersion ι₂ :=
      inferInstanceAs (IsOpenImmersion (Limits.colimit.ι ellipticSpan (some false)))
    have hpre₁ : IsOpenImmersion (f ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 1)).ι := inferInstance
    have hr₁ : Set.range ι₂ = Set.range (f ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 1)).ι :=
      sec7f2_doubleCover_preimage_basicOpen_1
    let e₁ := IsOpenImmersion.isoOfRangeEq ι₂ (f ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 1)).ι hr₁
    have hf2 : IsFinite sec7f2_f2 := by
      have : IsFinite (Spec.map (CommRingCat.ofHom sec7f2_away1ToR2)) :=
        (IsFinite.SpecMap_iff _).mpr sec7f2_away1ToR2_finite_flat.1
      exact MorphismProperty.comp_mem _ _ _ this inferInstance
    have hfac : e₁.hom ≫ (f ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X 1)) = sec7f2_f2 := by
      apply (cancel_mono (Proj.basicOpen 𝒜 (MvPolynomial.X 1)).ι).mp
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
      have hlift : e₁.hom ≫ (f ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 1)).ι = ι₂ :=
        IsOpenImmersion.lift_fac _ _ _
      rw [hlift]
      exact sec7f2_doubleCover_ι_false
    have heq : f ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X 1) = e₁.inv ≫ sec7f2_f2 := by
      rw [← hfac, Iso.inv_hom_id_assoc]
    change IsFinite (f ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X 1))
    rw [heq]
    infer_instance

private theorem sec7f2_ellipticMap_proper : IsProper ellipticMap := by
  rw [← sec7f2_doubleCover_hom]
  have : IsFinite sec7f2_doubleCover := sec7f2_doubleCover_isFinite
  have : IsProper (projLineB 2).hom := sec7f2_projLineB_proper
  infer_instance

end Sec7f2Geometry

/-- Paper: Complete proof of Lemma A.7.5.6, p. 587 ("These equations glue to a finite flat double cover `E`.
Each cubic has three simple roots over `B`, and the Jacobian criterion gives smoothness, including
at the point `u = v = 0`"). The curve `E` is smooth and proper over `B = ℤ[1/2]`, and its constant
lift admits a global model of `𝒦_X`. -/
theorem elliptic_geometry :
    Smooth ellipticMap ∧ IsProper ellipticMap ∧
      Nonempty (GlobalModel (constBaseLift ellipticMap)) := by
  have hs : Smooth ellipticMap := sec7f2_ellipticMap_smooth
  have hp : IsProper ellipticMap := sec7f2_ellipticMap_proper
  exact ⟨hs, hp, globalEtale (constBaseLift_smooth ellipticMap hs)⟩

section Sec7f2Coboundary

private def sec7f2_omega0 : KaehlerDifferential B₂ (Localization.Away ellipticX) :=
  let x := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
  let y := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY
  let h := algebraMap B₂ (Localization.Away ellipticX) sec7f2_half
  (h * (3 * x ^ 2 - 2)) • KaehlerDifferential.D B₂ (Localization.Away ellipticX) y -
    (9 * h ^ 2 * x * y) • KaehlerDifferential.D B₂ (Localization.Away ellipticX) x

private theorem sec7f2_diff_rel :
    (2 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) •
        KaehlerDifferential.D B₂ (Localization.Away ellipticX)
          (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) =
      (3 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX ^ 2 - 1) •
        KaehlerDifferential.D B₂ (Localization.Away ellipticX)
          (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) := by
  set x := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
  set y := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY
  have hy : y * y = x * (x * x) - x := by
    have h0 : y ^ 2 = x ^ 3 - x := by
      simpa [x, y, map_pow, map_sub] using
        congrArg (algebraMap ellipticR1 (Localization.Away ellipticX)) sec7f2_ellipticR1_rel
    simpa only [sq, pow_three] using h0
  have hd := congrArg (KaehlerDifferential.D B₂ (Localization.Away ellipticX)) hy
  rw [Derivation.leibniz, map_sub, Derivation.leibniz, Derivation.leibniz, smul_add,
    smul_smul] at hd
  have hl : y • KaehlerDifferential.D B₂ (Localization.Away ellipticX) y +
      y • KaehlerDifferential.D B₂ (Localization.Away ellipticX) y =
      (2 * y) • KaehlerDifferential.D B₂ (Localization.Away ellipticX) y := by
    rw [← add_smul, two_mul]
  have hd' : (2 * y) • KaehlerDifferential.D B₂ (Localization.Away ellipticX) y =
      ((x * x + x * x) + x * x - 1) •
        KaehlerDifferential.D B₂ (Localization.Away ellipticX) x := by
    rw [← hl, hd, sub_smul, one_smul, add_smul, add_smul]
  rw [hd']
  congr 1
  ring

private theorem sec7f2_twoY_smul_omega0 :
    (2 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) • sec7f2_omega0 =
      KaehlerDifferential.D B₂ (Localization.Away ellipticX)
        (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) := by
  set x := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
  set y := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY
  set h := algebraMap B₂ (Localization.Away ellipticX) sec7f2_half
  have hbez : h * (3 * x ^ 2 - 2) * (3 * x ^ 2 - 1) -
      (9 * h ^ 2 * x * y) * (2 * y) = 1 := by
    have h1 := congrArg (algebraMap ellipticR1 (Localization.Away ellipticX)) sec7f2_bezout_R1
    simpa only [map_sub, map_mul, map_pow, map_ofNat, map_one,
      ← IsScalarTower.algebraMap_apply B₂ ellipticR1 (Localization.Away ellipticX)] using h1
  change (2 * y) • ((h * (3 * x ^ 2 - 2)) • KaehlerDifferential.D B₂ _ y -
      (9 * h ^ 2 * x * y) • KaehlerDifferential.D B₂ _ x) = KaehlerDifferential.D B₂ _ x
  rw [smul_sub, smul_smul, smul_smul, mul_comm (2 * y) (h * (3 * x ^ 2 - 2)), ← smul_smul,
    sec7f2_diff_rel, smul_smul, ← sub_smul, mul_comm (2 * y) (9 * h ^ 2 * x * y), hbez, one_smul]

private theorem sec7f2_threeX2_smul_omega0 :
    (3 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX ^ 2 - 1) • sec7f2_omega0 =
      KaehlerDifferential.D B₂ (Localization.Away ellipticX)
        (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) := by
  set x := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
  set y := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY
  set h := algebraMap B₂ (Localization.Away ellipticX) sec7f2_half
  have hbez : h * (3 * x ^ 2 - 2) * (3 * x ^ 2 - 1) -
      (9 * h ^ 2 * x * y) * (2 * y) = 1 := by
    have h1 := congrArg (algebraMap ellipticR1 (Localization.Away ellipticX)) sec7f2_bezout_R1
    simpa only [map_sub, map_mul, map_pow, map_ofNat, map_one,
      ← IsScalarTower.algebraMap_apply B₂ ellipticR1 (Localization.Away ellipticX)] using h1
  change (3 * x ^ 2 - 1) • ((h * (3 * x ^ 2 - 2)) • KaehlerDifferential.D B₂ _ y -
      (9 * h ^ 2 * x * y) • KaehlerDifferential.D B₂ _ x) = KaehlerDifferential.D B₂ _ y
  rw [smul_sub, smul_smul, smul_smul, mul_comm (3 * x ^ 2 - 1) (9 * h ^ 2 * x * y),
    ← smul_smul (9 * h ^ 2 * x * y), ← sec7f2_diff_rel, smul_smul, ← sub_smul,
    mul_comm (3 * x ^ 2 - 1) (h * (3 * x ^ 2 - 2)), hbez, one_smul]

private def sec7f2_tszeR1 :
    ellipticR1 →ₐ[B₂]
      TrivSqZeroExt (Localization.Away ellipticX) (Localization.Away ellipticX) :=
  let x := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
  let y := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval
      ![TrivSqZeroExt.inl x + TrivSqZeroExt.inr (2 * y),
        TrivSqZeroExt.inl y + TrivSqZeroExt.inr (3 * x ^ 2 - 1)])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      suffices h0 : (MvPolynomial.aeval
          ![TrivSqZeroExt.inl x + TrivSqZeroExt.inr (2 * y),
            TrivSqZeroExt.inl y + TrivSqZeroExt.inr (3 * x ^ 2 - 1)])
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
            (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0)) = 0 by
        rw [h0, zero_mul]
      simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hy : y ^ 2 = x ^ 3 - x := by
        simpa [x, y, map_pow, map_sub] using
          congrArg (algebraMap ellipticR1 (Localization.Away ellipticX)) sec7f2_ellipticR1_rel
      ext
      · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_zero, hy,
          sub_self]
      · simp only [pow_succ, pow_zero, one_mul, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul,
          TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero, add_zero, zero_add, smul_eq_mul,
          op_smul_eq_mul]
        ring)

private theorem sec7f2_tszeR1_X :
    sec7f2_tszeR1 ellipticX =
      TrivSqZeroExt.inl (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) +
      TrivSqZeroExt.inr (2 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) := by
  change (MvPolynomial.aeval _) (MvPolynomial.X 0) = _
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero]

private theorem sec7f2_tszeR1_Y :
    sec7f2_tszeR1 ellipticY =
      TrivSqZeroExt.inl (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) +
      TrivSqZeroExt.inr (3 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX ^ 2 - 1) := by
  change (MvPolynomial.aeval _) (MvPolynomial.X 1) = _
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private theorem sec7f2_tszeR1_X_isUnit : IsUnit (sec7f2_tszeR1.toRingHom ellipticX) := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sec7f2_tszeR1_X]
  set x := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
  set y := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY
  set x' := IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX
  have hx : x * x' = 1 := IsLocalization.Away.mul_invSelf ellipticX
  refine IsUnit.of_mul_eq_one (TrivSqZeroExt.inl x' + TrivSqZeroExt.inr (-(2 * x' ^ 2 * y))) ?_
  ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_one, hx]
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one, add_zero, zero_add, smul_eq_mul,
      op_smul_eq_mul]
    calc x * -(2 * x' ^ 2 * y) + 2 * y * x'
        = -(2 * (x * x') * x' * y) + 2 * x' * y := by ring
      _ = 0 := by rw [hx]; ring

private def sec7f2_tszeLocX :
    Localization.Away ellipticX →ₐ[B₂]
      TrivSqZeroExt (Localization.Away ellipticX) (Localization.Away ellipticX) where
  toRingHom := IsLocalization.Away.lift ellipticX (g := sec7f2_tszeR1.toRingHom)
    sec7f2_tszeR1_X_isUnit
  commutes' b := by
    rw [IsScalarTower.algebraMap_apply B₂ ellipticR1 (Localization.Away ellipticX)]
    change IsLocalization.Away.lift ellipticX (g := sec7f2_tszeR1.toRingHom)
      sec7f2_tszeR1_X_isUnit _ = _
    rw [IsLocalization.Away.lift_eq]
    exact sec7f2_tszeR1.commutes b

private theorem sec7f2_tszeLocX_fst (z : Localization.Away ellipticX) :
    TrivSqZeroExt.fst (sec7f2_tszeLocX z) = z := by
  have h : (TrivSqZeroExt.fstHom B₂ (Localization.Away ellipticX) (Localization.Away ellipticX)).comp
      sec7f2_tszeLocX = AlgHom.id B₂ (Localization.Away ellipticX) := by
    apply sec7f2_locR1_algHom_ext
    · change TrivSqZeroExt.fst (IsLocalization.Away.lift ellipticX (g := sec7f2_tszeR1.toRingHom)
        sec7f2_tszeR1_X_isUnit _) = _
      rw [IsLocalization.Away.lift_eq]
      change TrivSqZeroExt.fst (sec7f2_tszeR1 ellipticX) = _
      rw [sec7f2_tszeR1_X]
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        AlgHom.id_apply]
    · change TrivSqZeroExt.fst (IsLocalization.Away.lift ellipticX (g := sec7f2_tszeR1.toRingHom)
        sec7f2_tszeR1_X_isUnit _) = _
      rw [IsLocalization.Away.lift_eq]
      change TrivSqZeroExt.fst (sec7f2_tszeR1 ellipticY) = _
      rw [sec7f2_tszeR1_Y]
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        AlgHom.id_apply]
  exact AlgHom.congr_fun h z

private def sec7f2_deriv :
    Derivation B₂ (Localization.Away ellipticX) (Localization.Away ellipticX) where
  toFun z := TrivSqZeroExt.snd (sec7f2_tszeLocX z)
  map_add' a b := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' r a := by
    rw [map_smul, RingHom.id_apply]
    change TrivSqZeroExt.snd (r • sec7f2_tszeLocX a) = r • TrivSqZeroExt.snd (sec7f2_tszeLocX a)
    exact TrivSqZeroExt.snd_smul r (sec7f2_tszeLocX a)
  map_one_eq_zero' := by
    change TrivSqZeroExt.snd (sec7f2_tszeLocX 1) = 0
    rw [map_one, TrivSqZeroExt.snd_one]
  leibniz' a b := by
    change TrivSqZeroExt.snd (sec7f2_tszeLocX (a * b)) = _
    rw [map_mul, TrivSqZeroExt.snd_mul, sec7f2_tszeLocX_fst, sec7f2_tszeLocX_fst]
    simp only [smul_eq_mul, op_smul_eq_mul]
    change a * TrivSqZeroExt.snd (sec7f2_tszeLocX b) +
        TrivSqZeroExt.snd (sec7f2_tszeLocX a) * b =
      a * TrivSqZeroExt.snd (sec7f2_tszeLocX b) +
        b * TrivSqZeroExt.snd (sec7f2_tszeLocX a)
    ring

private theorem sec7f2_deriv_X :
    sec7f2_deriv (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) =
      2 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY := by
  change TrivSqZeroExt.snd (IsLocalization.Away.lift ellipticX (g := sec7f2_tszeR1.toRingHom)
    sec7f2_tszeR1_X_isUnit _) = _
  rw [IsLocalization.Away.lift_eq]
  change TrivSqZeroExt.snd (sec7f2_tszeR1 ellipticX) = _
  rw [sec7f2_tszeR1_X]
  simp

private theorem sec7f2_deriv_Y :
    sec7f2_deriv (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) =
      3 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX ^ 2 - 1 := by
  change TrivSqZeroExt.snd (IsLocalization.Away.lift ellipticX (g := sec7f2_tszeR1.toRingHom)
    sec7f2_tszeR1_X_isUnit _) = _
  rw [IsLocalization.Away.lift_eq]
  change TrivSqZeroExt.snd (sec7f2_tszeR1 ellipticY) = _
  rw [sec7f2_tszeR1_Y]
  simp

private theorem sec7f2_locR1_derivation_ext {M : Type*} [AddCommGroup M]
    [Module (Localization.Away ellipticX) M] [Module B₂ M]
    [IsScalarTower B₂ (Localization.Away ellipticX) M]
    {d₁ d₂ : Derivation B₂ (Localization.Away ellipticX) M}
    (hx : d₁ (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX) =
      d₂ (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX))
    (hy : d₁ (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) =
      d₂ (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY)) : d₁ = d₂ := by
  have hR1 : ∀ r : ellipticR1,
      d₁ (algebraMap ellipticR1 (Localization.Away ellipticX) r) =
      d₂ (algebraMap ellipticR1 (Localization.Away ellipticX) r) := by
    let mkR1 : MvPolynomial (Fin 2) B₂ →+* ellipticR1 := Ideal.Quotient.mk _
    intro r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    change d₁ (algebraMap ellipticR1 (Localization.Away ellipticX) (mkR1 p)) =
      d₂ (algebraMap ellipticR1 (Localization.Away ellipticX) (mkR1 p))
    induction p using MvPolynomial.induction_on with
    | C b =>
      have hb : algebraMap ellipticR1 (Localization.Away ellipticX) (mkR1 (MvPolynomial.C b)) =
          algebraMap B₂ (Localization.Away ellipticX) b :=
        (IsScalarTower.algebraMap_apply B₂ ellipticR1 (Localization.Away ellipticX) b).symm
      rw [hb, Derivation.map_algebraMap, Derivation.map_algebraMap]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Derivation.leibniz, Derivation.leibniz, hp]
      fin_cases i
      · have h0 : mkR1 (MvPolynomial.X (⟨0, by decide⟩ : Fin 2)) = ellipticX := rfl
        dsimp only
        rw [h0, hx]
      · have h1 : mkR1 (MvPolynomial.X (⟨1, by decide⟩ : Fin 2)) = ellipticY := rfl
        dsimp only
        rw [h1, hy]
  ext z
  obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers ellipticX) z
  have h1 := congrArg d₁ hz
  have h2 := congrArg d₂ hz
  rw [Derivation.leibniz] at h1 h2
  rw [hR1 r, hR1 (ellipticX ^ k)] at h1
  have hsmul : algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k) • d₁ z =
      algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k) • d₂ z := by
    have hsum : algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k) • d₁ z +
        z • d₂ (algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k)) =
        algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k) • d₂ z +
        z • d₂ (algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k)) := by
      simpa only [add_comm] using h1.trans h2.symm
    exact add_right_cancel hsum
  have hxinv : IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ k *
      algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k) = 1 := by
    rw [map_pow, ← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
  calc d₁ z
      = (1 : Localization.Away ellipticX) • d₁ z := (one_smul _ _).symm
    _ = (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ k *
          algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k)) • d₁ z := by
        rw [hxinv]
    _ = IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ k •
          (algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k) • d₁ z) :=
        mul_smul _ _ _
    _ = IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ k •
          (algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k) • d₂ z) := by
        rw [hsmul]
    _ = (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX ^ k *
          algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k)) • d₂ z :=
        (mul_smul _ _ _).symm
    _ = d₂ z := by rw [hxinv, one_smul]

private theorem sec7f2_kaehler_eq_smul_omega0
    (α : KaehlerDifferential B₂ (Localization.Away ellipticX)) :
    α = sec7f2_deriv.liftKaehlerDifferential α • sec7f2_omega0 := by
  let g : KaehlerDifferential B₂ (Localization.Away ellipticX) →ₗ[Localization.Away ellipticX]
      KaehlerDifferential B₂ (Localization.Away ellipticX) :=
    (LinearMap.smulRight (LinearMap.id : Localization.Away ellipticX →ₗ[Localization.Away ellipticX]
      Localization.Away ellipticX) sec7f2_omega0).comp sec7f2_deriv.liftKaehlerDifferential
  suffices h : g = LinearMap.id by
    exact (LinearMap.congr_fun h α).symm
  apply Derivation.liftKaehlerDifferential_unique
  apply sec7f2_locR1_derivation_ext
  · change g (KaehlerDifferential.D B₂ (Localization.Away ellipticX)
        (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX)) =
      KaehlerDifferential.D B₂ (Localization.Away ellipticX)
        (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX)
    simp only [g, LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      Derivation.liftKaehlerDifferential_comp_D, sec7f2_deriv_X]
    exact sec7f2_twoY_smul_omega0
  · change g (KaehlerDifferential.D B₂ (Localization.Away ellipticX)
        (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY)) =
      KaehlerDifferential.D B₂ (Localization.Away ellipticX)
        (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY)
    simp only [g, LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      Derivation.liftKaehlerDifferential_comp_D, sec7f2_deriv_Y]
    exact sec7f2_threeX2_smul_omega0

private theorem sec7f2_isDomain_B2 : IsDomain B₂ := by
  have hle : Submonoid.powers (((2 : ℕ+) : ℕ) : ℤ) ≤ nonZeroDivisors ℤ := by
    rintro x ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n (by decide)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors B₂ hle

private theorem sec7f2_ellipticY_regular (a : ellipticR1) (ha : ellipticY * a = 0) : a = 0 := by
  have : Nontrivial B₂ := sec7f2_nontrivial_B2
  have : IsDomain B₂ := sec7f2_isDomain_B2
  apply sec7f2_R1EquivAdjoinRoot.injective
  rw [map_zero]
  set z : AdjoinRoot sec7f2_poly1 := sec7f2_R1EquivAdjoinRoot a
  have hz : AdjoinRoot.root sec7f2_poly1 * z = 0 := by
    have h := congrArg sec7f2_R1EquivAdjoinRoot ha
    rw [map_mul, map_zero] at h
    change sec7f2_R1ToAdjoinRoot ellipticY * z = 0 at h
    rwa [sec7f2_R1ToAdjoinRoot_Y] at h
  let pb := AdjoinRoot.powerBasis' sec7f2_poly1_monic
  have hdim : pb.dim = 2 := by
    change sec7f2_poly1.natDegree = 2
    dsimp only [sec7f2_poly1]
    exact Polynomial.natDegree_X_pow_sub_C (R := Polynomial B₂) _
  have hb0 : pb.basis ⟨0, by omega⟩ = 1 := by
    rw [pb.basis_eq_pow]; simp only [pow_zero]
  have hb1 : pb.basis ⟨1, by omega⟩ = AdjoinRoot.root sec7f2_poly1 := by
    rw [pb.basis_eq_pow]; simp only [pow_one, pb, AdjoinRoot.powerBasis'_gen]
  set p := pb.basis.repr z ⟨0, by omega⟩
  set q := pb.basis.repr z ⟨1, by omega⟩
  have hz_eq : z = AdjoinRoot.of sec7f2_poly1 p +
      AdjoinRoot.of sec7f2_poly1 q * AdjoinRoot.root sec7f2_poly1 := by
    have hsum := (pb.basis.sum_repr z).symm
    have h2 : ∑ i : Fin pb.dim, pb.basis.repr z i • pb.basis i =
        pb.basis.repr z ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ +
        pb.basis.repr z ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩ := by
      have hfin : (Finset.univ : Finset (Fin pb.dim)) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
          true_iff]
        omega
      rw [hfin, Finset.sum_pair (by intro h; simp at h)]
    rw [hsum, h2, hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rfl
  have hroot2 : AdjoinRoot.root sec7f2_poly1 ^ 2 =
      AdjoinRoot.of sec7f2_poly1 (Polynomial.X ^ 3 - Polynomial.X) := by
    have hroot : Polynomial.eval₂ (AdjoinRoot.of sec7f2_poly1)
        (AdjoinRoot.root sec7f2_poly1)
        (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 - Polynomial.X)) = 0 :=
      AdjoinRoot.eval₂_root sec7f2_poly1
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hroot
    exact sub_eq_zero.mp hroot
  have hmul : AdjoinRoot.root sec7f2_poly1 * z =
      (q * (Polynomial.X ^ 3 - Polynomial.X)) • pb.basis ⟨0, by omega⟩ +
      p • pb.basis ⟨1, by omega⟩ := by
    rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one, hz_eq]
    change AdjoinRoot.root sec7f2_poly1 * (AdjoinRoot.of sec7f2_poly1 p +
        AdjoinRoot.of sec7f2_poly1 q * AdjoinRoot.root sec7f2_poly1) =
      AdjoinRoot.of sec7f2_poly1 (q * (Polynomial.X ^ 3 - Polynomial.X)) +
      AdjoinRoot.of sec7f2_poly1 p * AdjoinRoot.root sec7f2_poly1
    rw [map_mul, ← hroot2]
    ring
  rw [hmul] at hz
  have hp0 : p = 0 := by
    have h := congrArg (fun u ↦ pb.basis.repr u ⟨1, by omega⟩) hz
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h
    have hne : (⟨0, by omega⟩ : Fin pb.dim) ≠ ⟨1, by omega⟩ := by intro heq; simp at heq
    simpa only [hne, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_add] using h
  have hq0 : q * (Polynomial.X ^ 3 - Polynomial.X) = 0 := by
    have h := congrArg (fun u ↦ pb.basis.repr u ⟨0, by omega⟩) hz
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h
    have hne : (⟨1, by omega⟩ : Fin pb.dim) ≠ ⟨0, by omega⟩ := by intro heq; simp at heq
    simpa only [hne, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, add_zero] using h
  have hcubic : (Polynomial.X ^ 3 - Polynomial.X : Polynomial B₂) ≠ 0 := by
    intro hc
    have h3 := congrArg (fun f : Polynomial B₂ ↦ f.coeff 3) hc
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ↓reduceIte] at h3
    have h13 : ¬((1 : ℕ) = 3) := by decide
    simp only [h13, ↓reduceIte, sub_zero] at h3
    exact one_ne_zero h3
  have hq : q = 0 := (mul_eq_zero.mp hq0).resolve_right hcubic
  rw [hz_eq, hp0, hq, map_zero, zero_mul, add_zero]

private theorem sec7f2_twoY_regular_locX (a : Localization.Away ellipticX)
    (ha : (2 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) * a = 0) :
    a = 0 := by
  have hy0 : algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY * a = 0 := by
    have h2 : algebraMap B₂ (Localization.Away ellipticX) sec7f2_half * 2 = 1 := by
      have h := congrArg (algebraMap B₂ (Localization.Away ellipticX)) sec7f2_two_mul_half
      simpa only [map_mul, map_ofNat, map_one, mul_comm] using h
    calc algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY * a
        = (algebraMap B₂ (Localization.Away ellipticX) sec7f2_half * 2) *
            (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY * a) := by
          rw [h2, one_mul]
      _ = algebraMap B₂ (Localization.Away ellipticX) sec7f2_half *
            ((2 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) * a) := by ring
      _ = 0 := by rw [ha, mul_zero]
  obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers ellipticX) a
  have hprod : algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticY * r) = 0 := by
    rw [map_mul, ← hr, ← mul_assoc, hy0, zero_mul]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers ellipticX)] at hprod
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hprod
  have hm' : ellipticY * (ellipticX ^ m * r) = 0 := by
    simpa only [mul_left_comm] using hm
  have hxr : ellipticX ^ m * r = 0 := sec7f2_ellipticY_regular _ hm'
  have ha0 : algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ m) *
      (a * algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k)) = 0 := by
    rw [hr, ← map_mul, hxr, map_zero]
  have hu : IsUnit (algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ m) *
      algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k)) := by
    rw [map_pow, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit ellipticX).pow m |>.mul
      ((IsLocalization.Away.algebraMap_isUnit ellipticX).pow k)
  apply hu.mul_left_cancel
  calc (algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ m) *
          algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k)) * a
      = algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ m) *
          (a * algebraMap ellipticR1 (Localization.Away ellipticX) (ellipticX ^ k)) := by ring
    _ = 0 := ha0
    _ = _ * 0 := (mul_zero _).symm

private theorem sec7f2_deriv_omega0 :
    sec7f2_deriv.liftKaehlerDifferential sec7f2_omega0 = 1 := by
  set x := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
  set y := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY
  set h := algebraMap B₂ (Localization.Away ellipticX) sec7f2_half
  have hbez : h * (3 * x ^ 2 - 2) * (3 * x ^ 2 - 1) -
      (9 * h ^ 2 * x * y) * (2 * y) = 1 := by
    have h1 := congrArg (algebraMap ellipticR1 (Localization.Away ellipticX)) sec7f2_bezout_R1
    simpa only [map_sub, map_mul, map_pow, map_ofNat, map_one,
      ← IsScalarTower.algebraMap_apply B₂ ellipticR1 (Localization.Away ellipticX)] using h1
  change sec7f2_deriv.liftKaehlerDifferential
      ((h * (3 * x ^ 2 - 2)) • KaehlerDifferential.D B₂ _ y -
        (9 * h ^ 2 * x * y) • KaehlerDifferential.D B₂ _ x) = 1
  simp only [map_sub, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
  dsimp only [x, y]
  rw [sec7f2_deriv_X, sec7f2_deriv_Y]
  exact hbez

private theorem sec7f2_nontrivial_locX : Nontrivial (Localization.Away ellipticX) := by
  let evR1 : ellipticR1 →+* ℚ :=
    Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (bettiToRat 2) ![1, 0])
      (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        rw [map_mul]
        suffices h0 : (MvPolynomial.eval₂Hom (bettiToRat 2) ![1, 0])
            ((MvPolynomial.X 1 : MvPolynomial (Fin 2) B₂) ^ 2 -
              (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0)) = 0 by
          rw [h0, zero_mul]
        simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring)
  have hevX : IsUnit (evR1 ellipticX) := by
    change IsUnit ((MvPolynomial.eval₂Hom (bettiToRat 2) ![1, 0]) (MvPolynomial.X 0))
    simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, isUnit_one]
  let evLoc : Localization.Away ellipticX →+* ℚ := IsLocalization.Away.lift ellipticX hevX
  exact evLoc.domain_nontrivial

private theorem sec7f2_omega0_ne_zero : sec7f2_omega0 ≠ 0 := by
  intro h0
  have : Nontrivial (Localization.Away ellipticX) := sec7f2_nontrivial_locX
  have h1 : (1 : Localization.Away ellipticX) = 0 := by
    rw [← sec7f2_deriv_omega0, h0, map_zero]
  exact one_ne_zero h1

end Sec7f2Coboundary

/-- Paper: Complete proof of Lemma A.7.5.6, p. 587, display (A.7.5.5) (`eq:i7-elliptic-coboundary`). On the
overlap `R₁[1/x]`, for the invariant differential `ω` satisfying `2y ω = dx`, we have
`d(y/x) = (x + x⁻¹) ω`. -/
theorem elliptic_coboundary (ω : KaehlerDifferential B₂ (Localization.Away ellipticX))
    (_hω : (2 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) • ω =
      KaehlerDifferential.D B₂ (Localization.Away ellipticX)
        (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX)) :
    KaehlerDifferential.D B₂ (Localization.Away ellipticX)
        (IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX *
          algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) =
      (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX +
        IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX) • ω := by
  set x := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX
  set y := algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY
  set x' := IsLocalization.Away.invSelf (S := Localization.Away ellipticX) ellipticX
  have hx : x * x' = 1 := IsLocalization.Away.mul_invSelf ellipticX
  have hy : y ^ 2 = x ^ 3 - x := by
    simpa [x, y, map_pow, map_sub] using
      congrArg (algebraMap ellipticR1 (Localization.Away ellipticX)) sec7f2_ellipticR1_rel
  have hφ : sec7f2_deriv.liftKaehlerDifferential ω = 1 := by
    have h1 := congrArg sec7f2_deriv.liftKaehlerDifferential _hω
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, sec7f2_deriv_X, smul_eq_mul] at h1
    have h2 : (2 * y) * (sec7f2_deriv.liftKaehlerDifferential ω - 1) = 0 := by
      rw [mul_sub, mul_one, h1, sub_self]
    exact sub_eq_zero.mp (sec7f2_twoY_regular_locX _ h2)
  have hωeq : ω = sec7f2_omega0 := by
    rw [sec7f2_kaehler_eq_smul_omega0 ω, hφ, one_smul]
  rw [hωeq, sec7f2_kaehler_eq_smul_omega0 (KaehlerDifferential.D B₂ _ (x' * y)),
    Derivation.liftKaehlerDifferential_comp_D]
  congr 1
  have hDx' : sec7f2_deriv x' = -(2 * x' ^ 2 * y) := by
    have h1 := congrArg sec7f2_deriv hx
    rw [Derivation.leibniz, sec7f2_deriv_X, Derivation.map_one_eq_zero, smul_eq_mul,
      smul_eq_mul] at h1
    calc sec7f2_deriv x'
        = (x * x') * sec7f2_deriv x' := by rw [hx, one_mul]
      _ = x' * (x * sec7f2_deriv x' + x' * (2 * y)) - 2 * x' ^ 2 * y := by ring
      _ = -(2 * x' ^ 2 * y) := by rw [h1]; ring
  rw [Derivation.leibniz, sec7f2_deriv_Y, hDx', smul_eq_mul, smul_eq_mul]
  calc x' * (3 * x ^ 2 - 1) + y * -(2 * x' ^ 2 * y)
      = 3 * (x * x') * x - x' - 2 * x' ^ 2 * y ^ 2 := by ring
    _ = 3 * 1 * x - x' - 2 * x' ^ 2 * (x ^ 3 - x) := by rw [hx, hy]
    _ = 3 * x - x' - 2 * (x * x') ^ 2 * x + 2 * (x * x') * x' := by ring
    _ = x + x' := by rw [hx]; ring

/-- Paper: Complete Lemma A.7.5.6, p. 587, `lem:i7-elliptic-betti`, TeX 7210–7282. The de Rham
cohomology over `B = ℤ[1/2]` of the elliptic curve (7.5.4) and its Betti cohomology with
coefficients in `B` are free of ranks `1, 2, 1` in degrees `0, 1, 2` (and `0` elsewhere).
Consequently Proposition 7.5.3 applies to `E`, computing `C_q(E ×_ℤ Spec(ℤ[q]))` over `B⟦h⟧` and
proving Conjecture 3.3 of [S2] for `E` over `B⸨h⸩` in every degree. -/
theorem elliptic_betti :
    letI : Smooth ellipticMap := elliptic_geometry.1
    (∀ j : ℤ,
      Nonempty (relDeRhamCoh ellipticMap j ≃ₗ[B₂] (Fin (ellipticBetti j) → B₂)) ∧
      Nonempty ((B₂ ⊗[ℤ] bettiCoh ellipticMap j) ≃ₗ[B₂] (Fin (ellipticBetti j) → B₂))) ∧
    ∀ (M : GlobalModel (constBaseLift ellipticMap))
      (CD : CochainComplex (ModuleCat.{0} D₂) ℤ),
      IsBettiComplex ellipticMap M CD →
      Nonempty (DerivedCategory.Q.obj CD ≅
        DerivedCategory.Q.obj (freeShiftComplex D₂ ellipticBetti)) ∧
      ∀ j : ℤ, Nonempty ((L₂ ⊗[D₂] CD.homology j) ≃ₗ[L₂]
        (L₂ ⊗[ℤ] bettiCoh ellipticMap j)) := by
  sorry

end EllipticCalc

/-! ### Joint non-vacuity witness for §7.5 Part 1 -/

section BettiPart1Witness

section Sec7f2WitnessHelper

private theorem sec7f2_nontrivial_of_tensor_fin {M : Type} [AddCommGroup M] [Module ℤ M]
    {k : ℕ} (hk : 0 < k) (e : (B₂ ⊗[ℤ] M) ≃ₗ[B₂] (Fin k → B₂)) : Nontrivial M := by
  have : Nontrivial B₂ := sec7f2_nontrivial_B2
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hsub : Subsingleton (B₂ ⊗[ℤ] M) := by
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ x : B₂ ⊗[ℤ] M, x = 0 := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [h0 a, h0 b]
  have h1 : (fun _ : Fin k ↦ (1 : B₂)) = 0 :=
    e.symm.injective (Subsingleton.elim (e.symm (fun _ ↦ (1 : B₂))) (e.symm 0))
  exact one_ne_zero (congrFun h1 ⟨0, hk⟩)

end Sec7f2WitnessHelper

/-- Paper: ADI Definition 7.5.1, Lemmas 7.5.2, 7.5.4, 7.5.6 and Proposition 7.5.3, pp. 96–98.
Joint non-vacuity witness: over `B = ℤ[1/2]`, both `ℙ¹_B` and the elliptic curve `E` are smooth
and proper, admit global models and perfect `D`-complexes `CD` lifting `C_q(X)`, have simultaneous
free de Rham and Betti cohomology ranks (`1, 2, 1` on `E`), admit a nonzero invariant differential
`ω` satisfying `2y ω = dx` on the overlap `R₁[1/x]`, and have nontrivial Betti cohomology. -/
theorem bettiPart1Witness :
    ∃ (M₁ : GlobalModel (constBaseLift (projLineBPow 2 1).hom))
      (CD₁ : CochainComplex (ModuleCat.{0} D₂) ℤ)
      (M₂ : GlobalModel (constBaseLift ellipticMap))
      (CD₂ : CochainComplex (ModuleCat.{0} D₂) ℤ),
      Smooth (projLineBPow 2 1).hom ∧ IsProper (projLineBPow 2 1).hom ∧
      IsBettiComplex (projLineBPow 2 1).hom M₁ CD₁ ∧
      Nontrivial (bettiCoh (projLineBPow 2 1).hom 0) ∧
      Nontrivial (bettiCoh (projLineBPow 2 1).hom 2) ∧
      Smooth ellipticMap ∧ IsProper ellipticMap ∧
      IsBettiComplex ellipticMap M₂ CD₂ ∧
      IsPerfectComplex D₂ CD₁ ∧ IsPerfectComplex D₂ CD₂ ∧
      (letI : Smooth ellipticMap := elliptic_geometry.1
       ∀ j, Nonempty (relDeRhamCoh ellipticMap j ≃ₗ[B₂] (Fin (ellipticBetti j) → B₂)) ∧
         Nonempty ((B₂ ⊗[ℤ] bettiCoh ellipticMap j) ≃ₗ[B₂] (Fin (ellipticBetti j) → B₂))) ∧
      (∃ ω : KaehlerDifferential B₂ (Localization.Away ellipticX), ω ≠ 0 ∧
        (2 * algebraMap ellipticR1 (Localization.Away ellipticX) ellipticY) • ω =
          KaehlerDifferential.D B₂ (Localization.Away ellipticX)
            (algebraMap ellipticR1 (Localization.Away ellipticX) ellipticX)) ∧
      Nontrivial (bettiCoh ellipticMap 0) ∧
      Nontrivial (bettiCoh ellipticMap 1) ∧
      Nontrivial (bettiCoh ellipticMap 2) := by
  obtain ⟨hs1, hp1, ⟨M₁⟩⟩ := projLineBPow_geometry 2 1
  obtain ⟨CD₁, hbc1, hperf1, -, -⟩ := betti_perfect 2 (projLineBPow 2 1).hom hs1 hp1 M₁
  obtain ⟨hs2, hp2, ⟨M₂⟩⟩ := elliptic_geometry
  obtain ⟨CD₂, hbc2, hperf2, -, -⟩ := betti_perfect 2 ellipticMap hs2 hp2 M₂
  have hlines0 := (betti_lines 2 1 0).2
  have hlines2 := (betti_lines 2 1 2).2
  have hell := elliptic_betti.1
  refine ⟨M₁, CD₁, M₂, CD₂, hs1, hp1, hbc1, ?_, ?_, hs2, hp2, hbc2, hperf1, hperf2, hell,
    ⟨sec7f2_omega0, sec7f2_omega0_ne_zero, sec7f2_twoY_smul_omega0⟩, ?_, ?_, ?_⟩
  · obtain ⟨e⟩ := hlines0
    exact sec7f2_nontrivial_of_tensor_fin (by decide) e
  · obtain ⟨e⟩ := hlines2
    exact sec7f2_nontrivial_of_tensor_fin (by decide) e
  · obtain ⟨e⟩ := (hell 0).2
    exact sec7f2_nontrivial_of_tensor_fin (by decide) e
  · obtain ⟨e⟩ := (hell 1).2
    exact sec7f2_nontrivial_of_tensor_fin (by decide) e
  · obtain ⟨e⟩ := (hell 2).2
    exact sec7f2_nontrivial_of_tensor_fin (by decide) e

end BettiPart1Witness

end Masullo.ADI.Scholze
