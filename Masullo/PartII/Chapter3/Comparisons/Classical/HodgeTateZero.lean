module

public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Closed
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Lift

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete, Theorem II.3.8.3.1.
The degree-zero comparison on a smooth affine chart. The augmentation
of the crystalline envelope detects the mark on the closed fibre. The
two Adams cofaces there give the PD tests for descent. Lift the resulting
equalizer to the completed Cartier fibre using the parameter of I. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory HodgeTateZero
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}

section Descent

variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
variable {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
variable (D : MarkedDiagram N V p)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (GlobalPrism.J G p)
local notation "Y" => adamsPullback G R p
local notation "ι" => RingHom.comp (algebraMap (B ⧸ J) Y)
  (RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B))
local notation "U" a:arg => D.algebras.obj a
local notation "L" a:arg => Ideal.map (algebraMap B (U a)) J
local notation "red" a:arg => Ideal.Quotient.mk (L a)
local notation "m" a:arg => Marking.mark (MarkedDiagram.point D a)

/-- The degree-zero marked prism is a faithful test for functions.
Its marked functions are exactly the classes fixed by the two cofaces. -/
theorem adams_mark_equalizer (_hD : D.IsAdamsDiagonal) :
    Function.Injective (D.point ⦋0⦌).mark ∧
    ∀ w : D.algebras.obj ⦋0⦌, (red ⦋1⦌) (diagonalDifferential D.algebras 0 w) = 0 →
      (red ⦋0⦌) w ∈ Set.range (D.point ⦋0⦌).mark := by
  let f (i : Fin 2) := ((cartierFibre J).map (D.algebras.map (SimplexCategory.δ i))).hom.toRingHom
  have hc (i : Fin 2) (y : Y) : (f i) ((m ⦋0⦌) y) = (m ⦋1⦌) y := by
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((m ⦋0⦌) y)
    rw [← hw]
    exact ((D.compatible (SimplexCategory.δ i)).2 y w hw.symm).symm
  obtain ⟨h, hI, hh⟩ : ∃ h : A, G.I = Ideal.span {h} ∧ (h = 0 ∨ IsLeftRegular h) := by
    rcases N.principal with hI | ⟨h, hh, hI⟩
    · exact ⟨0, hI.trans Ideal.span_singleton_zero.symm, Or.inl rfl⟩
    · exact ⟨h, hI, Or.inr hh⟩
  obtain ⟨hp, hh'⟩ := pullback_parameter N R p h hI
  have : IsAdicComplete (Ideal.span {(p.val : Y)}) Y := pullback_complete (G := G) R p
  have := complete_parameter (ι h) p.val hp hh'
  have hm := map_dvd (m ⦋0⦌) hp
  have hm' := map_dvd (m ⦋0⦌) hh'
  rw [map_natCast] at hm
  rw [map_natCast, map_pow] at hm'
  have : IsAdicComplete (Ideal.span {(p.val : (U ⦋0⦌) ⧸ L ⦋0⦌)}) ((U ⦋0⦌) ⧸ L ⦋0⦌) :=
    diagonal_quotient_complete D ⦋0⦌
  have := complete_parameter ((m ⦋0⦌) (ι h)) p.val hm hm'
  obtain ⟨W⟩ := crystallineFibre_exists (R := R) N p
  obtain ⟨hi, hd⟩ := closed_equalizer W D _hD h hI
  have hr : ι h = 0 ∨ IsLeftRegular ((m ⦋0⦌) (ι h)) ∧ IsLeftRegular (f 0 ((m ⦋0⦌) (ι h))) := by
    rcases hh with rfl | hh
    · exact Or.inl (map_zero _)
    have hr (a : SimplexCategory) : IsLeftRegular ((m a) (ι h)) := by
      have he : (m a) (ι h) = (red a) (algebraMap B (U a) (algebraMap A B h)) :=
        (D.point a).over _
      rw [he]
      exact diagonal_quotient_parameter D _hD a h hh hI
    rw [hc]
    exact Or.inr ⟨hr _, hr _⟩
  obtain ⟨hinj, hdesc⟩ := complete_equalizer (ι h) (m ⦋0⦌) (f 0) (f 1)
    (fun y => (hc 0 y).trans (hc 1 y).symm) hr hi (by
      intro x hx
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact hd w ((dvd_of_eq (hc 0 (ι h)).symm).trans hx))
  refine ⟨hinj, fun w hw => hdesc ((red ⦋0⦌) w) ?_⟩
  rw [diagonalDifferential_apply, Fin.sum_univ_two] at hw
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg, map_sub, sub_eq_zero] at hw
  exact hw

/-- The marking is injective on the completed Adams pullback. -/
theorem adams_mark_injective (_hD : D.IsAdamsDiagonal) : Function.Injective (D.point ⦋0⦌).mark :=
  (adams_mark_equalizer D _hD).1

/-- Every reduced function with vanishing alternating coface differential
descends to the completed Adams pullback. -/
theorem adams_equalizer_descent (_hD : D.IsAdamsDiagonal) :
    ∀ w : D.algebras.obj ⦋0⦌, (red ⦋1⦌) (diagonalDifferential D.algebras 0 w) = 0 →
      (red ⦋0⦌) w ∈ Set.range (D.point ⦋0⦌).mark :=
  (adams_mark_equalizer D _hD).2

end Descent

section Affine

variable (p : Nat.Primes)
variable {R : Type u} [rRing : CommRing R] [rAlgebra : Algebra (A ⧸ G.I) R]
variable {N : Normalization G} {V : Chart G R}

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "pIdeal" T => Ideal.span {(p.val : T)}

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 31. The degree-zero Hodge–Tate comparison
on a smooth formal affine, given by the marked structure map. -/
theorem affine_hodgeTate_zero (D : MarkedDiagram (G := G) (R := R) N V p)
    (_hD : D.IsAdamsDiagonal) :
    let K := affineComplex (@MarkedDiagram.algebras A _ G R rRing rAlgebra N V p D)
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    let Ωj : Type u := TensorProduct A₀ C (⋀[R]^0 (KaehlerDifferential A₀ R))
    let L := linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(0 : ℤ))
    Nonempty (((AdicCompletion (pIdeal C) Ωj) ⊗[C] L) ≃ₗ[C]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (0 : ℤ)).obj
        ((scalarExtension π).obj K) : ModuleCat.{u} C)) :=
  affine_hodgeTate_zero_of_equalizer D (adams_mark_injective D _hD) (adams_equalizer_descent D _hD)

end Affine

end Masullo.ADIV.PrimeComparison
