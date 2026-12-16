module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Fractions
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.Localization

/-! At precision one the coefficient extension is exactly localization
at the nonzero integers, also over the zero ring. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}

local notation "K" => Functor.obj (relativeComplex F) E
local notation "Z" => Functor.obj (relativeModules F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

open RelFrame.Precision (gen gen_induction)
local notation "B[" i "]" => ((A) ⧸ (Ideal.span {hA} ^ i)) ⊗[ℤ] ℚ
local notation "f[" i "]" => ratPrecMap R i
local notation "g[" i "]" => RingHom.comp (f[i]) (constIncl R)
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

section

variable {P T : Type} [CommRing P] [CommRing T]

private theorem loc_comp (e : R ≃+* P) (s : R →+* P ⊗[ℤ] ℚ)
    (he : ∀ r, s r = algebraMap P (P ⊗[ℤ] ℚ) (e r)) :
    letI := s.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors ℤ)) (P ⊗[ℤ] ℚ) := by
  let := s.toAlgebra
  have h : (Algebra.algebraMapSubmonoid R (nonZeroDivisors ℤ)).map e =
      Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ) :=
    Algebra.algebraMapSubmonoid_map_eq _ e.toRingHom.toIntAlgHom
  exact IsLocalization.of_ringEquiv_left e h he

private theorem flat_of_loc (s : P →+* T)
    (hl : letI := s.toAlgebra; IsLocalization (Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ)) T) :
    s.Flat := by
  let := s.toAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ)) T := hl
  exact IsLocalization.flat T (Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ))

end

variable (R)

/-- The un-rationalized first quotient identifies with the constant ring. -/
def constantEquiv : R ≃+* ((A) ⧸ (Ideal.span {hA} ^ 1)) := by
  let I := Ideal.span {hA} ^ 1
  let i := (Ideal.Quotient.mk I).comp (constIncl R)
  let p := Ideal.Quotient.lift I (constAug R) (by
    intro z hz
    exact RingHom.mem_ker.mp (by rw [ker_constAug]; simpa only [I, pow_one] using hz))
  have hi : Function.LeftInverse p i := fun x => constAug_constIncl x
  have hs : Function.Surjective i := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨constAug R x, Ideal.Quotient.eq.mpr ?_⟩
    change constIncl R (constAug R x) - x ∈ I
    rw [show I = RingHom.ker (constAug R) by rw [ker_constAug]; exact pow_one _,
      RingHom.mem_ker, map_sub, constAug_constIncl, sub_self]
  exact RingEquiv.ofBijective i ⟨hi.injective, hs⟩

theorem first_localization :
    letI := (g[1]).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors ℤ)) (B[1]) :=
  loc_comp (constantEquiv R) (g[1]) (fun _ => rfl)

theorem first_flat : (g[1]).Flat := flat_of_loc (g[1]) (first_localization R)

end Masullo.ADII.Scholze.RelativeTotal.Precision
