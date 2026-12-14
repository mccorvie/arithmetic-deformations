module

public import Masullo.ArithmeticDeformations.II.Sec10i_NormalCone_Stage
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Smooth.Flat

/-!
Complete, Theorem I.1.6.3.1, p. 44, lines 3123–3128. The conormal is a
direct summand of the differentials of the ambient space restricted to
the smooth base. Its symmetric algebra is flat even before passing to a
residue field.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open _root_.Masullo.ADII.Affine
open scoped TensorProduct

section Flatness

private theorem symmetric_flat (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] : Module.Flat R (SymmetricAlgebra R M) := by
  obtain ⟨i, h⟩ := Module.Projective.out (R := R) (P := M)
  let r := Finsupp.linearCombination R (id : M → M)
  let u := SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (M →₀ R)).comp i)
  let v := SymmetricAlgebra.lift ((SymmetricAlgebra.ι R M).comp r)
  have he : v.comp u = AlgHom.id R _ := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    change v (u (SymmetricAlgebra.ι R M x)) = SymmetricAlgebra.ι R M x
    simp only [u, v, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
    exact congrArg _ (h x)
  exact Module.Flat.of_retract u.toLinearMap v.toLinearMap
    (LinearMap.ext fun x => AlgHom.congr_fun he x)

private theorem projective (L P : Type) [CommRing L] [CommRing P] [Algebra L P]
    [Algebra.FormallySmooth L P] (J : Ideal P) [Algebra.FormallySmooth L (P ⧸ J)] :
    Module.Projective (P ⧸ J) J.Cotangent := by
  let Q := P ⧸ J
  have h : Function.Surjective (algebraMap P Q) := Ideal.Quotient.mk_surjective
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := L) h).mp
    (inferInstanceAs (Algebra.FormallySmooth L (P ⧸ J)))
  let e := Ideal.Cotangent.equivOfEq (RingHom.ker (algebraMap P Q)) J Ideal.mk_ker
  let i := (KaehlerDifferential.kerCotangentToTensor L P Q).comp e.symm.toLinearMap
  let r := e.toLinearMap.comp l
  refine Module.Projective.of_split (i.extendScalarsOfSurjective h)
    (r.extendScalarsOfSurjective h) (LinearMap.ext fun x => ?_)
  exact (congrArg e (LinearMap.congr_fun hl (e.symm x))).trans (e.apply_symm_apply x)

end Flatness

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. The normal bundle
algebra over any coefficient ring is flat over that ring, for all degrees. -/
theorem normal_flat (A : SmoothZ) (W : generatingSets A.obj) (L : Type)
    [CommRing L] (n : ℕ) : ((onBase A W L n).comp MvPolynomial.C).Flat := by
  let P := MvPolynomial (Fin ((n+1)*W.val.card)) L
  let I := (relations A W n).map (MvPolynomial.map (algebraMap ℤ L))
  let B := P ⧸ I
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth L B := Algebra.Smooth.of_equiv (coefficients A W L n).symm
  have : Module.Projective B I.Cotangent := projective L P I
  have hb : (algebraMap L B).Flat := RingHom.flat_algebraMap_iff.mpr (Algebra.Smooth.flat L B)
  have hn : (algebraMap B (SymmetricAlgebra B I.Cotangent)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (symmetric_flat B I.Cotangent)
  exact hb.comp hn

end Masullo.ADII.Hab.PowerDescent.NormalCone
