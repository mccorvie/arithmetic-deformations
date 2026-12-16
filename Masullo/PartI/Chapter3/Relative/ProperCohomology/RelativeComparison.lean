module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.ChainModel
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Reduction
import Masullo.PartI.Chapter3.Relative.ProperCohomology.RelativeComparison.First
import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison
import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel
import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison
import Masullo.PartI.Chapter3.Relative.ProperCohomology.ConnectionModel
import Masullo.PartI.Chapter3.Relative.ProperCohomology.ModelWitness

/-!
# The relative complex and its cohomology

ADII Theorem 9.3.1 and Corollary 9.3.2, pp. 26–28. Complete Theorem
I.3.5.5.1, pp. 107–108, and the existence assertion of Corollary
I.3.5.5.2, p. 109. All five existence statements use the same chain
algebra and the same normalized complex of the expanded nerve.
-/

public section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory AlgebraicGeometry Masullo.ADII.Higher
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

section Model

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The explicit Taylor map
in (I.3.5.5.2) is a quasi-isomorphism at every finite precision. -/
theorem Precision.finiteComparison_quasiIso (E : (smoothAlgebras R).FullSubcategory) (m : ℕ) :
    QuasiIso ((Precision.finiteComparison F m).app E) :=
  Precision.finite_quasi F E (Precision.first_quasiIso F E) m

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Equation (I.3.5.5.2)
on p. 108 holds for the normalized relative complex, naturally in the
smooth algebra and compatibly with all reductions of precision. -/
theorem rationalDiagrams : RationalDiagrams (relativeComplex F) :=
  Precision.rationalDiagrams_of_first F (Precision.first_quasiIso F)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The chain algebra of
the expanded nerve and its normalized complex give a relative model
with the projectivity and reduction property for proper smooth schemes. -/
theorem chainModel_and_properProjective :
    IsRelativeComplexModel F (chainModel F) (relativeComplex F) ∧
      ProperProjective (relativeComplex F) :=
  chainModel_of_comparisons F (rationalDiagrams F) (SpecialComparison.hfibre F) (hframe F)

end Model

local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The functorial relative
chain algebra has the de Rham special fibre, the framed Jackson
description and compatible rational comparisons. -/
theorem exists_relativeComplex {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    ∃ K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R)),
      IsRelativeComplex F K :=
  ⟨chainModel F, (chainModel_and_properProjective F).1.1⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The relative model can
be chosen with finite projective cohomology reducing to de Rham
cohomology under the stated proper smooth hypotheses. -/
theorem exists_relativeComplex_proper {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R)))
      (Knat : (smoothAlgebras R).FullSubcategory ⥤
        CochainComplex (ModuleCat.{0} Ah(R)) ℕ),
      IsRelativeComplexModel F K Knat ∧ ProperProjective Knat :=
  ⟨chainModel F, relativeComplex F, chainModel_and_properProjective F⟩

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The same model carries
a base-direction q-connection on every relative cohomology module of
a proper smooth scheme, as in ADII Corollary 9.3.2, p. 27. -/
theorem exists_relativeComplex_connection {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R)))
      (Knat : (smoothAlgebras R).FullSubcategory ⥤
        CochainComplex (ModuleCat.{0} Ah(R)) ℕ),
      IsRelativeComplexModel F K Knat ∧ ProperProjective Knat ∧
        ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] (j : ℤ),
          Nonempty (QConnection F (relCoh f Knat j)) :=
  ⟨chainModel F, relativeComplex F, (chainModel_and_properProjective F).1,
    (chainModel_and_properProjective F).2, fun _ f _ _ j => relCoh_connection F f j⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. On the identity scheme
over a nontrivial one-variable base, the degree-zero group and its
connection operator can both be taken nonzero. -/
theorem relative_joint_witness {R : Type} [CommRing R] [Nontrivial R] (F : ZFrame 1 R) :
    let f := 𝟙 (Spec (CommRingCat.of R))
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R)))
      (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ)
      (C : QConnection F (relCoh (R := R) f L 0)),
      IsRelativeComplexModel F K L ∧ ProperProjective L ∧
      IsProper f ∧ (∀ i : ℤ, Module.Finite R (relDeRhamCoh f i) ∧
        Module.Projective R (relDeRhamCoh f i)) ∧ Nontrivial (relCoh (R := R) f L 0) ∧
      C.D 0 ≠ 0 :=
  relative_joint_witness_of_model (chainModel_and_properProjective F).1

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The polynomial line
witnesses a nonzero relative differential, a nonzero de Rham identity
and nonvanishing degree-zero cohomology for the relative model. -/
theorem relative_line_witness :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R)))
      (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ)
      (E : (smoothAlgebras R).FullSubcategory) (U : RelFrame 1 1 R E.obj),
      IsRelativeComplexModel F K L ∧ ProperProjective L ∧
      U.base = F ∧ U.relDifferential 0 ≠ 0 ∧
      (relDeRham R).map (𝟙 E) ≠ 0 ∧
      ¬ Limits.IsZero ((L.obj E).homology 0) :=
  relative_line_witness_of_model (chainModel_and_properProjective (ZFrame.polynomial 1)).1

end Masullo.ADII.Scholze.RelativeTotal
