module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Descent

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27, (9.3.1). Iterated two-open descent
of the compatible rational comparison. Complete, Theorem I.3.5.5.1, p. 108. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

/-- Adjoin `n` cospan variables, one for each successive binary union. -/
@[expose] def cube : ℕ → ∀ (I : Type) [SmallCategory I], Cat.{0,0}
  | 0, I, _ => Cat.of I
  | n+1, I, _ => cube n (I × WalkingCospan)

/-- Totalize a diagram by taking the homotopy fibre of the difference
in each cospan variable, starting with the last. -/
@[expose] def total (C : Type*) [Category* C] [Abelian C] :
    ∀ (n : ℕ) (I : Type) [SmallCategory I],
      (cube n I ⥤ CochainComplex C ℤ) ⥤ I ⥤ CochainComplex C ℤ
  | 0, I, _ => 𝟭 (I ⥤ CochainComplex C ℤ)
  | n+1, I, _ => total C n (I × WalkingCospan) ⋙ step I C

variable {I : Type} [SmallCategory I]

/-- An objectwise quasi-isomorphism gives a quasi-isomorphism of finite totals. -/
theorem total_quasi {C : Type*} [Category* C] [Abelian C] (n : ℕ)
    {X Y : cube n I ⥤ CochainComplex C ℤ} (u : X ⟶ Y)
    (hu : ∀ i, QuasiIso (u.app i)) (i : I) : QuasiIso (((total C n I).map u).app i) := by
  induction n generalizing I with
  | zero => exact hu i
  | succ n ih => exact step_quasi ((total C n (I × WalkingCospan)).map u) (ih u hu) i

variable {A R : Type} [CommRing A] [CommRing R]

/-- Totalization retains the derived base change test and the strict
commuting quasi-isomorphisms, simultaneously for all precisions. -/
theorem Paired.totalize {t : A} {ι : R →+* A} (n : ℕ)
    {X : cube n I ⥤ CochainComplex (ModuleCat.{0} A) ℤ}
    {Y : cube n I ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
    (h : Paired t ι X Y) :
    Paired t ι ((total _ n I).obj X) ((total _ n I).obj Y) := by
  induction n generalizing I with
  | zero => exact h
  | succ n ih => exact (ih (I := I × WalkingCospan) h).mayer

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "t(" R ")" => algebraMap S Ah(R) h

/-- The integral total on a finite diagram of smooth algebras. -/
@[expose] def chartTotal (n : ℕ) (F : cube n I ⥤ (smoothAlgebras R).FullSubcategory)
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ)
    (i : I) : CochainComplex (ModuleCat.{0} A) ℤ :=
  ((total _ n I).obj (F ⋙ G ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} A))).obj i

/-- Paper: Complete Theorem I.3.5.5.1, p. 107, (I.3.5.5.2). For any common diagram of
smooth algebras with finitely many cospan variables, the rationalized
derived precision tower on its total is the polynomial tower on the
de Rham total. The isomorphisms identify every reduction with truncation. -/
theorem rational_chartTotal
    {G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ}
    (hg : RationalDiagrams G) (n : ℕ) (F : cube n I ⥤ (smoothAlgebras R).FullSubcategory)
    (i : I) :
    RationalComparison t(R) (Q.obj (chartTotal n F G i))
      (Q.obj (chartTotal n F (relDeRham R) i)) := by
  have h := Paired.totalize n ((paired_of_rational G hg).restrict F)
  exact h.comparison i (constAug R) (regular_parameter R) (constAug_comp_constIncl R)
    (ker_constAug R) (Iso.refl _) (Iso.refl _)

end Masullo.ADII.Scholze.Projectivity.GlobalRational
