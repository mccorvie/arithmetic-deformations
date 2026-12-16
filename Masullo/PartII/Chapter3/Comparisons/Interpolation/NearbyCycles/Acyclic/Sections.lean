module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.DerivedCohomology
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Acyclic.DimensionShift
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete II.3.8.4.1. Concentration of the actual derived étale sections
follows from positive-degree vanishing of sheaf cohomology. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Acyclic
open CategoryTheory Limits AlgebraicGeometry PrimeComparison.EtaleCoefficients
universe u

section Negative
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- The resolution defining the derived value is extended by zero in negative degrees. -/
theorem negative (G : C ⥤ D) [G.Additive] (X : C) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor D i).obj ((derivedValue G).obj X)) := by
  let I := InjectiveResolution.of X
  let K := (G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let H := DerivedCategory.homologyFunctor D i
  refine IsZero.of_iso ?_ (((H.mapIso (resolutionIso G I)).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors D i).app _)
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
    (K.extend_exactAt ComplexShape.embeddingUpNat i (fun n => by change (n : ℤ) ≠ i; omega))

end Negative

attribute [local instance] HasDerivedCategory.standard enoughInjectives

variable (X : Scheme.{u})

/-- Use the identity chart as terminal object. In degree zero, the natural
identification is ordinary evaluation and works in the coefficient universe. -/
theorem positive [HasExt.{u+1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1})] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1}) (n : ℕ) (hn : 0 < n)
    (hz : Subsingleton (Sheaf.H.{u+1} F n)) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} (n : ℤ)).obj ((derivedSections X).obj F)) := by
  let G := sections X (Scheme.Etale.mk (𝟙 X))
  have : PreservesFiniteLimits G := by unfold G sections; infer_instance
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine IsZero.of_iso ?_ ((derivedValueCohomology G (n+1)).app F)
  let P := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))
  exact derived_of_ext P G (fun Y => Sheaf.H.equiv₀ Y (identityTerminal X))
    (fun f x => Sheaf.H.equiv₀_naturality (identityTerminal X) f x) n F hz

/-- Vanishing off degree zero on the exact coefficient model in the affine comparison. -/
theorem value_of_subsingleton [HasExt.{u+1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1})] (m : ℕ)
    (h : ∀ n : ℕ, 0 < n → Subsingleton (Sheaf.H.{u+1} (coefficients X m) n))
    (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} i).obj (value X m)) := by
  rcases hi.lt_or_gt with hneg | hpos
  · exact negative (sections X (Scheme.Etale.mk (𝟙 X))) (coefficients X m) i hneg
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat,by omega⟩
  exact positive X _ n (by omega) (h n (by omega))

end Masullo.ADIV.Interpolation.NearbyCycles.Acyclic
