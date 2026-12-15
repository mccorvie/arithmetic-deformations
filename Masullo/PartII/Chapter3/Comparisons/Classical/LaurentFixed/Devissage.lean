module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Triangle
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Dévissage from p to every power of p

For the affine comparison of ADIV v1, Theorem 5.5.1, p. 32. First we
treat reductions of a chain map, then maps in the derived category,
then equivariant comparisons on actual complexes. The hypothesis in
the last case concerns only fixed-point cohomology modulo p.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.FiniteFixed

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex DerivedCategory

attribute [local implicit_reducible] mappingCocone coefficientTriangle coefficientTriangleMap

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : CochainComplex C ℤ}

section

/-- A quasi-isomorphism remains one after taking the cone of a scalar. -/
theorem quasiIso_reduction (m : ℕ) (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso ((reduction m).map f) := by
  let := HasDerivedCategory.standard C
  have e := (isIso_Q_map_iff_quasiIso C f).mpr hf
  apply (isIso_Q_map_iff_quasiIso C _).mp
  exact isIso₃_of_isIso₁₂
    (Q.mapTriangle.map (mappingCone.triangleMap (m • 𝟙 K) (m • 𝟙 L) f f (by simp)))
    (mappingCone_triangle_distinguished _) (mappingCone_triangle_distinguished _) e e

private theorem zero_mod_one [HasDerivedCategory.{w} C] (X : CochainComplex C ℤ) :
    Limits.IsZero (Q.obj ((reduction 1).obj X)) := by
  change Limits.IsZero (Q.obj (mappingCone ((1 : ℕ) • 𝟙 X)))
  rw [one_smul]
  exact Triangle.isZero₃_of_isIso₁ _ (mappingCone_triangle_distinguished (𝟙 X))
    (by change IsIso (Q.map (𝟙 X)); infer_instance)

/-- Derived reductions of a single chain map at coprime or non-coprime
levels m and n detect the comparison at their product. -/
theorem quasiIso_reduction_mul (f : K ⟶ L) (m n k : ℕ) (hk : m * n = k)
    (hm : QuasiIso ((reduction m).map f)) (hn : QuasiIso ((reduction n).map f)) :
    QuasiIso ((reduction k).map f) := by
  let := HasDerivedCategory.standard C
  apply (isIso_Q_map_iff_quasiIso C _).mp
  exact isIso₂_of_isIso₁₃ (Q.mapTriangle.map (coefficientTriangleMap m n k hk f))
    (coefficientTriangle_distinguished K m n k hk) (coefficientTriangle_distinguished L m n k hk)
    ((isIso_Q_map_iff_quasiIso C _).mpr hm) ((isIso_Q_map_iff_quasiIso C _).mpr hn)

/-- Dévissage on actual complexes using the natural coefficient triangle.
No flatness or boundedness assumption is needed. -/
theorem quasiIso_reduction_pow (f : K ⟶ L) (p : ℕ)
    (hp : QuasiIso ((reduction p).map f)) (r : ℕ) :
    QuasiIso ((reduction (p ^ r)).map f) := by
  induction r with
  | zero =>
    let := HasDerivedCategory.standard C
    rw [pow_zero, ← isIso_Q_map_iff_quasiIso C]
    exact (zero_mod_one K).isIso (zero_mod_one L) _
  | succ r ih => exact quasiIso_reduction_mul f p (p ^ r) _ (pow_succ' p r).symm hp ih

end

section Derived

variable [HasDerivedCategory.{w} C]

private theorem reduction_inverts (m : ℕ) :
    (HomologicalComplex.quasiIso C (.up ℤ)).IsInvertedBy (reduction m ⋙ Q) := by
  intro X Y f hf
  exact (isIso_Q_map_iff_quasiIso C _).mpr (quasiIso_reduction m f hf)

/-- Derived reduction modulo m as an endofunctor of the derived category,
obtained by descending the additive cone functor. -/
def derivedReduction (m : ℕ) : DerivedCategory C ⥤ DerivedCategory C :=
  Localization.lift (reduction m ⋙ Q) (reduction_inverts m) Q

/-- The descended functor computes reduction by the specific scalar cone. -/
def derivedReductionIso (m : ℕ) :
    Q ⋙ derivedReduction (C := C) m ≅ reduction m ⋙ Q :=
  Localization.fac _ (reduction_inverts m) Q

/-- A criterion for invertibility of derived reduction on a chain map. -/
theorem isIso_derivedReduction_map_iff (m : ℕ) (f : K ⟶ L) :
    IsIso ((derivedReduction m).map (Q.map f)) ↔ QuasiIso ((reduction m).map f) := by
  rw [← isIso_Q_map_iff_quasiIso C]
  exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoOfNatIso (derivedReductionIso m) (Arrow.mk f))

/-- Dévissage in D(C) for arbitrary morphisms. A roof for the comparison
works simultaneously at every level because reduction inverts its denominator. -/
theorem isIso_derivedReduction_pow {X Y : DerivedCategory C} (f : X ⟶ Y) (p : ℕ)
    (hp : IsIso ((derivedReduction p).map f)) (r : ℕ) :
    IsIso ((derivedReduction (p ^ r)).map f) := by
  let a := Q.objObjPreimageIso X
  let b := Q.objObjPreimageIso Y
  obtain ⟨M, s, hs, g, e⟩ := right_fac (a.hom ≫ f ≫ b.inv)
  have h (m : ℕ) : IsIso ((derivedReduction m).map f) ↔ QuasiIso ((reduction m).map g) := by
    have he := congrArg (derivedReduction m).map e
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at he
    rw [← isIso_derivedReduction_map_iff, ← isIso_comp_left_iff
      ((derivedReduction m).map (inv (Q.map s))), ← he, isIso_comp_left_iff, isIso_comp_right_iff]
  rw [h] at hp ⊢
  exact quasiIso_reduction_pow g p hp r

end Derived

variable (φ : K ⟶ K) (ψ : L ⟶ L) (f : K ⟶ L)

/-- The fixed-point comparison is a quasi-isomorphism exactly when the
derived reduction of the comparison of integral fibres is one. -/
theorem quasiIso_fixedMap_iff (hf : φ ≫ f = f ≫ ψ) (m : ℕ) :
    QuasiIso (fixedMap φ ψ m f hf) ↔ QuasiIso ((reduction m).map (fibreMap φ ψ f hf)) :=
  quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (fibreIso φ m) (fibreIso ψ m) (fixedMap_naturality φ ψ m f hf).symm)

/-- An equivariant comparison which is an isomorphism on fixed-point
cohomology modulo p induces one modulo every power of p. -/
theorem quasiIso_fixedMap_pow (hf : φ ≫ f = f ≫ ψ) (p : ℕ)
    (hp : QuasiIso (fixedMap φ ψ p f hf)) (r : ℕ) :
    QuasiIso (fixedMap φ ψ (p ^ r) f hf) :=
  (quasiIso_fixedMap_iff φ ψ f hf _).mpr
    (quasiIso_reduction_pow _ p ((quasiIso_fixedMap_iff φ ψ f hf _).mp hp) r)

end Masullo.ADIV.PrimeComparison.FiniteFixed
