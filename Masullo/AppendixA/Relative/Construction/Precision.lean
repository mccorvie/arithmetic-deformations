module

public import Masullo.AppendixA.Relative.Construction.Layers
public import Masullo.AppendixA.Relative.Construction.HyperQuotient
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Corollary
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge

/-! Complete A.7.3.7 and A.7.3.8, p. 579. The sheaf cohomology at every
integral precision on the actual normalized model. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory AlgebraicGeometry
open Masullo.ADII (h)
open Masullo.ADII.Scholze RelativeTotal SpecialComparison.GaussManin
open scoped TensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "t" => algebraMap S (A) h
local notation "π[" m "]" => Ideal.Quotient.mk ((Ideal.span {t}) ^ m)
local notation "K" => relativeComplex F
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] (i : ℤ)
local notation "M" => relCoh f K i
local notation "N[" m "]" => relCoh f (precModel K m) i

/-- Paper: Complete A.7.3.7, p. 579. The chosen affine model computes all
derived reductions by ordinary extension of scalars. -/
theorem computesPrec : ComputesPrec K := relativeComplex_precision_comparison F

theorem toPrecision (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧
    Module.Projective R (relDeRhamCoh f n)) (m : ℕ) :
    ∃ q : M ⟶ (ModuleCat.restrictScalars (π[m])).obj (N[m]), Function.Surjective q ∧
      ∀ x, q x = 0 ↔ ∃ y : M, t ^ m • y = x := by
  have : Algebra.Smooth ℤ R := zframe_smooth F
  let ι := (constIncl R).comp (algebraMap ℤ R)
  have hf : ι.Flat := RingHom.Flat.comp
    (RingHom.flat_algebraMap_iff.mpr inferInstance) (GlobalFibre.flat_constIncl R)
  have hb := quotient_flat t (constAug R) (Projectivity.ker_constAug R)
    (Projectivity.regular_parameter R) m
  exact quotientH f K ι (π[m]) (t ^ m) i hf
    (RingHom.flat_algebraMap_iff.mpr hb) Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker, Ideal.span_singleton_pow])
    (fun E n => (relativeComplex_regular F E n).pow m)
    ((proper_regular F f (i+1) hp).pow m)

/-- Paper: Complete A.7.3.7, p. 579. The inclusion of the top layer
is multiplication by the correct power of the parameter. The maps
come from descending maps on unreduced cohomology. -/
theorem layerSequences : LayerSequences K := by
  intro X f _ _ hp j m
  obtain ⟨q, sq, kq⟩ := toPrecision F f j hp (m+2)
  obtain ⟨r, sr, kr⟩ := toPrecision F f j hp (m+1)
  let p := globalReduction F f j
  have kp (x : relCoh f K j) : p x = 0 ↔ ∃ y : relCoh f K j, t • y = x := by
    refine ⟨globalReduction_kernel F f j x, ?_⟩
    rintro ⟨y,rfl⟩
    have ht : constAug R t = 0 := by
      change t ∈ RingHom.ker (constAug R)
      rw [Projectivity.ker_constAug R]
      exact Ideal.subset_span rfl
    exact (p.hom.map_smul t y).trans
      ((ModuleCat.restrictScalars.smul_def (constAug R) t (p y)).trans (by rw [ht, zero_smul]; rfl))
  obtain ⟨a,b,c,h⟩ := layers t (proper_regular F f j hp) (m+1) p q r
    (globalReduction_surjective F f j (proper_regular F f (j+1) hp)) sq sr kp kq kr
  refine ⟨a.hom.toAddMonoidHom, b.hom.toAddMonoidHom, c.hom.toAddMonoidHom, h,
    fun s v => ?_, fun u v => b.hom.map_smul u v⟩
  have h' : constIncl R s • (show (ModuleCat.restrictScalars (constAug R)).obj
      (relDeRhamCoh f j) from v) = s • v := by
    rw [ModuleCat.restrictScalars.smul_def, RelativeTotal.constAug_constIncl]
  exact (congrArg a h'.symm).trans (a.hom.map_smul (constIncl R s) v)

end Masullo.ADI.Scholze.Construction
