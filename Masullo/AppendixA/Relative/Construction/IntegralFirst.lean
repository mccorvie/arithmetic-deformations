module

public import Masullo.AppendixA.Relative.Construction.IntegralCoefficients
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Cochain
import Masullo.PartI.Chapter3.Relative.ProperCohomology.RelativeComparison.First
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity
import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison
import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.FirstRing

/-! Complete A.7.3.6. Reduction of the integral map to the specified
ordinary comparison after inverting the chosen factorial. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory RelativeTotal RelativeTotal.Precision
open scoped TensorProduct Simplicial
open RelFrame.Precision (gen)
local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "hA" => algebraMap S (A) h
local notation "Am" => (A) ⧸ (Ideal.span {hA} ^ 1)
local notation "B[" N "]" => Localization.Away ((Nat.factorial N : ℕ) : Am)
local notation "f[" N "]" => coefficient R 1 N
local notation "c[" N "]" => RingHom.comp (f[N]) (constIncl R)
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "K" => Functor.obj (relativeComplex F) E
local notation "W" => Functor.obj (relDeRham R) E

private theorem first_constant (N : ℕ) : (c[N]).comp (constAug R) = f[N] := by
  apply RingHom.ext
  intro x
  refine congrArg (algebraMap (Am) (B[N])) (Ideal.Quotient.eq.mpr ?_)
  rw [pow_one, ← Projectivity.ker_constAug, RingHom.mem_ker, map_sub]
  exact sub_eq_zero.mpr (constAug_constIncl _)

private theorem first_const_flat (N : ℕ) : (c[N]).Flat := by
  have h : (algebraMap (Am) (B[N])).Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat (B[N]) (Submonoid.powers (N.factorial : Am)))
  let I := Ideal.span {hA} ^ 1
  let i := (Ideal.Quotient.mk I).comp (constIncl R)
  let p := Ideal.Quotient.lift I (constAug R) (by
    intro z hz
    exact RingHom.mem_ker.mp (by rw [Projectivity.ker_constAug]; simpa only [I, pow_one] using hz))
  have hi : Function.LeftInverse p i := fun x => constAug_constIncl x
  have hs : Function.Surjective i := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨constAug R x, Ideal.Quotient.eq.mpr ?_⟩
    change constIncl R (constAug R x) - x ∈ I
    rw [show I = RingHom.ker (constAug R) by rw [Projectivity.ker_constAug]; exact pow_one _,
      RingHom.mem_ker, map_sub, constAug_constIncl, sub_self]
  change ((algebraMap (Am) (B[N])).comp i).Flat
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective (f := i) ⟨hi.injective,hs⟩) h

private theorem first_formula (a : (A) →+* (Am) ⊗[ℤ] ℚ)
    (q : ℚ →+* (Am) ⊗[ℤ] ℚ) (ha : IsNilpotent (a hA)) (e : a = ratPrecMap R 1)
    (n : ℕ) (x : (K).X n) :
    forms F E a q ha n (entry F E n x) =
      gen (a.comp (constIncl R)) ((W).X n)
        (((SpecialComparison.specialToForms F).app E).f n
          (((relativeReduction F).hom.app E).f n (gen (constAug R) _ x))) := by
  subst a
  rw [Subsingleton.elim q (rational R 1)]
  let y := (((relativeReduction F).hom.app E).f n (gen (constAug R) _ x))
  have hy : y.val = specializeAt F E ⦋n⦌ (entry F E n x) :=
    (relativeReduction_unit F E n x).trans
      (congrArg (specializeAt F E ⦋n⦌) (relativeNormalizationIso_inv_val F E n x).symm)
  erw [SpecialComparison.specialToForms_apply, hy, ← ordered_eq_onLabels, ordered_specialize]

private theorem split_exists {P Q T : Type} [CommRing P] [CommRing Q] [CommRing T]
    (a : P →+* Q) (b : Q →+* T) (f : P →+* T)
    (h : b.comp a = f) (X : CochainComplex (ModuleCat.{0} P) ℕ) :
    ∃ i : (extC(f)).obj X ≅ (extC(b)).obj ((extC(a)).obj X),
      ∀ n (x : X.X n), i.hom.f n (gen f _ x) = gen b _ (gen a _ x) := by
  subst f
  exact ⟨(NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp a b) (.up ℕ)).app X,
    fun n x => ModuleCat.extendScalarsComp_hom_app_one_tmul a b (X.X n) x⟩

/-- At precision one, the comparison is precisely the scalar extension
of the integral special comparison under the reduction isomorphism. -/
theorem first_factor {N : ℕ} (h : 1 ≤ N) :
    ∃ i : (extC(f[N])).obj (K) ≅ (extC(c[N])).obj ((extC(constAug R)).obj (K)),
      i.hom ≫ (extC(c[N])).map ((relativeReduction F).hom.app E) ≫
      (extC(c[N])).map ((SpecialComparison.specialToForms F).app E) =
        (integralComparison F (lattice F h)).app E := by
  obtain ⟨i,hi⟩ := split_exists (constAug R) (c[N]) (f[N]) (first_constant N) (K)
  refine ⟨i, ?_⟩
  ext n : 1
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let j := (extC(c[N])).map ((relativeReduction F).hom.app E)
  let k := (extC(c[N])).map ((SpecialComparison.specialToForms F).app E)
  change k.f n (j.f n (i.hom.f n (gen (f[N]) _ x))) = _
  rw [hi]
  apply (lattice F h).injective E n
  change lower _ _ _ _ _ (gen (c[N]) ((W).X n)
    (((SpecialComparison.specialToForms F).app E).f n
      (((relativeReduction F).hom.app E).f n (gen (constAug R) _ x)))) = _
  erw [down_gen, integralComparison_gen]
  exact (first_formula F E _ _ _ (embed_coefficient R 1 N) n x).symm

/-- The first comparison is a quasi-isomorphism with only N! inverted. -/
theorem integral_first {N : ℕ} (h : 1 ≤ N) :
    QuasiIso ((integralComparison F (lattice F h)).app E) := by
  obtain ⟨i,hi⟩ := first_factor F E h
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (first_const_flat N (R := R))
  have : (ModuleCat.extendScalars.{0,0,0} (c[N])).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} (c[N])).isLeftAdjoint
  have := SpecialComparison.specialToForms_quasiIso F E
  have := HomologicalComplex.quasiIso_map_of_preservesHomology
    ((SpecialComparison.specialToForms F).app E) (ModuleCat.extendScalars (c[N]))
  rw [← hi]
  infer_instance

end Masullo.ADI.Scholze.Construction.IntegralOrbit
