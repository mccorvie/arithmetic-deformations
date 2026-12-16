module

public import Masullo.AppendixA.Relative.Construction.IntegralTransition
import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Surjective

/-! Complete A.7.3.6. Integral surjectivity on terms by lifting
ordered wedges, as in PrecisionModel.Surjective. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory RelativeTotal RelativeTotal.Precision
open scoped TensorProduct
open RelFrame.Precision (gen gen_induction)
open KaehlerDifferential
local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "hA" => algebraMap S (A) h
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
variable {B D : Type} [CommRing B] [CommRing D]

variable {f : AdicCompletion
  (Ideal.span {algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] R) h}) (Polynomial ℤ ⊗[ℤ] R) →+* B}
    {b : B →+* D} (L : Lattice f b)
    (E : (smoothAlgebras R).FullSubcategory)
local notation "c" => f.comp (constIncl R)
local notation "c'" => RingHom.comp (b.comp f) (constIncl R)
local notation "X[" n "]" => HomologicalComplex.X (Functor.obj (relDeRham R) E) n
local notation "K" => Functor.obj (relativeComplex F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

/-- The same word lifts over the lattice, since it has the right image
after the injective change to the rational coefficient ring. -/
theorem integral_wedge {n : ℕ} (x : Fin (n+1) → E.obj) :
    ∃ y : (K).X n, ((integralComparison F L).app E).f n (gen f _ y) = gen c X[n] (wedge E x) := by
  obtain ⟨y, hy⟩ := wedge_lift F E (b.comp f) L.q L.nil x
  refine ⟨y, L.injective E n ?_⟩
  erw [integralComparison_gen, down_gen, ← degree_gen]
  exact hy

private theorem wedge_span (n : ℕ) (P : ↥(⋀[E.obj]^n (KaehlerDifferential R E.obj)) → Prop)
    (hz : P 0) (ha : ∀ y z, P y → P z → P (y + z)) (hw : ∀ x, P (wedge E x)) (y) :
    P y := by
  have hy : y ∈ Submodule.span E.obj
      (exteriorPower.ιMulti E.obj n '' {a : Fin n → KaehlerDifferential R E.obj |
        Set.range a ⊆ Set.range (D R E.obj)}) := by
    rw [exteriorPower.ιMulti_span_of_span E.obj n _ (KaehlerDifferential.span_range_derivation R E.obj)]
    exact Submodule.mem_top
  suffices ∀ r : E.obj, P (r • y) by simpa only [one_smul] using this 1
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw', rfl⟩ := hy
    have h (i : Fin n) : ∃ a : E.obj, D R E.obj a = w i := hw' (Set.mem_range_self i)
    choose a h using h
    intro r
    simpa only [wedge, Fin.cons_zero, Fin.cons_succ, h] using hw (Fin.cons r a)
  | zero =>
    intro r
    rw [smul_zero]
    exact hz
  | add y z _ _ hy hz =>
    intro r
    rw [smul_add]
    exact ha _ _ (hy r) (hz r)
  | smul t y _ hy =>
    intro r
    rw [smul_smul]
    exact hy (r*t)

/-- Each integral comparison is degreewise surjective. -/
theorem integral_surjective (n : ℕ) :
    Function.Surjective (((integralComparison F L).app E).f n) := by
  let u := (((integralComparison F L).app E).f n).hom
  have hgen (x : ↥(X[n])) : ∃ y, u y = gen c X[n] x := by
    refine wedge_span E n (fun z => ∃ y, u y = gen c X[n] z) ?_ ?_ ?_ x
    · exact ⟨0, (map_zero u).trans (map_zero (gen c X[n])).symm⟩
    · rintro z w ⟨v, hv⟩ ⟨v', hv'⟩
      exact ⟨v + v', (map_add u _ _).trans
        ((congrArg₂ (· + ·) hv hv').trans (map_add (gen c X[n]) z w).symm)⟩
    · intro a
      obtain ⟨v, hv⟩ := integral_wedge F L E a
      exact ⟨gen f _ v, hv⟩
  intro z
  change ∃ y, u y = z
  induction z using gen_induction c X[n] with
  | ht b x =>
    obtain ⟨v, hv⟩ := hgen x
    exact ⟨b • v, by rw [map_smul, hv]⟩
  | ha x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [map_add, hv, hw]⟩

end Masullo.ADI.Scholze.Construction.IntegralOrbit
