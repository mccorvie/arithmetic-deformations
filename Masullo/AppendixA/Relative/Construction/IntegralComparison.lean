module

public import Masullo.AppendixA.Relative.Construction.IntegralForms
public import Masullo.AppendixA.Relative.Construction.IntegralLinear
import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Constants

/-! Complete A.7.3.6, p. 578. A natural strict integral comparison for
the actual normalized relative cochains at every precision. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory RelativeTotal RelativeTotal.Precision
open scoped TensorProduct
open RelFrame.Precision (gen)
local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "hA" => algebraMap S (A) h
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
variable {B D : Type} [CommRing B] [CommRing D]

/-- A coefficient ring at finite precision together with a rational
overring. The required denominator bound refers to the precision. -/
structure Lattice (f : (A) →+* B) (b : B →+* D) where
  q : ℚ →+* D
  inj : Function.Injective b
  precision : ℕ
  vanishes : f hA ^ precision = 0
  unit : IsUnit (precision.factorial : B)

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

include L in
theorem Lattice.nil : IsNilpotent ((b.comp f) hA) :=
  ⟨L.precision, by rw [RingHom.comp_apply, ← map_pow, L.vanishes, map_zero]⟩

include L in
theorem Lattice.injective (n : ℕ) : Function.Injective (lower c b c' rfl X[n]) :=
  lower_injective c b c' rfl L.inj _ (forms_flat E n)

private theorem degree_exists (n : ℕ) :
    ∃ u : (ModuleCat.extendScalars f).obj ((K).X n) ⟶ (ModuleCat.extendScalars c).obj X[n],
      ∀ x, lower c b c' rfl X[n] (u (gen f _ x)) =
        forms F E (b.comp f) L.q L.nil n (entry F E n x) := by
  refine descend c b c' rfl f _ _ L.inj (forms_flat E n)
    ((forms F E (b.comp f) L.q L.nil n).comp (entry F E n)) ?_ ?_
  · intro r x
    simp only [AddMonoidHom.comp_apply, entry_smul, forms_smul, RingHom.comp_apply]
  · intro x
    exact forms_integral F E f b L.q L.unit L.vanishes L.nil n _

/-- The unique integral lift in degree n. -/
def integralDegree (n : ℕ) :
    (ModuleCat.extendScalars f).obj ((K).X n) ⟶ (ModuleCat.extendScalars c).obj X[n] :=
  (degree_exists F L E n).choose

theorem integralDegree_gen (n : ℕ) (x : (K).X n) :
    lower c b c' rfl X[n] (integralDegree F L E n (gen f _ x)) =
      forms F E (b.comp f) L.q L.nil n (entry F E n x) :=
  (degree_exists F L E n).choose_spec x

/-- The differential commutes with the lift by injectivity on forms. -/
@[expose] def integralAt : (extC(f)).obj (K) ⟶ (extC(c)).obj (W) :=
  CochainComplex.ofHom (fun n => integralDegree F L E n) fun n => by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change integralDegree F L E (n+1) (gen f _ ((K).d n (n+1) x)) =
      (ModuleCat.extendScalars c).map ((W).d n (n+1)) (integralDegree F L E n (gen f _ x))
    apply L.injective E (n+1)
    rw [integralDegree_gen, lower_map, integralDegree_gen, forms_d]

/-- The natural comparison on smooth R-algebras after inverting m!. -/
@[expose] def integralComparison :
    relativeComplex F ⋙ extC(f) ⟶ relDeRham R ⋙ extC(c) where
  app E := integralAt F L E
  naturality E E' u := by
    ext n : 1
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change integralDegree F L E' n (gen f _ (((relativeComplex F).map u).f n x)) =
      (ModuleCat.extendScalars c).map (((relDeRham R).map u).f n)
        (integralDegree F L E n (gen f _ x))
    apply L.injective E' n
    rw [integralDegree_gen, lower_map, integralDegree_gen, entry_natural, forms_natural]

/-- Agreement on generators with the fixed Part I rational comparison. -/
theorem integralComparison_gen (n : ℕ) (x : (K).X n) :
    lower c b c' rfl X[n] (((integralComparison F L).app E).f n (gen f _ x)) =
      forms F E (b.comp f) L.q L.nil n (entry F E n x) :=
  integralDegree_gen F L E n x

end Masullo.ADI.Scholze.Construction.IntegralOrbit
