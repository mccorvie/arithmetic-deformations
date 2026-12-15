module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeNerve
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Normalize
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Towers

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. Complete, (I.3.5.4.2) and (I.3.5.5.1),
pp. 106–107. The common relative nerve, normalized before either completion.
All comparison maps act on the indicated derived tensor towers. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Limits Pretriangulated Hab
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap S Habiro
local notation "D" => DerivedCategory (ModuleCat Habiro)

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
open RelativeNerve
open scoped Simplicial

local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "emb" => ComplexShape.embeddingUpNat

/-- Underlying cosimplicial Habiro modules of the filtered relative nerve. -/
@[expose] def modules : Sm ⥤ CosimplicialObject (ModuleCat.{0} Habiro) :=
  nerveFunctor F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj Taylor.underlying

/-- Paper: Complete (I.3.5.4.2), p. 106. Normalized totalization over ℋ. -/
@[expose] def cochains : Sm ⥤ CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  modules F ⋙ normalization Habiro

/-- The pullback is the prescribed substitution on the joint kernels. -/
theorem cochains_map {E E' : Sm} (f : E ⟶ E') (n : ℕ) (x : term ((modules F).obj E) n) :
    (((cochains F).map f).f n x).val = (nerveMap F f).app ⦋n⦌ x.val :=
  normalization_map_val ((modules F).map f) n x

/-- Extension by zero of the normalized complex, before localization. -/
@[expose] def complex : Sm ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  cochains F ⋙ (emb).extendFunctor _

/-- Paper: Complete (I.3.5.4.2), p. 106. The uncompleted derived total. -/
@[expose] def total : Sm ⥤ D := complex F ⋙ DerivedCategory.Q

/-- Paper: Complete (I.3.5.4.2), p. 106. Cyclotomic completion of Tot. -/
@[expose] def crystalline : Sm ⥤ D := total F ⋙ cyclotomicCompletionFunctor

/-- The unit into the first derived limit. -/
@[expose] def cyclotomicUnit : total F ⟶ crystalline F :=
  Functor.whiskerLeft (total F) cyclotomicCompletionUnit

/-- Paper: Complete (I.3.5.5.1), p. 107. Affine Taylor completion. -/
@[expose] def taylor : Sm ⥤ D := crystalline F ⋙ taylorCompletionFunctor

/-- Direct derived h-adic completion of the normalized totalization. -/
@[expose] def direct : Sm ⥤ D := total F ⋙ taylorCompletionFunctor

/-- The unit for the second limit. -/
@[expose] def taylorUnit : crystalline F ⟶ taylor F :=
  Functor.whiskerLeft (crystalline F) taylorCompletionUnit

/-- The unit for direct h-adic completion. -/
@[expose] def directUnit : total F ⟶ direct F :=
  Functor.whiskerLeft (total F) taylorCompletionUnit

/-- Paper: Complete (I.3.5.4.2), p. 106. The first Milnor triangle uses
the actual derived quotients by aᵣ, after totalization. -/
theorem crystalline_limit (E : Sm) :
    IsDerivedLimit (derivedQuotientTower ((total F).obj E) a a_dvd_succ)
      ((crystalline F).obj E) :=
  isCyclotomicCompletion_obj _

/-- Paper: Complete (I.3.5.5.1), p. 107. The second Milnor triangle uses
derived tensors of the first limit with S/(hᵐ) over ℋ. -/
theorem taylor_limit (E : Sm) :
    IsDerivedLimit ((tensorTower polynomialTower).obj ((crystalline F).obj E))
      ((taylor F).obj E) :=
  polynomial_limit (isTaylorCompletion_obj _)

/-- Comparison induced by Taylor completion of the cyclotomic unit. -/
@[expose] def comparison : direct F ≅ taylor F :=
  letI := isIso_taylorCompletion_cyclotomicUnit
  Functor.isoWhiskerLeft (total F)
    (asIso (Functor.whiskerRight cyclotomicCompletionUnit taylorCompletionFunctor))

theorem comparison_app (E : Sm) :
    (comparison F).hom.app E = taylorCompletionFunctor.map ((cyclotomicUnit F).app E) := by rfl

/-- The comparison identifies the two maps out of the normalized complex. -/
theorem comparison_fac :
    directUnit F ≫ (comparison F).hom = cyclotomicUnit F ≫ taylorUnit F := by
  apply NatTrans.ext
  funext E
  rw [NatTrans.comp_app, comparison_app]
  exact (taylorCompletionUnit.naturality ((cyclotomicUnit F).app E)).symm

/-- Uniqueness holds on the whole diagram of smooth algebras. -/
theorem comparison_unique (e : direct F ≅ taylor F)
    (he : directUnit F ≫ e.hom = cyclotomicUnit F ≫ taylorUnit F) : e = comparison F := by
  apply Iso.ext
  apply NatTrans.ext
  funext E
  have hc : IsDerivedCompleteAt ((taylor F).obj E) H :=
    taylorCompletion_complete (isTaylorCompletion_obj _) _ (Ideal.mem_span_singleton_self _)
  exact (taylorCompletionUnit_bijective ((total F).obj E) hc).injective
    (NatTrans.congr_app (he.trans (comparison_fac F).symm) E)

/-- The Taylor object also computes the direct derived h-adic limit. -/
theorem direct_limit (E : Sm) :
    IsTaylorCompletion ((total F).obj E) ((taylor F).obj E) :=
  transportLimit (Iso.refl _) ((comparison F).symm.app E)
    (isTaylorCompletion_obj ((total F).obj E))

/-- Likewise with the actual polynomial quotients of the direct total. -/
theorem direct_polynomial_limit (E : Sm) :
    IsDerivedLimit ((tensorTower polynomialTower).obj ((total F).obj E)) ((taylor F).obj E) :=
  polynomial_limit (direct_limit F E)

/-- Every finite aᵣ reduction of the first unit, with all transition squares. -/
theorem cyclotomicUnit_tower :
    IsIso (Functor.whiskerRight (cyclotomicUnit F)
      (tensorTower (quotientTower a a_dvd_succ))) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro E
  change IsIso ((tensorTower (quotientTower a a_dvd_succ)).map
    (cyclotomicCompletionUnit.app ((total F).obj E)))
  rw [cyclotomicCompletionUnit_app]
  exact tower_map_iso a_dvd_succ (isCyclotomicCompletion_obj ((total F).obj E)).unit_reduction_a

/-- Positive powers of every Taylor or cyclotomic divisor are preserved. -/
theorem cyclotomicUnit_reduction {t : S} (ht : IsTaylorOrCyclotomic t)
    {s : ℕ} (hs : 1 ≤ s) :
    IsIso (Functor.whiskerRight (cyclotomicUnit F) (derivedReduction (ι (t ^ s)))) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro E
  change IsIso ((derivedReduction (ι (t ^ s))).map (cyclotomicCompletionUnit.app ((total F).obj E)))
  rw [cyclotomicCompletionUnit_app]
  exact (isCyclotomicCompletion_obj _).unit_reduction ht hs

theorem cyclotomicUnit_mod_h (E : Sm) :
    IsIso ((derivedReduction H).map ((cyclotomicUnit F).app E)) := by
  change IsIso ((derivedReduction H).map (cyclotomicCompletionUnit.app ((total F).obj E)))
  rw [cyclotomicCompletionUnit_app]
  have hi := (isCyclotomicCompletion_obj ((total F).obj E)).unit_reduction
    isTaylorOrCyclotomic_h (le_refl 1)
  rw [pow_one] at hi
  exact hi

section
variable {B : Type*} [Category* B] {X Y : B ⥤ D}

private theorem taylor_towers (f : X ⟶ Y)
    (hf : ∀ E, IsIso ((derivedReduction H).map (f.app E))) :
    IsIso (Functor.whiskerRight f (tensorTower (quotientTower (h ^ ·) h_pow_dvd_succ))) ∧
      IsIso (Functor.whiskerRight f (tensorTower polynomialTower)) := by
  constructor
  · apply +allowSynthFailures NatIso.isIso_of_isIso_app
    exact fun E => taylor_map_iso (hf E)
  · apply +allowSynthFailures NatIso.isIso_of_isIso_app
    exact fun E => polynomial_map_iso (hf E)

private theorem unit_mod_h (K : D) :
    IsIso ((derivedReduction H).map (taylorCompletionUnit.app K)) := by
  rw [taylorCompletionUnit_app]
  have hi := (isTaylorCompletion_obj K).unit_reduction 1
  rw [pow_one] at hi
  exact hi

end

/-- Both descriptions of the derived Taylor tower are preserved by
`cyclotomicUnit`, naturally in E and simultaneously for all precisions. -/
theorem cyclotomicUnit_taylor_towers :
    IsIso (Functor.whiskerRight (cyclotomicUnit F)
      (tensorTower (quotientTower (h ^ ·) h_pow_dvd_succ))) ∧
    IsIso (Functor.whiskerRight (cyclotomicUnit F) (tensorTower polynomialTower)) :=
  taylor_towers (cyclotomicUnit F) (cyclotomicUnit_mod_h F)

/-- Both descriptions of the derived Taylor tower are preserved by
`taylorUnit`, naturally in E and simultaneously for all precisions. -/
theorem taylorUnit_taylor_towers :
    IsIso (Functor.whiskerRight (taylorUnit F)
      (tensorTower (quotientTower (h ^ ·) h_pow_dvd_succ))) ∧
    IsIso (Functor.whiskerRight (taylorUnit F) (tensorTower polynomialTower)) :=
  taylor_towers (taylorUnit F) (fun E => unit_mod_h ((crystalline F).obj E))

/-- Both descriptions of the derived Taylor tower are preserved by
`directUnit`, naturally in E and simultaneously for all precisions. -/
theorem directUnit_taylor_towers :
    IsIso (Functor.whiskerRight (directUnit F)
      (tensorTower (quotientTower (h ^ ·) h_pow_dvd_succ))) ∧
    IsIso (Functor.whiskerRight (directUnit F) (tensorTower polynomialTower)) :=
  taylor_towers (directUnit F) (fun E => unit_mod_h ((total F).obj E))

/-- Compatibility of the finite comparisons, as an equality of maps of
diagrams of towers. This applies to polynomial or Habiro coefficients. -/
theorem comparison_tower_fac (B : ℕᵒᵖ ⥤ ModuleCat.{0} Habiro) :
    Functor.whiskerRight (directUnit F) (tensorTower B) ≫
        Functor.whiskerRight (comparison F).hom (tensorTower B) =
      Functor.whiskerRight (cyclotomicUnit F) (tensorTower B) ≫
        Functor.whiskerRight (taylorUnit F) (tensorTower B) := by
  rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, comparison_fac]

/-- A strict representative for the first limit using the Milnor complex
of the cones on aᵣ. It requires no flatness of the totalization. -/
@[expose] def crystallineComplex : Sm ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  complex F ⋙ cyclotomicCompletionComplex

/-- The strict cyclotomic comparison intertwines the two units. -/
theorem crystallineComplex_comparison :
    ∃! e : crystalline F ≅ crystallineComplex F ⋙ DerivedCategory.Q,
      cyclotomicUnit F ≫ e.hom =
        Functor.whiskerRight (Functor.whiskerLeft (complex F)
          cyclotomicCompletionComplexUnit) DerivedCategory.Q :=
  existsUnique_cyclotomicCompletionIso (F := total F) _
    (fun E => cyclotomicCompletionComplex_complete ((complex F).obj E))
    (fun E => cyclotomicCompletionComplexUnit_reduction ((complex F).obj E))

/-- The strict complex realizes the first derived limit. -/
theorem crystallineComplex_limit (E : Sm) :
    IsCyclotomicCompletion ((total F).obj E)
      (DerivedCategory.Q.obj ((crystallineComplex F).obj E)) :=
  cyclotomicCompletionComplex_isCyclotomicCompletion _

end Masullo.ADII.Scholze.RelativeTotal
