module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Coefficients
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Completeness
import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Normalize
import Masullo.PartI.Chapter3.HodgeTate.DecalageAndBockstein.Regular
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.RingTheory.Flat.TorsionFree
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-!
# The natural Taylor map on affine cochains

ADII v1, (10.1.2) and Proposition 10.1.1, pp. 32–33, and Theorem 7.2.1,
pp. 14–15. The two filtered colimits use the same relabelling in each
block. We compare them before totalization and use the natural inclusion
of normalized cochains after restriction of scalars.

`comparison` works with the common representative of ADII (Definition
7.1.1, p. 13). `quotientTowerIso` compares the towers before taking their
derived limits. `comparison_iso` identifies the target with any functor
equipped with a universal completion map. Compare Complete, Theorem
I.1.6.4.3, p. 46, and Proposition I.3.2.1.3, p. 84.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TaylorNatural

open CategoryTheory Limits SimplexCategory AlgebraicTopology
  _root_.Masullo.ADII.Affine
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "H" => algebraMap S Habiro h
local notation "U₀" => Taylor.underlying
local notation "U₁" => Taylor.restricted
local notation "W₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U₀
local notation "W₁" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U₁

section Stages

private theorem presentation_ext {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] {D : ToricPresentation n T} {E : ToricPresentation m T'}
    {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Taylor expansion on the nerve
of a finite presentation commutes with every relabelling of blocks. -/
@[expose] def finiteTaylor {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) : cech habiroData U ⋙ U₀ ⟶ finiteCech U ⋙ U₁ where
  app a := Taylor.map (U.blocks a.len)
  naturality a b f := by
    let g := (U.blocks a.len).exists_rename (U.blocks b.len)
      (ToricPresentation.blockIndex f.toOrderHom) (U.blockIndex_eval f.toOrderHom)
    have he : blockPresentationMap U f.toOrderHom = g.choose :=
      presentation_ext ((blockPresentationMap_toRingHom U _).trans g.choose_spec.symm)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine (Taylor.natural _ _ (blockPresentationMap U f.toOrderHom) x).trans ?_
    rw [he]
    rfl

/-- Paper: Complete (I.1.6.1.2), p. 42. Both substitutions for an arbitrary
algebra map use the same polynomial map, even for repeated image labels. -/
theorem finiteTaylor_natural {A B : Sm} (f : A ⟶ B) (V : generatingSets A.obj)
    (W : generatingSets B.obj) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    (W₀).map (Hab.stageMap habiroData f V W hw) ≫ finiteTaylor (stage B W) =
      finiteTaylor (stage A V) ≫ (W₁).map (Affine.stageMap f V W hw) := by
  apply NatTrans.ext
  funext a
  let v := labelMap f V W hw
  obtain ⟨g, _, hg, eg⟩ := Hab.substitution_app habiroData (stage A V) (stage B W) _ v
    (stage_eval_labelMap f V W hw) a
  obtain ⟨g', hg', eg'⟩ := Affine.substitution_spec (stage A V) (stage B W) _ v
    (labelMap_eval f V W hw) a
  have e : g' = g := presentation_ext (hg'.trans hg.symm)
  subst g'
  change (U₀).map ((Hab.stageMap habiroData f V W hw).app a) ≫ _ =
    _ ≫ (U₁).map ((Affine.stageMap f V W hw).app a)
  unfold Hab.stageMap
  rw [eg]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Taylor.natural _ _ g x).trans (RingHom.congr_fun eg' _).symm

end Stages

section Colimit

variable (A : Sm)

private def sourceCocone :=
  (W₀).mapCocone (colimit.cocone (Hab.stages habiroData A))

private def targetCocone :=
  (W₁).mapCocone (colimit.cocone (Affine.stages A))

local notation "ev" => evaluation SimplexCategory (ModuleCat Habiro)

private def sourceColimitAt (a : SimplexCategory) :
    IsColimit ((forget (ModuleCat.{0} Habiro)).mapCocone
      (((ev).obj a).mapCocone (sourceCocone A))) := by
  let := generatingSets_filtered A
  exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
    (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a)
      (colimit.isColimit (Hab.stages habiroData A)))

private def targetColimitAt (a : SimplexCategory) :
    IsColimit ((forget (ModuleCat.{0} Habiro)).mapCocone
      (((ev).obj a).mapCocone (targetCocone A))) := by
  let := generatingSets_filtered A
  exact isColimitOfPreserves (forget (CommAlgCat.{0} Sh))
    (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj a)
      (colimit.isColimit (Affine.stages A)))

private def sourceColimit : IsColimit (sourceCocone A) := by
  let := generatingSets_filtered A
  exact evaluationJointlyReflectsColimits _ fun a =>
    isColimitOfReflects (forget (ModuleCat.{0} Habiro)) (sourceColimitAt A a)

private def stagesTaylor :
    Hab.stages habiroData A ⋙ W₀ ⟶ Affine.stages A ⋙ W₁ where
  app V := finiteTaylor (stage A V)
  naturality V W i := finiteTaylor_natural (𝟙 A) V W (fun _ hx => leOfHom i hx)

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The map of cosimplicial
Habiro modules induced by the Taylor maps on finite presentations. -/
def taylorNerve : cosimplicialModule habiroData A ⟶ Affine.common A ⋙ U₁ :=
  (sourceColimit A).map (targetCocone A) (stagesTaylor A)

/-- Taylor expansion on a representative of the filtered colimit. -/
theorem ι_taylorNerve (V : generatingSets A.obj) :
    (W₀).map (colimit.ι (Hab.stages habiroData A) V) ≫ taylorNerve A =
      finiteTaylor (stage A V) ≫ (W₁).map (colimit.ι (Affine.stages A) V) :=
  (sourceColimit A).ι_map (targetCocone A) (stagesTaylor A) V

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Each component on the actual
colimits is an isomorphism modulo h, with h regular on both modules. -/
theorem taylorNerve_reduction (a : SimplexCategory) :
    Reduction H ((taylorNerve A).app a) := by
  let := generatingSets_filtered A
  exact Reduction.filtered (sourceColimitAt A a) (targetColimitAt A a)
    (Functor.whiskerRight (stagesTaylor A) ((ev).obj a))
    (fun V => Taylor.reduction ((stage A V).blocks a.len)) _
    (fun V => NatTrans.congr_app (ι_taylorNerve A V) a)

end Colimit

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The comparison commutes
with the specified colimit maps on every homomorphism of smooth rings. -/
theorem taylorNerve_natural {A B : Sm} (f : A ⟶ B) :
    (W₀).map (Hab.commonMap habiroData f) ≫ taylorNerve B =
      taylorNerve A ≫ (W₁).map (Affine.commonMap f) := by
  apply (sourceColimit A).hom_ext
  intro V
  obtain ⟨W, hw⟩ := exists_targetStage f V
  change (W₀).map (colimit.ι (Hab.stages habiroData A) V) ≫ _ =
    (W₀).map (colimit.ι (Hab.stages habiroData A) V) ≫ _
  erw [← Category.assoc, ← Functor.map_comp, Hab.ι_commonMap habiroData f V W hw,
    Functor.map_comp, Category.assoc, ι_taylorNerve, ← Category.assoc, finiteTaylor_natural,
    Category.assoc, ← Functor.map_comp, ← Affine.ι_commonMap f V W hw, Functor.map_comp,
    ← Category.assoc, ← ι_taylorNerve, Category.assoc]

/-- The uncompleted Habiro nerve of (10.1.2) on smooth ℤ-algebras. -/
@[expose] def habiroNerve : Sm ⥤ CosimplicialObject (ModuleCat.{0} Habiro) :=
  Hab.commonFunctor habiroData ⋙ W₀

/-- The common cosimplicial algebra of §7.1 on its underlying Habiro modules. -/
@[expose] def restrictedNerve : Sm ⥤ CosimplicialObject (ModuleCat.{0} Habiro) :=
  Affine.commonFunctor ⋙ W₁

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Taylor expansion, natural
both in the simplex and in the smooth ℤ-algebra. -/
@[expose] def nerveComparison : habiroNerve ⟶ restrictedNerve where
  app := taylorNerve
  naturality _ _ f := taylorNerve_natural f

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Habiro)
local notation "res" => ModuleCat.restrictScalars taylor
local notation "resC" => Functor.mapHomologicalComplex (res) (ComplexShape.up ℕ)

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Taylor comparison on the
alternating cochains before passage to the derived category. -/
@[expose] def alternatingComparison :
    habiroNerve ⋙ Alt ⟶ restrictedNerve ⋙ Alt :=
  Functor.whiskerRight nerveComparison (Alt)

section Normalization

open HomologicalComplex

local notation "AltSh" => alternatingCofaceMapComplex (ModuleCat Sh)
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (res)
local notation "U" => Comparison.underlying

-- Restriction preserves the finite signed sum of cofaces. The comparison
-- is the identity in every degree, including on morphisms.
private def restrictAlternating :
    (AltSh) ⋙ resC ≅ (W) ⋙ Alt :=
  NatIso.ofComponents (fun X =>
    HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
      intro i j hij
      obtain rfl : i + 1 = j := hij
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      change ((Alt).obj (X ⋙ res)).d i (i+1) = (res).map (((AltSh).obj X).d i (i+1))
      simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
        CochainComplex.of_d, AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
      rfl)) (by
        intro X Y f
        ext n : 1
        exact (Category.comp_id ((res).map (f.app ⦋n⦌))).trans (Category.id_comp _).symm)

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The inclusion of joint kernels
into alternating cochains, natural on cosimplicial algebras after restriction
along the Taylor homomorphism. -/
def normalizedInclusion :
    normalization ⋙ resC ⟶ W₁ ⋙ Alt :=
  Functor.whiskerRight Descent.normalizationInclusion (resC) ≫
    Functor.whiskerLeft ((Functor.whiskeringRight _ _ _).obj U) restrictAlternating.hom

/-- The normalized inclusion uses the underlying coefficient in each degree. -/
theorem normalizedInclusion_apply (X : SimplexCategory ⥤ CommAlgCat.{0} Sh) (n : ℕ)
    (x : normalizedTerm X n) : (normalizedInclusion.app X).f n x = x.val :=
  Descent.normalizationInclusion_apply X n x

/-- The restricted inclusion is a quasi-isomorphism by Dold–Kan and exactness
of restriction of scalars. -/
theorem quasiIso_normalizedInclusion (X : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    QuasiIso (normalizedInclusion.app X) := by
  have := Descent.quasiIso_normalizationInclusion X
  have hq := quasiIso_map_of_preservesHomology (Descent.normalizationInclusion.app X) (res)
  have hi := quasiIso_of_isIso (restrictAlternating.hom.app (X ⋙ U))
  exact quasiIso_comp (hφ := hq) (hφ' := hi) _ _

end Normalization

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "Qℕ" => ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
  (ModuleCat Habiro) ⋙ DerivedCategory.Q

/-- Paper: Complete (I.1.6.1.2), p. 42. The functor with values
`derivedTotal habiroData A` before cyclotomic completion. -/
@[expose] def uncompleted : Sm ⥤ DerivedCategory (ModuleCat.{0} Habiro) :=
  habiroNerve ⋙ Alt ⋙ Qℕ

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The functor with values
`taylorRestrictedCochains A`, including the §7 pullback on normalized cochains. -/
@[expose] def restrictedCochains : Sm ⥤ DerivedCategory (ModuleCat.{0} Habiro) :=
  cochains ⋙ resC ⋙ Qℕ

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The natural equivalence between
alternating and normalized cochains in the derived category of Habiro modules.
The inverse is induced by the inclusion of normalized terms. -/
@[expose] def normalizationIso : restrictedNerve ⋙ Alt ⋙ Qℕ ≅ restrictedCochains := by
  let i : restrictedCochains ⟶ restrictedNerve ⋙ Alt ⋙ Qℕ :=
    Functor.whiskerRight (Functor.whiskerLeft Affine.commonFunctor normalizedInclusion) (Qℕ)
  have hi (A : Sm) : IsIso (i.app A) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
        (quasiIso_normalizedInclusion (Affine.common A)))
  have := NatIso.isIso_of_isIso_app i
  exact (asIso i).symm

/-- The inverse is induced by the actual inclusion, on the entire diagram. -/
theorem normalizationIso_inv :
    normalizationIso.inv =
      Functor.whiskerRight (Functor.whiskerLeft Affine.commonFunctor normalizedInclusion) (Qℕ) :=
  rfl

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The comparison from the
uncompleted Habiro total to the Taylor-restricted normalized cochains. -/
@[expose] def comparison : uncompleted ⟶ restrictedCochains :=
  Functor.whiskerRight alternatingComparison (Qℕ) ≫ normalizationIso.hom

/-- Formula for the comparison in terms of the original affine objects. -/
theorem comparison_app (A : Sm) :
    (comparison.app A : derivedTotal habiroData A ⟶ taylorRestrictedCochains A) =
      DerivedCategory.Q.map (HomologicalComplex.extendMap
        ((Alt).map (taylorNerve A)) ComplexShape.embeddingUpNat) ≫
        normalizationIso.hom.app A := rfl

/-- The target of the comparison is derived complete at h. -/
theorem restrictedCochains_complete (A : Sm) :
    IsDerivedCompleteAt (restrictedCochains.obj A) H :=
  Taylor.restrict_complete (cochains.obj A)
    (cochains_complete A _ (Ideal.mem_span_singleton_self _))

section Cones

open Pretriangulated

/-- The cone of the alternating comparison has invertible h, by the
termwise comparison on representatives. -/
theorem alternatingComparison_cone (A : Sm) :
    IsIso (H • 𝟙 (DerivedCategory.Q.obj (CochainComplex.mappingCone
      (HomologicalComplex.extendMap (alternatingComparison.app A) ComplexShape.embeddingUpNat)))) :=
  Reduction.cone (g := alternatingComparison.app A) (fun n => taylorNerve_reduction A ⦋n⦌)

private theorem invertible_of_iso {X Y : DerivedCategory (ModuleCat.{0} Habiro)}
    (e : X ≅ Y) {r : Habiro} (hi : IsIso (r • 𝟙 X)) : IsIso (r • 𝟙 Y) := by
  have he : e.hom ≫ (r • 𝟙 Y) = (r • 𝟙 X) ≫ e.hom := by
    rw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]
  rw [← isIso_comp_left_iff e.hom, he]
  infer_instance

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Multiplication by h is
invertible on every cone of the comparison with normalized cochains. -/
theorem comparison_cone (A : Sm) {Z : DerivedCategory (ModuleCat.{0} Habiro)}
    {v : restrictedCochains.obj A ⟶ Z} {w : Z ⟶ (uncompleted.obj A)⟦(1 : ℤ)⟧}
    (hd : Triangle.mk (comparison.app A) v w ∈ distTriang D) :
    IsIso (H • 𝟙 Z) := by
  let f := HomologicalComplex.extendMap (alternatingComparison.app A) ComplexShape.embeddingUpNat
  have hf := DerivedCategory.mappingCone_triangle_distinguished f
  let e := isoTriangleOfIso₁₂ _ _ hf hd (Iso.refl _) (normalizationIso.app A)
    ((comparison_app A).symm.trans (Category.id_comp _).symm)
  exact invertible_of_iso (Triangle.π₃.mapIso e) (alternatingComparison_cone A)

end Cones

section Quotients

open Pretriangulated CochainComplex.DerivedTensor

local notation "τ" => canonicalDerivedTensorProductFunctor Habiro
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Habiro) 0

-- A flat resolution computes the derived quotient by a regular scalar via
-- the cokernel of multiplication. If the scalar acts invertibly, this vanishes.
private theorem quotient_zero {Z : DerivedCategory (ModuleCat.{0} Habiro)}
    {r : Habiro} (hr : IsRegular r) (hi : IsIso (r • 𝟙 Z)) :
    IsZero (((τ).obj Z).obj ((ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r})))) := by
  obtain ⟨P, p, _, hp, hq, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution (DerivedCategory.Q.objPreimage Z)
  let e := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Z
  have hP (n : ℤ) : IsSMulRegular (P.X n) r := by
    have := hp n
    exact Module.Flat.isSMulRegular_of_isRegular hr
  obtain ⟨eq⟩ := derivedTensor_regular_quotient (c := r) hr.left P hP
  have he : (ShortComplex.mk _ _ (cokernel.condition (r • 𝟙 P))).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := HomologicalComplex.mono_of_mono_f (r • 𝟙 P) fun i =>
        (ModuleCat.mono_iff_injective _).mpr (hP i) }
  have hμ : IsIso (DerivedCategory.Q.map (r • 𝟙 P)) := by
    rw [Functor.map_smul, DerivedCategory.Q.map_id]
    exact invertible_of_iso e.symm hi
  have hz : IsZero (DerivedCategory.Q.obj (cokernel (r • 𝟙 P))) :=
    Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished he) hμ
  exact hz.of_iso (((τ).mapIso e.symm).app _ ≪≫ eq)

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Derived reduction of the
specific natural comparison is invertible at every Taylor precision. -/
theorem comparison_quotient (A : Sm) (s : ℕ) :
    IsIso (((τ).map (comparison.app A)).app ((ι₀).obj
      (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {algebraMap S Habiro (h ^ s)})))) := by
  obtain ⟨Z, v, w, hd⟩ := distinguished_cocone_triangle (comparison.app A)
  let M := (ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {algebraMap S Habiro (h ^ s)}))
  let T := canonicalDerivedTensorProduct Habiro
  let := T.commShift_left M
  have := T.exact_left M
  apply (Triangle.isZero₃_iff_isIso₁ _ ((T.tensor.flip.obj M).map_distinguished _ hd)).mp
  refine quotient_zero (Z := Z) (r := algebraMap S Habiro (h ^ s)) ?_ ?_
  · rw [map_pow]
    exact IsRegular.pow s (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h)
  · have hu : IsUnit (H • (1 : CategoryTheory.End Z)) :=
      (CategoryTheory.isUnit_iff_isIso _).mpr (comparison_cone A hd)
    rw [map_pow, ← smul_id_pow]
    exact (CategoryTheory.isUnit_iff_isIso _).mp (hu.pow s)

/-- The actual derived quotient tower of §10.1 in the variable complex. -/
@[expose] def taylorTower :
    DerivedCategory (ModuleCat.{0} Habiro) ⥤ ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} Habiro) :=
  (τ) ⋙ (Functor.whiskeringLeft _ _ _).obj (quotientTower (h ^ ·) h_pow_dvd_succ ⋙ ι₀)

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The comparison identifies
the entire towers, naturally in the ring and in the precision. -/
@[expose] def quotientTowerIso : uncompleted ⋙ taylorTower ≅ restrictedCochains ⋙ taylorTower := by
  let u := Functor.whiskerRight comparison taylorTower
  have hi (A : Sm) : IsIso (u.app A) := by
    have hj (s : ℕᵒᵖ) : IsIso ((u.app A).app s) := comparison_quotient A s.unop
    exact NatIso.isIso_of_isIso_app _
  have := NatIso.isIso_of_isIso_app u
  exact asIso u

/-- On each ring the tower map is induced by the comparison itself. -/
theorem quotientTowerIso_hom (A : Sm) :
    (quotientTowerIso.hom.app A :
      derivedQuotientTower (derivedTotal habiroData A) (h ^ ·) h_pow_dvd_succ ⟶
      derivedQuotientTower (taylorRestrictedCochains A) (h ^ ·) h_pow_dvd_succ) =
    Functor.whiskerLeft (quotientTower (h ^ ·) h_pow_dvd_succ ⋙ ι₀)
      ((τ).map (comparison.app A)) := rfl

end Quotients

section Universal

open Pretriangulated

-- A map out of Z extends backwards along multiplication by h on Y. Its
-- sequence of lifts lies in the kernel of 1 − h·shift, hence vanishes.
private theorem orthogonal {Z Y : DerivedCategory (ModuleCat.{0} Habiro)}
    (hi : IsIso (H • 𝟙 Z)) (hY : IsDerivedCompleteAt Y H) (g : Z ⟶ Y) : g = 0 := by
  let u := inv (H • 𝟙 Z)
  have hu : H • u = 𝟙 Z := by
    simpa only [Linear.smul_comp, Category.id_comp] using IsIso.hom_inv_id (H • 𝟙 Z)
  let a : ℕ → (Z ⟶ Y) := fun n => (u ≫ ·)^[n] g
  have ha (n : ℕ) : H • a (n+1) = a n := by
    rw [show a (n+1) = u ≫ a n from Function.iterate_succ_apply' _ n g,
      ← Linear.smul_comp, hu, Category.id_comp]
  have := isDerivedCompleteAt_iff_isIso.mp hY
  have hz : Pi.lift a = 0 := by
    rw [← cancel_mono (oneSubSmulShift Y H), zero_comp]
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Pi.lift_comp_π, Pi.lift_comp_π, ha, sub_self, zero_comp]
  exact (Pi.lift_comp_π a 0).symm.trans (by rw [hz, zero_comp])

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The comparison is universal
for maps to any complex derived complete at h. -/
theorem comparison_universal (A : Sm) (Y : DerivedCategory (ModuleCat.{0} Habiro))
    (hY : IsDerivedCompleteAt Y H) :
    Function.Bijective (fun g : restrictedCochains.obj A ⟶ Y => comparison.app A ≫ g) := by
  obtain ⟨Z, v, w, hd⟩ := distinguished_cocone_triangle (comparison.app A)
  have hi := comparison_cone A hd
  constructor
  · intro f g he
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hd (f - g)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact he)
    exact sub_eq_zero.mp (hk.trans (by rw [orthogonal hi hY k, comp_zero]))
  · intro f
    have hi' : IsIso (H • 𝟙 (Z⟦(-1 : ℤ)⟧)) := by
      rw [← (shiftFunctor D (-1 : ℤ)).map_id, ← Functor.map_smul]
      infer_instance
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hd) f
      (orthogonal hi' hY _)
    exact ⟨g, hg.symm⟩

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The objectwise factorizations
into a diagram of derived complete targets are uniquely natural. -/
theorem comparison_lift {Y : Sm ⥤ DerivedCategory (ModuleCat.{0} Habiro)}
    (hY : ∀ A, IsDerivedCompleteAt (Y.obj A) H) (u : uncompleted ⟶ Y) :
    ∃! g : restrictedCochains ⟶ Y, comparison ≫ g = u := by
  choose g hg using fun A => (comparison_universal A _ (hY A)).surjective (u.app A)
  have h (A : Sm) : comparison.app A ≫ g A = u.app A := hg A
  have hn {A B : Sm} (f : A ⟶ B) : restrictedCochains.map f ≫ g B = g A ≫ Y.map f := by
    apply (comparison_universal A _ (hY B)).injective
    dsimp only
    rw [← Category.assoc, ← comparison.naturality, Category.assoc, h, ← Category.assoc, h,
      u.naturality]
  refine ⟨⟨g, fun _ _ f => hn f⟩, NatTrans.ext (funext h), ?_⟩
  intro k hk
  apply NatTrans.ext
  funext A
  exact (comparison_universal A _ (hY A)).injective
    ((NatTrans.congr_app hk A).trans (h A).symm)

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Any natural unit from the
uncompleted functor which is objectwise universal into h-complete objects
has a unique comparison isomorphism respecting that unit. -/
theorem comparison_iso {T : Sm ⥤ DerivedCategory (ModuleCat.{0} Habiro)}
    (u : uncompleted ⟶ T) (hT : ∀ A, IsDerivedCompleteAt (T.obj A) H)
    (hu : ∀ A (Y : DerivedCategory (ModuleCat.{0} Habiro)), IsDerivedCompleteAt Y H →
      Function.Bijective (fun g : T.obj A ⟶ Y => u.app A ≫ g)) :
    ∃! e : T ≅ restrictedCochains, u ≫ e.hom = comparison := by
  obtain ⟨k, hk, uniq⟩ := comparison_lift hT u
  have hi (A : Sm) : IsIso (k.app A) := by
    have hkA : comparison.app A ≫ k.app A = u.app A := NatTrans.congr_app hk A
    have hc := restrictedCochains_complete A
    obtain ⟨l, hl⟩ := (hu A _ hc).surjective (comparison.app A)
    change u.app A ≫ l = comparison.app A at hl
    refine ⟨l, (comparison_universal A _ hc).injective ?_, (hu A _ (hT A)).injective ?_⟩
    · simp only [← Category.assoc, hkA, hl, Category.comp_id]
    · simp only [← Category.assoc, hl, hkA, Category.comp_id]
  have := NatIso.isIso_of_isIso_app k
  refine ⟨(asIso k).symm, ?_, ?_⟩
  · exact (Iso.comp_inv_eq (asIso k)).mpr hk.symm
  · intro e he
    exact Iso.ext_inv (uniq e.inv ((Iso.comp_inv_eq e).mpr he.symm))

end Universal

end Masullo.ADII.Hab.TaylorNatural
