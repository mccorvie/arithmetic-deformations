module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Fold
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Complete I.3.5.5.1. Pass the finite-stage contraction to the
filtered nerve. Only the equality defining a cocycle has to be
witnessed at a common finite stage. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable (E : (smoothAlgebras R).FullSubcategory)
variable (G : CompatibleFrame F E)

open _root_.Masullo.ADII.Affine.ClassicalCech
open MvPolynomial (C X rename_C rename_X eval₂Hom eval₂Hom_X' eval₂Hom_C)
local notation "D(" V "," a ")" => Crystalline.DividedPowerEnvelope.object (ordinary F V a)
local notation "P(" V "," a ")" => pdCompletion D(V,a)
local notation "B(" V "," a ")" =>
  MvPolynomial (Fin ((SimplexCategory.len a) + 1) × {v // v ∈ Subtype.val V}) (MvPolynomial (Fin d) ℤ)

open SimplexCategory Limits AlgebraicTopology
local notation "N(" a ")" => (Functor.obj (Functor.obj (specialNerve F) E) a : CommAlgCat R)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Include a completed
ordinary stage in the actual special fibre of the nerve. -/
def includeStage (V : generators F E) (a : SimplexCategory) : P(V,a) →+* N(a) :=
  (nervePD F E a).symm.toRingHom.comp (pdInclusion F V a).hom

section

variable (V : generators F E) {a b : SimplexCategory}

/-- The stage inclusion on specialized coefficients. -/
theorem includeStage_specialize (a : SimplexCategory) (x : (toric F V a).habiroEnvelope) :
    includeStage F E V a (stageSpecialize F V a x) =
      Ideal.Quotient.mk (fibreIdeal ((nerve F E).obj a)) ((RelativeNerve.inclusion F V).app a x) :=
  (nervePD F E a).symm_apply_eq.mpr ((nerveSpecialize_inclusion F V a x).symm.trans
    (nervePD_mk F E a _).symm)

private theorem includeStage_map (θ : a ⟶ b) (x : P(V,a)) :
    includeStage F E V b ((pdStage F V).map θ x) = ((specialNerve F).obj E).map θ (includeStage F E V a x) := by
  obtain ⟨p, rfl⟩ := stageSpecialize_surjective F V a x
  have he : (pdStage F V).map θ (stageSpecialize F V a p) =
      stageSpecialize F V b ((stage F V).map θ p) :=
    stageSpecialize_natural F (𝟙 E) V V (fun _ h => h) θ p
  refine (congrArg (includeStage F E V b) he).trans ((includeStage_specialize F E V b _).trans ?_)
  erw [includeStage_specialize, specialNerve_simplex]
  exact congrArg (Ideal.Quotient.mk _) (simplex_inclusion_apply F V θ p).symm

private theorem exists_includeStage (a : SimplexCategory) (x : N(a)) :
    ∃ (W : generators F E) (z : P(W,a)), includeStage F E W a z = x := by
  let := generators_filtered F E
  let hc := isColimitOfPreserves (forget CommRingCat) (colimit.isColimit (pdStages F E a))
  obtain ⟨W, y, hy⟩ := Types.jointly_surjective _ hc (nervePD F E a x)
  exact ⟨W, y, (nervePD F E a).symm_apply_eq.mpr hy⟩

private theorem includeStage_eq (W : generators F E) (a : SimplexCategory) (x : P(V,a)) (y : P(W,a))
    (he : includeStage F E V a x = includeStage F E W a y) :
    ∃ (Z : generators F E) (u : V ⟶ Z) (v : W ⟶ Z),
      (pdStages F E a).map u x = (pdStages F E a).map v y := by
  let := generators_filtered F E
  let hc := isColimitOfPreserves (forget CommRingCat) (colimit.isColimit (pdStages F E a))
  exact (Types.FilteredColimit.isColimit_eq_iff _ hc).mp ((nervePD F E a).symm.injective he)

private theorem transition (W : generators F E) (u : V ⟶ W) (a : SimplexCategory) (x : P(V,a)) :
    includeStage F E W a ((pdStages F E a).map u x) = includeStage F E V a x :=
  congrArg (nervePD F E a).symm (ConcreteCategory.congr_hom (colimit.w (pdStages F E a) u) x)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Any finite presentation
gives the same specialized étale section in the filtered nerve. -/
theorem includeStage_section (W : generators F E) (a : SimplexCategory) (x : E.obj) :
    includeStage F E V a (sectionPD F E G V a x) = includeStage F E W a (sectionPD F E G W a x) := by
  let := generators_filtered F E
  have he (U Z : generators F E) (u : U ⟶ Z) :
      includeStage F E U a (sectionPD F E G U a x) = includeStage F E Z a (sectionPD F E G Z a x) :=
    (transition F E U Z u a _).symm.trans
      (congrArg (includeStage F E Z a) (sectionPD_map F E G U Z u (𝟙 a) x))
  exact (he V _ (IsFiltered.leftToMax V W)).trans (he W _ (IsFiltered.rightToMax V W)).symm

private theorem section_inj (x y : E.obj) (he :
    includeStage F E V ⦋0⦌ (sectionPD F E G V ⦋0⦌ x) =
    includeStage F E V ⦋0⦌ (sectionPD F E G V ⦋0⦌ y)) : x = y := by
  obtain ⟨W,u,v,h⟩ := includeStage_eq F E V V _ _ _ he
  exact sectionPD_injective F E G W ⦋0⦌
    ((sectionPD_map F E G V W u (𝟙 _) x).symm.trans
      (h.trans (sectionPD_map F E G V W v (𝟙 _) y)))

end

private def deltaSum (n : ℕ) (x : N(⦋n⦌)) : N(⦋n+1⦌) :=
  ∑ i : Fin (n+2), (-1 : ℤ)^i.val • ((specialNerve F).obj E).map (δ i) x

private theorem includeStage_alt (V : generators F E) (n : ℕ) (x : P(V,⦋n⦌)) :
    includeStage F E V ⦋n+1⦌ (alt F E V n x) = deltaSum F E n (includeStage F E V ⦋n⦌ x) := by
  rw [alt_apply]
  let u : ((pdStage F V).obj ⦋n+1⦌) →+* N(⦋n+1⦌) := includeStage F E V ⦋n+1⦌
  change u (∑ i : Fin (n+2), (-1 : ℤ)^i.val • (pdStage F V).map (δ i) x) = _
  simp only [map_sum, map_zsmul, deltaSum]
  exact Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ)^i.val • ·) (includeStage_map F E V (δ i) x)

private theorem transition_alt (V W : generators F E) (u : V ⟶ W) (n : ℕ) (x : P(V,⦋n⦌)) :
    (pdStages F E ⦋n+1⦌).map u (alt F E V n x) =
      alt F E W n ((pdStages F E ⦋n⦌).map u x) := by
  let m := pdStageMap F (𝟙 E) V W (fun _ h => leOfHom u h)
  erw [alt_apply, alt_apply]
  change (m.app ⦋n+1⦌).hom _ = _
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ)^i.val • ·)
    (ConcreteCategory.congr_hom (m.naturality (δ i)) x)

private theorem lift_cycle (n : ℕ) (x : N(⦋n⦌)) (hx : deltaSum F E n x = 0) :
    ∃ (V : generators F E) (y : P(V,⦋n⦌)), includeStage F E V ⦋n⦌ y = x ∧ alt F E V n y = 0 := by
  obtain ⟨V,z,rfl⟩ := exists_includeStage F E ⦋n⦌ x
  obtain ⟨W,u,v,h⟩ := includeStage_eq F E V V ⦋n+1⦌ (alt F E V n z) 0
    ((includeStage_alt F E V n z).trans (hx.trans (map_zero _).symm))
  exact ⟨W, (pdStages F E ⦋n⦌).map u z, transition F E V W u _ z,
    (transition_alt F E V W u n z).symm.trans (h.trans (map_zero ((pdStages F E _).map v).hom))⟩

private theorem cycle_zero (V : generators F E) (x : N(⦋0⦌)) (hx : deltaSum F E 0 x = 0) :
    ∃ t, includeStage F E V ⦋0⦌ (sectionPD F E G V ⦋0⦌ t) = x := by
  obtain ⟨W,z,rfl,hz⟩ := lift_cycle F E 0 x hx
  rw [alt_apply, Fin.sum_univ_two] at hz
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_zsmul] at hz
  obtain ⟨t, ht⟩ := (stage_equalizer F E G W z).mp (add_neg_eq_zero.mp hz)
  exact ⟨t, (includeStage_section F E G V W ⦋0⦌ t).trans (congrArg (includeStage F E W ⦋0⦌) ht)⟩

include G in
private theorem cycle_succ (n : ℕ) (x : N(⦋n+1⦌)) (hx : deltaSum F E (n+1) x = 0) :
    ∃ y, deltaSum F E n y = x := by
  obtain ⟨V,z,rfl,hz⟩ := lift_cycle F E (n+1) x hx
  have h := fold_identity F E G V n z
  rw [hz, show fold F E G V (n+1) 0 = 0 from map_zero (fold F E G V (n+1)).toRingHom,
    zero_add] at h
  exact ⟨_, (includeStage_alt F E V n _).symm.trans (congrArg (includeStage F E V ⦋n+1⦌) h)⟩

section
open HomologicalComplex
local notation "M" => Functor.obj (specialModules F) E
local notation "K" => Functor.obj (alternatingCofaceMapComplex (ModuleCat R)) M

private theorem objD_apply (Y : CosimplicialObject (ModuleCat.{0} R)) (n : ℕ)
    (x : Y.obj ⦋n⦌) : AlternatingCofaceMapComplex.objD Y n x =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • Y.δ i x := by
  change (AlternatingCofaceMapComplex.objD Y n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private theorem coface_apply (n : ℕ) (x : N(⦋n⦌)) :
    (K).d n (n+1) x = deltaSum F E n x := by
  have hd : (K).d n (n+1) = AlternatingCofaceMapComplex.objD M n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD M) n
  rw [hd]
  exact objD_apply M n x

private theorem alt_quasiIso (V : generators F E)
    (f : (CochainComplex.single₀ _).obj (ModuleCat.of R E.obj) ⟶ K)
    (hf : ∀ x : E.obj, f.f 0 x = includeStage F E V ⦋0⦌ (sectionPD F E G V ⦋0⦌ x)) :
    QuasiIso f := by
  constructor
  rintro (_ | n)
  · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine ⟨(ShortComplex.moduleCat_exact_iff _).2 ?_, (ModuleCat.mono_iff_injective _).2 ?_⟩
      · intro x hx
        obtain ⟨y,hy⟩ := cycle_zero F E G V x ((coface_apply F E 0 x).symm.trans hx)
        exact ⟨y, (hf y).trans hy⟩
      · intro x y hxy
        exact section_inj F E G V x y ((hf x).symm.trans (hxy.trans (hf y)))
    · rfl
    · rfl
    · exact (K).shape _ _ (by decide)
  · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)]
    refine ((K).exactAt_iff' n (n+1) (n+2) (by simp) (by simp)).2
      ((ShortComplex.moduleCat_exact_iff _).2 ?_)
    intro x hx
    obtain ⟨y,hy⟩ := cycle_succ F E G n x ((coface_apply F E (n+1) x).symm.trans hx)
    exact ⟨y, (coface_apply F E n y).trans hy⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. An augmentation whose
degree-zero coefficient is the specialized étale section is a
quasi-isomorphism onto the normalized special fibre. -/
theorem special_quasiIso (V : generators F E)
    (f : (CochainComplex.single₀ _).obj (ModuleCat.of R E.obj) ⟶ normalized M)
    (hf : ∀ x : E.obj, (show term M 0 from f.f 0 x).val =
      includeStage F E V ⦋0⦌ (sectionPD F E G V ⦋0⦌ x)) : QuasiIso f := by
  let j := (RelativeTotal.inclusion R).app M
  have hj : QuasiIso j := inclusion_quasiIso M
  have : QuasiIso (f ≫ j) := alt_quasiIso F E G V (f ≫ j) fun x =>
    (inclusion_val M _ _).trans (hf x)
  exact quasiIso_of_comp_right f j (hφ := hj) (hφφ' := this)

end
end Masullo.ADII.Scholze.RelativeTotal.Framed
