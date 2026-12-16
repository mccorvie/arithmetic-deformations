module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Residue

import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.FirstRing
import Mathlib.Algebra.Category.ModuleCat.Descent

/-! The cochain comparison for the alternating complex of the special
nerve. No normalization is needed in the remaining Poincaré problem. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}

local notation "K" => Functor.obj (relativeComplex F) E
local notation "Z" => Functor.obj (relativeModules F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

open RelFrame.Precision (gen gen_induction)
local notation "B[" i "]" => ((A) ⧸ (Ideal.span {hA} ^ i)) ⊗[ℤ] ℚ
local notation "f[" i "]" => ratPrecMap R i
local notation "g[" i "]" => RingHom.comp (f[i]) (constIncl R)
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

open AlgebraicTopology
local notation "SN" => Functor.obj (specialModules F) E
local notation "SX[" i "]" => Functor.obj (SN) ⦋i⦌
local notation "DX[" i "]" => HomologicalComplex.X (W) i
local notation "alts" => alternatingCofaceMapComplex (ModuleCat R)
local notation "raw" => Functor.obj (alts) (SN)
local notation "fo[" i "]" => forms F E (f[1]) (rational R 1) (parameter_nilpotent R 1) i

section

variable (E)

private theorem exists_ordinaryDegree (n : ℕ) :
    ∃ v : M[g[1],SX[n]] ⟶ M[g[1],DX[n]],
      ∀ x, v (gen (g[1]) _ x) = ordered F E n x := by
  let a := ModuleCat.extendRestrictScalarsAdj.{0,0,0} (g[1])
  let T := (ModuleCat.restrictScalars (g[1])).obj (M[g[1],DX[n]])
  let l : ↥(SX[n]) →ₗ[R] T :=
    { toFun := fun x => ordered F E n x
      map_add' := fun x y => map_add _ _ _
      map_smul' := ordered_smul F E n }
  let v : SX[n] ⟶ T := ModuleCat.ofHom (X := ↥(SX[n])) (Y := ↥T) l
  let e := a.homEquiv SX[n] (M[g[1],DX[n]])
  exact ⟨e.symm v, fun x => ConcreteCategory.congr_hom (e.apply_symm_apply v) x⟩

/-- Ordered evaluation, rationalized on the source too. -/
def ordinaryDegree (n : ℕ) : M[g[1],SX[n]] ⟶ M[g[1],DX[n]] :=
  (exists_ordinaryDegree F E n).choose

theorem ordinaryDegree_gen (n : ℕ) (x : ↥(SX[n])) :
    ordinaryDegree F E n (gen (g[1]) _ x) = ordered F E n x :=
  (exists_ordinaryDegree F E n).choose_spec x

/-- The comparison out of the alternating coface complex. -/
@[expose] def ordinaryAt : (extC(g[1])).obj (raw) ⟶ (extC(g[1])).obj (W) :=
  CochainComplex.ofHom (ordinaryDegree F E) fun n => by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change ordinaryDegree F E (n+1) (gen (g[1]) _ ((raw).d n (n+1) x)) =
      (ModuleCat.extendScalars (g[1])).map ((W).d n (n+1))
        (ordinaryDegree F E n (gen (g[1]) _ x))
    erw [ordinaryDegree_gen, ordinaryDegree_gen, ordered_d]

end

/-- The special comparison uses the usual face operators and respects
all substitutions between smooth R-algebras. -/
@[expose] def ordinary :
    (specialModules F ⋙ (alts)) ⋙ extC(g[1]) ⟶ relDeRham R ⋙ extC(g[1]) where
  app E := ordinaryAt F E
  naturality E E' u := by
    ext n : 1
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change ordinaryDegree F E' n (gen (g[1]) _ (((specialModules F).map u).app ⦋n⦌ x)) =
      (ModuleCat.extendScalars (g[1])).map (((relDeRham R).map u).f n)
        (ordinaryDegree F E n (gen (g[1]) _ x))
    erw [ordinaryDegree_gen, ordinaryDegree_gen, ordered_natural]

section
variable {P Q T : Type} [CommRing P] [CommRing Q] [CommRing T]

private theorem split_exists (a : P →+* Q) (b : Q →+* T) (f : P →+* T)
    (h : b.comp a = f) (X : CochainComplex (ModuleCat.{0} P) ℕ) :
    ∃ i : (extC(f)).obj X ≅ (extC(b)).obj ((extC(a)).obj X),
      ∀ n (x : X.X n), i.hom.f n (gen f _ x) = gen b _ (gen a _ x) := by
  subst f
  exact ⟨(NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp a b) (.up ℕ)).app X,
    fun n x => ModuleCat.extendScalarsComp_hom_app_one_tmul a b (X.X n) x⟩

private theorem map_inclusion (a : P →+* Q) (ha : a.Flat)
    (X : CosimplicialObject (ModuleCat.{0} P)) :
    QuasiIso ((extC(a)).map ((inclusion P).app X)) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat ha
  have : (ModuleCat.extendScalars.{0,0,0} a).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).isLeftAdjoint
  have := inclusion_quasiIso X
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ (ModuleCat.extendScalars a)

end

variable (E)

/-- The first Taylor evaluation is the ordinary comparison preceded by
the base change of the normalization inclusion. -/
theorem factor_first :
    ∃ u : (extC(f[1])).obj (K) ⟶ (extC(g[1])).obj (raw),
      QuasiIso u ∧ u ≫ (ordinary F).app E = (finiteComparison F 1).app E := by
  obtain ⟨i, hi⟩ := split_exists (constAug R) (g[1]) (f[1]) (first_factors R) (K)
  let j := (extC(g[1])).map ((relativeReduction F).hom.app E)
  let k := (extC(g[1])).map ((inclusion R).app (SN))
  have hk : QuasiIso k := map_inclusion (g[1]) (first_flat R) (SN)
  have hj : IsIso j := inferInstanceAs (IsIso ((extC(g[1])).map ((relativeReduction F).hom.app E)))
  refine ⟨i.hom ≫ j ≫ k, by infer_instance, ?_⟩
  ext n : 1
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let y := (((relativeReduction F).hom.app E).f n (gen (constAug R) _ x))
  have hy : y.val = specializeAt F E ⦋n⦌ (entry F E n x) :=
    (relativeReduction_unit F E n x).trans
      (congrArg (specializeAt F E ⦋n⦌) (relativeNormalizationIso_inv_val F E n x).symm)
  change ordinaryDegree F E n (k.f n (j.f n (i.hom.f n (gen (f[1]) _ x)))) =
    ((finiteComparison F 1).app E).f n (gen (f[1]) _ x)
  rw [hi]
  change ordinaryDegree F E n (gen (g[1]) _ (((inclusion R).app (SN)).f n y)) = _
  erw [inclusion_val]
  erw [ordinaryDegree_gen, hy, ordered_specialize]
  exact (comparison_gen F E (f[1]) (rational R 1) (parameter_nilpotent R 1) n x).symm

theorem ordinary_iff :
    QuasiIso ((finiteComparison F 1).app E) ↔ QuasiIso ((ordinary F).app E) := by
  obtain ⟨u, hu, h⟩ := factor_first F E
  rw [← h, quasiIso_iff_comp_left]

theorem ordinary_surjective (i : ℕ) : Function.Surjective (((ordinary F).app E).f i) := by
  obtain ⟨u, _, hu⟩ := factor_first F E
  intro y
  obtain ⟨x, hx⟩ := finite_surjective F E 1 i y
  exact ⟨u.f i x, (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hu i) x).trans hx⟩

end Masullo.ADII.Scholze.RelativeTotal.Precision
