module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Cofaces

/-! ADII (9.3.1) and Complete (I.3.5.5.2). The comparison map on the actual
strict model via its normalized coefficients. -/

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
local notation "p(" V "," a ")" => P[d + (SimplexCategory.len a+1)*Finset.card (Subtype.val V)]


open RelFrame.Precision (gen gen_smul gen_induction map_gen)
open KaehlerDifferential
variable {B : Type} [CommRing B] (f : AdicCompletion
  (Ideal.span {algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] R) h}) (Polynomial ℤ ⊗[ℤ] R) →+* B) (q : ℚ →+* B)
local notation "c" => f.comp (constIncl R)
local notation "X[" n "]" => HomologicalComplex.X (Functor.obj (relDeRham R) E) n
local notation "Y[" n "]" => Functor.obj (ModuleCat.extendScalars c) X[n]


local notation "K" => Functor.obj (relativeComplex F) E
local notation "Z" => Functor.obj (relativeModules F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)


section
variable (E)

/-- The underlying Taylor coefficient of a normalized cochain. -/
@[expose] def entry (n : ℕ) : (K).X n →+ ↥(((expandedNerve F).obj E).obj ⦋n⦌) :=
  (term (Z) n).subtype.toAddMonoidHom.comp
    (((relativeNormalizationIso F).inv.app E).f n).hom.toAddMonoidHom

theorem entry_smul (n : ℕ) (r : A) (x : (K).X n) :
    entry F E n (r • x) = scalars F E ⦋n⦌ r * entry F E n x :=
  congrArg Subtype.val ((((relativeNormalizationIso F).inv.app E).f n).hom.map_smul r x)

theorem entry_d (n : ℕ) (x : (K).X n) :
    entry F E (n+1) ((K).d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        ((expandedNerve F).obj E).map (SimplexCategory.δ i) (entry F E n x) := by
  let u : K ⟶ normalized (Z) := (relativeNormalizationIso F).inv.app E
  have hu := u.comm n (n+1)
  rw [normalized_d] at hu
  exact (congrArg Subtype.val (ConcreteCategory.congr_hom hu.symm x)).trans
    (step_val (Z) n (u.f n x))

theorem forms_d (hf : IsNilpotent (f hA)) (n : ℕ) (x : (K).X n) :
    forms F E f q hf (n+1) (entry F E (n+1) ((K).d n (n+1) x)) =
      (ModuleCat.extendScalars c).map ((W).d n (n+1))
        (forms F E f q hf n (entry F E n x)) := by
  rw [entry_d, map_sum, Fin.sum_univ_succ]
  simp only [map_zsmul, forms_later, smul_zero, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_smul, forms_first]
end

theorem entry_natural (u : E ⟶ E') (n : ℕ) (x : (K).X n) :
    entry F E' n (((relativeComplex F).map u).f n x) =
      ((expandedNerve F).map u).app ⦋n⦌ (entry F E n x) := by
  have he := HomologicalComplex.congr_hom ((relativeNormalizationIso F).inv.naturality u) n
  exact (congrArg Subtype.val (ConcreteCategory.congr_hom he x)).trans
    (normalization_map_val ((relativeModules F).map u) n
      (((relativeNormalizationIso F).inv.app E).f n x))

section
variable {P Q : Type} [CommRing P] [CommRing Q]

private theorem lift_generator (s : P →+* Q) (M : ModuleCat.{0} P) (N : ModuleCat.{0} Q)
    (b : M →+ N) (hb : ∀ r x, b (r • x) = s r • b x) :
    ∃ u : (ModuleCat.extendScalars s).obj M ⟶ N, ∀ x, u (gen s M x) = b x := by
  let v : M ⟶ (ModuleCat.restrictScalars s).obj N :=
    ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars s).obj N)
      ({ toFun := fun x => b x
         map_add' := fun x y => map_add b x y
         map_smul' := hb } : M →ₗ[P] (ModuleCat.restrictScalars s).obj N)
  let e := (ModuleCat.extendRestrictScalarsAdj s).homEquiv M N
  exact ⟨e.symm v, fun x => ConcreteCategory.congr_hom (e.apply_symm_apply v) x⟩

end

section
variable (E)

private theorem exists_degree (hf : IsNilpotent (f hA)) (n : ℕ) :
    ∃ u : (ModuleCat.extendScalars f).obj ((K).X n) ⟶ Y[n],
      ∀ x, u (gen f _ x) = forms F E f q hf n (entry F E n x) := by
  refine lift_generator f _ _ ((forms F E f q hf n).comp (entry F E n)) ?_
  intro r x
  simp only [AddMonoidHom.comp_apply, entry_smul, forms_smul]

/-- Evaluation of a normalized term, extended over the chosen rational coefficients. -/
def degree (hf : IsNilpotent (f hA)) (n : ℕ) :
    (ModuleCat.extendScalars f).obj ((K).X n) ⟶ Y[n] :=
  (exists_degree F E f q hf n).choose

theorem degree_gen (hf : IsNilpotent (f hA)) (n : ℕ) (x : (K).X n) :
    degree F E f q hf n (gen f _ x) = forms F E f q hf n (entry F E n x) :=
  (exists_degree F E f q hf n).choose_spec x

/-- The cochain map over any rational coefficient ring with nilpotent parameter. -/
@[expose] def compareAt (hf : IsNilpotent (f hA)) :
    (extC(f)).obj (K) ⟶ (extC(c)).obj (W) :=
  CochainComplex.ofHom (fun n => degree F E f q hf n) fun n => by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change degree F E f q hf (n+1) (gen f _ ((K).d n (n+1) x)) =
      (ModuleCat.extendScalars c).map ((W).d n (n+1)) (degree F E f q hf n (gen f _ x))
    rw [degree_gen, degree_gen, forms_d]

end

/-- Paper: ADII (9.3.1), p. 27, Complete (I.3.5.5.2), p. 107. Natural comparison
from the rational Taylor nerve to forms, for arbitrary nilpotent precision. -/
@[expose] def comparison (hf : IsNilpotent (f hA)) :
    relativeComplex F ⋙ extC(f) ⟶ relDeRham R ⋙ extC(c) where
  app E := compareAt F E f q hf
  naturality E E' u := by
    ext n : 1
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change degree F E' f q hf n (gen f _ (((relativeComplex F).map u).f n x)) =
      (ModuleCat.extendScalars c).map (((relDeRham R).map u).f n)
        (degree F E f q hf n (gen f _ x))
    rw [degree_gen, degree_gen, entry_natural, forms_natural]

variable (E)

theorem comparison_gen (hf : IsNilpotent (f hA)) (n : ℕ) (x : (K).X n) :
    ((comparison F f q hf).app E).f n (gen f _ x) =
      forms F E f q hf n (entry F E n x) :=
  degree_gen F E f q hf n x

end Masullo.ADII.Scholze.RelativeTotal.Precision
