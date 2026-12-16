module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Criterion
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.PD

/-! Complete I.3.5.5.1, p. 108. The ordered map on the completed
PD diagonals of the actual presentations. -/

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

open CategoryTheory.Limits
local notation "U(" V "," a ")" => Functor.obj (stage F V) a
local notation "J(" D ")" => Ideal.span {algebraMap Habiro (CommAlgCat.carrier D) H}
local notation "Nv" => RelativeNerve.nerve F E
local notation "inV(" V "," a ")" => NatTrans.app (RelativeNerve.inclusion F V) a
local notation "tr(" u "," a ")" => NatTrans.app (Functor.map (stages F E) u) a
local notation "pr(" n ")" => ComplexShape.prev (ComplexShape.up ℕ) n
local notation "nx(" n ")" => ComplexShape.next (ComplexShape.up ℕ) n

open Affine.ClassicalCech
variable (V : generators F E) (n : ℕ)
local notation "U₀" => toric F V ⦋n⦌

/-- The ordered map in classical PD coordinates. -/
@[expose] def pdForm :
    pdCompletion (U₀).specialEnvelope.object →+ ↥(M[g[1],DX[n]]) :=
  (stageForm F V n).comp (residueIso (U₀)).symm.toAddEquiv.toAddMonoidHom

theorem pdForm_project (x : (U₀).habiroEnvelope) :
    pdForm F V n (projectPD (U₀) x) = fo[n] (insertStage F V ⦋n⦌ x) := by
  exact (congrArg (stageForm F V n) ((residueIso (U₀)).symm_apply_apply
    (Ideal.Quotient.mk _ x))).trans (stageForm_mk F V n x)

theorem pdForm_bounded :
    StageBound (U₀) (fun z => pdForm F V n (projectPD (U₀) z)) := by
  simp only [pdForm_project]
  exact (forms_bounded F E (f[1]) (rational R 1) (parameter_nilpotent R 1) n).2 V

/-- Evaluation of the image of an arbitrary polynomial in the PD envelope. -/
theorem pdForm_poly (p : P[d+(n+1)*V.val.card]) :
    pdForm F V n (toPDCompletion (U₀).specialEnvelope.object
      (algebraMap P[d+(n+1)*V.val.card] (U₀).C p)) =
    fo[n] (insertStage F V ⦋n⦌ (coefficient F V ⦋n⦌ p)) := by
  exact (congrArg (pdForm F V n) (projectPD_poly (U₀) p).symm).trans
    (pdForm_project F V n _)

/-- Exact divided power rule after extracting the differential form.
The multiplier can be any element of the completed PD envelope. -/
theorem pdForm_dpow (x y : pdCompletion (U₀).specialEnvelope.object)
    (hx : x ∈ (pdCompletion (U₀).specialEnvelope.object).ideal) (k : ℕ) :
    pdForm F V n ((pdCompletion (U₀).specialEnvelope.object).dividedPowers.dpow k x * y) =
      rational R 1 ((k.factorial : ℚ)⁻¹) • pdForm F V n (x ^ k * y) :=
  evaluate_dpow (rational R 1) (pdForm F V n) x y hx k

/-- On an ordered product of one variable from each slot this is the
wedge of the last n differentials with the zeroth variable as coefficient. -/
theorem pdForm_word (x : Fin (n+1) → V.val) :
    pdForm F V n (toPDCompletion (U₀).specialEnvelope.object
      (algebraMap P[d+(n+1)*V.val.card] (U₀).C (∏ i, Y F V ⦋n⦌ i (x i)))) =
      gen (g[1]) DX[n] (wedge E (fun i => (x i).val)) := by
  rw [pdForm_poly]
  have he : insertStage F V ⦋n⦌ (coefficient F V ⦋n⦌ (∏ i, Y F V ⦋n⦌ i (x i))) =
      word F E 1 (fun i => [(x i).val]) := by
    simp only [map_prod, label_stage, word, slot, List.map_singleton, List.prod_singleton,
      map_one, one_mul]
  rw [he, forms_word, map_one, one_smul]
  simp only [List.prod_singleton]

section

/-- A polynomial from the common block times a monomial at each vertex.
The lists allow repeated variables as well as empty slots. -/
@[expose] def presentationWord (p : P[d]) (x : Fin (n+1) → List V.val) :
    P[d+(n+1)*V.val.card] :=
  basePolynomial F V ⦋n⦌ p * ∏ i, ((x i).map (Y F V ⦋n⦌ i)).prod

private theorem word_insert (p : P[d]) (x : Fin (n+1) → List V.val) :
    insertStage F V ⦋n⦌ (coefficient F V ⦋n⦌ (presentationWord F V n p x)) =
      word F E (algebraMap (RQ) (A) (F.liftMap p)) (fun i => (x i).map Subtype.val) := by
  have he : insertStage F V ⦋n⦌ (coefficient F V ⦋n⦌ (basePolynomial F V ⦋n⦌ p)) =
      scalars F E ⦋n⦌ (algebraMap (RQ) (A) (F.liftMap p)) := by
    rw [scalars_polynomial, nerveBase_of F V]
    rfl
  simp only [presentationWord, map_mul, map_prod, he, word, slot, map_list_prod,
    List.map_map, Function.comp_def, label_stage]

/-- Formula in terms of the actual finite labels. The base polynomial
acts through the single scalar block, and slot products are differentiated. -/
theorem pdForm_monomial (p : P[d]) (x : Fin (n+1) → List V.val) :
    pdForm F V n (toPDCompletion (U₀).specialEnvelope.object
      (algebraMap P[d+(n+1)*V.val.card] (U₀).C (presentationWord F V n p x))) =
      (f[1]) (algebraMap (RQ) (A) (F.liftMap p)) •
        gen (g[1]) DX[n] (wedge E (fun i => ((x i).map Subtype.val).prod)) := by
  rw [pdForm_poly, word_insert, forms_word]

private theorem word_factor (i : Fin (n+1)) (y : V.val) (p : P[d])
    (x : Fin (n+1) → List V.val) :
    Y F V ⦋n⦌ i y * presentationWord F V n p x =
      presentationWord F V n p (Function.update x i (y :: x i)) := by
  rw [presentationWord, presentationWord, mul_left_comm,
    Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
  simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _),
    List.map_cons, List.prod_cons, mul_assoc]

private theorem presentationWord_ext {M : Type} [AddCommGroup M]
    (u v : P[d+(n+1)*V.val.card] →+ M)
    (he : ∀ p x, u (presentationWord F V n p x) = v (presentationWord F V n p x))
    (z : P[d+(n+1)*V.val.card]) : u z = v z := by
  have aux (p : P[d]) (x : Fin (n+1) → List V.val) :
      u (z * presentationWord F V n p x) = v (z * presentationWord F V n p x) := by
    induction z using MvPolynomial.induction_on generalizing p x with
    | C s =>
      have hc : MvPolynomial.C s * presentationWord F V n p x =
          presentationWord F V n (MvPolynomial.C s * p) x := by
        rw [presentationWord, presentationWord, map_mul, basePolynomial, MvPolynomial.rename_C,
          mul_assoc]
      rw [hc, he]
    | add z₁ z₂ hp hq => rw [add_mul z₁ z₂, map_add, map_add, hp, hq]
    | mul_X q i hp =>
      rw [mul_assoc]
      obtain ⟨i, rfl⟩ := (indices F V ⦋n⦌).surjective i
      rcases i with i | ⟨j,y⟩
      · have hc : MvPolynomial.X (indices F V ⦋n⦌ (.inl i)) * presentationWord F V n p x =
            presentationWord F V n (MvPolynomial.X i * p) x := by
          rw [presentationWord, presentationWord, map_mul, basePolynomial, MvPolynomial.rename_X,
            mul_assoc]
        rw [hc]
        exact hp _ _
      · rw [show MvPolynomial.X (indices F V ⦋n⦌ (.inr (j, y))) = Y F V ⦋n⦌ j y from rfl,
          word_factor]
        exact hp _ _
  have hone : presentationWord F V n 1 (fun _ => []) = 1 := by
    simp only [presentationWord, map_one, List.map_nil, List.prod_nil, Finset.prod_const_one, one_mul]
  simpa only [hone, mul_one] using aux 1 (fun _ => [])

/-- Monomials characterize all bounded additive maps on the factorial
PD completion, also on elements that are not polynomial. -/
theorem pdForm_ext {M : Type} [AddCommGroup M] [Module ℚ M]
    (u v : pdCompletion (U₀).specialEnvelope.object →+ M)
    (hu : StageBound (U₀) (fun z => u (projectPD (U₀) z)))
    (hv : StageBound (U₀) (fun z => v (projectPD (U₀) z)))
    (he : ∀ p x, u (toPDCompletion (U₀).specialEnvelope.object
        (algebraMap P[d+(n+1)*V.val.card] (U₀).C (presentationWord F V n p x))) =
      v (toPDCompletion (U₀).specialEnvelope.object
        (algebraMap P[d+(n+1)*V.val.card] (U₀).C (presentationWord F V n p x)))) :
    u = v := by
  let c : P[d+(n+1)*V.val.card] →+ pdCompletion (U₀).specialEnvelope.object :=
    (projectPD (U₀)).toAddMonoidHom.comp ((coefficient F V ⦋n⦌).toAddMonoidHom)
  have hc (z) : c z = toPDCompletion (U₀).specialEnvelope.object
      (algebraMap P[d+(n+1)*V.val.card] (U₀).C z) := projectPD_poly (U₀) z
  have e : ∀ p x, (u.comp c) (presentationWord F V n p x) =
      (v.comp c) (presentationWord F V n p x) := by
    intro p x
    exact (congrArg u (hc _)).trans ((he p x).trans (congrArg v (hc _).symm))
  apply AddMonoidHom.ext
  refine pd_ext (U₀) u v hu hv ?_
  intro z
  exact (congrArg u (hc z).symm).trans ((presentationWord_ext F V n _ _ e z).trans
    (congrArg v (hc z)))

end

section
variable (f : E ⟶ E') (W' : generators F E')

/-- The ordered evaluation on stages is compatible with every
substitution into a generating set containing the image labels. -/
theorem stageForm_substitution (h : ∀ x ∈ V.val, f.hom.hom x ∈ W'.val)
    (z : (stageComplex F V).X n) :
    stageForm F W' n (habiroFibre.map ((stageMap F f V W' h).app ⦋n⦌) z) =
      (ModuleCat.extendScalars (g[1])).map (((relDeRham R).map f).f n) (stageForm F V n z) := by
  have he : inV(V,⦋n⦌) ≫ (nerveMap F f).app ⦋n⦌ =
      (stageMap F f V W' h).app ⦋n⦌ ≫ inV(W',⦋n⦌) :=
    NatTrans.congr_app (inclusion_nerveMap F f V W' h) ⦋n⦌
  have hv : represent F W' ⦋n⦌ (habiroFibre.map ((stageMap F f V W' h).app ⦋n⦌) z) =
      ((specialModules F).map f).app ⦋n⦌ (represent F V ⦋n⦌ z) :=
    ConcreteCategory.congr_hom ((habiroFibre.map_comp _ _).symm.trans
      ((congrArg habiroFibre.map he.symm).trans (habiroFibre.map_comp _ _))) z
  exact (congrArg (ordered F E' n) hv).trans (ordered_natural F f n _)

/-- In classical PD coordinates the same substitution is given by the
map of the actual quotient rings transported along the fibre isomorphisms. -/
theorem pdForm_substitution (h : ∀ x ∈ V.val, f.hom.hom x ∈ W'.val)
    (z : pdCompletion (U₀).specialEnvelope.object) :
    pdForm F W' n (residueIso (toric F W' ⦋n⦌)
      (habiroFibre.map ((stageMap F f V W' h).app ⦋n⦌) ((residueIso (U₀)).symm z))) =
      (ModuleCat.extendScalars (g[1])).map (((relDeRham R).map f).f n) (pdForm F V n z) := by
  exact (congrArg (stageForm F W' n) ((residueIso (toric F W' ⦋n⦌)).symm_apply_apply _)).trans
    (stageForm_substitution F V n f W' h ((residueIso (U₀)).symm z))

end

end Masullo.ADII.Scholze.RelativeTotal.Precision
