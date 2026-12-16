module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Forms

/-! Naturality and the Alexander–Spanier formula on the full completed
terms. ADII 9.3.1, p. 27. Complete (I.3.5.5.2), p. 108. -/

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



section
variable (E)

/-- Project a Taylor coefficient to the ordered wedge. -/
def forms (hf : IsNilpotent (f hA)) (n : ℕ) : ((expandedNerve F).obj E).obj ⦋n⦌ →+ ↥(Y[n]) :=
  (exists_forms F E f q hf n).choose

theorem forms_bounded (hf : IsNilpotent (f hA)) (n : ℕ) : Bounded F E ⦋n⦌ (forms F E f q hf n) :=
  (exists_forms F E f q hf n).choose_spec.1

theorem forms_smul (hf : IsNilpotent (f hA)) (n : ℕ) (r : A) (x : ((expandedNerve F).obj E).obj ⦋n⦌) :
    forms F E f q hf n (scalars F E ⦋n⦌ r * x) = f r • forms F E f q hf n x :=
  (exists_forms F E f q hf n).choose_spec.2.1 r x

theorem forms_word (hf : IsNilpotent (f hA)) {n : ℕ} (r : A) (x : Fin (n+1) → List E.obj) :
    forms F E f q hf n (word F E r x) = f r • gen c X[n] (wedge E (fun i => (x i).prod)) :=
  (exists_forms F E f q hf n).choose_spec.2.2 r x

end

section

theorem wedge_natural (u : E ⟶ E') {n : ℕ} (x : Fin (n+1) → E.obj) :
    ((relDeRham R).map u).f n (wedge E x) = wedge E' (fun i => u.hom.hom (x i)) := by
  change (relDeRhamMap u).f n _ = _
  rw [relDeRhamMap_choice]
  exact (exists_relDeRhamMap u).exists.choose_spec n (x 0) (fun i => x i.succ)

theorem forms_natural (hf : IsNilpotent (f hA)) (u : E ⟶ E') (n : ℕ) (z : ((expandedNerve F).obj E).obj ⦋n⦌) :
    forms F E' f q hf n (((expandedNerve F).map u).app ⦋n⦌ z) =
      (ModuleCat.extendScalars c).map (((relDeRham R).map u).f n) (forms F E f q hf n z) := by
  let G := (ModuleCat.extendScalars c).map (((relDeRham R).map u).f n)
  let : Module ℚ ((ModuleCat.extendScalars c).obj (((relDeRham R).obj E').X n)) :=
    Module.compHom _ q
  refine word_ext F ((forms F E' f q hf n).comp
      (((expandedNerve F).map u).app ⦋n⦌).hom.toRingHom.toAddMonoidHom)
    (G.hom.toAddMonoidHom.comp (forms F E f q hf n)) (bounded_natural F u
      (forms_bounded F E' f q hf n)) (bounded_comp F (forms_bounded F E f q hf n) G.hom.toAddMonoidHom) ?_ z
  intro r x
  change forms F E' f q hf n (((expandedNerve F).map u).app ⦋n⦌ (word F E r x)) =
    G (forms F E f q hf n (word F E r x))
  rw [word_natural, forms_word, forms_word, map_smul]
  simp only [← map_list_prod]
  exact congrArg (f r • ·) ((map_gen c (((relDeRham R).map u).f n) _).trans
    (congrArg (gen c _) (wedge_natural u (fun i => (x i).prod)))).symm

end

section
variable (E)

private theorem first_wedge {n : ℕ} (x : Fin (n+1) → List E.obj) :
    wedge E (fun i => ((0 : Fin (n+2)).insertNth (α := fun _ => List E.obj) [] x i).prod) =
      (((relDeRham R).obj E).d n (n+1)) (wedge E (fun i => (x i).prod)) := by
  rw [Fin.insertNth_zero']
  simp only [wedge, Fin.cons_zero, Fin.cons_succ, List.prod_nil, one_smul]
  exact (deRhamComplex_d_smul_ιMulti_D («A» := R) (B := E.obj) n
    (fun i => (x i).prod)).symm

private theorem later_wedge {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → List E.obj) :
    wedge E (fun j => (i.succ.insertNth (α := fun _ => List E.obj) [] x j).prod) = 0 := by
  apply smul_eq_zero_of_right
  apply AlternatingMap.map_coord_zero _ i
  simp only [Fin.insertNth_apply_same, List.prod_nil, Derivation.map_one_eq_zero]

theorem forms_first (hf : IsNilpotent (f hA)) (n : ℕ)
    (z : ((expandedNerve F).obj E).obj ⦋n⦌) :
    forms F E f q hf (n+1) (((expandedNerve F).obj E).map (SimplexCategory.δ 0) z) =
      (ModuleCat.extendScalars c).map (((relDeRham R).obj E).d n (n+1))
        (forms F E f q hf n z) := by
  let G := (ModuleCat.extendScalars c).map (((relDeRham R).obj E).d n (n+1))
  let : Module ℚ ↥(Y[n+1]) := Module.compHom _ q
  refine word_ext F ((forms F E f q hf (n+1)).comp
      (((expandedNerve F).obj E).map (SimplexCategory.δ 0)).hom.toRingHom.toAddMonoidHom)
    (G.hom.toAddMonoidHom.comp (forms F E f q hf n)) (bounded_simplex F _
      (forms_bounded F E f q hf (n+1))) (bounded_comp F (forms_bounded F E f q hf n) G.hom.toAddMonoidHom) ?_ z
  intro r x
  change forms F E f q hf (n+1) (((expandedNerve F).obj E).map (SimplexCategory.δ 0)
    (word F E r x)) = G (forms F E f q hf n (word F E r x))
  rw [word_face, forms_word, forms_word, map_smul, first_wedge]
  rfl

theorem forms_later (hf : IsNilpotent (f hA)) {n : ℕ} (i : Fin (n+1))
    (z : ((expandedNerve F).obj E).obj ⦋n⦌) :
    forms F E f q hf (n+1) (((expandedNerve F).obj E).map (SimplexCategory.δ i.succ) z) = 0 := by
  let : Module ℚ ↥(Y[n+1]) := Module.compHom _ q
  let G := (forms F E f q hf (n+1)).comp
    (((expandedNerve F).obj E).map (SimplexCategory.δ i.succ)).hom.toRingHom.toAddMonoidHom
  have hb : Bounded F E ⦋n⦌ G := bounded_simplex F _ (forms_bounded F E f q hf (n+1))
  refine word_ext F G (0 : _ →+ ↥(Y[n+1])) hb
    (bounded_comp F hb (0 : ↥(Y[n+1]) →+ ↥(Y[n+1]))) ?_ z
  intro r x
  change forms F E f q hf (n+1) (((expandedNerve F).obj E).map (SimplexCategory.δ i.succ)
    (word F E r x)) = 0
  rw [word_face, forms_word, later_wedge]
  exact (congrArg (f r • ·) (map_zero (gen c X[n+1]))).trans (smul_zero _)

end

end Masullo.ADII.Scholze.RelativeTotal.Precision
