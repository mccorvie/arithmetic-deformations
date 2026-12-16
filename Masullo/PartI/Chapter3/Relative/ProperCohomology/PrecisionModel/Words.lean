module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Scalars

/-! Polynomial words in the Taylor nerve of Complete I.3.5.5.1. A slot
is a product of moving variables in one vertex. The common block can be
absorbed into the completed scalar in front of the word. -/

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

variable {n : ℕ}

/-- A moving variable in the expanded colimit. -/
@[expose] def label (E : Sm) (n : ℕ) (i : Fin (n+1)) (x : E.obj) :
    ((expandedNerve F).obj E).obj ⦋n⦌ :=
  expand.app _ (nerveY F E ⦋n⦌ i x)

/-- A monomial at one vertex. -/
@[expose] def slot (E : Sm) (n : ℕ) (i : Fin (n+1)) (x : List E.obj) :
    ((expandedNerve F).obj E).obj ⦋n⦌ :=
  (x.map (label F E n i)).prod

/-- A product of vertex monomials with a completed scalar coefficient. -/
@[expose] def word (E : Sm) (r : A) (x : Fin (n+1) → List E.obj) :
    ((expandedNerve F).obj E).obj ⦋n⦌ :=
  scalars F E ⦋n⦌ r * ∏ i, slot F E n i (x i)

theorem label_stage (V : generators F E) (i : Fin (n+1)) (x : V.val) :
    insertStage F V ⦋n⦌ (coefficient F V ⦋n⦌ (Y F V ⦋n⦌ i x)) = label F E n i x.val :=
  congrArg (expand.app _) (inclusion_Y F V ⦋n⦌ i x)

theorem label_natural (f : E ⟶ E') (i : Fin (n+1)) (x : E.obj) :
    ((expandedNerve F).map f).app ⦋n⦌ (label F E n i x) =
      label F E' n i (f.hom.hom x) :=
  (ConcreteCategory.congr_hom (expand.naturality ((nerveMap F f).app ⦋n⦌)).symm _).trans
    (congrArg (expand.app _) (nerveMap_Y F f ⦋n⦌ i x))

theorem label_simplex {m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n+1)) (x : E.obj) :
    ((expandedNerve F).obj E).map θ (label F E n i x) =
      label F E m (θ.toOrderHom i) x :=
  (ConcreteCategory.congr_hom (expand.naturality ((RelativeNerve.nerve F E).map θ)).symm _).trans
    (congrArg (expand.app _) (simplex_Y F E θ i x))

theorem word_natural (f : E ⟶ E') (r : A) (x : Fin (n+1) → List E.obj) :
    ((expandedNerve F).map f).app ⦋n⦌ (word F E r x) =
      word F E' r (fun i => (x i).map f.hom.hom) := by
  simp only [word, map_mul, scalars_natural, map_prod, slot, map_list_prod, List.map_map,
    Function.comp_def, label_natural]

theorem word_face (i : Fin (n+2)) (r : A) (x : Fin (n+1) → List E.obj) :
    ((expandedNerve F).obj E).map (SimplexCategory.δ i) (word F E r x) =
      word F E r (i.insertNth [] x) := by
  rw [word, word, map_mul, scalars_simplex, map_prod, Fin.prod_univ_succAbove _ i,
    Fin.insertNth_apply_same, show slot F E (n+1) i [] = 1 from rfl, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [Fin.insertNth_apply_succAbove]
  simp only [slot, map_list_prod, List.map_map, Function.comp_def, label_simplex]
  rfl

section

private theorem word_mul_scalar (s r : A) (x : Fin (n+1) → List E.obj) :
    scalars F E ⦋n⦌ s * word F E r x = word F E (s*r) x := by
  rw [word, word, map_mul, mul_assoc]

private theorem word_mul_label (i : Fin (n+1)) (y : E.obj) (r : A)
    (x : Fin (n+1) → List E.obj) :
    label F E n i y * word F E r x = word F E r (Function.update x i (y :: x i)) := by
  rw [word, word, mul_left_comm, Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
  simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _),
    slot, List.map_cons, List.prod_cons, mul_assoc]

private theorem insert_scalar (V : generators F E) (s : S) :
    insertStage F V ⦋n⦌ (coefficient F V ⦋n⦌ (MvPolynomial.C s)) =
      scalars F E ⦋n⦌ (algebraMap (RQ) (A) (algebraMap S (RQ) s)) := by
  rw [coefficient_C, scalars_parameter]
  exact ((RelativeNerve.inclusion F V).app ⦋n⦌ ≫
    expand.app ((RelativeNerve.nerve F E).obj ⦋n⦌)).hom.commutes _

private theorem insert_base (V : generators F E) (i : Fin d) :
    insertStage F V ⦋n⦌ (coefficient F V ⦋n⦌ (MvPolynomial.X (indices F V ⦋n⦌ (.inl i)))) =
      scalars F E ⦋n⦌ (algebraMap (RQ) (A) (F.liftMap (MvPolynomial.X i))) := by
  rw [scalars_coord, nerveBase_of F V, basePolynomial, MvPolynomial.rename_X]
  rfl

end

/-- The words suffice to test equality on the completed colimit. -/
theorem word_ext {M : Type} [AddCommGroup M] [Module ℚ M]
    (g k : ((expandedNerve F).obj E).obj ⦋n⦌ →+ M)
    (hg : Bounded F E ⦋n⦌ g) (hk : Bounded F E ⦋n⦌ k)
    (he : ∀ r (x : Fin (n+1) → List E.obj), g (word F E r x) = k (word F E r x))
    (z : ((expandedNerve F).obj E).obj ⦋n⦌) : g z = k z := by
  refine bounded_ext F g k hg hk ?_ z
  intro V p
  let u := insertStage F V ⦋n⦌
  let c := coefficient F V ⦋n⦌
  have aux (r : A) (x : Fin (n+1) → List E.obj) :
      g (u (c p) * word F E r x) = k (u (c p) * word F E r x) := by
    induction p using MvPolynomial.induction_on generalizing r x with
    | C s =>
      rw [show u (c (MvPolynomial.C s)) = _ from insert_scalar F V s, word_mul_scalar, he]
    | add p q hp hq => rw [map_add c, map_add u, add_mul, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul c, map_mul u, mul_assoc]
      obtain ⟨i, rfl⟩ := (indices F V ⦋n⦌).surjective i
      rcases i with i | ⟨j,y⟩
      · rw [show u (c _) = _ from insert_base F V i, word_mul_scalar]
        exact hp _ _
      · rw [show u (c (MvPolynomial.X (indices F V ⦋n⦌ (.inr (j,y))))) =
            label F E n j y.val from label_stage F V j y, word_mul_label]
        exact hp _ _
  have hone : word F E 1 (fun _ : Fin (n+1) => []) = 1 := by
    simp only [word, map_one, slot, List.map_nil, List.prod_nil, Finset.prod_const_one, one_mul]
  simpa only [hone, mul_one] using aux 1 (fun _ => [])

section
variable {D : Type} [CommRing D] [Algebra ℚ D] (w : Points E ⦋n⦌ D)
    (g : ((expandedNerve F).obj E).obj ⦋n⦌ →+* D)

theorem evaluation_label
    (hg : ∀ (V : generators F E) p, g (insertStage F V ⦋n⦌ (coefficient F V ⦋n⦌ p)) =
      poly F w V p) (j : Fin (n+1)) (x : E.obj) : g (label F E n j x) = w.v j x := by
  obtain ⟨V, hx⟩ := exists_label F (E := E) x
  rw [← label_stage F V j ⟨x,hx⟩, hg]
  exact poly_Y F w V j ⟨x,hx⟩

theorem evaluation_word
    (hg : ∀ (V : generators F E) p, g (insertStage F V ⦋n⦌ (coefficient F V ⦋n⦌ p)) =
      poly F w V p) (r : A) (x : Fin (n+1) → List E.obj) :
    g (word F E r x) = g (scalars F E ⦋n⦌ r) * ∏ i, w.v i (x i).prod := by
  simp only [word, slot, map_mul, map_prod, map_list_prod, List.map_map, Function.comp_def,
    evaluation_label F w g hg]

end

end Masullo.ADII.Scholze.RelativeTotal.Precision
