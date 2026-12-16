module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Insertion
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Operators
import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Constant

/-! Complete I.3.5.5.1. Insertion after expansion is linear for the
completed base, and is killed by all common fibre derivatives. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" T ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] T) h}) (S ⊗[ℤ] T)
variable {d : ℕ} {R : Type} [CommRing R]
variable (E : (smoothAlgebras R).FullSubcategory)

variable {e : ℕ} (L : RelFrame d e R E.obj)
local notation "F" => RelFrame.base L
local notation "G" => RelFrame.total L
local notation "B" => baseObject E.obj
local notation "A" => Ah(R)

open CategoryTheory.Limits
local notation "N(" a ")" => (Functor.obj (Functor.obj (relativeNerve F) E) a : CommAlgCat A)
local notation "N'(" a ")" => (Functor.obj (Functor.obj (relativeNerve G) (B)) a : CommAlgCat Ah(E.obj))

section
variable (V : generators L.base (baseObject R)) (W : generators L.base E)

private theorem base_on_stage (hw : ∀ v ∈ V.val, (fromBase E).hom.hom v ∈ W.val)
    (a : SimplexCategory) (x : A) :
    completeAlgebra.map (insertStage E L W a)
      (completeAlgebra.map (envelopeMap F (fromBase E) V W hw (𝟙 a))
        (stageLift (framed F V a) x)) =
      stageLift (framed G (labels E L W) a) (baseMap R E.obj x) := by
  let m := fromBase E
  let f := Algebra.TensorProduct.map (AlgHom.id S S) m.hom.hom.toRingHom.toIntAlgHom
  let v := (MvPolynomial.rename (insertIndex E L W a) (R := S)).comp
    (MvPolynomial.rename (reindex F m V W hw (𝟙 a)))
  let j := envelopeMap F m V W hw (𝟙 a)
  let j' := insertStage E L W a
  refine stageLift_natural (framed F V a) (framed G (labels E L W) a) (Fin.castAdd e)
    f v (completeAlgebra.map j ≫ completeAlgebra.map j') ?_ ?_ ?_ ?_ (baseMap R E.obj) ?_ x
  · intro p
    have he : (toric G (labels E L W) a).ε.comp
        (MvPolynomial.rename (insertIndex E L W a)) = (toric F W a).ε := by
      apply MvPolynomial.algHom_ext
      intro i
      erw [AlgHom.comp_apply, MvPolynomial.rename_X]
      have h := (insertion E L W a).eval_eq i
      change Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.id ℤ E.obj)
        ((toric F W a).ε (MvPolynomial.X i)) = _ at h
      rw [Algebra.TensorProduct.map_id, AlgHom.id_apply] at h
      exact h.symm
    refine (AlgHom.congr_fun he (MvPolynomial.rename (reindex F m V W hw (𝟙 a)) p)).trans ?_
    change (toric F W a).ε _ = f ((toric F V a).ε p)
    erw [toric_eval, toric_eval]
    exact AlgHom.congr_fun (evaluation_substitution F m V W hw (𝟙 a)) p
  · intro p
    refine (ConcreteCategory.congr_hom (show expand.app _ ≫
        (completeAlgebra.map j ≫ completeAlgebra.map j') = (j ≫ j') ≫ expand.app _ by
      rw [← completeAlgebra.map_comp]
      exact (expand.naturality _).symm) _).trans ?_
    apply congrArg (expand.app (toric G (labels E L W) a).habiroEnvelope)
    exact (congrArg j' (envelopeMap_coefficient F m V W hw (𝟙 a) p)).trans
      (insertStage_polynomial E L W a _)
  · intro i
    dsimp only [v]
    erw [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.rename_X]
    exact congrArg MvPolynomial.X ((congrArg (insertIndex E L W a)
      (reindex_base F m V W hw (𝟙 a) i)).trans (insert_base E L W a i))
  · intro p
    suffices he : f.comp (F).lift.g = (G).lift.g.comp (MvPolynomial.rename (Fin.castAdd e)) from
      AlgHom.congr_fun he p
    apply MvPolynomial.algHom_ext
    intro i
    erw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, ZFrame.lift_g_X,
      ZFrame.lift_g_X]
    exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans
      (congrArg (fun z : E.obj => (1 : S) ⊗ₜ[ℤ] z) (common_base E L i).symm)
  · intro b
    exact AdicCompletion.mapₐ_of _ _ b

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The map on the
expanded relative nerves, after adjoining common fibre coordinates. -/
@[expose] def insertExpanded (a : SimplexCategory) : N(a) →+* N'(a) :=
  (completeAlgebra.map ((insertNerve E L).app a)).hom.toRingHom

private theorem map_apply {C D H : CommAlgCat.{0} Habiro} (f : C ⟶ D) (g : D ⟶ H)
    (x : completeAlgebra.obj C) :
    completeAlgebra.map g (completeAlgebra.map f x) = completeAlgebra.map (f ≫ g) x :=
  ConcreteCategory.congr_hom (completeAlgebra.map_comp f g).symm x

theorem insert_simplex {a b : SimplexCategory} (θ : a ⟶ b) (x : N(a)) :
    insertExpanded E L b (((relativeNerve F).obj E).map θ x) =
      ((relativeNerve G).obj (B)).map θ (insertExpanded E L a x) :=
  (map_apply ((nerve F E).map θ) ((insertNerve E L).app b) x).trans
    ((congrArg (fun f => completeAlgebra.map f x) ((insertNerve E L).naturality θ)).trans
      (map_apply ((insertNerve E L).app a) ((nerve G (B)).map θ) x).symm)

theorem insert_scalar (a : SimplexCategory) (x : A) :
    insertExpanded E L a (algebraMap (A) N(a) x) =
      algebraMap Ah(E.obj) N'(a) (baseMap R E.obj x) := by
  let := generators_filtered F (baseObject R)
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F (baseObject R))
  obtain ⟨W,hw⟩ := exists_target F (fromBase E) V
  let j := envelopeMap F (fromBase E) V W hw (𝟙 a)
  let i := (RelativeNerve.inclusion F V).app a
  let i' := (RelativeNerve.inclusion F W).app a
  let i'' := (RelativeNerve.inclusion G (labels E L W)).app a
  let b := (nerveMap F (fromBase E)).app a
  let f := (insertNerve E L).app a
  have hb : i ≫ b = j ≫ i' := NatTrans.congr_app (inclusion_nerveMap F (fromBase E) V W hw) a
  have hi : i' ≫ f = insertStage E L W a ≫ i'' :=
    NatTrans.congr_app (inclusion_insertNerve E L W) a
  have hsq : (i ≫ b) ≫ f = (j ≫ insertStage E L W a) ≫ i'' := by
    erw [hb, Category.assoc, hi, Category.assoc]
    rfl
  have he := congrArg completeAlgebra.map hsq
  erw [completeAlgebra.map_comp, completeAlgebra.map_comp, completeAlgebra.map_comp,
    completeAlgebra.map_comp] at he
  erw [relativeNerve_algebraMap, scalars_apply F E a V,
    ← lift_identity G (labels E L W) a (baseMap R E.obj x), lift_apply]
  exact (ConcreteCategory.congr_hom he (stageLift (framed F V a) x)).trans
    (congrArg (completeAlgebra.map i'') (base_on_stage E L V W hw a x))

theorem insert_partial (a : SimplexCategory) (j : Fin e) (x : (nerve F E).obj a) :
    nervePartial G (B) a (Fin.natAdd d j) ((insertNerve E L).app a x) = 0 := by
  obtain ⟨V,y,rfl⟩ := exists_representative F a x
  have he := NatTrans.congr_app (inclusion_insertNerve E L V) a
  let W := labels E L V
  have hv : (insertNerve E L).app a ((RelativeNerve.inclusion F V).app a y) =
      (RelativeNerve.inclusion G W).app a (insertStage E L V a y) :=
    ConcreteCategory.congr_hom he y
  rw [hv, nervePartial_inclusion]
  have h : stagePartial G W a (Fin.natAdd d j) (insertStage E L V a y) = 0 :=
    envelope_zero (toric F V a) (toric G W a) (insertion E L V a).toPresentationMap
      (indices G W a (.inl (Fin.natAdd d j))) (insertIndex E L V a)
        (insertion E L V a).toPresentationMap_toRingHom (insert_avoids E L V a j) y
  rw [h]
  exact map_zero ((RelativeNerve.inclusion G W).app a).hom

private theorem kills_adic {C D : CommAlgCat.{0} Habiro} (f : C ⟶ D)
    (P : D →ₗ[Habiro] D) (hp : ∀ x, P (f x) = 0) (x : AdicCompletion (taylorIdeal C) C) :
    adicPartial P (completeAlgebra.map f x) = 0 := by
  erw [← adic_eq]
  apply AdicCompletion.ext_evalₐ
  intro r
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (taylorIdeal C) r x)
  rw [adicPartial_eval _ _ _ _ (adicMap_eval f r x w hw.symm), hp, map_zero, map_zero]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Every common fibre
derivative kills the image, in all degrees of the expanded nerve. -/
theorem insert_derivative (a : SimplexCategory) (j : Fin e) (x : N(a)) :
    derivative G (B) a (Fin.natAdd d j) (insertExpanded E L a x) = 0 :=
  kills_adic ((insertNerve E L).app a) (nervePartial G (B) a (Fin.natAdd d j))
    (insert_partial E L a j) x

end Masullo.ADII.Scholze.RelativeTotal.Framed
