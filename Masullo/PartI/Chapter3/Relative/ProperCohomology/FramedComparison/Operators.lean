module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Base
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Scalars

/-! Complete I.3.5.5.1. Compare the two constructions of the Taylor
section and act in the fibre directions on the actual normalized terms. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" T ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] T) h}) (S ⊗[ℤ] T)
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable (E : (smoothAlgebras R).FullSubcategory)

local notation "A" => Ah(R)
local notation "N(" a ")" => (Functor.obj (Functor.obj (relativeNerve F) E) a : CommAlgCat A)
local notation "M" => Functor.obj (relativeModules F) E

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The Taylor map in the
operator construction is precisely functorial h-adic completion. -/
theorem adic_eq {B C : CommAlgCat.{0} Habiro} (f : B ⟶ C)
    (x : AdicCompletion (taylorIdeal B) B) :
    adicMap f x = completeAlgebra.map f x := by
  apply AdicCompletion.ext_evalₐ
  intro r
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (taylorIdeal B) r x)
  refine (adicMap_eval f r x b hb.symm).trans (Eq.symm ?_)
  refine (AdicCompletion.evalₐ_mapₐ f.hom (map_ideal f) r x).trans ?_
  erw [← hb, Ideal.quotientMap_mk]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The scalar used for
the Taylor operators is the algebra map on the expanded nerve. -/
theorem scalar_eq (a : SimplexCategory) (r : A) :
    scalar F E a r = algebraMap (A) N(a) r := by
  let := generators_filtered F (baseObject R)
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F (baseObject R))
  have hs : stageSection F V a r = stageLift (framed F V a) r :=
    (stageLift_eq (framed F V a) (coefficientEquiv (toric F V a)).toRingHom
      (coefficientEquiv_polynomial _) r).symm
  rw [scalar, RingHom.comp_apply, baseSection_apply F V, hs,
    relativeNerve_algebraMap, scalars_apply F E a V]
  exact (adic_eq _ _).trans (congrArg (completeAlgebra.map _) (adic_eq _ _))

private theorem self_map (r : A) : baseMap R R r = r := by
  let I := Ideal.span {algebraMap S (S ⊗[ℤ] R) h}
  have hi : I ≤ I.comap (AlgHom.id S (S ⊗[ℤ] R)) := fun _ hx => hx
  have hm : Algebra.TensorProduct.map (AlgHom.id S S)
      ((IsScalarTower.toAlgHom R R R).restrictScalars ℤ) = AlgHom.id S (S ⊗[ℤ] R) :=
    Algebra.TensorProduct.map_id
  rw [baseMap]
  exact (AdicCompletion.mapₐ_congr (hf₂ := hi) (AlgHom.congr_fun hm) r).trans
    (AlgHom.congr_fun (AdicCompletion.mapₐ_id hi) r)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The coefficient lift
at the identity chart is the canonical algebra map in every degree. -/
theorem lift_identity (V : generators F (baseObject R)) (a : SimplexCategory) (r : A) :
    lift F (baseObject R) ⟨F, fun _ => rfl⟩ V a r =
      algebraMap (A) (((relativeNerve F).obj (baseObject R)).obj a) r :=
  (congrArg (lift F (baseObject R) ⟨F, fun _ => rfl⟩ V a) (self_map r).symm).trans
    (lift_scalars F (baseObject R) _ V a r)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The Taylor derivative
on an actual expanded simplex. -/
@[expose] def derivative (a : SimplexCategory) (i : Fin d) :
    (M).obj a →+ (M).obj a :=
  adicPartial (nervePartial F E a i)

theorem derivative_natural {a b : SimplexCategory} (g : a ⟶ b) (i : Fin d) (x : (M).obj a) :
    (M).map g (derivative F E a i x) = derivative F E b i ((M).map g x) := by
  let f := (nerve F E).map g
  exact (adic_eq f _).symm.trans ((adicMap_partial f _ _ (simplex_partial F E g i) x).trans
    (congrArg (derivative F E b i) (adic_eq f x)))

theorem derivative_commute (a : SimplexCategory) (i j : Fin d) :
    Function.Commute (derivative F E a i) (derivative F E a j) :=
  adicPartial_commute _ _ (nervePartial_commute F E a i j)

theorem derivative_scalar (a : SimplexCategory) (i : Fin d) (r : A) :
    derivative F E a i (algebraMap (A) N(a) r) =
      algebraMap (A) N(a) (F.lift.partialOp i r) := by
  rw [← scalar_eq, ← scalar_eq]
  exact scalar_partial F E a i r

theorem derivative_smul (a : SimplexCategory) (i : Fin d) (r : A) (x : (M).obj a) :
    derivative F E a i (r • x) =
      F.lift.partialOp i r • x + F.lift.shift i r • derivative F E a i x := by
  have h := taylor_leibniz F E a i r x
  rw [scalar_eq, scalar_eq, scalar_eq] at h
  exact h

private theorem mem (n : ℕ) (i : Fin d) (x : term M n) :
    derivative F E ⦋n⦌ i x.val ∈ term M n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    refine (mem_term M n _).mpr fun j => ?_
    exact (derivative_natural F E (SimplexCategory.σ j) i x.val).trans
      ((congrArg (derivative F E _ i) ((mem_term M n _).mp x.property j)).trans (map_zero _))

private theorem step_derivative (n : ℕ) (i : Fin d) (x : term M n) :
    (step M n ⟨derivative F E ⦋n⦌ i x.val, mem F E n i x⟩).val =
      derivative F E ⦋n+1⦌ i (step M n x).val := by
  rw [step_val, step_val, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ)^j.val • ·)
    (derivative_natural F E (SimplexCategory.δ j) i x.val)

section
variable {e : ℕ} {B : Type} [CommRing B] [Algebra R B] (L : RelFrame d e R B)
local notation "Y" => Functor.obj (relativeModules L.total) (baseObject B)
local notation "res" => ModuleCat.restrictScalars (AlgHom.toRingHom (baseMap R B))
local notation "upN" => ComplexShape.up ℕ

private theorem rel_zero (j : Fin e) (r : A) :
    L.relPartial j (baseMap R B r) = 0 := by
  have h1 : L.relPartial j 1 = 0 := by
    apply L.total.lift.ht_regular (Fin.natAdd d j)
    beta_reduce
    rw [RelFrame.relPartial, L.total.lift.partial_difference, map_one, sub_self, mul_zero]
  have h := L.relPartial_baseLinear j r 1
  rw [mul_one, h1, mul_zero] at h
  exact h

private theorem rel_fixed (j : Fin e) (r : A) :
    L.total.lift.shift (Fin.natAdd d j) (baseMap R B r) = baseMap R B r := by
  apply sub_eq_zero.mp
  rw [← L.total.lift.partial_difference]
  exact (congrArg (_ * ·) (rel_zero L j r)).trans (mul_zero _)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Horizontal complex on the
total chart, viewed over the completed original base. The fibre variables
now occur in the common block. -/
@[expose] def horizontal : CochainComplex (ModuleCat.{0} (A)) ℕ :=
  ((res).mapHomologicalComplex upN).obj (normalized (Y))

private def linearTerm (n : ℕ) (j : Fin e) : (horizontal L).X n ⟶ (horizontal L).X n :=
  ModuleCat.ofHom (X := (horizontal L).X n) («Y» := (horizontal L).X n)
    { toFun := fun x : (horizontal L).X n =>
        (⟨derivative L.total (baseObject B) ⦋n⦌ (Fin.natAdd d j) (show term (Y) n from x).val,
          mem L.total (baseObject B) n (Fin.natAdd d j) x⟩ : term (Y) n)
      map_add' := fun x y => Subtype.ext (map_add (derivative L.total (baseObject B) ⦋n⦌
        (Fin.natAdd d j)) (show term (Y) n from x).val (show term (Y) n from y).val)
      map_smul' := fun r x => by
        apply Subtype.ext
        refine (derivative_smul L.total (baseObject B) ⦋n⦌ (Fin.natAdd d j)
          (baseMap R B r) (show term (Y) n from x).val).trans ?_
        rw [show L.total.lift.partialOp (Fin.natAdd d j) (baseMap R B r) = 0 from rel_zero L j r,
          rel_fixed, zero_smul, zero_add]
        rfl }

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The actual Jackson
derivative in a common fibre coordinate commutes with the horizontal
differential and is linear over the completed original base. -/
def fibreOp (j : Fin e) : horizontal L ⟶ horizontal L := by
  refine CochainComplex.ofHom (fun n => linearTerm L n j) (fun n => ?_)
  symm
  change linearTerm L n j ≫ (res).map ((normalized (Y)).d n (n+1)) =
    (res).map ((normalized (Y)).d n (n+1)) ≫ linearTerm L (n+1) j
  rw [normalized_d]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => Subtype.ext (step_derivative L.total (baseObject B) n (Fin.natAdd d j) x)

theorem fibreOp_apply (j : Fin e) (n : ℕ) (x : term (Y) n) :
    (show term (Y) n from (fibreOp L j).f n x).val =
      derivative L.total (baseObject B) ⦋n⦌ (Fin.natAdd d j) x.val := by rfl

theorem fibreOp_commute (i j : Fin e) (n : ℕ) :
    Function.Commute ((fibreOp L i).f n) ((fibreOp L j).f n) := by
  intro x
  exact Subtype.ext (derivative_commute L.total (baseObject B) ⦋n⦌
    (Fin.natAdd d i) (Fin.natAdd d j) (show term (Y) n from x).val)

end

end Masullo.ADII.Scholze.RelativeTotal.Framed
