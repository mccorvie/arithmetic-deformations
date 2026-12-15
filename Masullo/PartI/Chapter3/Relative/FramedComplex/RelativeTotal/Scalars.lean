module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Action
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Base

/-! Restriction of the R⟦h⟧ action to the original ground ring and common
polynomial block. Complete (I.3.5.5.1), p. 107. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

section

private theorem taylor_ext {B : Type} [CommRing B] [Algebra Habiro B]
    [IsHausdorff (Ideal.span {H}) B] (f : Habiro →+* B)
    (hf : ∀ s, f (algebraMap S Habiro s) = algebraMap Habiro B (algebraMap S Habiro s))
    (x : Habiro) : f x = algebraMap Habiro B x := by
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {H})]
  intro n
  cases n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul, SModEq.sub_mem]
    exact Submodule.mem_top
  | succ n =>
    obtain ⟨z, hz⟩ := (quotient_bijective isTaylorOrCyclotomic_h (Nat.succ_pos n)).surjective
      (Ideal.Quotient.mk _ x)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.quotientMap_mk] at hz
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hz.symm)
    rw [map_pow, sub_eq_iff_eq_add] at hw
    rw [hw, map_add, map_mul, map_pow, hf h, hf p, map_add, map_mul, map_pow]
    rw [SModEq.sub_mem, add_sub_add_right_eq_sub, ← mul_sub, ← map_pow,
      ← Algebra.smul_def, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    exact ⟨_, Submodule.mem_top, rfl⟩

end

/-- The canonical Taylor homomorphism to the project model of R⟦h⟧. -/
def ground (R : Type) [CommRing R] : Habiro →+* (A) :=
  let f := Algebra.ofId S (RQ)
  let hf : Ideal.span {h} ≤ (Ideal.span {algebraMap S (RQ) h}).comap f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))
  (AdicCompletion.mapₐ f hf).toRingHom.comp Hab.taylor

theorem ground_of (s : S) :
    ground R (algebraMap S Habiro s) = algebraMap (RQ) (A) (algebraMap S (RQ) s) := by
  unfold ground
  rw [RingHom.comp_apply, taylor_algebraMap]
  exact AdicCompletion.mapₐ_of _ _ _

/-- The étale lift extends the given Habiro action, even on nonpolynomial
Habiro scalars. -/
theorem scalars_ground (E : Sm) (a : SimplexCategory) (r : Habiro) :
    scalars F E a (ground R r) = algebraMap Habiro (((expandedNerve F).obj E).obj a) r := by
  let B := ((expandedNerve F).obj E).obj a
  have : IsAdicComplete (Ideal.span {H}) B := completeAlgebra_complete ((nerve F E).obj a)
  apply taylor_ext ((scalars F E a).comp (ground R)) _ r
  intro s
  rw [RingHom.comp_apply, ground_of]
  exact scalars_parameter F E a s

/-- Paper: Complete (I.3.5.5.1), p. 107. All common polynomial scalars
are recovered after the extension. -/
theorem scalars_polynomial (E : Sm) (a : SimplexCategory) (p : P[d]) :
    scalars F E a (algebraMap (RQ) (A) (F.liftMap p)) =
      expand.app ((nerve F E).obj a) (nerveBase F E a ((baseSystem d).of p)) := by
  let f := (scalars F E a).comp ((algebraMap (RQ) (A)).comp F.liftMap.toRingHom)
  let g := (expand.app ((nerve F E).obj a)).hom.toRingHom.comp
    ((nerveBase F E a).comp (baseSystem d).of)
  suffices f = g from RingHom.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro s
    let := generators_filtered F E
    obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
    have he : nerveBase F E a ((baseSystem d).of (MvPolynomial.C s)) =
        algebraMap Habiro ((nerve F E).obj a) (algebraMap S Habiro s) := by
      rw [nerveBase_of F V, basePolynomial, MvPolynomial.rename_C, coefficient_C]
      exact ((RelativeNerve.inclusion F V).app a).hom.commutes _
    have hc : F.liftMap (MvPolynomial.C s) = algebraMap S (RQ) s := F.liftMap.commutes s
    exact (congrArg (fun z => scalars F E a (algebraMap (RQ) (A) z)) hc).trans
      ((scalars_parameter F E a s).trans ((expand.app ((nerve F E).obj a)).hom.commutes
        (algebraMap S Habiro s)).symm) |>.trans
        (congrArg (expand.app ((nerve F E).obj a)) he.symm)
  · exact scalars_coord F E a

/-- The completed relative scalars as a ring of strict natural chain maps. -/
@[expose] def strictScalars : (A) →+* CategoryTheory.End (strict F) :=
  scalarAction (expandedNerve F) (scalars F)
    (fun E {_ _} g r => scalars_simplex F E g r)
    (fun {_ _} f a r => scalars_natural F f a r)

/-- Scalar multiplication on normalized cochains is multiplication in the
expanded coefficient algebra, restricted to the joint kernel. -/
theorem strictScalars_val (r : A) (E : Sm) (n : ℕ)
    (x : term (((expandedNerve F).obj E) ⋙ Taylor.underlying) n) :
    ((((strictScalars F r).asHom.app E).f n) x).val =
      scalars F E ⦋n⦌ r * (show ((expandedNerve F).obj E).obj ⦋n⦌ from x.val) :=
  scalarAction_val (expandedNerve F) (scalars F)
    (fun E {_ _} g r => scalars_simplex F E g r)
    (fun {_ _} f a r => scalars_natural F f a r) r E n x

theorem strictScalars_ground (r : Habiro) (E : Sm) (n : ℕ)
    (x : ((strict F).obj E).X n) :
    ((strictScalars F (ground R r)).asHom.app E).f n x = r • x := by
  apply Subtype.ext
  refine (strictScalars_val F _ E n x).trans ?_
  rw [scalars_ground]
  exact (Algebra.smul_def r (show ((expandedNerve F).obj E).obj ⦋n⦌ from x.val)).symm

/-- Scalar compatibility on the expanded nerve descends to normalization. -/
theorem strictUnit_linear_of (r : (baseSystem d).limit) (t : A)
    (ht : ∀ E a, scalars F E a t = expand.app ((nerve F E).obj a) (nerveBase F E a r)) :
    (cochainScalars F r).asHom ≫ strictUnit F =
      strictUnit F ≫ (strictScalars F t).asHom := by
  apply NatTrans.ext
  funext E
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : term ((modules F).obj E) n := x
  let u := ((expandNerve F).app E)
  let v := expand.app ((nerve F E).obj ⦋n⦌)
  have hy := normalization_map_val u n y
  apply Subtype.ext
  refine (normalization_map_val u n _).trans (Eq.trans ?_ (strictScalars_val F _ E n _).symm)
  let z := nerveBase F E ⦋n⦌ r
  let w : (nerve F E).obj ⦋n⦌ := y.val
  refine (congrArg (fun t => v t) (cochainScalars_val F r E n y)).trans ?_
  refine (map_mul v.hom z w).trans ?_
  exact congrArg₂ (fun a b : ((expandedNerve F).obj E).obj ⦋n⦌ => a * b)
    (ht E ⦋n⦌).symm hy.symm

/-- The expansion itself is a map of complexes over the common polynomial ring. -/
theorem strictUnit_linear (p : P[d]) :
    (cochainScalars F ((baseSystem d).of p)).asHom ≫ strictUnit F =
      strictUnit F ≫ (strictScalars F (algebraMap (RQ) (A) (F.liftMap p))).asHom :=
  strictUnit_linear_of F _ _ (fun E a => scalars_polynomial F E a p)

end Masullo.ADII.Scholze.RelativeTotal
