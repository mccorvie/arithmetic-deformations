module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Cochains
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Expansion

/-! Complete (I.3.5.4.2), p. 106. Moving labels stay distinct from
the corresponding framed coordinate after h-adic completion. The common
derivative distinguishes them even for a base-valued label. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "N(" E "," a ")" => (Functor.obj (nerve F E) a : CommAlgCat Habiro)
local notation "Ht(" A ")" => AdicCompletion (taylorIdeal A) A
local notation "unitH(" A ")" => algebraMap A Ht(A)
local notation "H" => algebraMap S Habiro h

section

private theorem quotient_nontrivial {n : ℕ} {A : Type} [CommRing A] [Nontrivial A]
    [Module.Flat ℤ A] (U : ToricPresentation n (S ⊗[ℤ] A)) :
    Nontrivial (U.toPresentation.T 1) := by
  let e : S ⊗[ℤ] A →+* A :=
    (Algebra.TensorProduct.lift (Polynomial.aeval (1 : A)) (AlgHom.id ℤ A)
      (fun _ _ => Commute.all _ _)).toRingHom
  let f := e.comp U.ε.toRingHom
  have ha : U.toPresentation.a ^ 1 ≤ RingHom.ker f := by
    rw [pow_one, Presentation.a]
    refine sup_le (fun p hp => RingHom.mem_ker.mpr
      ((congrArg e (RingHom.mem_ker.mp hp)).trans (map_zero _)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr ?_)))
    change e (U.ε (algebraMap S P[n] h)) = 0
    rw [AlgHom.commutes]
    simp only [e, h, Algebra.TensorProduct.algebraMap_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.lift_tmul, Algebra.algebraMap_self,
      RingHom.id_apply, map_sub, Polynomial.aeval_X, map_one, mul_one, sub_self]
  let q := Ideal.Quotient.lift _ f (fun _ hx => RingHom.mem_ker.mp (ha hx))
  let inc : A →ₐ[ℤ] ℚ ⊗[ℤ] A := Algebra.TensorProduct.includeRight
  have hinj : Function.Injective inc := Module.Flat.tensorProduct_mk_injective ℤ A ℚ
  have : Nontrivial (ℚ ⊗[ℤ] A) := hinj.nontrivial
  let g : U.toPresentation.T 1 →ₐ[ℚ] ℚ ⊗[ℤ] A :=
    AlgHom.liftEquiv ℤ ℚ _ _ (inc.comp q.toIntAlgHom)
  exact g.toRingHom.domain_nontrivial

open scoped Pointwise in
private theorem stage_not_unit {n : ℕ} {A : Type} [CommRing A] [Nontrivial A]
    [Module.Flat ℤ A] (U : ToricPresentation n (S ⊗[ℤ] A)) (x : U.habiroEnvelope) :
    algebraMap Habiro U.habiroEnvelope H * x ≠ 1 := by
  have := quotient_nontrivial U
  let B := U.toAmbient.Bf U.J
  let L := U.fractional
  let t := algebraMap P[n] B (algebraMap S P[n] h)
  let π : U.habiroEnvelope →+* B ⧸ L.H 3 :=
    (Pi.evalRingHom _ 3).comp L.HSystem.limit.subtype
  have hker : L.H 3 ≤ RingHom.ker (L.tau 1) :=
    fun _ hx => Submodule.smul_le_self_of_tower _ (L.F 1) (L.H_three_le_G 1 hx)
  let e := Ideal.Quotient.lift _ (L.tau 1) (fun _ hx => RingHom.mem_ker.mp (hker hx))
  have hz : e (π (algebraMap Habiro U.habiroEnvelope H)) = 0 := by
    rw [← U.toHabiroEnvelope_algebraMap]
    change L.tau 1 t = 0
    rw [show L.tau 1 t = U.toPresentation.toT 1 (algebraMap S P[n] h) from L.tau_coeff _ _]
    have hh : algebraMap S P[n] h ∈ U.toPresentation.a ^ 1 := by
      rw [pow_one, Presentation.a]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    exact (congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ))
      (Ideal.Quotient.eq_zero_iff_mem.mpr hh)).trans (map_zero _)
  intro he
  have h' := congrArg (fun z => e (π z)) he
  rw [map_mul, map_mul, hz, zero_mul, map_one, map_one] at h'
  exact (zero_ne_one : (0 : U.toPresentation.T 1) ≠ 1) h'

private theorem nerve_not_unit (E : (smoothAlgebras R).FullSubcategory) [Nontrivial E.obj]
    (a : SimplexCategory) (x : N(E,a)) : algebraMap Habiro N(E,a) H * x ≠ 1 := by
  have := smooth_int F E
  obtain ⟨V, y, rfl⟩ := exists_representative F a x
  intro he
  let U := toric F V a
  have eq : (inclusion F V).app a (algebraMap Habiro U.habiroEnvelope H * y) =
      (inclusion F V).app a 1 := by
    erw [map_mul ((inclusion F V).app a).hom, AlgHom.commutes, map_one ((inclusion F V).app a).hom]
    exact he
  obtain ⟨Z, u, v, hZ⟩ := (inclusion_eq_iff F V V a _ _).mp eq
  let g := ((stages F E).map u).app a
  erw [map_mul g.hom, AlgHom.commutes, map_one (((stages F E).map v).app a).hom] at hZ
  exact stage_not_unit (toric F Z a) (g y) hZ

end

/-- The Taylor terms of a nonzero smooth algebra are nonzero. This
uses the first rational jet only to detect that h has no inverse. -/
theorem taylorTerm_nontrivial (E : (smoothAlgebras R).FullSubcategory) [Nontrivial E.obj]
    (a : SimplexCategory) : Nontrivial Ht(N(E,a)) := by
  refine ⟨1, 0, fun he => ?_⟩
  have hz := congrArg (AdicCompletion.evalOneₐ (taylorIdeal N(E,a))) he
  rw [map_one, map_zero] at hz
  have hm : (1 : N(E,a)) ∈ taylorIdeal N(E,a) := Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_one (Ideal.Quotient.mk _)).trans hz)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hm
  exact nerve_not_unit F E a x hx.symm

/-- Scaling a common coordinate is a ring endomorphism of the Taylor term. -/
def taylorShift (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) (i : Fin d) :
    Ht(N(E,a)) →+* Ht(N(E,a)) :=
  adicMap (CommAlgCat.ofHom (R := Habiro) (X := N(E,a)) (Y := N(E,a)) (nerveShift F E a i))

/-- The ring endomorphism agrees with the dilation of the connection. -/
theorem taylorShift_apply (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (x : Ht(N(E,a))) :
    taylorShift F E a i x = (termConnection F E a).dilation i x := by
  rw [termConnection_dilation]
  apply AdicCompletion.ext_evalₐ
  intro m
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (taylorIdeal N(E,a)) m x)
  unfold taylorShift
  let g : N(E,a) ⟶ N(E,a) := CommAlgCat.ofHom (nerveShift F E a i)
  exact (adicMap_eval g m x y hy.symm).trans
    (adicPartial_eval (nerveShift F E a i).toLinearMap m x y hy.symm).symm

/-- The Taylor scalings commute. -/
theorem taylorShift_commute (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i j : Fin d) : Function.Commute (taylorShift F E a i) (taylorShift F E a j) := by
  intro x
  erw [taylorShift_apply, taylorShift_apply, taylorShift_apply, taylorShift_apply,
    termConnection_dilation, termConnection_dilation, termConnection_dilation,
    termConnection_dilation]
  exact adicPartial_commute _ _ (nerveShift_commute F E a i j) x

/-- Differentiation also commutes with the other scalings after completion. -/
theorem taylorShift_partial (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i j : Fin d) (hij : i ≠ j) (x : Ht(N(E,a))) :
    adicPartial (nervePartial F E a i) (taylorShift F E a j x) =
      taylorShift F E a j (adicPartial (nervePartial F E a i) x) := by
  erw [taylorShift_apply, taylorShift_apply, termConnection_dilation, termConnection_dilation]
  exact adicPartial_commute (nervePartial F E a i) (nerveShift F E a j).toLinearMap
    (nervePartial_shift F E a i j hij) x

/-- Paper: Complete (I.3.5.4.2), p. 106. The completed common operator
kills every moving variable. -/
theorem taylorPartial_Y (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (j : Fin (a.len + 1)) (v : E.obj) :
    adicPartial (nervePartial F E a i) (unitH(N(E,a)) (nerveY F E a j v)) = 0 := by
  rw [adicPartial_of, nervePartial_Y, map_zero]

/-- The completed derivative of the actual framed coordinate equals one. -/
theorem taylorPartial_t (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) :
    adicPartial (nervePartial F E a i) (scalar F E a (F.lift.t i)) = 1 := by
  have hx : jacksonPolynomial i (MvPolynomial.X i) = 1 := by
    simpa only [pow_one, Nat.sub_self, pow_zero, qInt_eq_sum, Finset.sum_range_one,
      map_one, mul_one] using jacksonPolynomial_X_pow i 1
  rw [show scalar F E a (F.lift.t i) = _ from scalar_polynomial F E a (MvPolynomial.X i),
    adicPartial_of, nervePartial_polynomial, hx, map_one, map_one]

/-- Even a map of algebras sending a label to the value of the framed
coordinate does not identify their Taylor variables in a nonzero target. -/
theorem taylorMap_Y_ne_t [Nontrivial E'.obj] (f : E ⟶ E') (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : E.obj) (i : Fin d) :
    adicMap ((nerveMap F f).app a) (unitH(N(E,a)) (nerveY F E a j v)) ≠
      scalar F E' a (F.lift.t i) := by
  have := taylorTerm_nontrivial F E' a
  rw [adicMap_of, nerveMap_Y]
  intro he
  have hd := congrArg (adicPartial (nervePartial F E' a i)) he
  rw [taylorPartial_Y, taylorPartial_t] at hd
  exact zero_ne_one hd

end Masullo.ADII.Scholze.RelativeNerve
