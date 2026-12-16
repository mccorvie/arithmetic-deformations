module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Derivative
public import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.Connection

/-! Complete I.3.5.5.2, p. 109. The absolute differential of the ordered lift
minus the lift of the alternating differential. The identity holds even
before dividing out wedges containing two base differentials. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal Limits MvPolynomial
open Affine.ClassicalCech (complete completeMap)
open scoped Simplicial
open KaehlerDifferential
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
variable {E E' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," n "]" =>
  MvPolynomial (Fin (n + 1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" V "," n "]" => DividedPowerEnvelope.object (ordinary F V ⦋n⦌)
local notation "Ω[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential ℤ ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X[" E "," n "]" =>
  (Functor.obj (Functor.obj (specialNerve F) E) ⦋n⦌ : CommAlgCat R)

open Hab
variable (V : generators F E) (n : ℕ)
local notation "N[" E "," n "]" => (Functor.obj (nerve F E) ⦋n⦌ : CommAlgCat Habiro)
local notation "H[" V "," n "]" => ToricPresentation.habiroEnvelope (toric F V ⦋n⦌)

section

private theorem scalar_D (E : Sm) (t : A₀) :
    D ℤ E.obj (scalar F E t) =
      ∑ i, scalar F E (pderiv i t) • D ℤ E.obj (scalar F E (X i)) := by
  have hx (j : Fin d) : (∑ i, scalar F E (pderiv i (X j)) • D ℤ E.obj (scalar F E (X i))) =
      D ℤ E.obj (scalar F E (X j)) := by
    rw [Finset.sum_eq_single j, pderiv_X_self, map_one, one_smul]
    · intro i _ h
      rw [pderiv_X_of_ne h.symm, map_zero, zero_smul]
    · exact fun h => (h (Finset.mem_univ j)).elim
  induction t using MvPolynomial.induction_on with
  | C a =>
    have h : C a = a • (1 : A₀) := by
      simpa only [zsmul_one, Int.cast_id, map_one] using map_zsmul (C : ℤ →+* A₀) a 1
    simp only [pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]
    rw [h, map_zsmul, map_zsmul, map_one, Derivation.map_one_eq_zero, smul_zero]
  | add x y ha hb =>
    simp only [map_add, add_smul, Finset.sum_add_distrib, ha, hb]
  | mul_X x j ha =>
    rw [map_mul, Derivation.leibniz, ha]
    simp only [pderiv_mul, map_add, map_mul, add_smul, Finset.sum_add_distrib,
      mul_smul, ← Finset.smul_sum, hx]
    rw [add_comm]
    congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem d_simple {B : Type} [CommRing B] (b : B) (a : Fin n → B) :
    deRhamDifferential (A := ℤ) n (b • exteriorPower.ιMulti B n (fun i => D ℤ B (a i))) =
      leftWedge n (D ℤ B b) (exteriorPower.ιMulti B n (fun i => D ℤ B (a i))) := by
  have h := deRhamDifferential_smul_ιMulti_D (A := ℤ) (B := B) n (Fin.cons b a)
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  rw [h, leftWedge_ιMulti]
  apply congrArg (exteriorPower.ιMulti B (n+1))
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

private theorem d_ordered (E : Sm) (t : A₀) (a : Fin (n+1) → E.obj) :
    deRhamDifferential (A := ℤ) n (scalar F E t • ordered n E a) =
      scalar F E t • deRhamDifferential (A := ℤ) n (ordered n E a) +
        ∑ i, leftWedge n (D ℤ E.obj (scalar F E (X i)))
          (scalar F E (pderiv i t) • ordered n E a) := by
  rw [ordered, ← mul_smul, d_simple, d_simple, Derivation.leibniz, map_add,
    LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    scalar_D]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)

end

/-- The coface acting on the actual quotient before normalization. -/
@[expose] def face (E : Sm) (j : Fin (n+2)) : X[E,n] →+* X[E,n+1] :=
  (((specialNerve F).obj E).δ j).hom.toRingHom

theorem face_tensor (j : Fin (n+2)) (t : A₀) (w : Fin (n+1) → MvPolynomial V.val ℤ) :
    face F n E j (stageι F ⦋n⦌ V (tensor F V n t w)) =
      stageι F ⦋n+1⦌ V (tensor F V (n+1) t (j.insertNth 1 w)) := by
  refine (stageι_simplex F V (SimplexCategory.δ j) _).trans ?_
  apply congrArg (stageι F ⦋n+1⦌ V)
  let g := ordinaryMap F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ j)
  change completeMap g _ = _
  erw [tensor, tensor, completeMap_coefficient, map_mul, map_prod]
  let r := rename₀ F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ j)
  apply congrArg (pdCoefficient F V ⦋n+1⦌)
  rw [show r (C t) = C t from rename_C _ _, Fin.prod_univ_succAbove _ j,
    Fin.insertNth_apply_same, map_one, one_mul]
  apply congrArg (C t * ·)
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.insertNth_apply_succAbove]
  suffices h : r.toRingHom.comp (block A₀ i) =
      (block A₀ (j.succAbove i) : MvPolynomial V.val ℤ →+* _) from RingHom.congr_fun h (w i)
  apply MvPolynomial.ringHom_ext'
  · exact RingHom.ext_int _ _
  · intro v
    simp only [r, rename₀, block, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, rename_X, eval₂Hom_X']
    rfl

private theorem absolute_face_level (j : Fin (n+2)) (x y : complete O[V,n])
    (h : readLevel O[V,n] (2^(n+1)) x = readLevel O[V,n] (2^(n+1)) y) :
    absolute F (n+1) E (face F n E j (stageι F ⦋n⦌ V x)) =
      absolute F (n+1) E (face F n E j (stageι F ⦋n⦌ V y)) := by
  refine (congrArg (absolute F (n+1) E) (stageι_simplex F V (SimplexCategory.δ j) x)).trans ?_
  refine Eq.trans ?_ (congrArg (absolute F (n+1) E) (stageι_simplex F V (SimplexCategory.δ j) y)).symm
  exact absolute_level F V (n+1) _ _ (readLevel_map
    (ordinaryMap F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ j)) h)

private theorem absolute_face_zero_tensor (t : A₀) (w : Fin (n+1) → MvPolynomial V.val ℤ) :
    absolute F (n+1) E (face F n E 0 (stageι F ⦋n⦌ V (tensor F V n t w))) =
      scalar F E t • deRhamDifferential (A := ℤ) n (ordered n E (fun i => label F V (w i))) := by
  rw [face_tensor, absolute_tensor, ordered, Fin.insertNth_zero', Fin.cons_zero, map_one, one_smul]
  exact congrArg (scalar F E t • ·)
    (deRhamDifferential_smul_ιMulti_D (A := ℤ) n (fun i => label F V (w i))).symm

theorem absolute_face_succ (E : Sm) (j : Fin (n+1)) (z : X[E,n]) :
    absolute F (n+1) E (face F n E j.succ z) = 0 := by
  obtain ⟨V,x,rfl⟩ := exists_stage F ⦋n⦌ z
  refine tensor_ext F V n (abs_regular F E (n+1))
    ((absolute F (n+1) E).comp ((face F n E j.succ).comp (stageι F ⦋n⦌ V)).toAddMonoidHom)
    0 (2^(n+1)) (absolute_face_level F V n j.succ) (fun _ _ _ => rfl) ?_ x
  intro t w
  change absolute F (n+1) E (face F n E j.succ (stageι F ⦋n⦌ V (tensor F V n t w))) = 0
  rw [face_tensor, absolute_tensor, ordered]
  refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ ?_)
  apply AlternatingMap.map_coord_zero _ j
  rw [Fin.insertNth_apply_same, map_one, Derivation.map_one_eq_zero]


/-- Left multiplication by the pullback of the ith coordinate differential. -/
@[expose] def dt (E : Sm) (i : Fin d) : Ω[E,n] →ₗ[E.obj] Ω[E,n+1] :=
  leftWedge n (D ℤ E.obj (scalar F E (X i)))

/-- Base-first formula for the zeroth coface on completed cochains. -/
theorem absolute_face_zero (E : Sm) (z : X[E,n]) :
    deRhamDifferential (A := ℤ) n (absolute F n E z) =
      absolute F (n+1) E (face F n E 0 z) +
        ∑ i, dt F n E i (absolute F n E (derivative F n E i z)) := by
  obtain ⟨V,x,rfl⟩ := exists_stage F ⦋n⦌ z
  let f := (deRhamDifferential (A := ℤ) (B := E.obj) n).toAddMonoidHom.comp (absolute F n E)
  let g := (absolute F (n+1) E).comp (face F n E 0).toAddMonoidHom
  let r (i : Fin d) := (dt F n E i).toAddMonoidHom.comp
    ((absolute F n E).comp (derivative F n E i))
  have e (a : X[E,n]) : (g + ∑ i, r i) a =
      absolute F (n+1) E (face F n E 0 a) +
        ∑ i, dt F n E i (absolute F n E (derivative F n E i a)) := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply]
    rfl
  refine Eq.trans ?_ (e _)
  refine derivative_ext F V n (abs_regular F E (n+1)) f (g + ∑ i, r i) (2^(n+1)) ?_ ?_ x
  · intro x y h hd
    have hl := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_succ n)
    have hf := congrArg (deRhamDifferential (A := ℤ) n)
      (absolute_level F V n _ _ (readLevel_mono hl h))
    have hr (i : Fin d) :
        dt F n E i (absolute F n E (derivative F n E i (stageι F ⦋n⦌ V
          (stageSpecialize F V ⦋n⦌ x)))) =
        dt F n E i (absolute F n E (derivative F n E i (stageι F ⦋n⦌ V
          (stageSpecialize F V ⦋n⦌ y)))) := by
      rw [derivative_stage, derivative_stage]
      exact congrArg _ (absolute_level F V n _ _ (readLevel_mono hl (hd i)))
    rw [e, e, absolute_face_level F V n 0 _ _ h, Finset.sum_congr rfl (fun i _ => hr i)]
    exact iff_of_eq (congrArg (· = _) hf)
  · intro t w
    rw [e, absolute_face_zero_tensor]
    simp only [f, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, derivative_tensor,
      absolute_tensor]
    exact d_ordered F n E t (fun i => label F V (w i))

open AlgebraicTopology
local notation "K[" E "]" =>
  (Functor.obj (alternatingCofaceMapComplex (ModuleCat R : Type 1)) (Functor.obj (specialModules F) E))


private theorem alt_apply {A : Type} [CommRing A] (X : CosimplicialObject (ModuleCat.{0} A))
    (q : ℕ) (z : X.obj ⦋q⦌) :
    ((alternatingCofaceMapComplex _).obj X).d q (q+1) z =
      ∑ i : Fin (q+2), (-1 : ℤ)^i.val • (X.δ i z) := by
  rw [show ((alternatingCofaceMapComplex _).obj X).d q (q+1) =
    AlternatingCofaceMapComplex.objD X q from
      CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) q]
  change (AlternatingCofaceMapComplex.objD X q).hom z = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private theorem alternating (E : Sm) (z : X[E,n]) :
    K[E].d n (n+1) z = (∑ j : Fin (n+2), (-1 : ℤ)^j.val • face F n E j z : X[E,n+1]) :=
  alt_apply ((specialModules F).obj E) n z
/-- Paper: Complete Corollary I.3.5.5.2, p. 109. On the entire alternating
complex of the special fibre, the defect of the absolute lift is the sum
of the base one-forms on the left wedged with the lifted reduced operators.
All terms use the same presentation colimit and the same graded lift. -/
theorem absolute_d (E : Sm) (z : X[E,n]) :
    deRhamDifferential (A := ℤ) n (absolute F n E z) =
      absolute F (n+1) E (K[E].d n (n+1) z) +
        ∑ i, dt F n E i (absolute F n E (derivative F n E i z)) := by
  refine (absolute_face_zero F n E z).trans ?_
  apply congrArg (· + _)
  refine Eq.trans ?_ (congrArg (absolute F (n+1) E) (alternating F n E z)).symm
  rw [map_sum, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rw [Fin.val_zero, pow_zero, one_zsmul]
  · intro i _
    rw [map_zsmul, absolute_face_succ, smul_zero]

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. On a cocycle the differential
of the lift is already in the first step of the base filtration. -/
theorem absolute_cycle (E : Sm) (z : X[E,n]) (hz : K[E].d n (n+1) z = 0) :
    deRhamDifferential (A := ℤ) n (absolute F n E z) =
      ∑ i, dt F n E i (absolute F n E (derivative F n E i z)) := by
  have h : (K[E].d n (n+1) z : X[E,n+1]) = 0 := hz
  erw [absolute_d, h, map_zero, zero_add]

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
