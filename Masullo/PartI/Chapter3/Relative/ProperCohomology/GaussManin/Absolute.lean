module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Cochain
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Envelope
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-! Complete I.3.5.5.2, p. 109. Lift the ordered comparison directly from the
relative polynomial nerve to absolute forms. Positive slots differentiate the
moving labels over ℤ and leave the common block in the coefficient. -/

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

section Polynomials

variable {I J : Type} [Fintype I] {A : Type} [CommRing A]

/-- Insert an integral polynomial into one moving slot. -/
@[expose] def block (A : Type) [CommRing A] (i : I) :
    MvPolynomial J ℤ →+* MvPolynomial (I × J) A :=
  eval₂Hom (algebraMap ℤ _) (fun j => X (i,j))

theorem block_induction (P : MvPolynomial (I × J) A → Prop)
    (ha : ∀ p q, P p → P q → P (p+q))
    (hw : ∀ t : A, ∀ w : I → MvPolynomial J ℤ, P (C t * ∏ i, block A i (w i)))
    (x : MvPolynomial (I × J) A) : P x := by
  classical
  suffices ∀ t : A, ∀ w : I → MvPolynomial J ℤ, P (C t * (∏ i, block A i (w i)) * x) by
    simpa using this 1 (fun _ => 1)
  induction x using MvPolynomial.induction_on with
  | C a =>
    intro t w
    rw [mul_right_comm, ← map_mul]
    exact hw _ _
  | add p q h k =>
    intro t w
    rw [mul_add]
    exact ha _ _ (h _ _) (k _ _)
  | mul_X p j h =>
    intro t w
    let u := Function.update w j.1 (w j.1 * X j.2)
    have e : (∏ i, block A i (u i)) = (∏ i, block A i (w i)) * X j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j.1),
        ← Finset.mul_prod_erase _ (fun i => block A i (w i)) (Finset.mem_univ j.1)]
      have he : (∏ i ∈ Finset.univ.erase j.1, block A i (u i)) =
          ∏ i ∈ Finset.univ.erase j.1, block A i (w i) :=
        Finset.prod_congr rfl fun i hi => congrArg _ (Function.update_of_ne
          (Finset.mem_erase.mp hi).1 _ _)
      rw [he, show u j.1 = _ from Function.update_self _ _ _, map_mul,
        show block A j.1 (X j.2) = X j from eval₂Hom_X' _ _ _, mul_right_comm]
    specialize h t u
    rw [e, ← mul_assoc, mul_right_comm, mul_assoc] at h
    exact h

end Polynomials

variable (V : generators F E) (n : ℕ)

/-- A polynomial tensor with all base coefficients collected out front. -/
@[expose] def tensor (t : A₀) (w : Fin (n+1) → MvPolynomial V.val ℤ) :
    complete O[V,n] :=
  pdCoefficient F V ⦋n⦌ (C t * ∏ i, block A₀ i (w i))

theorem tensor_ext {M : Type} [AddCommGroup M]
    (ht : ∀ m : ℕ, m ≠ 0 → IsSMulRegular M m)
    (f g : complete O[V,n] →+ M) (k : ℕ)
    (hf : ∀ x y, readLevel O[V,n] k x = readLevel O[V,n] k y → f x = f y)
    (hg : ∀ x y, readLevel O[V,n] k x = readLevel O[V,n] k y → g x = g y)
    (hw : ∀ t w, f (tensor F V n t w) = g (tensor F V n t w)) (x : complete O[V,n]) :
    f x = g x := by
  let j : O[V,n] →+* complete O[V,n] := (pdSystem O[V,n].dividedPowers).of
  have ha (a : B[V,n]) : f (pdCoefficient F V ⦋n⦌ a) = g (pdCoefficient F V ⦋n⦌ a) := by
    refine block_induction (fun p : B[V,n] => f (pdCoefficient F V ⦋n⦌ p) = g (pdCoefficient F V ⦋n⦌ p)) ?_ hw a
    intro p q h k
    rw [map_add, map_add, map_add, h, k]
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (readLevel O[V,n] k x)
  refine (hf x (j z) hz.symm).trans (Eq.trans ?_ (hg (j z) x hz))
  obtain ⟨m,hm,a,he⟩ := ADIV.PrimeComparison.crystallineEnvelope_multiple (ordinary F V ⦋n⦌) z
  specialize ha a
  change f (j ((ordinary F V ⦋n⦌).algebraMap.toRingHom a)) =
    g (j ((ordinary F V ⦋n⦌).algebraMap.toRingHom a)) at ha
  rw [he, map_nsmul, map_nsmul, map_nsmul] at ha
  exact ht m hm ha


include F in
theorem regular (E : Sm) (m : ℕ) :
    IsSMulRegular E.obj (m.factorial : E.obj) := by
  have := smooth_int F E
  rw [← map_natCast (algebraMap ℤ E.obj), isSMulRegular_algebraMap_iff]
  exact Module.Flat.isSMulRegular_of_isRegular
    (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))

include F in
theorem abs_regular (E : Sm) (n m : ℕ) (hm : m ≠ 0) : IsSMulRegular Ω[E,n] m := by
  have := smooth_int F E
  have : Module.Projective E.obj Ω[E,n] := exteriorPower.instProjective n
  have : Module.Flat E.obj Ω[E,n] := Module.Flat.of_projective
  have : Module.Flat ℤ Ω[E,n] := Module.Flat.trans ℤ E.obj _
  have h : IsSMulRegular Ω[E,n] (m : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm))
  intro x y e
  apply h
  simpa only [Nat.cast_smul_eq_nsmul] using e

/-- The common coefficient of a tensor evaluated in the smooth algebra. -/
@[expose] def scalar (E : Sm) : A₀ →+* E.obj :=
  (algebraMap R E.obj).comp F.x.toRingHom

/-- Evaluate an integral polynomial on labels. -/
@[expose] def label : MvPolynomial V.val ℤ →+* E.obj :=
  eval₂Hom (algebraMap ℤ _) (fun j => j.val)

open TauCeti

private theorem stageJet {T : Type} [CommRing T] [Algebra E.obj T] (p : T →+* E.obj)
    (v : Fin (n+1) → E.obj →+* T) (ht : ∀ k : ℕ, IsSMulRegular T (k.factorial : T))
    (hp : RingHom.ker p ^ (2^n) = ⊥) (hb : ∀ x, p (algebraMap E.obj T x) = x)
    (hv : ∀ i x, p (v i x) = x)
    (hi : ∀ i x, v i x - algebraMap E.obj T x ∈ factorialDvdPowIdeal T) :
    ∃ g : complete O[V,n] →+* T,
      (∀ t w, g (tensor F V n t w) =
        algebraMap E.obj T (scalar F E t) * ∏ i, v i (label F V (w i))) ∧
      ∀ z z', readLevel O[V,n] (2^n) z = readLevel O[V,n] (2^n) z' → g z = g z' := by
  let b := algebraMap E.obj T
  let I := RingHom.ker p ⊓ factorialDvdPowIdeal T
  let r : B[V,n] →+* T := eval₂Hom (b.comp (scalar F E)) (fun j => v j.1 j.2.val)
  let q := Ideal.Quotient.mk I
  have e : q.comp r = (q.comp b).comp (evaluation₀ F V ⦋n⦌) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      simp only [r, evaluation₀, RingHom.comp_apply, eval₂Hom_C, scalar]
    · rintro ⟨j,a⟩
      simp only [r, evaluation₀, RingHom.comp_apply, eval₂Hom_X']
      exact Ideal.Quotient.eq.mpr ⟨RingHom.mem_ker.mpr
        (by rw [map_sub, hv, hb, sub_self]), hi _ _⟩
  have h : (RingHom.ker (evaluation₀ F V ⦋n⦌)).map r ≤ I := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    change r x ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (RingHom.congr_fun e x).trans
      ((congrArg (q.comp b) (RingHom.mem_ker.mp hx)).trans (map_zero _))
  obtain ⟨u,hu,-⟩ := ordinary_lift_unique F V ⦋n⦌
    (DividedPowerRing.of T I (jetPowers p ht (regular F E))) r h
  have hn : I ^ (2^n) = ⊥ := bot_unique ((Ideal.pow_right_mono inf_le_left _).trans hp.le)
  obtain ⟨g,hg,hc⟩ := complete_lift u ht hn
  refine ⟨g, fun t w => ?_, hc⟩
  refine (hg _).trans ((hu _).trans ?_)
  have hr (i : Fin (n+1)) : r.comp (block A₀ i) = (v i).comp (label F V) := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro a
      simp only [r, label, block, RingHom.comp_apply, eval₂Hom_X']
  rw [map_mul, map_prod, show r (C t) = b (scalar F E t) from eval₂Hom_C _ _ _]
  exact congrArg (b (scalar F E t) * ·) (Finset.prod_congr rfl fun i _ =>
    RingHom.congr_fun (hr i) (w i))


/-- Restriction of a moving polynomial, allowing identification of labels. -/
@[expose] def relabel (f : E ⟶ E') (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) :
    MvPolynomial V.val ℤ →ₐ[ℤ] MvPolynomial W.val ℤ :=
  rename (fun v => ⟨f.hom.hom v.val, hw _ v.property⟩)

theorem label_relabel (f : E ⟶ E') (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (x : MvPolynomial V.val ℤ) :
    label F W (relabel F V f W hw x) = f.hom.hom (label F V x) := by
  suffices h : (label F W).comp (relabel F V f W hw).toRingHom =
      f.hom.hom.toRingHom.comp (label F V) from RingHom.congr_fun h x
  apply MvPolynomial.ringHom_ext'
  · exact RingHom.ext_int _ _
  · intro v
    simp only [relabel, label, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, rename_X, eval₂Hom_X']

theorem tensor_map (f : E ⟶ E') (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (t : A₀) (w : Fin (n+1) → MvPolynomial V.val ℤ) :
    completeMap (ordinaryMap F f V W hw (𝟙 ⦋n⦌)) (tensor F V n t w) =
      tensor F W n t (fun i => relabel F V f W hw (w i)) := by
  rw [tensor, tensor, completeMap_coefficient, map_mul, map_prod]
  let r := rename₀ F f V W hw (𝟙 ⦋n⦌)
  apply congrArg (pdCoefficient F W ⦋n⦌)
  rw [show r (C t) = C t from rename_C _ _]
  apply congrArg (C t * ·)
  apply Finset.prod_congr rfl
  intro i _
  suffices h : r.toRingHom.comp (block A₀ i) =
      (block A₀ i).comp (relabel F V f W hw).toRingHom from RingHom.congr_fun h (w i)
  apply MvPolynomial.ringHom_ext'
  · exact RingHom.ext_int _ _
  · intro v
    simp only [r, rename₀, block, relabel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, rename_X, eval₂Hom_X']
    rfl

/-- Absolute ordered differential of a tensor of labels. -/
@[expose] def ordered (E : Sm) (a : Fin (n+1) → E.obj) : Ω[E,n] :=
  a 0 • exteriorPower.ιMulti E.obj n (fun i => D ℤ E.obj (a i.succ))

private theorem exists_stageForm :
    ∃ g : complete O[V,n] →+ Ω[E,n],
      (∀ t w, g (tensor F V n t w) =
        scalar F E t • ordered n E (fun i => label F V (w i))) ∧
      ∀ z z', readLevel O[V,n] (2^n) z = readLevel O[V,n] (2^n) z' → g z = g z' := by
  have := smooth_int F E
  obtain ⟨T, _, _, _, _, p, v, l, hp, hp₀, hpv, ht, hv, hl⟩ :=
    Jets.augmented ℤ E.obj (fun k => IsSMulRegular.of_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))) n
  let u : Fin (n+1) → E.obj →+* T := Fin.cons (algebraMap E.obj T) (fun i => (v i).toRingHom)
  have hu (i : Fin (n+1)) (x : E.obj) : p (u i x) = x ∧
      u i x - algebraMap E.obj T x ∈ factorialDvdPowIdeal T := by
    cases i using Fin.cases with
    | zero =>
      refine ⟨hp₀ x, ?_⟩
      change algebraMap E.obj T x - algebraMap E.obj T x ∈ _
      rw [sub_self]
      exact Ideal.zero_mem _
    | succ i => exact ⟨hpv i x, hv i x⟩
  obtain ⟨g,hg,hc⟩ := stageJet F V n p u ht hp hp₀ (fun i x => (hu i x).1) (fun i x => (hu i x).2)
  refine ⟨l.toAddMonoidHom.comp g.toAddMonoidHom, fun t w => ?_,
    fun x y h => congrArg l (hc x y h)⟩
  change l (g _) = _
  rw [hg, Fin.prod_univ_succ, ← Algebra.smul_def, map_smul]
  change _ • l (algebraMap E.obj T (label F V (w 0)) * ∏ i, v i (label F V (w i.succ))) = _
  rw [← Algebra.smul_def, map_smul, hl (fun i => label F V (w i.succ))]
  rfl


section Colimit

private def stageForm := (exists_stageForm F V n).choose

private theorem stageForm_tensors (t : A₀) (w : Fin (n+1) → MvPolynomial V.val ℤ) :
    stageForm F V n (tensor F V n t w) =
      scalar F E t • ordered n E (fun i => label F V (w i)) :=
  (exists_stageForm F V n).choose_spec.1 t w

private theorem transition {V W : generators F E} (u : V ⟶ W)
    (x : complete O[V,n]) :
    stageForm F W n ((pdStages F E ⦋n⦌).map u x) = stageForm F V n x := by
  let hw : ∀ v ∈ V.val, v ∈ W.val := fun _ h => leOfHom u h
  let g := ordinaryMap F (𝟙 E) V W hw (𝟙 ⦋n⦌)
  refine tensor_ext F V n (abs_regular F E n)
    ((stageForm F W n).comp (completeMap g).hom.toRingHom.toAddMonoidHom)
    (stageForm F V n) (2^n) (fun x y e =>
      (exists_stageForm F W n).choose_spec.2 _ _ (readLevel_map g e))
    (exists_stageForm F V n).choose_spec.2 ?_ x
  intro t w
  change stageForm F W n (completeMap g (tensor F V n t w)) = _
  erw [tensor_map F V n (𝟙 E) W hw, stageForm_tensors, stageForm_tensors]
  exact congrArg (fun a => scalar F E t • ordered n E a)
    (funext fun i => label_relabel F V (𝟙 E) W hw (w i))

private theorem exists_absolute (E : Sm) :
    ∃ g : X[E,n] →+ Ω[E,n], ∀ V : generators F E, ∀ z,
      g (stageι F ⦋n⦌ V z) = stageForm F V n z := by
  let := generators_filtered F E
  let U := forget₂ CommRingCat.{0} RingCat.{0} ⋙ forget₂ RingCat.{0} AddCommGrpCat.{0}
  let hc := isColimitOfPreserves U (colimit.isColimit (pdStages F E ⦋n⦌))
  let c : Cocone (pdStages F E ⦋n⦌ ⋙ U) :=
    { pt := AddCommGrpCat.of Ω[E,n]
      ι :=
        { app := fun V => AddCommGrpCat.ofHom (stageForm F V n)
          naturality := fun _ _ u => AddCommGrpCat.ext (transition F n u) } }
  refine ⟨(hc.desc c).hom.comp (toPD F E ⦋n⦌).toRingHom.toAddMonoidHom, fun V z => ?_⟩
  exact (congrArg (hc.desc c) (toPD_stageι F ⦋n⦌ V z)).trans
    (ConcreteCategory.congr_hom (hc.fac c V) z)

/-- Paper: Complete I.3.5.5.2, p. 109. The graded absolute lift on the
special fibre before normalization. It descends from all finite presentations. -/
def absolute (E : Sm) : X[E,n] →+ Ω[E,n] :=
  (exists_absolute F n E).choose

theorem absolute_tensor (t : A₀) (w : Fin (n+1) → MvPolynomial V.val ℤ) :
    absolute F n E (stageι F ⦋n⦌ V (tensor F V n t w)) =
      scalar F E t • ordered n E (fun i => label F V (w i)) :=
  ((exists_absolute F n E).choose_spec V _).trans (stageForm_tensors F V n t w)

theorem absolute_level (x y : complete O[V,n])
    (h : readLevel O[V,n] (2^n) x = readLevel O[V,n] (2^n) y) :
    absolute F n E (stageι F ⦋n⦌ V x) = absolute F n E (stageι F ⦋n⦌ V y) :=
  ((exists_absolute F n E).choose_spec V x).trans
    (((exists_stageForm F V n).choose_spec.2 x y h).trans
      ((exists_absolute F n E).choose_spec V y).symm)

end Colimit

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
