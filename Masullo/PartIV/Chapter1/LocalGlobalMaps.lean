module

public import Masullo.PartIV.Chapter1.LocalGlobalDescent
public import Masullo.PartIV.Chapter1.LocalGlobalCoordinates
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Masullo.PartIV.Chapter1.LocalGlobalMaps_Imports

/-! Complete §IV.1.7 (2026-12-13), scalar monodromy and Proposition IV.1.7.1.1, pp. 394–395. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalGlobalComparison

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped CategoryTheory.PreGaloisCategory TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "Gk" => Gal(AlgebraicClosure k / k)
local notation "Gab" => Field.absoluteGaloisGroupAbelianization E
local notation "Ehat" => ScalarGlobalCFT.Hat Eˣ
local notation "ΠB" => Gal((maximalUnramifiedExtension H) / H)

open ScalarGlobalCFT

section Monodromy

local notation "Index" => { N : OpenNormalSubgroup Eˣ // N.toSubgroup.FiniteIndex }

/-- Paper: Complete IV.1.7.1, p. 394. A scalar torsor at a continuous
finite quotient. In the product algebra the pullback along a is evaluation
at a·r, encoding the left diagonal action ([a]x, ar). -/
structure ScalarCover (M : IntegralModel c) (N : Index) where
  Y : Cover M (Z D)
  split : ∀ U : X M (integral D),
    (Y.alg U).obj ≃ₐ[U.test.carrier] (Eˣ ⧸ N.val.toSubgroup → U.test.carrier)
  diagonal : ∀ {U W : X M (integral D)} (f : LocalCompletion.Arrow (Z D) U W)
    (t : (Y.alg U).obj) (r : Eˣ ⧸ N.val.toSubgroup),
    split W (Y.pull f t) r = f.φ.toRingHom (split U t (QuotientGroup.mk f.a * r))

section

@[reducible] private def splitFamily (M : IntegralModel c) (N : Index) : Family M (Z D) where
  alg U :=
    let := N.property
    CommAlgCat.FiniteEtale.of U.test.carrier ((Eˣ ⧸ N.val.toSubgroup) → U.test.carrier)
  pull {_U _W} f :=
    RingHom.pi fun r ↦ f.φ.toRingHom.comp (Pi.evalRingHom _ (QuotientGroup.mk f.a * r))

private theorem splitFamily_pull (N : Index) {U W : X M (integral D)}
    (f : LocalCompletion.Arrow (Z D) U W)
    (t : (Eˣ ⧸ N.val.toSubgroup) → U.test.carrier) (r : Eˣ ⧸ N.val.toSubgroup) :
    (splitFamily M N).pull f t r = f.φ.toRingHom (t (QuotientGroup.mk f.a * r)) := rfl

private theorem splitFamily_cartesian (N : Index) {U W : X M (integral D)}
    (f : LocalCompletion.Arrow (Z D) U W) :
    Cartesian (R := (splitFamily M N).alg U) (S := (splitFamily M N).alg W)
      f ((splitFamily M N).pull f) := by
  classical
  let : N.val.toSubgroup.FiniteIndex := N.property
  let := Fintype.ofFinite (Eˣ ⧸ N.val.toSubgroup)
  let := f.φ.toRingHom.toAlgebra
  let shift : (Eˣ ⧸ N.val.toSubgroup) ≃ (Eˣ ⧸ N.val.toSubgroup) :=
    Equiv.mulLeft (QuotientGroup.mk f.a)
  refine ⟨(Algebra.TensorProduct.piScalarRight U.test.carrier W.test.carrier
    W.test.carrier (Eˣ ⧸ N.val.toSubgroup)).trans (AlgEquiv.piCongrLeft' _ _ shift.symm), ?_⟩
  intro t
  funext r
  change (t (shift r)) • (1 : W.test.carrier) = f.φ.toRingHom (t (shift r))
  exact (Algebra.smul_def (t (shift r)) (1 : W.test.carrier)).trans (mul_one _)

private theorem splitFamily_continuous (N : Index) : (splitFamily M N).ContinuousAction := by
  intro U S t
  let := N.property
  let : DiscreteTopology (Eˣ ⧸ N.val.toSubgroup) :=
    QuotientGroup.discreteTopology N.val.toOpenSubgroup.isOpen'
  have htop : moduleTopology U.test.carrier ((Eˣ ⧸ N.val.toSubgroup) → U.test.carrier) =
      (inferInstance : TopologicalSpace ((Eˣ ⧸ N.val.toSubgroup) → U.test.carrier)) :=
    (eq_moduleTopology U.test.carrier ((Eˣ ⧸ N.val.toSubgroup) → U.test.carrier)).symm
  rw [htop]
  apply continuous_pi
  intro r
  let q : S.group → (Eˣ ⧸ N.val.toSubgroup) := fun a ↦ QuotientGroup.mk a.val.val * r
  have hval : Continuous (fun a : S.group ↦ (a.val.val : Eˣ)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hmk : Continuous (fun a : S.group ↦ (QuotientGroup.mk a.val.val :
      Eˣ ⧸ N.val.toSubgroup)) := QuotientGroup.continuous_mk.comp hval
  have hq : Continuous q := hmk.mul continuous_const
  apply continuous_iff_continuousAt.mpr
  intro a
  refine (S.continuous (t (q a))).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_discrete ({q a} : Set (Eˣ ⧸ N.val.toSubgroup))).preimage hq |>.mem_nhds
    (Set.mem_singleton (q a))] with b hb
  have h : q b = q a := Set.mem_singleton_iff.mp hb
  calc
    _ = (S.act b).φ.toRingHom (t (QuotientGroup.mk (S.act b).a * r)) :=
      splitFamily_pull N (S.act b) t r
    _ = (S.act b).φ.toRingHom (t (q a)) := by
      rw [S.scalar b]
      exact congrArg (fun i ↦ (S.act b).φ.toRingHom (t i)) h

end

/-- Paper: Complete IV.1.7.1, p. 394. Every such finite continuous scalar quotient gives a cover. -/
theorem scalarCover_nonempty (M : IntegralModel c) (N : Index) :
    Nonempty (ScalarCover M N) := by
  refine ⟨{ Y := ⟨splitFamily M N, splitFamily_cartesian N, ?_, ?_, splitFamily_continuous N⟩
            split := fun _ ↦ AlgEquiv.refl
            diagonal := fun f t r ↦ splitFamily_pull N f t r }⟩
  · intro U f ha hφ
    apply RingHom.ext
    intro t
    funext r
    change f.φ.toRingHom (t (QuotientGroup.mk f.a * r)) = t r
    rw [ha, QuotientGroup.mk_one, one_mul, hφ]
    rfl
  · intro U W T f h j ha hφ
    apply RingHom.ext
    intro t
    funext r
    simp only [RingHom.comp_apply, ha, QuotientGroup.mk_mul, mul_assoc, hφ]
    rfl

variable {A : ClosureData D} (p : Points M A)

/-- The integral geometric point underlying the chosen fibre functor. -/
@[expose] def closedPoint : Point M (Z D) := (p.pb.over (barToS D)).over (sToV D)

/-- Paper: Complete IV.1.7.1, p. 394. A sheet labelled r is evaluation
of the split algebra at r, followed by the specified point of the atlas. -/
@[expose] def IsSheet {N : Index} (R : ScalarCover M N) (x : p.integralFiber.obj R.Y)
    (r : Eˣ ⧸ N.val.toSubgroup) : Prop :=
  ∀ t : (R.Y.alg (closedPoint p).x).obj, (closedPoint p).value R.Y x t =
    algebraMap (closedPoint p).x.test.carrier (closedPoint p).Ω (R.split _ t r)

/-- Each sheet has exactly one point over the specified geometric point. -/
theorem sheet_existsUnique {N : Index} (R : ScalarCover M N) (r : Eˣ ⧸ N.val.toSubgroup) :
    ∃! x, IsSheet p R x r := by
  let z := closedPoint p
  let ev : (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω :=
    (Algebra.ofId z.x.test.carrier z.Ω).comp
      ((Pi.evalAlgHom z.x.test.carrier (fun _ ↦ z.x.test.carrier) r).comp
        (R.split z.x).toAlgHom)
  refine ⟨ev, ?_, ?_⟩
  · intro t
    rfl
  · intro y hy
    exact AlgHom.ext hy

section

private theorem algHom_pi_exists_eval {ι R L : Type*} [Finite ι] [CommRing R]
    [Field L] [Algebra R L] (f : (ι → R) →ₐ[R] L) :
    ∃ r, ∀ t, f t = algebraMap R L (t r) := by
  let P : PrimeSpectrum (ι → R) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  obtain ⟨r, Q, hQ⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq P
  refine ⟨r, fun t ↦ ?_⟩
  have hmem : t - algebraMap R (ι → R) (t r) ∈ P.asIdeal := by
    rw [← hQ]
    change (Pi.evalRingHom (fun _ : ι ↦ R) r) (t - algebraMap R (ι → R) (t r)) ∈ Q.asIdeal
    rw [map_sub]
    exact (sub_self (t r)).symm ▸ Q.asIdeal.zero_mem
  change f (t - algebraMap R (ι → R) (t r)) = 0 at hmem
  rwa [map_sub, f.commutes, sub_eq_zero] at hmem

private theorem sheet_labels_eq {N : Index} {R : ScalarCover M N}
    {x : p.integralFiber.obj R.Y} {r s : Eˣ ⧸ N.val.toSubgroup}
    (hr : IsSheet p R x r) (hs : IsSheet p R x s) : r = s := by
  classical
  by_contra h
  let t := (R.split (closedPoint p).x).symm
    (Pi.single r (1 : (closedPoint p).x.test.carrier))
  have he := (hr t).symm.trans (hs t)
  simp only [t, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h),
    map_one, map_zero] at he
  exact one_ne_zero he

private theorem sheet_label_exists {N : Index} (R : ScalarCover M N)
    (x : p.integralFiber.obj R.Y) : ∃ r, IsSheet p R x r := by
  let := N.property
  let z := closedPoint p
  let f : (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω := x
  obtain ⟨r, hr⟩ := algHom_pi_exists_eval (f.comp (R.split z.x).symm.toAlgHom)
  refine ⟨r, fun t ↦ ?_⟩
  calc
    (closedPoint p).value R.Y x t = f t := rfl
    _ = _ := by
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
        hr (R.split z.x t)

private def sheetLabel {N : Index} (R : ScalarCover M N) (x : p.integralFiber.obj R.Y) :
    Eˣ ⧸ N.val.toSubgroup := (sheet_label_exists p R x).choose

private theorem sheetLabel_spec {N : Index} (R : ScalarCover M N)
    (x : p.integralFiber.obj R.Y) : IsSheet p R x (sheetLabel p R x) :=
  (sheet_label_exists p R x).choose_spec

private theorem sheet_action_natural {N L : Index} (R : ScalarCover M N) (S : ScalarCover M L)
    (q : (Eˣ ⧸ N.val.toSubgroup) → (Eˣ ⧸ L.val.toSubgroup))
    (hq : ∀ (a : Eˣ) r, q (QuotientGroup.mk a * r) = QuotientGroup.mk a * q r)
    (γ : Aut p.integralFiber) {x : p.integralFiber.obj R.Y} {y : p.integralFiber.obj S.Y}
    {r : Eˣ ⧸ N.val.toSubgroup} (hx : IsSheet p R x r) (hy : IsSheet p S y (q r)) :
    sheetLabel p S (γ.asIso.hom.app S.Y y) = q (sheetLabel p R (γ.asIso.hom.app R.Y x)) := by
  let app (U : X M (integral D)) : (S.Y.alg U).obj →ₐ[U.test.carrier] (R.Y.alg U).obj :=
    (R.split U).symm.toAlgHom.comp
      (AlgHom.pi fun i ↦ (Pi.evalAlgHom U.test.carrier (fun _ ↦ U.test.carrier) (q i)).comp
        (S.split U).toAlgHom)
  have happ (U : X M (integral D)) (t : (S.Y.alg U).obj) (i : Eˣ ⧸ N.val.toSubgroup) :
      R.split U (app U t) i = S.split U t (q i) :=
    congrFun ((R.split U).apply_symm_apply _) i
  let f : R.Y ⟶ S.Y := ⟨app, fun {U W} a t ↦ by
    apply (R.split W).injective
    funext i
    calc
      _ = S.split W (S.Y.pull a t) (q i) := happ W _ i
      _ = a.φ.toRingHom (S.split U t (QuotientGroup.mk a.a * q i)) := S.diagonal a t (q i)
      _ = a.φ.toRingHom (R.split U (app U t) (QuotientGroup.mk a.a * i)) :=
        congrArg a.φ.toRingHom ((congrArg (S.split U t) (hq a.a i)).symm.trans (happ U t _).symm)
      _ = _ := (R.diagonal a (app U t) i).symm⟩
  have hmap (v : p.integralFiber.obj R.Y) {i : Eˣ ⧸ N.val.toSubgroup}
      (hi : IsSheet p R v i) : IsSheet p S (p.integralFiber.map f v) (q i) := by
    intro t
    calc
      (closedPoint p).value S.Y (p.integralFiber.map f v) t =
          (closedPoint p).value R.Y v (app (closedPoint p).x t) := rfl
      _ = _ := (hi _).trans (congrArg (algebraMap _ _) (happ _ t i))
  obtain ⟨z, _, hz⟩ := sheet_existsUnique p S (q r)
  have he : p.integralFiber.map f x = y := (hz _ (hmap x hx)).trans (hz _ hy).symm
  have hn := γ.asIso.hom.naturality_apply f x
  change γ.asIso.hom.app S.Y (p.integralFiber.map f x) =
    p.integralFiber.map f (γ.asIso.hom.app R.Y x) at hn
  rw [he] at hn
  apply sheet_labels_eq p (sheetLabel_spec p S _)
  rw [hn]
  exact hmap _ (sheetLabel_spec p R _)

end

/-- Paper: Complete IV.1.7.1, p. 394. All translation permutations together
determine a unique continuous scalar homomorphism. -/
theorem existsUnique_theta :
    ∃! θ : Aut p.integralFiber →ₜ* Ehat,
      ∀ (N : Index) (R : ScalarCover M N) γ x r, IsSheet p R x r →
        IsSheet p R (γ.asIso.hom.app R.Y x) ((θ γ).val N * r) := by
  let R (N : Index) : ScalarCover M N := (scalarCover_nonempty M N).some
  let x (N : Index) : p.integralFiber.obj (R N).Y :=
    (sheet_existsUnique p (R N) 1).exists.choose
  have hx (N : Index) : IsSheet p (R N) (x N) 1 :=
    (sheet_existsUnique p (R N) 1).exists.choose_spec
  let coord (γ : Aut p.integralFiber) (N : Index) :=
    sheetLabel p (R N) (γ.asIso.hom.app (R N).Y (x N))
  have htranslate (γ : Aut p.integralFiber) (N : Index) (S : ScalarCover M N)
      (y : p.integralFiber.obj S.Y) (r : Eˣ ⧸ N.val.toSubgroup) (hy : IsSheet p S y r) :
      IsSheet p S (γ.asIso.hom.app S.Y y) (coord γ N * r) := by
    rw [← sheet_action_natural p (R N) S (fun i ↦ i * r)
      (fun a i ↦ mul_assoc (QuotientGroup.mk a) i r) γ (hx N) (by simpa only [one_mul] using hy)]
    exact sheetLabel_spec p S _
  have hcompat (γ : Aut p.integralFiber) : coord γ ∈ (reductions Eˣ).range.topologicalClosure := by
    apply (mem_hat_iff Eˣ _).mpr
    intro N L h
    let q := QuotientGroup.map N.val.toSubgroup L.val.toSubgroup (MonoidHom.id Eˣ) h
    have hq (a : Eˣ) (r : Eˣ ⧸ N.val.toSubgroup) :
        q (QuotientGroup.mk a * r) = QuotientGroup.mk a * q r := map_mul q _ _
    exact (sheet_action_natural p (R N) (R L) q hq γ (hx N)
      (by simpa only [map_one] using hx L)).symm
  let θ : Aut p.integralFiber →ₜ* Ehat :=
    { toFun := fun γ ↦ ⟨coord γ, hcompat γ⟩
      map_one' := by
        apply Subtype.ext
        funext N
        exact sheet_labels_eq p (sheetLabel_spec p (R N) (x N)) (hx N)
      map_mul' := fun γ τ ↦ by
        apply Subtype.ext
        funext N
        have hy := sheetLabel_spec p (R N) (τ.asIso.hom.app (R N).Y (x N))
        exact sheet_labels_eq p (sheetLabel_spec p (R N) _)
          (htranslate γ N (R N) _ _ hy)
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro N
        have h : Continuous (PreGaloisCategory.autEmbedding p.integralFiber) :=
          continuous_induced_dom
        exact (continuous_of_discreteTopology (f := fun σ : Aut (p.integralFiber.obj (R N).Y) ↦
          sheetLabel p (R N) (σ.asIso.hom (x N)))).comp ((continuous_apply (R N).Y).comp h) }
  refine ⟨θ, fun N S γ y r hy ↦ htranslate γ N S y r hy, ?_⟩
  intro ψ hψ
  apply ContinuousMonoidHom.ext
  intro γ
  apply Subtype.ext
  funext N
  exact (mul_one ((ψ γ).val N)).symm.trans
    (sheet_labels_eq p (hψ N (R N) γ (x N) 1 (hx N)) (sheetLabel_spec p (R N) _))

/-- Paper: Complete IV.1.7.1, p. 394. Monodromy of the scalar torsor. -/
def theta : Aut p.integralFiber →ₜ* Ehat := (existsUnique_theta p).exists.choose

/-- Paper: Complete IV.1.7.1, p. 394. The N-component translates all sheets. -/
theorem theta_apply {N : Index} (R : ScalarCover M N) (γ : Aut p.integralFiber)
    (x : p.integralFiber.obj R.Y) (r : Eˣ ⧸ N.val.toSubgroup) (hx : IsSheet p R x r) :
    IsSheet p R (γ.asIso.hom.app R.Y x) ((theta p γ).val N * r) :=
  (existsUnique_theta p).exists.choose_spec N R γ x r hx

/-- Paper: Complete IV.1.7.2, p. 395. In the quotient ([a]x,r) represents
(x,a⁻¹r). This is the inverse substitution in the split section algebra. -/
theorem diagonal_inverse {N : Index} (R : ScalarCover M N)
    {U W : X M (integral D)} (f : LocalCompletion.Arrow (Z D) U W)
    (t : (R.Y.alg U).obj) (r : Eˣ ⧸ N.val.toSubgroup) :
    R.split W (R.Y.pull f t) ((QuotientGroup.mk f.a : Eˣ ⧸ N.val.toSubgroup)⁻¹ * r) =
      f.φ.toRingHom (R.split U t r) := by
  simpa only [mul_inv_cancel_left] using
    R.diagonal f t ((QuotientGroup.mk f.a : Eˣ ⧸ N.val.toSubgroup)⁻¹ * r)

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. Restrict to the
geometric generic fibre using both actual restriction homomorphisms. -/
@[expose] def thetaC : Aut p.pc.fiber →ₜ* Ehat :=
  (theta p).comp (p.fromη.comp p.fromC)

/-- Paper: Complete proof of Proposition IV.1.7.1.1, p. 395. Geometric
monodromy surjects by connectedness of the regular scalar covers. -/
theorem thetaC_surjective : Function.Surjective (thetaC p) := by sorry

/-- A nonconstant permutation on a regular cover comes from a geometric loop. -/
theorem scalarSheet_example :
    ∃ (N : Index) (R : ScalarCover M N) (γ : Aut p.pc.fiber) (x : p.integralFiber.obj R.Y),
      IsSheet p R x 1 ∧ (thetaC p γ).val N ≠ 1 ∧
      (p.fromη (p.fromC γ)).asIso.hom.app R.Y x ≠ x := by
  classical
  obtain ⟨π, hπ⟩ := TauCeti.normalizedValuation_surjective (K := E) (.ofAdd 1)
  let parity : Multiplicative ℤ →* ℤˣ :=
    { toFun := fun n ↦ (-1 : ℤˣ) ^ n.toAdd
      map_one' := zpow_zero _
      map_mul' := fun m n ↦ by simp only [toAdd_mul, zpow_add] }
  let χ : Eˣ →ₜ* ℤˣ := ⟨parity.comp (TauCeti.normalizedValuation E),
    (continuous_of_discreteTopology (f := parity)).comp (TauCeti.continuous_normalizedValuation E)⟩
  have hχ : χ π = -1 := by
    change (-1 : ℤˣ) ^ (TauCeti.normalizedValuation E π).toAdd = -1
    rw [hπ, toAdd_ofAdd, zpow_one]
  have hη : eta Eˣ π ≠ 1 := by
    intro h
    have he := lift_eta χ π
    rw [h, map_one, hχ] at he
    exact (by decide : (-1 : ℤˣ) ≠ 1) he.symm
  obtain ⟨N, hN⟩ : ∃ N : Index, (eta Eˣ π).val N ≠ 1 := by
    by_contra! h
    exact hη (Subtype.ext (funext h))
  obtain ⟨R⟩ := scalarCover_nonempty M N
  obtain ⟨γ, hγ⟩ := thetaC_surjective p (eta Eˣ π)
  obtain ⟨x, hx, _⟩ := sheet_existsUnique p R 1
  refine ⟨N, R, γ, x, hx, hγ.symm ▸ hN, ?_⟩
  intro hfix
  have hs := theta_apply p R (p.fromη (p.fromC γ)) x 1 hx
  rw [hfix, mul_one] at hs
  have he : (thetaC p γ).val N = 1 := sheet_labels_eq p hs hx
  exact hN (hγ ▸ he)

end Monodromy

section Coefficients

local notation "Hur" => (maximalUnramifiedExtension H)

/-- Paper: Complete IV.1.7.1, p. 394. Choose a prime of the maximal
unramified extension above w by a reduction to the algebraic closure of k. -/
structure Reduction (D : Place g) where
  red : 𝓞 Hur →+* AlgebraicClosure (IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers H))
  over : ∀ b : 𝓞 H, red (algebraMap (𝓞 H) (𝓞 Hur) b) =
    algebraMap (IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers H)) _
      (IsLocalRing.residue _ (algebraMap (𝓞 H) (D.w.w.adicCompletionIntegers H) b))

/-- A compatible geometric point above w exists. -/
theorem reduction_nonempty (D : Place g) : Nonempty (Reduction D) := by
  let v := D.w.w
  have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, hQ, hOver⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Hur) v.asIdeal
  let P := Q.comap (algebraMap (𝓞 H) (𝓞 Hur))
  have hP : P = v.asIdeal := hOver.over.symm
  have : P.IsMaximal := by rw [hP]; exact hmax
  let := Ideal.Quotient.field P
  let e := v.residueFieldEquivAdicCompletionIntegers (K := H)
  have hle : P ≤ v.asIdeal.comap (RingHom.id (𝓞 H)) := by
    rw [hP, Ideal.comap_id]
  let j : (𝓞 H ⧸ P) →+* IsLocalRing.ResidueField (v.adicCompletionIntegers H) :=
    e.toRingHom.comp (Ideal.quotientMap v.asIdeal (RingHom.id _) hle)
  let _ : Algebra (𝓞 H ⧸ P)
      (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers H))) :=
    ((algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers H)) _).comp j).toAlgebra
  let l : (𝓞 Hur ⧸ Q) →ₐ[𝓞 H ⧸ P]
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers H)) := IsAlgClosed.lift
  refine ⟨⟨l.toRingHom.comp (Ideal.Quotient.mk Q), fun b ↦ ?_⟩⟩
  calc
    _ = l (algebraMap (𝓞 H ⧸ P) (𝓞 Hur ⧸ Q) (Ideal.Quotient.mk P b)) := rfl
    _ = algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers H)) _
        (e (Ideal.Quotient.mk v.asIdeal b)) :=
      l.commutes (Ideal.Quotient.mk P b)
    _ = _ := congrArg (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers H)) _)
      (v.residueFieldEquivAdicCompletionIntegers_apply_mk b)

variable (w : Reduction D)

section

open Algebra.FormallyUnramified

-- A geometric point separates maps out of an unramified algebra into a domain.
private theorem unramified_maps_eq {R S B T : Type} [CommRing R] [CommRing S]
    [CommRing B] [IsDomain B] [CommRing T] [Nontrivial T]
    [Algebra R S] [Algebra R B] [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]
    (r : B →+* T) (f g : S →ₐ[R] B) (h : ∀ x, r (f x) = r (g x)) : f = g := by
  let := (r.comp (algebraMap R B)).toAlgebra
  let φ : B →ₐ[R] T := { r with commutes' := fun _ ↦ rfl }
  have he : φ.comp f = φ.comp g := AlgHom.ext h
  apply equalizerIdempotent_eq_one_iff.mp
  refine (isIdempotentElem_equalizerIdempotent f g).eq_zero_or_one.resolve_left fun h0 ↦ ?_
  have hm := map_equalizerIdempotent f g φ
  rw [h0, map_zero, he, equalizerIdempotent_self] at hm
  exact zero_ne_one hm

private theorem reduction_injective (σ τ : ΠB)
    (h : ∀ x : 𝓞 Hur, w.red (σ • x) = w.red (τ • x)) : σ = τ := by
  -- Test equality on each generator of the supremum defining the unramified field.
  let J := σ.toAlgHom.fieldEqualizer τ.toAlgHom
  suffices hJ : Hur ≤ IntermediateField.lift J from
    AlgEquiv.ext fun x ↦ (IntermediateField.mem_lift («E» := J) x).mp (hJ x.property)
  conv_lhs => rw [maximalUnramifiedExtension_def]
  refine iSup₂_le fun L hL ↦ ?_
  have hle : L ≤ Hur := by
    rw [maximalUnramifiedExtension_def]
    exact le_iSup₂_of_le L hL le_rfl
  obtain ⟨hfin, hu⟩ := hL
  let : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  have : Algebra.FormallyUnramified (𝓞 H) (𝓞 L) :=
    Algebra.formallyUnramified_iff_forall.mpr fun q ↦ by
      by_cases hq : q.asIdeal = ⊥
      · rw [show q = ⟨⊥, hq ▸ q.2⟩ from PrimeSpectrum.ext hq]
        exact Algebra.isUnramifiedAt_bot
      · exact hu ⟨q.asIdeal, q.2, hq⟩
  let i := IntermediateField.inclusion hle
  let j := RingOfIntegers.mapAlgHom i
  have he := unramified_maps_eq w.red ((RingOfIntegers.mapAlgHom σ).comp j)
    ((RingOfIntegers.mapAlgHom τ).comp j) (fun x ↦ h (j x))
  have he' (x : 𝓞 L) : σ (i (x : L)) = τ (i (x : L)) :=
    congrArg RingOfIntegers.val (AlgHom.congr_fun he x)
  intro x hx
  let y : L := ⟨x, hx⟩
  apply (IntermediateField.mem_lift («E» := J) (i y)).mpr
  refine (AlgHom.mem_fieldEqualizer _ _ _).mpr ?_
  obtain ⟨a, b, _, hy⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  rw [← hy, map_div₀, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (he' a) (he' b)

private theorem gal_eval_local {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] (x : L) :
    IsLocallyConstant (fun σ : Gal(L/K) ↦ σ x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ ↦ ?_
  filter_upwards [((stabilizer_isOpen_of_isIntegral (K := K) x).leftCoset σ).mem_nhds
    ⟨1, (MulAction.stabilizer Gal(L/K) x).one_mem, mul_one σ⟩] with τ hτ
  obtain ⟨u, hu, rfl⟩ := hτ
  exact congrArg σ (MulAction.mem_stabilizer_iff.mp hu)

private theorem reduction_continuous [TopologicalSpace (AlgebraicClosure k)] (x : 𝓞 Hur) :
    Continuous (fun σ : ΠB ↦ w.red (σ • x)) := by
  apply IsLocallyConstant.continuous
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (gal_eval_local (K := H) (x : Hur)) σ] with τ hτ
  exact congrArg w.red (RingOfIntegers.ext hτ)

-- Conjugacy of reductions at a finite Galois level, extended to the ambient field.
private theorem finite_reduction_lift {L T : Type} [Field L] [Algebra H L] [IsGalois H L]
    [Field T] (r t : 𝓞 L →+* T)
    (h : ∀ b : 𝓞 H, r (algebraMap (𝓞 H) (𝓞 L) b) = t (algebraMap (𝓞 H) (𝓞 L) b))
    (s : Finset (𝓞 L)) : ∃ σ : Gal(L/H), ∀ x ∈ s, r (σ • x) = t x := by
  let S := RingOfIntegers.val '' (s : Set (𝓞 L))
  have : Finite S := (Finset.finite_toSet s).image RingOfIntegers.val
  let B := (FiniteGaloisIntermediateField.adjoin H S).toIntermediateField
  let : NumberField B := NumberField.of_module_finite H B
  let j := algebraMap (𝓞 B) (𝓞 L)
  have hj : (r.comp j).comp (algebraMap (𝓞 H) (𝓞 B)) =
      (t.comp j).comp (algebraMap (𝓞 H) (𝓞 B)) := by
    apply RingHom.ext
    intro b
    simp only [RingHom.comp_apply, j, ← IsScalarTower.algebraMap_apply, h]
  obtain ⟨u, hu⟩ := TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq
    (𝓞 H) Gal(B/H) _ _ hj
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L u
  refine ⟨σ, fun x hx ↦ ?_⟩
  let b : B := ⟨x, FiniteGaloisIntermediateField.subset_adjoin H S ⟨x, hx, rfl⟩⟩
  let a : 𝓞 B := ⟨b, (isIntegral_algebraMap_iff (R := ℤ) (B := L) (x := b)).mp x.property⟩
  have he : j ((AlgEquiv.restrictNormalHom B σ) • a) = σ • x :=
    RingOfIntegers.ext (σ.restrictNormal_commutes B b)
  exact (congrArg r he.symm).trans (RingHom.congr_fun hu a)

private theorem reduction_lift (s : Gk) :
    ∃ σ : ΠB, ∀ x : 𝓞 Hur, w.red (σ • x) = s (w.red x) := by
  let : Normal H Hur := maximalUnramifiedExtension_normal
  let : IsGalois H Hur := ⟨⟩
  let : TopologicalSpace (AlgebraicClosure k) := ⊥
  let : DiscreteTopology (AlgebraicClosure k) := ⟨rfl⟩
  let C (x : 𝓞 Hur) := {σ : ΠB | w.red (σ • x) = s (w.red x)}
  have hc : ∀ x, IsClosed (C x) := fun x ↦
    isClosed_eq (reduction_continuous w x) continuous_const
  have h (b : 𝓞 H) : w.red (algebraMap (𝓞 H) (𝓞 Hur) b) =
      s (w.red (algebraMap (𝓞 H) (𝓞 Hur) b)) := by
    rw [w.over, s.commutes]
  obtain ⟨σ, hσ⟩ := CompactSpace.iInter_nonempty hc (fun t ↦ by
    obtain ⟨σ, hσ⟩ := finite_reduction_lift (H := H) w.red (s.toRingHom.comp w.red) h t
    exact ⟨σ, Set.mem_iInter₂.mpr hσ⟩)
  exact ⟨σ, Set.mem_iInter.mp hσ⟩

end

/-- Paper: Complete IV.1.7.1, p. 394. The map of Spec k into Spec B on
fundamental groups is determined by reduction on all unramified integers. -/
theorem existsUnique_delta :
    ∃! δ : Gk →ₜ* ΠB, ∀ (s : Gk) (x : 𝓞 Hur),
      ∃ y : 𝓞 Hur, (y : Hur) = δ s (x : Hur) ∧ w.red y = s (w.red x) := by
  choose d hd using reduction_lift w
  let : Normal H Hur := maximalUnramifiedExtension_normal
  let : IsGalois H Hur := ⟨⟩
  let : TopologicalSpace (AlgebraicClosure k) := ⊥
  let : DiscreteTopology (AlgebraicClosure k) := ⟨rfl⟩
  -- The reduced evaluations embed the compact Galois group into a product.
  let j : ΠB → 𝓞 Hur → AlgebraicClosure k := fun σ x ↦ w.red (σ • x)
  have hj : Continuous j := continuous_pi (reduction_continuous w)
  have hinj : Function.Injective j := fun σ τ h ↦ reduction_injective w σ τ (congrFun h)
  have hc : Continuous d := by
    apply (hj.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr
    have he : j ∘ d = fun s x ↦ s (w.red x) := funext fun s ↦ funext (hd s)
    rw [he]
    exact continuous_pi fun x ↦ (gal_eval_local (K := k) (w.red x)).continuous
  let δ : Gk →ₜ* ΠB :=
    { toFun := d
      continuous_toFun := hc
      map_one' := reduction_injective w _ _ fun x ↦ (hd 1 x).trans (by rw [one_smul]; rfl)
      map_mul' := fun s t ↦ reduction_injective w _ _ fun x ↦ by
        rw [hd, mul_smul, hd, hd]
        rfl }
  refine ⟨δ, fun s x ↦ ⟨d s • x, rfl, hd s x⟩, fun ε hε ↦ ?_⟩
  apply ContinuousMonoidHom.ext
  intro s
  apply reduction_injective w
  intro x
  obtain ⟨y, hy, hr⟩ := hε s x
  exact (congrArg w.red (RingOfIntegers.ext hy.symm)).trans (hr.trans (hd s x).symm)

/-- Paper: Complete IV.1.7.1, p. 394. The coefficient homomorphism δ_w. -/
def delta : Gk →ₜ* ΠB := (existsUnique_delta w).exists.choose

/-- Paper: Complete IV.1.7.1, p. 394. The coefficient action agrees with G_k at the specified reduction. -/
theorem delta_apply (s : Gk) (x : 𝓞 Hur) :
    ∃ y : 𝓞 Hur, (y : Hur) = delta w s (x : Hur) ∧ w.red y = s (w.red x) :=
  (existsUnique_delta w).exists.choose_spec s x

/-- Paper: Complete IV.1.7.1, p. 394. The image of arithmetic Frobenius
is a Frobenius at w, characterized on integers at the chosen prime. -/
theorem delta_frobenius (x : 𝓞 Hur) :
    ∃ y : 𝓞 Hur, (y : Hur) = delta w (frobeniusAt D) (x : Hur) ∧
      w.red y = w.red x ^ Nat.card k := by
  obtain ⟨y, hy, hred⟩ := delta_apply w (frobeniusAt D) x
  exact ⟨y, hy, hred.trans (frobeniusAt_apply D (w.red x))⟩

end Coefficients

/-- Passage to the topological abelianization, by the closed commutator subgroup. -/
@[expose] def ab {L : Type} [Field L] (σ : Gal(AlgebraicClosure L / L)) :
    Field.absoluteGaloisGroupAbelianization L :=
  QuotientGroup.mk (show Field.absoluteGaloisGroup L from σ)

variable {A : ClosureData D} {p : Points M A}

/-- Paper: Complete (IV.1.7.1.4) (iv:lglobal), p. 395. The geometric
comparison in the quotient coordinates. The coefficient projection is
defined on constant covers in §IV.1.6. -/
@[expose] def comparison (w : Reduction D) (p : Points M A) :
    Aut p.integralFiber →ₜ* ΠB × Ehat :=
  ((delta w).comp p.integralProjection).prod (theta p)

/-- Paper: Complete Proposition IV.1.7.1.1 (iv:comparison), p. 395.
Completion and continuous extension preserve the fibre. With a compatible
path, the induced map on the actual category is the stated product map. -/
theorem comparison_pullback (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] (w : Reduction D) (p : Points M A) :
    ∃ path : vFiber M Ω D ≅ extendCovers M D ⋙ p.integralFiber,
      ∀ γ, vCoordinates M Ω D (induced (extendCovers M D) path γ) = comparison w p γ := by sorry

/-- Paper: Complete (IV.1.7.1.4), p. 395. Formula in local coordinates. -/
theorem comparison_apply (w : Reduction D) (e : Coordinates p) (γ : Aut p.integralFiber) :
    comparison w p γ = (delta w (e.overV γ).2, theta p γ) :=
  Prod.ext (congrArg (delta w) (e.coefficientsV γ).symm) rfl

section

private theorem geometric_coefficient_one (e : Coordinates p) (γ : Aut p.pc.fiber) :
    p.integralProjection (p.fromη (p.fromC γ)) = 1 := by
  rw [← e.coefficientsV, e.toIntegral, e.toGeneric]
  exact map_one (res A)

end

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. The two factors of
the image can be prescribed independently. -/
theorem comparison_range (w : Reduction D) (p : Points M A) :
    Set.range (comparison w p) = Set.range (delta w) ×ˢ (Set.univ : Set Ehat) := by
  obtain ⟨e⟩ := localComparison p
  ext ⟨a, b⟩
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨⟨p.integralProjection γ, congrArg Prod.fst hγ⟩, Set.mem_univ _⟩
  · rintro ⟨⟨s, hs⟩, _⟩
    let γ₀ := e.overV.symm (1, s)
    have h₀ : p.integralProjection γ₀ = s :=
      (e.coefficientsV γ₀).symm.trans (congrArg Prod.snd (e.overV.apply_symm_apply (1, s)))
    obtain ⟨γ, hγ⟩ := thetaC_surjective p ((theta p γ₀)⁻¹ * b)
    refine ⟨γ₀ * p.fromη (p.fromC γ), Prod.ext ?_ ?_⟩
    · change delta w (p.integralProjection (γ₀ * p.fromη (p.fromC γ))) = a
      rw [map_mul, h₀, geometric_coefficient_one e γ, mul_one]
      exact hs
    · change theta p (γ₀ * p.fromη (p.fromC γ)) = b
      rw [map_mul]
      exact (congrArg (theta p γ₀ * ·) hγ).trans (mul_inv_cancel_left _ _)

/-- Paper: Complete (IV.1.7.1.5) (iv:abel), p. 395. Geometric scalar
monodromy induces a topological isomorphism even before choosing a sign. -/
theorem existsUnique_thetaAb (e : Coordinates p) :
    ∃! t : Gab ≃ₜ* Ehat, ∀ γ, t (ab (e.overC γ)) = thetaC p γ := by sorry

/-- Paper: Complete (IV.1.7.1.5), p. 395. The geometric isomorphism. -/
def thetaAb (e : Coordinates p) : Gab ≃ₜ* Ehat :=
  (existsUnique_thetaAb e).exists.choose

/-- Paper: Complete (IV.1.7.1.5), p. 395. The isomorphism is induced by restriction of the scalar torsor to C. -/
theorem thetaAb_apply (e : Coordinates p) (γ : Aut p.pc.fiber) :
    thetaAb e (ab (e.overC γ)) = thetaC p γ :=
  (existsUnique_thetaAb e).exists.choose_spec γ

/-- Paper: Complete IV.1.7.3, p. 397. On global covers with continuous
descent the geometric group acts through its abelianization. -/
theorem geometric_comparison (w : Reduction D) (e : Coordinates p) (γ : Aut p.pc.fiber) :
    comparison w p (p.fromη (p.fromC γ)) = (1, thetaAb e (ab (e.overC γ))) := by
  apply Prod.ext
  · change delta w (p.integralProjection (p.fromη (p.fromC γ))) = 1
    rw [geometric_coefficient_one e γ, map_one]
  · exact (thetaAb_apply e γ).symm

section Reverse

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete (IV.1.7.1.6) (iv:reverse), p. 395. Project the quotient
by continuity to its second factor and invert the geometric isomorphism. -/
def reverseMap (e : Pinned p) : Aut (globalFiber M Ω) →ₜ* Gab :=
  (thetaAb e.toCoordinates).symm.toContinuousMonoidHom.comp
    ((ContinuousMonoidHom.snd ΠB Ehat).comp
      ((vCoordinates M Ω D).toContinuousMonoidHom.comp (quotient M Ω D)))

/-- Paper: Complete (IV.1.7.1.6), p. 395. Formula on the global group. -/
theorem reverseMap_apply (e : Pinned p) (γ : Aut (globalFiber M Ω)) :
    reverseMap Ω e γ = (thetaAb e.toCoordinates).symm
      (lambdaV F D.v (globalCoordinates M Ω γ).2) :=
  congrArg (thetaAb e.toCoordinates).symm
    (congrArg Prod.snd (vCoordinates_apply M Ω D γ))

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. The reverse map is onto. -/
theorem reverseMap_surjective (e : Pinned p) : Function.Surjective (reverseMap Ω e) := by
  intro z
  let t := thetaAb e.toCoordinates
  let v := vCoordinates M Ω D
  obtain ⟨γ, hγ⟩ := quotient_surjective M Ω D (v.symm (1, t z))
  have h : v (quotient M Ω D γ) = (1, t z) :=
    (congrArg v hγ).trans (v.apply_symm_apply _)
  exact ⟨γ, (congrArg (fun xy : ΠB × Ehat ↦ t.symm xy.2) h).trans (t.symm_apply_apply z)⟩

/-- Paper: Complete IV.1.7.1, p. 395. Index arbitrary choices of w, points
and coordinate data by the downstairs prime. Equality of places transports
the dependent target along the indicated identification. -/
@[expose] def AtPlace (M : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (φ : Aut (globalFiber M Ω) →ₜ* Field.absoluteGaloisGroupAbelianization (v.adicCompletion F)) :
    Prop :=
  ∃ (d : Place g) (a : ClosureData d) (q : Points M a) (e : Pinned q),
    ∃ h : d.v = v, φ = h ▸ reverseMap Ω e

/-- Each finite prime admits these actual local comparison data. -/
theorem atPlace_exists (M : IntegralModel c) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ φ, AtPlace Ω M v φ := by
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, hQ, hOver⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 H) v.asIdeal
  let w : HeightOneSpectrum (𝓞 H) :=
    ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  obtain ⟨d, hd, _, _, _⟩ := place_exists g v w hOver π hπ
  obtain ⟨a⟩ := closureData_nonempty d
  obtain ⟨q⟩ := points_nonempty M a
  obtain ⟨e⟩ := pinned_nonempty q
  exact ⟨hd ▸ reverseMap Ω e, d, a, q, e, hd, rfl⟩

/-- Paper: Complete IV.1.7.1, p. 395. Joint surjectivity over all finite
places, with target the full product of local abelianizations. -/
theorem reverseMap_joint (M : IntegralModel c)
    (φ : ∀ v : HeightOneSpectrum (𝓞 F),
      Aut (globalFiber M Ω) →ₜ* Field.absoluteGaloisGroupAbelianization (v.adicCompletion F))
    (hφ : ∀ v, AtPlace Ω M v (φ v)) :
    Function.Surjective (fun γ ↦ fun v ↦ φ v γ) := by
  have hcoord (v : HeightOneSpectrum (𝓞 F)) :
      ∃ e : Hat (v.adicCompletion F)ˣ ≃ₜ* Field.absoluteGaloisGroupAbelianization (v.adicCompletion F),
        ∀ γ, φ v γ = e (lambdaV F v (globalCoordinates M Ω γ).2) := by
    obtain ⟨d, a, q, e, h, he⟩ := hφ v
    subst v
    refine ⟨(thetaAb e.toCoordinates).symm, fun γ ↦ ?_⟩
    exact (congrArg (fun f : Aut (globalFiber M Ω) →ₜ*
      Field.absoluteGaloisGroupAbelianization (d.v.adicCompletion F) ↦ f γ) he).trans
        (reverseMap_apply Ω e γ)
  choose e he using hcoord
  intro z
  obtain ⟨d, hd⟩ := lambdaAll_surjective F (fun v ↦ (e v).symm (z v))
  obtain ⟨γ, hγ⟩ := (integralPiToProd_spec M Ω).1.2 (1, d)
  refine ⟨γ, funext fun v ↦ (he v γ).trans ?_⟩
  have hv : lambdaV F v (globalCoordinates M Ω γ).2 = (e v).symm (z v) :=
    (congrArg (lambdaV F v) (congrArg Prod.snd hγ)).trans
      ((lambdaAll_apply F d v).symm.trans (congrFun hd v))
  exact (congrArg (e v) hv).trans ((e v).apply_symm_apply (z v))

end Reverse

end Masullo.PartIV.Chapter1.LocalGlobalComparison
