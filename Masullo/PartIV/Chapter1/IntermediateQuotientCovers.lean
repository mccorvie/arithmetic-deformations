module

public import Masullo.PartIV.Chapter1.LocalGlobalMaps
import Masullo.PartIV.Chapter1.IntermediateQuotientCovers_Imports

/-! Complete §IV.1.8 (2026-12-13), the discrete span and its finite scalar covers, pp. 397–398. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)

variable {B B' : Base D}

/-- Paper: Complete IV.1.8.1 (iv:fourspaces), p. 397. Finite étale covers
of W(Y) on the completed tests. The arrows of Zv retain the unique global
label by discreteArrow_unique. Only algebraic descent is imposed. -/
structure W (M : IntegralModel c) (B : Base D) extends Family M (Zv B) where
  cartesian : ∀ {U T : X M B} (f : LocalCompletion.Arrow (Zv B) U T),
    Cartesian (R := alg U) (S := alg T) f (pull f)
  identity : ∀ {U : X M B} (f : LocalCompletion.Arrow (Zv B) U U), f.a = 1 →
    f.φ = 𝟙 U.test → pull f = RingHom.id _
  composition : ∀ {U T R : X M B} (f : LocalCompletion.Arrow (Zv B) U T)
    (h : LocalCompletion.Arrow (Zv B) T R) (j : LocalCompletion.Arrow (Zv B) U R),
    j.a = f.a * h.a → j.φ = f.φ ≫ h.φ → pull j = (pull h).comp (pull f)

/-- Paper: Complete IV.1.8.1, p. 397. Morphisms intertwine every discrete scalar arrow. -/
@[ext] structure W.Hom (Y Y' : W M B) where
  app : ∀ U : X M B, (Y'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj
  natural : ∀ {U T : X M B} (f : LocalCompletion.Arrow (Zv B) U T) (x : (Y'.alg U).obj),
    app T (Y'.pull f x) = Y.pull f (app U x)

/-- Paper: Complete IV.1.8.1, p. 397. Compositions respect discrete descent. -/
theorem W.Hom.comp_natural {Y Y' Y'' : W M B} (f : Y.Hom Y') (h : Y'.Hom Y'')
    {U T : X M B} (a : LocalCompletion.Arrow (Zv B) U T) (x : (Y''.alg U).obj) :
    f.app T (h.app T (Y''.pull a x)) = Y.pull a (f.app U (h.app U x)) := by
  rw [h.natural a x, f.natural a]

instance instCategoryDiscreteQuotient : Category (W M B) where
  Hom := W.Hom
  id Y := ⟨fun U ↦ AlgHom.id _ (Y.alg U).obj, fun _ _ ↦ rfl⟩
  comp f h := ⟨fun U ↦ (f.app U).comp (h.app U), W.Hom.comp_natural f h⟩
  id_comp _ := W.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)
  comp_id _ := W.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)
  assoc _ _ _ := W.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)

/-- Paper: Complete IV.1.8.1, p. 397. Base change retains all discrete labels. -/
@[expose] def restrict (M : IntegralModel c) (i : Change B B') : W M B ⥤ W M B' :=
  let j : Map (Zv B') (Zv B) := ⟨i, le_rfl⟩
  { obj Y :=
      { alg := fun U ↦ Y.alg (j.onTest U)
        pull := fun a ↦ Y.pull (j.onArrow a)
        cartesian := fun a ↦ Y.cartesian (j.onArrow a)
        identity := fun a ↦ Y.identity (j.onArrow a)
        composition := fun a b d ↦ Y.composition (j.onArrow a) (j.onArrow b) (j.onArrow d) }
    map f := ⟨fun U ↦ f.app (j.onTest U), fun a x ↦ f.natural (j.onArrow a) x⟩
    map_id _ := rfl
    map_comp _ _ := rfl }

/-- Paper: Complete IV.1.8.1, p. 397. Pullback from Z(Y) to W(Y) by scalar inclusion. -/
@[expose] def right (M : IntegralModel c) (B : Base D) : Cover M ⟨B, ⊤⟩ ⥤ W M B :=
  let j := (denseMap B).restrict M
  { obj Y := ⟨(j.obj Y).toFamily, (j.obj Y).descent.cartesian, (j.obj Y).descent.identity,
      (j.obj Y).descent.composition⟩
    map f := ⟨(j.map f).app, (j.map f).natural⟩
    map_id _ := rfl
    map_comp _ _ := rfl }

section

-- The algebraic part of LocalGlobalComparison.completed_descent works over any
-- base and uses no continuity hypothesis on the global action.
private theorem localArrow_ext {Q : Presentation D} {U V : X M Q.base}
    {f h : LocalCompletion.Arrow Q U V} (ha : f.a = h.a) (hφ : f.φ = h.φ) : f = h := by
  cases f
  cases h
  cases ha
  cases hφ
  rfl

variable {U V T : X M B} (Y : EquivariantFiniteEtaleCover M)

private theorem completed_cartesian (f : LocalCompletion.Arrow (Zv B) U V) :
    Cartesian (R := (completedFamily B Y).alg U) (S := (completedFamily B Y).alg V)
      f ((completedFamily B Y).pull f) := by
  obtain ⟨h, hh⟩ := (discreteArrow_unique f).exists
  -- Translating the point leaves the test ring for base change unchanged.
  let V' : TestOverX M := ⟨V.test, h.d • V.pt⟩
  let φ : U.toTestOverX ⟶ V' := h.left
  let ψ := Y.cover.pullbackMap φ
  have hc : Cartesian (R := Y.cover.alg U.toTestOverX) (S := Y.cover.alg V.toTestOverX)
      h.right ((Y.act h.d V.toTestOverX).toAlgHom.toRingHom.comp ψ) := by
    let := φ.hom.toRingHom.toAlgebra
    let e := AlgEquiv.ofBijective (baseChangeHom M φ ψ (Y.cover.pullbackMap_algebraMap φ))
      (Y.cover.isBaseChange φ)
    refine ⟨e.trans (Y.act h.d V.toTestOverX), fun z ↦ ?_⟩
    have he : e (1 ⊗ₜ[U.test.carrier] z) =
        algebraMap V'.test.carrier (Y.cover.alg V').obj 1 * ψ z := rfl
    rw [map_one, one_mul] at he
    exact congrArg (Y.act h.d V.toTestOverX) he
  rw [hh] at hc
  obtain ⟨e', he'⟩ := hc
  exact ⟨e', fun z ↦ (he' z).trans (completedFamily_pull Y f h hh z).symm⟩

private theorem completed_identity (f : LocalCompletion.Arrow (Zv B) U U)
    (ha : f.a = 1) (hφ : f.φ = 𝟙 U.test) :
    (completedFamily B Y).pull f = RingHom.id _ := by
  let h : DiscreteArrow U U :=
    ⟨1, 𝟙 U.test, RingHom.id_comp _, by rw [PuncturedTowerPoint.map_id, one_smul]⟩
  have hh : h.right = (denseMap B).onArrow f :=
    localArrow_ext ((map_one _).trans ha.symm) hφ.symm
  have hid : h.left ≫ (scalarEndoOneIso M U.toTestOverX).hom = 𝟙 _ :=
    TestOverX.Hom.ext (Category.id_comp _)
  refine RingHom.ext fun (z : (Y.cover.alg U.toTestOverX).obj) ↦ ?_
  have he := RingHom.congr_fun (Y.cover.pullbackMap_comp h.left
    (scalarEndoOneIso M U.toTestOverX).hom) z
  rw [hid, Y.cover.pullbackMap_id] at he
  exact (completedFamily_pull Y f h hh z).trans
    ((Y.act_one U.toTestOverX (Y.cover.pullbackMap h.left z)).trans he.symm)

private theorem completed_composition (f : LocalCompletion.Arrow (Zv B) U V)
    (h : LocalCompletion.Arrow (Zv B) V T) (j : LocalCompletion.Arrow (Zv B) U T)
    (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    (completedFamily B Y).pull j =
      ((completedFamily B Y).pull h).comp ((completedFamily B Y).pull f) := by
  obtain ⟨f', hf'⟩ := (discreteArrow_unique f).exists
  obtain ⟨h', hh'⟩ := (discreteArrow_unique h).exists
  obtain ⟨⟨d, φ, coeff, point⟩, hd, hleft, hright, hcomp⟩ :=
    DiscreteArrow.composition f' h'
  change d = f'.d * h'.d at hd
  subst d
  let j' : DiscreteArrow U T := ⟨f'.d * h'.d, φ, coeff, point⟩
  have hj' : j'.right = (denseMap B).onArrow j := by
    apply localArrow_ext
    · exact hright.trans ((congrArg₂ (· * ·) (congrArg LocalCompletion.Arrow.a hf')
        (congrArg LocalCompletion.Arrow.a hh')).trans ha.symm)
    · exact hcomp.trans ((congrArg₂ (· ≫ ·) (congrArg LocalCompletion.Arrow.φ hf')
        (congrArg LocalCompletion.Arrow.φ hh')).trans hφ.symm)
  have hjcomp : j'.left ≫ (scalarEndoMulIso M f'.d h'.d T.toTestOverX).hom =
      f'.left ≫ scalarEndoMap M f'.d h'.left := by
    apply TestOverX.Hom.ext
    exact (Category.comp_id j'.φ).trans hleft
  refine RingHom.ext fun (z : (Y.cover.alg U.toTestOverX).obj) ↦ ?_
  -- Compare the two pullbacks before applying the two scalar actions.
  have hp₁ := RingHom.congr_fun (Y.cover.pullbackMap_comp j'.left
    (scalarEndoMulIso M f'.d h'.d T.toTestOverX).hom) z
  have hp₂ := RingHom.congr_fun (Y.cover.pullbackMap_comp f'.left
    (scalarEndoMap M f'.d h'.left)) z
  have hp := hp₁.symm.trans ((congrArg (fun k ↦ Y.cover.pullbackMap k z) hjcomp).trans hp₂)
  have hact := congrArg (Y.act h'.d T.toTestOverX)
    ((congrArg (Y.act f'.d ((scalarEndo M h'.d).obj T.toTestOverX)) hp).trans
      (Y.act_natural f'.d h'.left (Y.cover.pullbackMap f'.left z)))
  have hmul := Y.act_mul f'.d h'.d T.toTestOverX (Y.cover.pullbackMap j'.left z)
  have hfz := congrArg (fun x ↦ Y.act h'.d T.toTestOverX (Y.cover.pullbackMap h'.left x))
    (completedFamily_pull Y f f' hf' z).symm
  exact (completedFamily_pull Y j j' hj' z).trans
    (hmul.trans (hact.trans (hfz.trans
      (completedFamily_pull Y h h' hh' ((completedFamily B Y).pull f z)).symm)))

end

/-- Paper: Complete IV.1.8.1, p. 397. The unrestricted global pullback
is cartesian and functorial even for permutations discontinuous at v. -/
theorem completed_discrete (B : Base D) (Y : EquivariantFiniteEtaleCover M) :
    ∃ T : W M B, T.toFamily = completedFamily B Y :=
  ⟨⟨completedFamily B Y, completed_cartesian Y, completed_identity Y, completed_composition Y⟩,
    rfl⟩

/-- Paper: Complete IV.1.8.1, p. 397. The left leg on objects, with
the same section algebras and pullbacks as in (IV.1.7.1.2). -/
@[expose] def leftObj (B : Base D) (Y : EquivariantFiniteEtaleCover M) : W M B where
  toFamily := completedFamily B Y
  cartesian := (completed_discrete B Y).choose_spec ▸ (completed_discrete B Y).choose.cartesian
  identity := (completed_discrete B Y).choose_spec ▸ (completed_discrete B Y).choose.identity
  composition := (completed_discrete B Y).choose_spec ▸ (completed_discrete B Y).choose.composition

/-- Paper: Complete IV.1.8.1, p. 397. Global morphisms commute with discrete base change. -/
theorem left_natural {Y Y' : EquivariantFiniteEtaleCover M} (f : Y ⟶ Y')
    {U T : X M B} (a : LocalCompletion.Arrow (Zv B) U T)
    (z : (Y'.cover.alg U.toTestOverX).obj) :
    f.toCoverHom.app T.toTestOverX ((leftObj B Y').pull a z) =
      (leftObj B Y).pull a (f.toCoverHom.app U.toTestOverX z) := by
  obtain ⟨d, hd⟩ := (discreteArrow_unique a).exists
  exact (congrArg (f.toCoverHom.app T.toTestOverX) (completedFamily_pull Y' a d hd z)).trans
    ((f.comm d.d T.toTestOverX (Y'.cover.pullbackMap d.left z)).symm.trans
      ((congrArg (Y.act d.d T.toTestOverX) (f.toCoverHom.naturality d.left z)).trans
        (completedFamily_pull Y a d hd (f.toCoverHom.app U.toTestOverX z)).symm))

/-- Paper: Complete IV.1.8.1, p. 397. Forgetting the completion on the left leg. -/
@[expose] def left (M : IntegralModel c) (B : Base D) : EquivariantFiniteEtaleCover M ⥤ W M B where
  obj := leftObj B
  map f := ⟨fun U ↦ f.toCoverHom.app U.toTestOverX, left_natural f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (z : Point M ⟨B, ⊤⟩)

/-- Paper: Complete IV.1.8.1, p. 398. Evaluation of W-covers on the
very same test as the point of Z(Y). -/
@[expose] def evaluate : W M B ⥤ (CommAlgCat.FiniteEtale.{0} z.x.test.carrier)ᵒᵖ where
  obj Y := Opposite.op (Y.alg z.x)
  map f := (CommAlgCat.FiniteEtale.ofHom (f.app z.x)).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete IV.1.8.1, p. 398. The fibre functor whose automorphisms give π₁(W(Y)). -/
@[expose] def fiber : W M B ⥤ FintypeCat.{0} :=
  evaluate z ⋙ CommAlgCat.FiniteEtale.fiber z.x.test.carrier z.Ω

/-- Paper: Complete (IV.1.8.1.2), p. 398. Restrict a loop to the continuously equivariant covers. -/
@[expose] def rightPi : Aut (fiber z) →ₜ* Aut z.fiber :=
  induced (right M B) (Iso.refl z.fiber)

local notation "Index" => FiniteIndexNormalSubgroup (GrpCat.of Fˣ)

/-- Paper: Complete IV.1.8.1, p. 397. The regular discrete torsor for
D/N, with diagonal translation on sheets, on every local test. -/
structure Regular (M : IntegralModel c) (B : Base D) (N : Index) where
  Y : W M B
  split : ∀ U : X M B, (Y.alg U).obj ≃ₐ[U.test.carrier] (Fˣ ⧸ N.toSubgroup → U.test.carrier)
  diagonal : ∀ {U T : X M B} (a : LocalCompletion.Arrow (Zv B) U T) (d : DiscreteArrow U T),
    d.right = (denseMap B).onArrow a → ∀ t r,
      split T (Y.pull a t) r = a.φ.toRingHom (split U t (QuotientGroup.mk d.d * r))

section

private theorem split_base_change (R S ι : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) :
    ∃ e : (S ⊗[R] (ι → R)) ≃ₐ[S] (ι → S),
      ∀ t i, e (1 ⊗ₜ t) i = algebraMap R S (t (σ i)) := by
  refine ⟨(Algebra.TensorProduct.piScalarRight R S S ι).trans
    (AlgEquiv.piCongrLeft S (fun _ : ι ↦ S) σ).symm, fun t i ↦ ?_⟩
  exact (Algebra.TensorProduct.piScalarRight_tmul_apply R S S 1 t (σ i)).trans
    ((Algebra.smul_def _ _).trans (mul_one _))

private theorem discrete_label_eq {U T : X M B} {a : LocalCompletion.Arrow (Zv B) U T}
    {d : DiscreteArrow U T} (h : d.right = (denseMap B).onArrow a) :
    Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom d.d = a.a :=
  congrArg LocalCompletion.Arrow.a h

end

/-- Paper: Complete IV.1.8.1, p. 397. All finite discrete quotients occur. -/
theorem regular_nonempty (M : IntegralModel c) (B : Base D) (N : Index) :
    Nonempty (Regular M B N) := by
  classical
  let I := Fˣ ⧸ N.toSubgroup
  let : Fintype I := Fintype.ofFinite I
  let d {U T : X M B} (a : LocalCompletion.Arrow (Zv B) U T) :=
    (discreteArrow_unique a).exists.choose
  have hd {U T : X M B} (a : LocalCompletion.Arrow (Zv B) U T) :
      (d a).right = (denseMap B).onArrow a := (discreteArrow_unique a).exists.choose_spec
  let Y : Family M (Zv B) :=
    { alg U := CommAlgCat.FiniteEtale.of U.test.carrier (I → U.test.carrier)
      pull := fun {_ _} a ↦ RingHom.pi fun i ↦
        a.φ.toRingHom.comp (Pi.evalRingHom _ (QuotientGroup.mk (d a).d * i)) }
  have hinj := Units.map_injective (RingHom.injective (algebraMap F (D.v.adicCompletion F)))
  refine ⟨⟨⟨Y, ?_, ?_, ?_⟩, fun _ ↦ AlgEquiv.refl, ?_⟩⟩
  · intro U T a
    let := a.φ.toRingHom.toAlgebra
    obtain ⟨e, he⟩ := split_base_change U.test.carrier T.test.carrier I
      (Equiv.mulLeft (QuotientGroup.mk (d a).d))
    exact ⟨e, fun t ↦ funext (he t)⟩
  · intro U a ha hφ
    have hone : (d a).d = 1 := hinj ((discrete_label_eq (hd a)).trans (ha.trans (map_one _).symm))
    apply RingHom.ext
    intro t
    funext i
    have happ : a.φ.toRingHom (t (QuotientGroup.mk (d a).d * i)) = t i := by
      rw [hone, QuotientGroup.mk_one, one_mul, hφ]
      rfl
    exact happ
  · intro U T R a b j ha hφ
    have hmul : (d j).d = (d a).d * (d b).d := hinj (by
      rw [map_mul, discrete_label_eq (hd j), discrete_label_eq (hd a), discrete_label_eq (hd b), ha])
    apply RingHom.ext
    intro t
    funext i
    have happ : j.φ.toRingHom (t (QuotientGroup.mk (d j).d * i)) =
        b.φ.toRingHom (a.φ.toRingHom
          (t (QuotientGroup.mk (d a).d * (QuotientGroup.mk (d b).d * i)))) := by
      rw [hmul, QuotientGroup.mk_mul, mul_assoc, hφ]
      rfl
    exact happ
  · intro U T a p hp t i
    have e : d a = p := (discreteArrow_unique a).unique (hd a) hp
    exact congrArg (fun q : DiscreteArrow U T ↦ a.φ.toRingHom (t (QuotientGroup.mk q.d * i))) e

/-- Paper: Complete IV.1.8.1, p. 397. Identification of a geometric point
of the split torsor with the indicated evaluation homomorphism. -/
@[expose] def Sheet {N : Index} (R : Regular M B N) (x : (fiber z).obj R.Y)
    (r : Fˣ ⧸ N.toSubgroup) : Prop :=
  ∀ t : (R.Y.alg z.x).obj, (show (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω from x) t =
    algebraMap z.x.test.carrier z.Ω (R.split _ t r)

section

private def sheetPoint {N : Index} (R : Regular M B N) (r : Fˣ ⧸ N.toSubgroup) :
    (fiber z).obj R.Y :=
  (Algebra.ofId z.x.test.carrier z.Ω).comp
    ((Pi.evalAlgHom z.x.test.carrier (fun _ ↦ z.x.test.carrier) r).comp (R.split z.x).toAlgHom)

private theorem sheetPoint_spec {N : Index} (R : Regular M B N) (r : Fˣ ⧸ N.toSubgroup) :
    Sheet z R (sheetPoint z R r) r :=
  fun _ ↦ rfl

end

/-- Paper: Complete IV.1.8.1, p. 397. Each label gives exactly one geometric sheet. -/
theorem sheet_unique {N : Index} (R : Regular M B N) (r : Fˣ ⧸ N.toSubgroup) :
    ∃! x, Sheet z R x r :=
  ⟨sheetPoint z R r, sheetPoint_spec z R r, fun _ hx ↦ AlgHom.ext hx⟩

section

private theorem algHom_pi_exists_eval {ι A L : Type*} [Finite ι] [CommRing A]
    [Field L] [Algebra A L] (f : (ι → A) →ₐ[A] L) :
    ∃ r, ∀ t, f t = algebraMap A L (t r) := by
  let P : PrimeSpectrum (ι → A) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  obtain ⟨r, Q, hQ⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq P
  refine ⟨r, fun t ↦ ?_⟩
  have hmem : t - algebraMap A (ι → A) (t r) ∈ P.asIdeal := by
    rw [← hQ]
    change Pi.evalRingHom (fun _ : ι ↦ A) r (t - algebraMap A (ι → A) (t r)) ∈ Q.asIdeal
    rw [map_sub]
    exact (sub_self (t r)).symm ▸ Q.asIdeal.zero_mem
  change f (t - algebraMap A (ι → A) (t r)) = 0 at hmem
  rwa [map_sub, f.commutes, sub_eq_zero] at hmem

private theorem sheetPoint_bijective {N : Index} (R : Regular M B N) :
    Function.Bijective (sheetPoint z R) := by
  classical
  constructor
  · intro r s hrs
    by_contra h
    let t := (R.split z.x).symm (Pi.single r (1 : z.x.test.carrier))
    have he := (sheetPoint_spec z R r t).symm.trans
      ((AlgHom.congr_fun hrs t).trans (sheetPoint_spec z R s t))
    simp only [t, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h),
      map_one, map_zero] at he
    exact one_ne_zero he
  · intro x
    let f : (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω := x
    obtain ⟨r, hr⟩ := algHom_pi_exists_eval (f.comp (R.split z.x).symm.toAlgHom)
    refine ⟨r, AlgHom.ext fun t ↦ ?_⟩
    exact (sheetPoint_spec z R r t).trans
      ((hr (R.split z.x t)).symm.trans (congrArg f ((R.split z.x).symm_apply_apply t)))

private def sheetEquiv {N : Index} (R : Regular M B N) :
    (Fˣ ⧸ N.toSubgroup) ≃ (fiber z).obj R.Y :=
  Equiv.ofBijective (sheetPoint z R) (sheetPoint_bijective z R)

private theorem sheet_action_natural {N L : Index} (R : Regular M B N) (S : Regular M B L)
    (q : (Fˣ ⧸ N.toSubgroup) → (Fˣ ⧸ L.toSubgroup))
    (hq : ∀ (a : Fˣ) r, q (QuotientGroup.mk a * r) = QuotientGroup.mk a * q r)
    (γ : Aut (fiber z)) (r : Fˣ ⧸ N.toSubgroup) :
    (sheetEquiv z S).symm (γ • sheetPoint z S (q r)) =
      q ((sheetEquiv z R).symm (γ • sheetPoint z R r)) := by
  let app (U : X M B) : (S.Y.alg U).obj →ₐ[U.test.carrier] (R.Y.alg U).obj :=
    (R.split U).symm.toAlgHom.comp
      (AlgHom.pi fun i ↦ (Pi.evalAlgHom U.test.carrier (fun _ ↦ U.test.carrier) (q i)).comp
        (S.split U).toAlgHom)
  have happ (U : X M B) (t : (S.Y.alg U).obj) (i : Fˣ ⧸ N.toSubgroup) :
      R.split U (app U t) i = S.split U t (q i) :=
    congrFun ((R.split U).apply_symm_apply _) i
  let f : R.Y ⟶ S.Y := ⟨app, fun {U T} a t ↦ by
    obtain ⟨d, hd⟩ := (discreteArrow_unique a).exists
    apply (R.split T).injective
    funext i
    calc
      _ = S.split T (S.Y.pull a t) (q i) := happ T _ i
      _ = a.φ.toRingHom (S.split U t (QuotientGroup.mk d.d * q i)) := S.diagonal a d hd t (q i)
      _ = a.φ.toRingHom (R.split U (app U t) (QuotientGroup.mk d.d * i)) :=
        congrArg a.φ.toRingHom ((congrArg (S.split U t) (hq d.d i)).symm.trans (happ U t _).symm)
      _ = _ := (R.diagonal a d hd (app U t) i).symm⟩
  have hmap (i : Fˣ ⧸ N.toSubgroup) :
      (fiber z).map f (sheetPoint z R i) = sheetPoint z S (q i) :=
    AlgHom.ext fun t ↦ congrArg (algebraMap z.x.test.carrier z.Ω) (happ z.x t i)
  have hγ : sheetPoint z R ((sheetEquiv z R).symm (γ • sheetPoint z R r)) =
      γ • sheetPoint z R r := (sheetEquiv z R).apply_symm_apply _
  apply (sheetEquiv z S).symm_apply_eq.mpr
  exact (congrArg (fun x : (fiber z).obj S.Y ↦ γ • x) (hmap r).symm).trans
    ((PreGaloisCategory.mulAction_naturality (fiber z) γ f _).trans
      ((congrArg (fun x : (fiber z).obj R.Y ↦ (fiber z).map f x) hγ.symm).trans (hmap _)))

end

/-- Paper: Complete (IV.1.8.1.2), p. 398. Read the scalar coordinate
from the translations on all finite discrete torsors. -/
theorem existsUnique_scalar :
    ∃! s : Aut (fiber z) →ₜ* Dhat, ∀ (N : Index) (R : Regular M B N) γ x r,
      Sheet z R x r → Sheet z R (γ.asIso.hom.app R.Y x) (let d : Fˣ ⧸ N.toSubgroup := (s γ).val N
        d * r) := by
  let R (N : Index) := (regular_nonempty M B N).some
  let coord (γ : Aut (fiber z)) (N : Index) :=
    (sheetEquiv z (R N)).symm (γ • sheetPoint z (R N) 1)
  have htranslate (γ : Aut (fiber z)) (N : Index) (S : Regular M B N) (r : Fˣ ⧸ N.toSubgroup) :
      (sheetEquiv z S).symm (γ • sheetPoint z S r) = coord γ N * r := by
    simpa only [one_mul] using sheet_action_natural z (R N) S (fun i ↦ i * r)
      (fun a i ↦ mul_assoc (QuotientGroup.mk a) i r) γ 1
  let s : Aut (fiber z) →ₜ* Dhat :=
    { toFun := fun γ ↦ ⟨coord γ, fun N L h ↦ by
        let q := QuotientGroup.map N.toSubgroup L.toSubgroup (MonoidHom.id _) h.le
        have hq (a : Fˣ) (r : Fˣ ⧸ N.toSubgroup) :
            q (QuotientGroup.mk a * r) = QuotientGroup.mk a * q r := map_mul q _ _
        exact (show coord γ L = q (coord γ N) from by
          simpa only [map_one] using sheet_action_natural z (R N) (R L) q hq γ 1).symm⟩
      map_one' := by
        apply Subtype.ext
        funext N
        exact (sheetEquiv z (R N)).symm_apply_eq.mpr (one_smul _ _)
      map_mul' := fun γ τ ↦ by
        apply Subtype.ext
        funext N
        have hτ : sheetPoint z (R N) (coord τ N) = τ • sheetPoint z (R N) 1 :=
          (sheetEquiv z (R N)).apply_symm_apply _
        refine (congrArg (sheetEquiv z (R N)).symm ?_).trans (htranslate γ N (R N) (coord τ N))
        exact (mul_smul γ τ _).trans (congrArg (fun x : (fiber z).obj (R N).Y ↦ γ • x) hτ.symm)
      continuous_toFun := by
        let _ : ∀ N : Index, TopologicalSpace (Fˣ ⧸ N.toSubgroup) := fun _ ↦ ⊥
        refine (continuous_pi fun N ↦ ?_).subtype_mk _
        exact (continuous_of_discreteTopology (f := (sheetEquiv z (R N)).symm)).comp
          (continuous_id.smul continuous_const) }
  refine ⟨s, ?_, ?_⟩
  · intro N S γ x r hx
    have h : x = sheetPoint z S r := AlgHom.ext hx
    have he : γ • sheetPoint z S r = sheetPoint z S (coord γ N * r) :=
      (sheetEquiv z S).symm_apply_eq.mp (htranslate γ N S r)
    exact (congrArg (fun y : (fiber z).obj S.Y ↦ Sheet z S y (coord γ N * r))
      ((congrArg (fun y : (fiber z).obj S.Y ↦ γ • y) h).trans he)).mpr
      (sheetPoint_spec z S (coord γ N * r))
  · intro s' hs'
    apply ContinuousMonoidHom.ext
    intro γ
    apply Subtype.ext
    funext N
    let u : Fˣ ⧸ N.toSubgroup := (s' γ).val N
    have h : γ • sheetPoint z (R N) 1 = sheetPoint z (R N) (u * 1) :=
      AlgHom.ext (hs' N (R N) γ (sheetPoint z (R N) 1) 1 (sheetPoint_spec z (R N) 1))
    exact (mul_one u).symm.trans ((sheetEquiv z (R N)).symm_apply_eq.mpr h).symm

/-- Paper: Complete (IV.1.8.1.2), p. 398. The action on finite D-sets. -/
def scalar : Aut (fiber z) →ₜ* Dhat := (existsUnique_scalar z).exists.choose

/-- Paper: Complete (IV.1.8.1.2), p. 398. Translation of a sheet by the discrete monodromy. -/
theorem scalar_apply {N : Index} (R : Regular M B N) (γ : Aut (fiber z))
    (x : (fiber z).obj R.Y) (r : Fˣ ⧸ N.toSubgroup) (hx : Sheet z R x r) :
    Sheet z R (γ.asIso.hom.app R.Y x) (let d : Fˣ ⧸ N.toSubgroup := (scalar z γ).val N
        d * r) :=
  (existsUnique_scalar z).exists.choose_spec N R γ x r hx

end Masullo.PartIV.Chapter1.IntermediateQuotient
