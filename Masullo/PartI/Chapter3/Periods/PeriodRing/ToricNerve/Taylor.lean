module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Prime

/-! Complete I.3.5.3.1, p. 102. Identify the factor used in the
period nerve with the (p,h)-adic completion of the Taylor coefficients.
The map before completion is specified on the fractional generators. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory Limits TauCeti
local notation "S" => Polynomial ℤ

section

-- As in the point calculation in PointAndAffineLine, now retaining
-- the evaluation formula for arbitrary polynomial presentations.
private theorem limit_leftInverse {B C : Type} [CommRing B] [CommRing C]
    (F : Masullo.System B) (G : Masullo.System C) (e : B ≃+* C)
    (hf : ∀ n, F.level n ≤ (G.level n).comap e.toRingHom)
    (hg : ∀ n, G.level n ≤ (F.level n).comap e.symm.toRingHom) :
    Function.LeftInverse (G.map F e.symm.toRingHom id monotone_id hg)
      (F.map G e.toRingHom id monotone_id hf) := by
  intro x
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ _ (hg n) (Ideal.quotientMap _ _ (hf n) (x.val n)) = x.val n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hb, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (e.symm_apply_apply b)

variable {B R : Type} [CommRing B] [Algebra S B] [CommRing R] [Algebra S R]

private theorem limit_comparison (V : Setup B R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] B)) :
    ∃ e : V.ccD ≃ₐ[B] V.toPresentation.localCcD poly, ∀ b : V.B,
      e (V.toCcD b) = (OrderRing.localD V.toPresentation poly).HSystem.of
        (toCompletion _ (V.fractionComparison b)) := by
  let X := OrderRing.onD V
  let Y := OrderRing.localD V.toPresentation poly
  let f := PresentationMap.id V.toAmbient V.toPresentation.J
  have hid (x : B) : f.toRingHom x = x := by
    change (TauCeti.PreLambdaHom.id V.toAmbient.lambda) x = x
    rw [TauCeti.PreLambdaHom.coe_id]
    rfl
  have hf (n : ℕ) : X.H n ≤ (Y.H n).comap V.fractionEquiv.toRingHom := by
    refine X.map_H Y f _ (RingHom.ext fun x => ?_) ?_ n
    · rw [RingHom.comp_apply, RingHom.comp_apply, hid]
      exact V.fractionEquiv.commutes x
    · rw [show f.completedMap = RingHom.id _ from completedMap_id _ _]
      rfl
  have hg (n : ℕ) : Y.H n ≤ (X.H n).comap V.fractionEquiv.symm.toRingHom := by
    refine Y.map_H X f _ (RingHom.ext fun x => ?_) ?_ n
    · rw [RingHom.comp_apply, RingHom.comp_apply, hid]
      exact V.fractionEquiv.symm.commutes x
    · rw [show f.completedMap = RingHom.id _ from completedMap_id _ _]
      exact RingHom.ext fun x => V.fractionEquiv.apply_symm_apply x
  let e := V.fractionEquiv.toRingEquiv
  refine ⟨AlgEquiv.ofBijective (show V.ccD →ₐ[B] V.toPresentation.localCcD poly from
    { X.mapHLimit Y e.toRingHom hf with commutes' := fun x => ?_ }) ?_, ?_⟩
  · exact (Masullo.System.map_of X.HSystem Y.HSystem _ id monotone_id hf _).trans
      (congrArg Y.HSystem.of (V.fractionEquiv.commutes x))
  · exact ⟨(limit_leftInverse X.HSystem Y.HSystem e hf hg).injective,
      (limit_leftInverse Y.HSystem X.HSystem e.symm hg hf).surjective⟩
  · intro b
    exact (Masullo.System.map_of X.HSystem Y.HSystem e.toRingHom id monotone_id hf
      (toCompletion V.B b)).trans
      (congrArg Y.HSystem.of (DFunLike.congr_fun V.fractionEquiv_spec b))

end

private def completeCongr {B T : Type} [CommRing B] [CommRing T] (I : Ideal B) (J : Ideal T)
    (e : B ≃+* T) (he : I.map e.toRingHom = J) :
    AdicCompletion I B ≃+* AdicCompletion J T := by
  let f := e.toRingHom.toIntAlgHom
  have hf : I ≤ J.comap f := Ideal.map_le_iff_le_comap.mp he.le
  refine (AlgEquiv.ofBijective _ (AdicCompletion.mapₐ_bijective f hf ?_)).toRingEquiv
  intro n
  have hn : J ^ n = (I ^ n).map e.toRingHom := by rw [Ideal.map_pow, he]
  exact (Ideal.quotientEquiv _ _ e hn).bijective

private theorem completeCongr_of {B T : Type} [CommRing B] [CommRing T] (I : Ideal B)
    (J : Ideal T) (e : B ≃+* T) (he : I.map e.toRingHom = J) (x : B) :
    completeCongr I J e he (AdicCompletion.of I B x) = AdicCompletion.of J T (e x) :=
  AdicCompletion.mapₐ_of e.toRingHom.toIntAlgHom (Ideal.map_le_iff_le_comap.mp he.le) x

private theorem primeMap_of {B : Type} [CommRing B] [Algebra S B]
    {A A' : CommAlgCat.{0} B} (p : Nat.Primes) (g : A →ₐ[B] A') (x : A) :
    primeCompletionMap p (A := A) (A' := A') g (AdicCompletion.of (primeIdeal p A) A x) =
      AdicCompletion.of (primeIdeal p A') A' (g x) :=
  AdicCompletion.mapₐ_of g (Ideal.map_le_iff_le_comap.mp (by
    simp only [primeIdeal, parameter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      map_natCast, AlgHom.commutes, le_refl])) x

local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
local notation "Y(" D ")" => OrderRing.localD (ToricPresentation.toPresentation (Chart.pres D)) poly
local notation "T(" D ")" => Affine.coefficient (Chart.pres D)
variable (p : Nat.Primes)
local notation "Env(" D ")" => CommAlgCat.of P[D] (Setup.E (Chart.setup D) p)
local notation "F(" D ")" => primeCompletion p Env(D)
local notation "frac(" D ")" => Classical.choose (ExistsUnique.exists (Setup.exists_factorComparison (Chart.setup D) p))

/-- Evaluation on an element of the original delta envelope, before
taking the (p,h)-adic completion of the Taylor coefficients. -/
@[expose] def taylorEval (D : Chart) : Env(D) →+* T(D) :=
  (Y(D)).HSystem.of.comp ((toCompletion _).toRingHom.comp
    (((D.pres.includeFraction D.pres.J p).comp frac(D)).toRingHom))

private theorem taylorLimit (D : Chart) :
    ∃ e : D.setup.ccD ≃ₐ[P[D]] D.pres.toPresentation.localCcD poly,
      ∀ x : Env(D), e (D.setup.toCcD (D.setup.factorToB p x)) = taylorEval p D x := by
  obtain ⟨e, he⟩ := limit_comparison D.setup poly
  refine ⟨e, fun x => (he _).trans ?_⟩
  have ht := congrArg (fun f : Env(D) ⟶ D.setup.toAmbient.Bf D.setup.toPresentation.J =>
    f.hom x) (Sigma.ι_comp_desc (f := fun l : Nat.Primes => CommAlgCat.of P[D] (D.setup.E l))
      (fun l => CommAlgCat.ofHom
        ((D.setup.toAmbient.includeFraction D.setup.toPresentation.J l).comp
          (D.setup.exists_factorComparison l).exists.choose)) p)
  exact congrArg (fun z => (Y(D)).HSystem.of (toCompletion _ z)) ht

/-- The evaluation of polynomial scalars is the Taylor base action. -/
theorem taylorEval_scalar (D : Chart) (a : S) :
    taylorEval p D (algebraMap P[D] Env(D) (algebraMap S P[D] a)) =
      algebraMap (AdicCompletion (Ideal.span {h}) S) T(D)
        (algebraMap S (AdicCompletion (Ideal.span {h}) S) a) := by
  let Y := Y(D)
  let g := (D.pres.includeFraction D.pres.J p).comp frac(D)
  have he := ((toCompletion _).comp g).commutes (algebraMap S P[D] a)
  have ht : Y.completedBaseMap (AdicCompletion.of _ S a) =
      Y.HSystem.of (algebraMap P[D] (completed (D.pres.Bf D.pres.J)) (algebraMap S P[D] a)) :=
    congrArg Y.HSystem.of ((AdicCompletion.mapₐ_of _ _ a).trans
      ((toCompletion (D.pres.Bf D.pres.J)).commutes (algebraMap S _ a)))
  exact (congrArg Y.HSystem.of he).trans ht.symm

/-- The p-factor in a regular stage is the joint completion of the
original Taylor coefficients. This identifies the map on the dense
image of the uncompleted p-factor. -/
theorem exists_taylorEquiv (D : Chart) :
    ∃ e : F(D) ≃+* primeCompletion p T(D), ∀ x : Env(D),
      e (AdicCompletion.of (primeIdeal p Env(D)) Env(D) x) =
        AdicCompletion.of (primeIdeal p T(D)) T(D) (taylorEval p D x) := by
  obtain ⟨e, he⟩ := taylorLimit p D
  have ht : e.toRingEquiv (parameter D.setup.ccD) = parameter T(D) := by
    have hc := he (algebraMap P[D] Env(D) (algebraMap S P[D] h))
    rw [AlgHom.commutes, AlgHom.commutes, taylorEval_scalar] at hc
    exact hc
  have hi : (primeIdeal p D.setup.ccD).map e.toRingEquiv.toRingHom = primeIdeal p T(D) := by
    rw [primeIdeal, Ideal.map_span, Set.image_pair, map_natCast]
    exact congrArg (fun y => Ideal.span {(p.val : T(D)), y}) ht
  refine ⟨((D.setup.primeFactorEquiv p).toRingEquiv.trans
    (D.setup.primeCcDEquiv p).toRingEquiv).trans (completeCongr _ _ e.toRingEquiv hi), fun x => ?_⟩
  have ha := primeMap_of (A := Env(D)) (A' := D.setup.B) p (D.setup.factorToB p) x
  have hb := primeMap_of (A := D.setup.B) (A' := D.setup.ccD) p D.setup.toCcD (D.setup.factorToB p x)
  exact (congrArg (completeCongr _ _ e.toRingEquiv hi)
      ((congrArg (D.setup.primeCcDEquiv p) ha).trans hb)).trans
    ((completeCongr_of _ _ _ hi _).trans
      (congrArg (AdicCompletion.of (primeIdeal p T(D)) T(D)) (he x)))

end Masullo.ADII.Scholze.ToricNerve
