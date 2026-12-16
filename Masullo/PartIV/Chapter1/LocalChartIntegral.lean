module

public import Masullo.PartIV.Chapter1.LocalChartResidue
import Masullo.PartIV.Chapter1.LocalChartIntegral_Imports

/-! Complete IV.1.4 (2026-12-13), unique extension over V and normalization over B (p. 387). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}


namespace HorizontalComparison

section

open scoped nonZeroDivisors

/-- Inverting the nonzero scalars in the integral closure recovers the original algebra. -/
private theorem integralClosure_isLocalization (R K E : Type*) [CommRing R] [IsDomain R]
    [Field K] [CommRing E] [Algebra R K] [IsFractionRing R K] [Algebra K E] [Algebra R E]
    [IsScalarTower R K E] [Algebra.IsIntegral K E] :
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R E) R⁰) E := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, r, hr, rfl⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K E]
    exact (IsLocalization.map_units K (⟨r, hr⟩ : R⁰)).map (algebraMap K E)
  · intro x
    obtain ⟨r, hr⟩ := IsIntegral.exists_multiple_integral_of_isLocalization R⁰ x
      (Algebra.IsIntegral.isIntegral x : IsIntegral K x)
    refine ⟨⟨⟨r • x, hr⟩, ⟨algebraMap R _ r, r, r.property, rfl⟩⟩, ?_⟩
    simp only [← IsScalarTower.algebraMap_apply, Submonoid.smul_def, Algebra.smul_def, mul_comm]
    rfl
  · intro x y h
    have hxy : x = y := Subtype.ext h
    exact ⟨1, congrArg _ hxy⟩

end

variable (C : HorizontalComparison M) (v : ChartPlace H)

/-- Paper: Complete Lemma IV.1.4.2.2, p. 387. The finite étale V-model is
the normalization inside the actual scalar extension of the coefficient algebra. -/
@[expose] def localModel : CommAlgCat.FiniteEtale.{u} (v.w.adicCompletionIntegers H) :=
  letI := C.localNormalization_finite v
  letI := C.unramified_at v
  CommAlgCat.FiniteEtale.of (v.w.adicCompletionIntegers H)
    (integralClosure (v.w.adicCompletionIntegers H) (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj))

/-- Paper: Complete Lemma IV.1.4.2.2, p. 387. The generic-fibre comparison is
the one induced by the inclusion of the normalization, not an arbitrary isomorphism. -/
theorem localModel_generic :
    ∃ e : (v.w.adicCompletion H ⊗[v.w.adicCompletionIntegers H] (C.localModel v).obj)
        ≃ₐ[v.w.adicCompletion H] (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj),
      ∀ a : (C.localModel v).obj, e (1 ⊗ₜ[v.w.adicCompletionIntegers H] a) = a.val := by
  let V := v.w.adicCompletionIntegers H
  let K := v.w.adicCompletion H
  let E := K ⊗[H] C.P.V.unop.obj
  have : Algebra.IsIntegral K E := inferInstanceAs
    (Algebra.IsIntegral (v.w.adicCompletion H) (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj))
  have := integralClosure_isLocalization V K E
  have : Algebra.IsPushout V K (integralClosure V E) E :=
    (Algebra.isPushout_of_isLocalization (nonZeroDivisors V) K (integralClosure V E) E).symm
  have h (a : integralClosure V E) :
      Algebra.IsPushout.equiv V K (integralClosure V E) E (1 ⊗ₜ[V] a) = a.val := by
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    rfl
  exact ⟨Algebra.IsPushout.equiv V K (integralClosure V E) E, h⟩

/-- Paper: Complete IV.1.4.2, p. 387. Restriction of integral coefficients to
a K-test through the specified embedding of the model in the generic fibre. -/
@[expose] def genericValue (W : LocalTestOverX M v.w) (r : (C.localModel v).obj) :
    letI : Algebra H W.test.carrier := W.instAlgebraH
    W.test.carrier ⊗[H] C.P.V.unop.obj :=
  letI : Algebra H W.test.carrier := W.instAlgebraH
  let f : v.w.adicCompletion H →ₐ[H] W.test.carrier :=
    { W.toK with commutes' := fun _ ↦ rfl }
  Algebra.TensorProduct.map f (AlgHom.id H C.P.V.unop.obj) r.val

/-- Paper: Complete Lemma IV.1.4.2.2, p. 387. Isomorphisms over the entire
integral local puncture, in particular over tests with π = 0. -/
@[expose] def IntegralFamily :=
  ∀ W : IntegralLocalTest M v.w,
    letI := W.toV.toAlgebra
    (W.test.carrier ⊗[v.w.adicCompletionIntegers H] (C.localModel v).obj) ≃ₐ[W.test.carrier]
      (C.Y.cover.alg W.toTestOverX).obj

/-- Paper: Complete Lemma IV.1.4.2.2, p. 387. Compatibility of a natural
identification with the precise mixed extension of Lemma IV.1.4.2.1. -/
structure ExtendsMixed (f : C.IntegralFamily v) : Prop where
  natural : ∀ {W Z : IntegralLocalTest M v.w} (φ : IntegralLocalTest.Hom W Z)
      (b : W.test.carrier) (r : (C.localModel v).obj),
    letI := W.toV.toAlgebra
    letI := Z.toV.toAlgebra
    C.Y.cover.pullbackMap φ.toHom (f W (b ⊗ₜ[v.w.adicCompletionIntegers H] r)) =
      f Z (φ.hom.toRingHom b ⊗ₜ[v.w.adicCompletionIntegers H] r)
  agreement : ∀ (W : LocalTestOverX M v.w) (r : (C.localModel v).obj),
    letI := W.integral.toV.toAlgebra
    f W.integral (1 ⊗ₜ[v.w.adicCompletionIntegers H] r) =
      C.mixedIso v W (C.genericValue v W r)

section IntegralExtension

open LocalChart

/- On each translate of U₂, extend the graph of the mixed isomorphism by
extending its idempotent in the finite étale algebra representing isomorphisms.
The mixed bands determine the extension uniquely (`extend_bands`).

For descent, `shift_bound` puts any two tests in a common translated chart.
Maps out of that chart are unique on rings. Comparing two presentations
through a common chart therefore gives the same isomorphism on the test. -/

section Graph

open Algebra.FormallyUnramified

private theorem graph_sheet {A I S : Type u} [CommRing A] [CommRing I] [CommRing S]
    [Algebra A I] [Module.Finite A I] [Algebra.Etale A I] [Algebra A S]
    (f : I →ₐ[A] S) :
    let e := Algebra.TensorProduct.map f (AlgHom.id A I) (elem A I)
    IsSheet S e ∧ ∀ y : I, f y • e = (1 ⊗ₜ[A] y) * e := by
  intro e
  let φ := Algebra.TensorProduct.map f (AlgHom.id A I)
  let μ : S ⊗[A] I →ₐ[S] S :=
    Algebra.TensorProduct.lift (AlgHom.id S S) f (fun _ _ ↦ Commute.all _ _)
  have hμ : ∀ t : I ⊗[A] I, μ (φ t) = f (Algebra.TensorProduct.lmul' A t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x y => exact (map_mul f x y).symm
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have he : μ e = 1 := (hμ _).trans (by rw [lmul_elem, map_one])
  have hy (y : I) : f y • e = (1 ⊗ₜ[A] y) * e := by
    have h := congrArg φ (one_tmul_mul_elem (R := A) y).symm
    rw [map_mul, map_mul] at h
    simp only [φ, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at h
    rw [Algebra.smul_def]
    exact h
  have hx (x : S ⊗[A] I) : μ x • e = x * e := by
    induction x using TensorProduct.inductionOn with
    | tmul b y =>
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, smul_eq_mul, mul_smul,
        smul_mul_assoc]
      have hm : μ (1 ⊗ₜ[A] y) = f y := one_mul _
      rw [hm, hy]
    | add x y hx hy => rw [map_add, add_smul, hx, hy, add_mul]
  refine ⟨⟨(isIdempotentElem_elem A I).map φ, fun x ↦ ⟨μ x, hx x, fun a ha ↦ ?_⟩⟩, hy⟩
  have h := congrArg μ ha
  rwa [map_smul, map_mul, he, smul_eq_mul, mul_one, mul_one] at h

private theorem extend_section {H : Type u} [Field H] [NumberField H] {v : ChartPlace H}
    {D : CoeffField v} {N : ℕ} (X : Exhaustion D N) (I : Type u) [CommRing I]
    [Algebra X.integral.test.carrier I] [Module.Finite X.integral.test.carrier I]
    [Algebra.Etale X.integral.test.carrier I]
    (s : ∀ m, I →ₐ[X.integral.test.carrier] (X.mixed m).test.carrier)
    (hs : ∀ m k h, (X.transitionAlg m k h).comp (s k) = s m) :
    ∃! t : I →ₐ[X.integral.test.carrier] X.integral.test.carrier,
      ∀ m y, (X.res m).toRingHom (t y) = s m y := by
  let A := X.integral.test.carrier
  let e : X.MixedIdempotent I :=
    { val := fun m ↦ Algebra.TensorProduct.map (s m) (AlgHom.id A I) (elem A I)
      idem := fun m ↦ (graph_sheet (s m)).1.1
      compatible := fun m k h ↦ by
        rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hs, AlgHom.id_comp] }
  obtain ⟨z, hz, _⟩ := X.extend_idempotent e
  let i : {M : ℕ // N < M} := ⟨N + 1, Nat.lt_succ_self N⟩
  have hsheet := X.sheet_persists z hz.1 i (by rw [hz.2]; exact (graph_sheet (s i)).1)
  choose t ht using fun y ↦ (hsheet.2 y).exists
  have hres (m) (y : I) : (X.res m).toRingHom (t y) = s m y := by
    let S := (X.mixed m).test.carrier
    let j : I →ₐ[A] S ⊗[A] I := Algebra.TensorProduct.includeRight
    have hj : j z = e.val m := hz.2 m
    refine ((graph_sheet (s m)).1.2 (j y)).unique ?_ ((graph_sheet (s m)).2 y)
    have hm : algebraMap A S (t y) • e.val m = j y * e.val m := by
      rw [← hj, IsScalarTower.algebraMap_smul, ← map_smul, ht, map_mul]
    exact hm
  have hi := X.res_injective i
  refine ⟨{
    toFun := t
    map_one' := hi (by rw [hres, map_one, map_one])
    map_mul' := fun x y ↦ hi (by rw [hres, map_mul, map_mul, hres, hres])
    map_zero' := hi (by rw [hres, map_zero, map_zero])
    map_add' := fun x y ↦ hi (by rw [hres, map_add, map_add, hres, hres])
    commutes' := fun b ↦ hi ((hres i _).trans ((s i).commutes b))
  }, hres, fun _ h ↦ AlgHom.ext fun y ↦ hi ((h i y).trans (hres i y).symm)⟩

private theorem scalarExtension_ext {R S A B : Type*} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R S] [Algebra R A] [Algebra S B]
    {f g : (S ⊗[R] A) ≃ₐ[S] B} (h : ∀ a, f (1 ⊗ₜ[R] a) = g (1 ⊗ₜ[R] a)) : f = g := by
  refine AlgEquiv.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
  · intro b a
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, h]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

private theorem extend_isom {H : Type u} [Field H] [NumberField H] {v : ChartPlace H}
    {D : CoeffField v} {N : ℕ} (X : Exhaustion D N) (E B : Type u)
    [CommRing E] [CommRing B]
    [Algebra X.integral.test.carrier E] [Module.Finite X.integral.test.carrier E]
    [Algebra.Etale X.integral.test.carrier E]
    [Algebra X.integral.test.carrier B] [Module.Finite X.integral.test.carrier B]
    [Algebra.Etale X.integral.test.carrier B]
    (θ : ∀ m, ((X.mixed m).test.carrier ⊗[X.integral.test.carrier] E) ≃ₐ[(X.mixed m).test.carrier]
      ((X.mixed m).test.carrier ⊗[X.integral.test.carrier] B))
    (hθ : ∀ m k h y, Algebra.TensorProduct.map (X.transitionAlg m k h)
      (AlgHom.id X.integral.test.carrier B) (θ k (1 ⊗ₜ[X.integral.test.carrier] y)) =
        θ m (1 ⊗ₜ[X.integral.test.carrier] y)) :
    ∃! d : E ≃ₐ[X.integral.test.carrier] B, ∀ m y,
      (1 : (X.mixed m).test.carrier) ⊗ₜ[X.integral.test.carrier] d y =
        θ m (1 ⊗ₜ[X.integral.test.carrier] y) := by
  let A := X.integral.test.carrier
  obtain ⟨I, cI, aI, hI, eI, rep, nat⟩ := finiteEtale_isom_representable (R := A) E B
  let s (m) := (rep (X.mixed m).test.carrier).symm (θ m)
  have hs (m) : rep (X.mixed m).test.carrier (s m) = θ m := Equiv.apply_symm_apply _ _
  have hcomp (m k) (h : m ≤ k) : (X.transitionAlg m k h).comp (s k) = s m := by
    apply (rep (X.mixed m).test.carrier).injective
    refine scalarExtension_ext fun y ↦ ?_
    rw [← nat, hs, hs, hθ]
  obtain ⟨t, ht, _⟩ := extend_section X I s hcomp
  let d := (Algebra.TensorProduct.lid A E).symm.trans
    ((rep A t).trans (Algebra.TensorProduct.lid A B))
  have hd (y : E) : rep A t (1 ⊗ₜ[A] y) = 1 ⊗ₜ[A] d y :=
    ((Algebra.TensorProduct.lid A B).symm_apply_apply _).symm
  have hm (m) (y : E) : (1 : (X.mixed m).test.carrier) ⊗ₜ[A] d y = θ m (1 ⊗ₜ[A] y) := by
    let φ := Algebra.ofId A (X.mixed m).test.carrier
    have h := nat φ t y
    rw [hd, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      show φ.comp t = s m from AlgHom.ext (ht m), hs] at h
    exact h
  let i : {M : ℕ // N < M} := ⟨N + 1, Nat.lt_succ_self N⟩
  exact ⟨d, hm, fun _ h ↦ AlgEquiv.ext fun y ↦ X.finite_restriction_injective B i
    ((h i y).trans (hm i y).symm)⟩

end Graph

section Descent
variable {v : ChartPlace H} {T : TowerParameter v M} {D : CoeffField v} {N : ℕ}

private def bandTransition (S : SplittingCharts T D N)
    (m k : {M : ℕ // N < M}) (h : m ≤ k) : (S.band k).Hom (S.band m) := by
  let f := S.charts.transition m k h
  refine ⟨⟨f, ((S.mixed k).restrict (S.mixed m) f (S.charts.transition_coeff m k h)).1⟩, ?_⟩
  ext b
  apply (S.charts.mixed m).ext
  intro i
  exact (congrFun (S.charts.transition_coeff m k h _) i).trans
    ((S.scalar_coeff k _ i).trans (S.scalar_coeff m _ i).symm)

private def coverBaseChange (Y : FiniteEtaleCover M) {U V : TestOverX M} (f : U ⟶ V) :
    letI : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
    (V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj) ≃ₐ[V.test.carrier] (Y.alg V).obj :=
  AlgEquiv.ofBijective (baseChangeHom M f (Y.pullbackMap f) (Y.pullbackMap_algebraMap f))
    (Y.isBaseChange f)

private theorem coverBaseChange_tmul (Y : FiniteEtaleCover M) {U V : TestOverX M} (f : U ⟶ V)
    (b : V.test.carrier) (x : (Y.alg U).obj) :
    letI : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
    coverBaseChange Y f (b ⊗ₜ[U.test.carrier] x) =
      algebraMap V.test.carrier (Y.alg V).obj b * Y.pullbackMap f x := rfl

private theorem coverBaseChange_one (Y : FiniteEtaleCover M) {U V : TestOverX M} (f : U ⟶ V)
    (x : (Y.alg U).obj) :
    letI : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
    coverBaseChange Y f ((1 : V.test.carrier) ⊗ₜ[U.test.carrier] x) = Y.pullbackMap f x := by
  exact (coverBaseChange_tmul Y f 1 x).trans
    (by rw [map_one, one_mul])

private theorem cover_comp_apply (Y : FiniteEtaleCover M) {U V W : TestOverX M}
    (f : U ⟶ V) (g : V ⟶ W) (x : (Y.alg U).obj) :
    Y.pullbackMap (f ≫ g) x = Y.pullbackMap g (Y.pullbackMap f x) :=
  RingHom.congr_fun (Y.pullbackMap_comp f g) x

private theorem cover_scalar_apply (Y : FiniteEtaleCover M) {U V : TestOverX M}
    (f : U ⟶ V) (b : U.test.carrier) :
    Y.pullbackMap f (algebraMap U.test.carrier (Y.alg U).obj b) =
      algebraMap V.test.carrier (Y.alg V).obj (f.hom.toRingHom b) :=
  RingHom.congr_fun (Y.pullbackMap_algebraMap f) b

variable {W Z U : IntegralLocalTest M v.w}

private def icomp (f : IntegralLocalTest.Hom U W) (g : IntegralLocalTest.Hom W Z) :
    IntegralLocalTest.Hom U Z := by
  let i : U.toTestOverX ⟶ W.toTestOverX := f.toHom
  let j : W.toTestOverX ⟶ Z.toTestOverX := g.toHom
  refine ⟨i ≫ j, ?_⟩
  exact (RingHom.comp_assoc U.toV f.hom.toRingHom g.hom.toRingHom).trans
    ((congrArg g.hom.toRingHom.comp f.comm_toV).trans g.comm_toV)

private def changeIso (f : IntegralLocalTest.Hom W Z)
    (e : letI := W.toV.toAlgebra
         (W.test.carrier ⊗[v.w.adicCompletionIntegers H] (C.localModel v).obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj) :
    letI := Z.toV.toAlgebra
    (Z.test.carrier ⊗[v.w.adicCompletionIntegers H] (C.localModel v).obj) ≃ₐ[Z.test.carrier]
      (C.Y.cover.alg Z.toTestOverX).obj := by
  let V := v.w.adicCompletionIntegers H
  let := W.toV.toAlgebra
  let := Z.toV.toAlgebra
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower V W.test.carrier Z.test.carrier :=
    IsScalarTower.of_algebraMap_eq' f.comm_toV.symm
  exact (Algebra.TensorProduct.cancelBaseChange V W.test.carrier Z.test.carrier
    Z.test.carrier (C.localModel v).obj).symm.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : Z.test.carrier ≃ₐ[Z.test.carrier] Z.test.carrier)
        e).trans (coverBaseChange C.Y.cover f.toHom))

private theorem change_one (f : IntegralLocalTest.Hom W Z)
    (e : letI := W.toV.toAlgebra
         (W.test.carrier ⊗[v.w.adicCompletionIntegers H] (C.localModel v).obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj) (r : (C.localModel v).obj) :
    letI := W.toV.toAlgebra
    letI := Z.toV.toAlgebra
    changeIso C f e (1 ⊗ₜ[v.w.adicCompletionIntegers H] r) =
      C.Y.cover.pullbackMap f.toHom (e (1 ⊗ₜ[v.w.adicCompletionIntegers H] r)) :=
  coverBaseChange_one C.Y.cover f.toHom _

private theorem generic_iso (v : ChartPlace H) (L : LocalTestOverX M v.w) :
    letI : Algebra (v.w.adicCompletionIntegers H) L.test.carrier := L.integral.toV.toAlgebra
    ∃ e : (L.test.carrier ⊗[v.w.adicCompletionIntegers H] (C.localModel v).obj) ≃ₐ[L.test.carrier]
      (C.Y.cover.alg L.toTestOverX).obj, ∀ r, e (1 ⊗ₜ[v.w.adicCompletionIntegers H] r) =
        C.mixedIso v L (C.genericValue v L r) := by
  let V := v.w.adicCompletionIntegers H
  let K := v.w.adicCompletion H
  let R := L.test.carrier
  let : Algebra V R := L.integral.toV.toAlgebra
  let := L.toK.toAlgebra
  let := L.instAlgebraH
  have : IsScalarTower V K R := .of_algebraMap_eq' rfl
  have : IsScalarTower H K R := .of_algebraMap_eq' rfl
  obtain ⟨e,he⟩ := C.localModel_generic v
  let d := Algebra.TensorProduct.cancelBaseChange H K R R C.P.V.unop.obj
  let j : K →ₐ[H] R := { L.toK with commutes' := fun _ ↦ rfl }
  have hd (z : K ⊗[H] C.P.V.unop.obj) : d (1 ⊗ₜ[K] z) =
      Algebra.TensorProduct.map j (AlgHom.id H C.P.V.unop.obj) z := by
    induction z using TensorProduct.inductionOn with
    | tmul b s =>
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  refine ⟨(Algebra.TensorProduct.cancelBaseChange V K R R (C.localModel v).obj).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e).trans
      (d.trans (C.mixedIso v L))), fun r ↦ ?_⟩
  exact congrArg (C.mixedIso v L) ((congrArg (fun z ↦ d (1 ⊗ₜ[K] z)) (he r)).trans (hd _))

private theorem mixed_nat (v : ChartPlace H) {L Q : LocalTestOverX M v.w}
    (f : LocalTestOverX.Hom L Q) (r : (C.localModel v).obj) :
    C.Y.cover.pullbackMap f.toHom (C.mixedIso v L (C.genericValue v L r)) =
      C.mixedIso v Q (C.genericValue v Q r) := by
  let := L.instAlgebraH
  let := Q.instAlgebraH
  let jL : v.w.adicCompletion H →ₐ[H] L.test.carrier := { L.toK with commutes' := fun _ ↦ rfl }
  let jQ : v.w.adicCompletion H →ₐ[H] Q.test.carrier := { Q.toK with commutes' := fun _ ↦ rfl }
  let A := C.P.V.unop.obj
  have h (z : v.w.adicCompletion H ⊗[H] A) :
      C.Y.cover.pullbackMap f.toHom (C.mixedIso v L
        (Algebra.TensorProduct.map jL (AlgHom.id H A) z)) =
      C.mixedIso v Q (Algebra.TensorProduct.map jQ (AlgHom.id H A) z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
    | tmul b s =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact ((C.mixedIso_spec v).natural f (jL b) s).trans
        (congrArg (fun y ↦ C.mixedIso v Q (y ⊗ₜ[H] s)) (RingHom.congr_fun f.comm_toK b))
  exact h r.val

-- Test agreement after every map to a mixed test, even when π vanishes on W.
private def Good (W : IntegralLocalTest M v.w)
    (e : letI := W.toV.toAlgebra
         (W.test.carrier ⊗[v.w.adicCompletionIntegers H] (C.localModel v).obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj) : Prop :=
  letI := W.toV.toAlgebra
  ∀ (L : LocalTestOverX M v.w) (f : IntegralLocalTest.Hom W L.integral) (r : (C.localModel v).obj),
    C.Y.cover.pullbackMap f.toHom (e (1 ⊗ₜ[v.w.adicCompletionIntegers H] r)) =
      C.mixedIso v L (C.genericValue v L r)

private theorem good_change (f : IntegralLocalTest.Hom W Z) {e} (he : Good C W e) :
    Good C Z (changeIso C f e) := by
  intro L g r
  rw [change_one, ← cover_comp_apply]
  exact he L (icomp f g) r

private theorem theta (L : LocalTestOverX M v.w) (f : IntegralLocalTest.Hom W L.integral) :
    letI := W.toV.toAlgebra
    letI : Algebra W.test.carrier L.test.carrier := f.hom.toRingHom.toAlgebra
    ∃ θ : (L.test.carrier ⊗[W.test.carrier]
      (W.test.carrier ⊗[v.w.adicCompletionIntegers H] (C.localModel v).obj))
        ≃ₐ[L.test.carrier] (L.test.carrier ⊗[W.test.carrier] (C.Y.cover.alg W.toTestOverX).obj),
      ∀ b r, coverBaseChange C.Y.cover f.toHom (θ (1 ⊗ₜ[W.test.carrier]
        (b ⊗ₜ[v.w.adicCompletionIntegers H] r))) =
        algebraMap L.test.carrier (C.Y.cover.alg L.toTestOverX).obj (f.hom.toRingHom b) *
          C.mixedIso v L (C.genericValue v L r) := by
  let V := v.w.adicCompletionIntegers H
  let := W.toV.toAlgebra
  let : Algebra V L.test.carrier := L.integral.toV.toAlgebra
  let : Algebra W.test.carrier L.test.carrier := f.hom.toRingHom.toAlgebra
  have : IsScalarTower V W.test.carrier L.test.carrier :=
    IsScalarTower.of_algebraMap_eq' f.comm_toV.symm
  obtain ⟨e,he⟩ := C.generic_iso v L
  let d := Algebra.TensorProduct.cancelBaseChange V W.test.carrier L.test.carrier
    L.test.carrier (C.localModel v).obj
  let q := coverBaseChange C.Y.cover f.toHom
  refine ⟨d.trans (e.trans q.symm), fun b r ↦ ?_⟩
  refine (q.apply_symm_apply (e (d (1 ⊗ₜ[W.test.carrier] (b ⊗ₜ[V] r))))).trans ?_
  dsimp only [d]
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one,
    TensorProduct.tmul_eq_smul_one_tmul, map_smul, he, Algebra.smul_def]
  rfl

variable (S : SplittingCharts T (baseField v) 2) (a : Fˣ)

private def resI (m) : IntegralLocalTest.Hom (S.point.testOverV.scalarAct a)
    (((S.band m).scalarAct a).integral) := by
  refine ⟨scalarEndoMap M a (S.res m), RingHom.ext fun b ↦ (S.charts.mixed m).ext fun i ↦ ?_⟩
  exact (congrFun (S.charts.res_coeff m _) i).trans
    ((S.point.constants b i).trans (S.scalar_coeff m _ i).symm)

end Descent

section Shift
variable {v : ChartPlace H}
open Filter

private theorem exists_integralSeriesEval {B : Type u} [CommRing B] (S : UniformTateTest B)
    (y : S.carrier) (hy : IsTopologicallyNilpotent y) :
    ∃ E : PowerSeries B →+* S.carrier, E PowerSeries.X = y ∧
      ∀ P, HasSum (fun n : ℕ ↦ S.algebraMapB (PowerSeries.coeff n P) * y ^ n) (E P) := by
  let _ : UniformSpace B := ⊥
  have : DiscreteUniformity B := ⟨rfl⟩
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  let z : S.plus := ⟨y, S.mem_plus_of_isTopologicallyNilpotent hy⟩
  have hz : PowerSeries.HasEval z := S.isTopologicallyNilpotent_plus hy
  have hφ : Continuous S.plusRingHom := continuous_of_discreteTopology
  let E := PowerSeries.eval₂Hom hφ hz
  refine ⟨S.plus.subtype.comp E, ?_, fun P ↦ ?_⟩
  · exact congrArg Subtype.val ((congrFun (PowerSeries.coe_eval₂Hom hφ hz) _).trans
      (PowerSeries.eval₂_X _ _))
  · have h := (PowerSeries.hasSum_eval₂ hφ hz P).map S.plus.subtype continuous_subtypeVal
    rw [← congrFun (PowerSeries.coe_eval₂Hom hφ hz) P] at h
    exact h

private theorem evalNatEndo_eq_quadratic {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} (S : UniformTateTest (𝓞 H)) (p : ℕ)
    (y : S.carrier) (hy : IsTopologicallyNilpotent y) :
    ∃ b ∈ S.plus, S.evalFormalEndo (M.action.act (p : 𝓞 F)) y hy = y * (p + y * b) := by
  let P := (M.action.act (p : 𝓞 F)).toPowerSeries
  have hP₀ : P.constantCoeff = 0 := (M.action.act (p : 𝓞 F)).zero_constantCoeff
  have hP₁ : PowerSeries.coeff 1 P = (p : 𝓞 H) := by
    rw [M.action.coeff_one_act, map_natCast]
  let Q := PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 2) P)
  have hPQ : P = PowerSeries.C (p : 𝓞 H) * PowerSeries.X + Q * PowerSeries.X ^ 2 := by
    have h₁ := PowerSeries.eq_shift_mul_X_add_const P
    rw [hP₀, map_zero, add_zero] at h₁
    have h₂ := PowerSeries.eq_shift_mul_X_add_const (PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) P))
    rw [PowerSeries.constantCoeff_mk, zero_add, hP₁] at h₂
    have hQ : PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1)
        (PowerSeries.mk (fun i ↦ PowerSeries.coeff (i + 1) P))) = Q := by
      ext n
      simp only [Q, PowerSeries.coeff_mk, Nat.add_assoc, one_add_one_eq_two]
    rw [h₁, h₂, hQ]
    ring
  obtain ⟨E, hX, hE⟩ := exists_integralSeriesEval S y hy
  have hEval := (S.hasSum_evalFormalEndo (M.action.act (p : 𝓞 F)) y hy).unique (hE P)
  have hC : E (PowerSeries.C (p : 𝓞 H)) = (p : S.carrier) := by rw [map_natCast, map_natCast]
  refine ⟨E Q, ?_, ?_⟩
  · have hclosed := S.plus.toAddSubgroup.isClosed_of_isOpen S.isOpen_plus
    refine hclosed.mem_of_tendsto (hE Q) (Filter.Eventually.of_forall fun s ↦ ?_)
    exact S.plus.sum_mem fun n _ ↦ S.plus.mul_mem (S.map_mem_plus _)
      (S.plus.pow_mem (S.mem_plus_of_isTopologicallyNilpotent hy) _)
  · rw [hEval, hPQ, map_add, map_mul, map_mul, map_pow, hC, hX]
    ring

private def hcoord (W : IntegralLocalTest M v.w) (m : ℕ+) : W.test.plus :=
  ⟨W.pt.coord m, W.test.mem_plus_of_isTopologicallyNilpotent (W.pt.isTopologicallyNilpotent m)⟩

private theorem hstep (W : IntegralLocalTest M v.w) (m r : ℕ+) :
    ∃ b : W.test.plus, hcoord W m = hcoord W (m * r) * ((r : ℕ) + hcoord W (m * r) * b) := by
  obtain ⟨b,hb,he⟩ := evalNatEndo_eq_quadratic (M := M) W.test r _
    (W.pt.isTopologicallyNilpotent (m * r))
  refine ⟨⟨b,hb⟩, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_natCast]
  exact (W.pt.compat m r).trans he

-- Continuity controls the quotient in the tower even when π is a zero divisor on the test.
private theorem root_sq (T : TowerParameter v M) (W : IntegralLocalTest M v.w) :
    ∃ b ∈ W.test.plus, (T.root W 0 - W.pt.coord 1)^2 = W.toV v.π * b := by
  let φ := (existsUnique_towerEvaluation v W).exists.choose
  have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp T.mod_pi
  have he : T.root W 0 - W.pt.coord 1 = W.toV v.π * φ z := by
    have h := congrArg φ hz
    rw [map_sub, map_mul, hφ.constants, hφ.coord] at h
    exact h
  obtain ⟨n,hn⟩ := hφ.continuous _ (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)
  let a := towerStage v.π (divisionStep v M) 0 (PowerSeries.C v.π)
  have ha : a ∈ towerIdeal v.π (divisionStep v M) := Ideal.subset_span (Set.mem_insert _ _)
  have hp := hn _ (Ideal.pow_le_pow_right (Nat.le_succ n)
    (Ideal.pow_mem_pow (Ideal.mul_mem_right (z ^ 2) _ ha) (n+1)))
  rw [map_pow, map_mul, map_pow, show φ a = _ from hφ.constants v.π] at hp
  exact ⟨_, W.test.isIntegrallyClosed_plus _ (IsIntegral.of_pow (Nat.succ_pos n)
    (isIntegral_algebraMap (R := W.test.plus) (A := W.test.carrier) (x := ⟨_,hp⟩))),
    by rw [he]; ring⟩

private theorem bound_of_power {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a t : S.plus) (ha : IsTopologicallyNilpotent a) (ht : IsUnit (t : S.carrier))
    (k : ℕ) (hk : 0 < k) (h : a ^ k ∈ (Ideal.span {a} ⊔ Ideal.span {t}) ^ (k+1+2*k)) :
    ∃ b ∈ S.plus, (a : S.carrier) = (t : S.carrier)^2 * b := by
  have hh := Ideal.sup_pow_add_le_pow_sup_pow h
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at hh
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have := IsLinearTopology.nonarchimedeanAddGroup S.plus (M := S.plus)
  have hn : IsTopologicallyNilpotent (b*a) := by
    simp only [IsTopologicallyNilpotent, mul_pow]
    exact IsLinearTopology.tendsto_mul_zero_of_right _ _ ha
  have hdiv : t^(2*k) ∣ a^k := by
    have hd : t^(2*k) ∣ a^k * (1 - b*a) := by
      rw [show a^k * (1 - b*a) = y by linear_combination -he]
      exact Ideal.mem_span_singleton.mp hy
    exact (hn.isUnit_one_sub.dvd_mul_right).mp hd
  obtain ⟨d,hd⟩ := hdiv
  obtain ⟨u,hu⟩ := (ht.pow 2).exists_right_inv
  have heq : ((a : S.carrier) * u)^k = d := by
    rw [mul_pow, ← Subring.coe_pow, hd, pow_mul, Subring.coe_mul, Subring.coe_pow,
      Subring.coe_pow, mul_right_comm, ← mul_pow, hu, one_pow, one_mul]
  refine ⟨(a : S.carrier) * u, S.isIntegrallyClosed_plus _ (IsIntegral.of_pow hk ?_), ?_⟩
  · rw [heq]
    exact isIntegral_algebraMap (R := S.plus) (A := S.carrier) (x := d)
  · rw [mul_left_comm, hu, mul_one]

private def pp (v : ChartPlace H) (n : ℕ) : ℕ+ := ⟨v.p^n,pow_pos v.prime.pos n⟩

-- Each multiplication by p gains a power of the ideal once the squared input belongs to it.
private theorem gain (W : IntegralLocalTest M v.w) (I : Ideal W.test.plus)
    (hp : (v.p : W.test.plus) ∈ I) (n : ℕ) (m : ℕ+)
    (hy : hcoord W (m * pp v (n+1)) ^ 2 ∈ I) :
    hcoord W m ∈ I ^ (n+1) := by
  let p : ℕ+ := ⟨v.p,v.prime.pos⟩
  induction n generalizing m with
  | zero =>
    rw [show pp v (0+1) = p from Subtype.ext (pow_one _)] at hy
    rw [pow_one]
    obtain ⟨b,hb⟩ := hstep W m p
    rw [hb, mul_add, ← mul_assoc, ← sq]
    exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_right _ hy)
  | succ n ih =>
    rw [show pp v (n+1+1) = p * pp v (n+1) from Subtype.ext (pow_succ' _ _), ← mul_assoc] at hy
    have hi := ih (m*p) hy
    obtain ⟨b,hb⟩ := hstep W m p
    rw [hb, pow_succ _ (n+1)]
    exact Ideal.mul_mem_mul hi (I.add_mem hp (I.mul_mem_right _ (Ideal.pow_le_self (by omega) hi)))

private theorem unit_dvd_power {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a y : S.plus) (ha : IsTopologicallyNilpotent a) (hy : IsUnit (y : S.carrier)) :
    ∃ k : ℕ, 0 < k ∧ y ∣ a^k := by
  obtain ⟨u,hu⟩ := hy.exists_right_inv
  have ht : Tendsto (fun n : ℕ ↦ u * (a : S.carrier)^n) atTop (nhds 0) := by
    simpa only [mul_zero] using!
      (tendsto_const_nhds (x := u)).mul (ha.map (φ := S.plus.subtype) continuous_subtypeVal)
  obtain ⟨k,hk,hpos⟩ := ((ht.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)).and
    (eventually_gt_atTop 0)).exists
  exact ⟨k,hpos,⟨_,hk⟩, Subtype.ext (by
    simp only [Subring.coe_pow, Subring.coe_mul, ← mul_assoc, hu, one_mul])⟩

-- Choose a unit coordinate h_m dividing π^k in the plus ring. After enough
-- p-division, the square bound on the translated root t forces π^k into
-- (π^(k+1), t^(2k)). The same estimate holds after further division by r.
private theorem shift_bound (T : TowerParameter v M) (W : IntegralLocalTest M v.w) :
    ∃ l : ℕ+, ∀ r : ℕ+, ∀ a : Fˣ, (a : F) = ((↑(l*r) : F)⁻¹) →
      Factors T (W.scalarAct a) (.integral 2 (by decide)) := by
  let j := W.toV.codRestrict W.test.plus W.map_plus
  let π := j v.π
  have hπ : IsTopologicallyNilpotent π := by
    have hv : IsTopologicallyNilpotent v.π := tendsto_subtype_rng.mpr
      (Valued.tendsto_zero_pow_of_le_exp_neg_one v.uniformizer.le)
    exact W.test.isTopologicallyNilpotent_plus (hv.map W.continuous_toV)
  obtain ⟨m,hm⟩ := W.pt.exists_isUnit
  obtain ⟨k,hk,b,hb⟩ := unit_dvd_power W.test π (hcoord W m) hπ hm
  let n := k+1+2*k
  let l := m * pp v (n+1)
  refine ⟨l, fun r a ha ↦ ?_⟩
  let U := W.scalarAct a
  let t : W.test.plus := ⟨T.root U 0, U.test.mem_plus_of_isTopologicallyNilpotent
    (T.punctured U).isTopologicallyNilpotent⟩
  let I : Ideal W.test.plus := Ideal.span {π} ⊔ Ideal.span {t}
  have hI : π ∈ I := (show Ideal.span {π} ≤ I from le_sup_left) (Ideal.mem_span_singleton_self _)
  have ht : t ∈ I := (show Ideal.span {t} ≤ I from le_sup_right) (Ideal.mem_span_singleton_self _)
  have hp : (v.p : W.test.plus) ∈ I := by
    have hh : IsLocalRing.maximalIdeal (v.w.adicCompletionIntegers H) = Ideal.span {v.π} :=
      (TauCeti.isUniformizer_adicCompletion_iff.mpr v.uniformizer).is_generator
    have h : (v.p : v.w.adicCompletionIntegers H) ∈ Ideal.span {v.π} := by
      rw [← hh]
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦
        (v.w.isUnit_natCast_adicCompletionIntegers_iff v.p).mp h v.above
    rw [← map_natCast j]
    obtain ⟨q,hq⟩ := map_dvd j (Ideal.mem_span_singleton.mp h)
    rw [hq]
    exact I.mul_mem_right _ hI
  have hy : hcoord W (l*r) ^ 2 ∈ I := by
    obtain ⟨z,hz,he⟩ := root_sq T U
    have he' : (t - hcoord W (l*r))^2 = π * (⟨z,hz⟩ : W.test.plus) := by
      apply Subtype.ext
      have hf : U.pt.coord 1 = W.pt.coord (l*r) := by
        simpa only [mul_one] using! scalarAct_inv_nat M W.test W.pt (l*r) a ha 1
      rw [hf] at he
      exact he
    rw [show hcoord W (l*r)^2 = π * (⟨z,hz⟩ : W.test.plus) +
      t * (2*hcoord W (l*r) - t) by rw [← he']; ring]
    exact I.add_mem (I.mul_mem_right _ hI) (I.mul_mem_right _ ht)
  obtain ⟨d,hd⟩ := hstep W l r
  have hsq : hcoord W l ^ 2 ∈ I := by rw [hd, mul_pow]; exact I.mul_mem_right _ hy
  apply bound_of_power W.test π t hπ (T.punctured U).isUnit k hk
  rw [hb]
  exact (I ^ n).mul_mem_right _ (Ideal.pow_le_pow_right (Nat.le_succ n) (gain W I hp n m hsq))

end Shift

section UniqueMap
variable {v : ChartPlace H} {T : TowerParameter v M} {D : CoeffField v} {B : Band}
  {A : LaurentChart D B}

private theorem map_chart_root (T : TowerParameter v M) {W Z : IntegralLocalTest M v.w}
    (f : IntegralLocalTest.Hom W Z) (n : ℕ) :
    f.hom.toRingHom (T.root W n) = T.root Z n := by
  let φ := (existsUnique_towerEvaluation v W).exists.choose
  have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  have hcomp : IsTowerEvaluation v Z (f.hom.toRingHom.comp φ) := by
    refine ⟨fun b ↦ ?_, fun i ↦ ?_, fun U hU ↦ ?_⟩
    · rw [RingHom.comp_apply, hφ.constants]
      exact RingHom.congr_fun f.comm_toV b
    · rw [RingHom.comp_apply, hφ.coord]
      exact congrArg (fun x : PuncturedTowerPoint M.action Z.test ↦ x.coord
        ⟨v.p ^ i, pow_pos v.prime.pos i⟩) f.map_pt
    · have hpre := f.hom.continuous_toRingHom.continuousAt.preimage_mem_nhds
        (show U ∈ nhds (f.hom.toRingHom 0) by rwa [map_zero])
      obtain ⟨m, hm⟩ := hφ.continuous _ hpre
      exact ⟨m, fun x hx ↦ hm x hx⟩
  have he := (existsUnique_towerEvaluation v Z).unique hcomp
    (existsUnique_towerEvaluation v Z).exists.choose_spec
  exact RingHom.congr_fun he _

private theorem exists_monomial (Z : LaurentChart D B) (j : exponents v.p) (b : D.L)
    (hb : ∀ N hN, B = .integral N hN → Valued.v b ≤ 1) :
    ∃ f, ∀ i, Z.coeff f i = if i = j then b else 0 := by
  classical
  let a (i : exponents v.p) : D.L := if i = j then b else 0
  have hc (r : ℚ) : Converges D r a := fun c ↦ (Set.finite_singleton j).subset
    (fun i hi ↦ by
      by_contra hij
      exact hi.1 (ite_eq_right hij))
  have ha : Expands D a B := by
    cases B with
    | integral N hN =>
      refine ⟨fun i ↦ ?_, hc N⟩
      dsimp only [a]
      split
      · exact hb N hN rfl
      · simp only [map_zero, zero_le_one]
    | mixed l r hl hlr => exact ⟨hc l, hc r⟩
  obtain ⟨f, hf, _⟩ := Z.existsUnique_of_expands a ha
  exact ⟨f, congrFun hf⟩

private theorem monomial_mul_coeff {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (g : A.test.carrier) (i : exponents v.p) :
    A.coeff (f * g) i = b * A.coeff g (i - j) := by
  classical
  have hsum := A.convolution f g i
  have hs (k : exponents v.p) (hk : k ≠ j) : A.coeff f k * A.coeff g (i - k) = 0 := by
    rw [hf, ite_eq_right hk, zero_mul]
  rw [hsum.unique (hasSum_single j hs), hf j, ite_eq_left rfl]

private theorem monomial_mul {f g : A.test.carrier} {j k : exponents v.p} {b c : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0)
    (hg : ∀ i, A.coeff g i = if i = k then c else 0) (i : exponents v.p) :
    A.coeff (f * g) i = if i = j + k then b * c else 0 := by
  rw [monomial_mul_coeff hf, hg]
  simp only [sub_eq_iff_eq_add, add_comm k j, mul_ite, mul_zero]

private theorem monomial_pow {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (n : ℕ) :
    ∀ i : exponents v.p, A.coeff (f ^ n) i = if i = n • j then b ^ n else 0 := by
  induction n with
  | zero =>
    intro i
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [pow_zero, zero_nsmul, hi] using A.one i
  | succ n ih =>
    intro i
    simp only [pow_succ, monomial_mul ih hf, succ_nsmul]

private theorem clearIndex (j : exponents v.p) :
    ∃ d k l : ℕ, j + k • rootIndex v.p d = l • rootIndex v.p d := by
  obtain ⟨d,m,hm⟩ := (mem_exponents v.prime _).mp j.property
  have he : m + (↑(-m).toNat : ℤ) = (m.toNat : ℤ) := by omega
  have hp : (v.p : ℚ) ≠ 0 := by exact_mod_cast v.prime.ne_zero
  refine ⟨d,(-m).toNat,m.toNat,Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex]
  rw [(eq_div_iff (pow_ne_zero d hp)).mpr hm, div_eq_mul_inv, ← add_mul]
  exact congrArg (· * ((v.p : ℚ)^d)⁻¹) (by exact_mod_cast he)

variable {Z : LaurentChart (baseField v) (.integral 2 (by decide))}
  (x : ChartPoint T Z) {W : IntegralLocalTest M v.w}

private theorem agree_mono (f g : IntegralLocalTest.Hom x.testOverV W)
    (j : exponents v.p) (b : v.w.adicCompletionIntegers H) (y : Z.test.carrier)
    (hy : ∀ i, Z.coeff y i = if i = j then b.val else 0) :
    f.hom.toRingHom y = g.hom.toRingHom y := by
  obtain ⟨d,k,l,he⟩ := clearIndex j
  let t : Z.test.carrier := T.root x.testOverV d
  have ht (i) : Z.coeff t i = if i = rootIndex v.p d then 1 else 0 := by
    simpa only [Subtype.val_inj] using! x.roots d i
  have hb (i) : Z.coeff (x.toV b) i = if i = 0 then b.val else 0 := by
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [hi] using! x.constants b i
  have h : y * t ^ k = x.toV b * t ^ l := Z.ext fun i ↦ by
    rw [monomial_mul hy (monomial_pow ht k), monomial_mul hb (monomial_pow ht l),
      he, zero_add, one_pow, one_pow]
  have hu : IsUnit (T.root W d) := by
    clear h ht t he
    induction d with
    | zero => exact (T.punctured W).isUnit
    | succ d ih => rw [← T.root_pow W d] at ih; exact (isUnit_pow_iff v.prime.ne_zero).mp ih
  have hf (u : IntegralLocalTest.Hom x.testOverV W) :
      u.hom.toRingHom y * T.root W d ^ k = W.toV b * T.root W d ^ l := by
    let φ : Z.test.carrier →+* W.test.carrier := u.hom.toRingHom
    have hh := congrArg φ h
    rw [map_mul, map_mul, map_pow, map_pow, show φ t = _ from map_chart_root T u d,
      show φ (x.toV b) = W.toV b from RingHom.congr_fun u.comm_toV b] at hh
    exact hh
  exact (hu.pow k).mul_left_inj.mp ((hf f).trans (hf g).symm)

private theorem chart_unique (f g : IntegralLocalTest.Hom x.testOverV W) :
    f.hom.toRingHom = g.hom.toRingHom := by
  classical
  apply RingHom.ext
  intro a
  refine Set.EqOn.closure ?_ f.hom.continuous_toRingHom g.hom.continuous_toRingHom (Z.dense a)
  intro y hy
  have hfin : (Function.support (Z.coeff y)).Finite := hy
  choose z hz using fun i ↦ exists_monomial Z i (Z.coeff y i) (fun _ _ _ ↦ (Z.expands y).1 i)
  let s := hfin.toFinset
  have he : y = ∑ i ∈ s, z i := Z.ext fun i ↦ by
    simp only [map_sum, Finset.sum_apply, hz, Finset.sum_ite_eq, s, Set.Finite.mem_toFinset,
      Function.mem_support]
    split
    · rfl
    · rename_i h
      exact not_not.mp h
  let φ : Z.test.carrier →+* W.test.carrier := f.hom.toRingHom
  let ψ : Z.test.carrier →+* W.test.carrier := g.hom.toRingHom
  rw [he]
  refine (map_sum φ z s).trans (Eq.trans ?_ (map_sum ψ z s).symm)
  exact Finset.sum_congr rfl fun i _ ↦ agree_mono x f g i ⟨_,(Z.expands y).1 i⟩ _ (hz i)

end UniqueMap

section BandComparison

-- The base change maps for a cover commute with restriction on the scalar factor.
private theorem cover_square (Y : FiniteEtaleCover M) {U V W : TestOverX M}
    (f : U ⟶ V) (g : U ⟶ W) (h : V ⟶ W) (he : f ≫ h = g) :
    letI : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
    letI : Algebra U.test.carrier W.test.carrier := g.hom.toRingHom.toAlgebra
    ∀ (τ : V.test.carrier →ₐ[U.test.carrier] W.test.carrier),
      (∀ b, τ b = h.hom.toRingHom b) →
      ∀ z, coverBaseChange Y g (Algebra.TensorProduct.map τ (AlgHom.id _ (Y.alg U).obj) z) =
        Y.pullbackMap h (coverBaseChange Y f z) := by
  let : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier W.test.carrier := g.hom.toRingHom.toAlgebra
  intro τ hτ z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul b x =>
    have hc := cover_comp_apply Y f h x
    rw [he] at hc
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, coverBaseChange_tmul,
      coverBaseChange_tmul, map_mul, cover_scalar_apply, hτ, hc]

variable {v : ChartPlace H} {W : IntegralLocalTest M v.w}

private theorem theta_generator {L Q : LocalTestOverX M v.w}
    (f : IntegralLocalTest.Hom W L.integral) (g : IntegralLocalTest.Hom W Q.integral)
    (h : LocalTestOverX.Hom L Q)
    (he : ∀ b, h.hom.toRingHom (f.hom.toRingHom b) = g.hom.toRingHom b) :
    letI := W.toV.toAlgebra
    letI : Algebra W.test.carrier L.test.carrier := f.hom.toRingHom.toAlgebra
    letI : Algebra W.test.carrier Q.test.carrier := g.hom.toRingHom.toAlgebra
    ∀ (τ : L.test.carrier →ₐ[W.test.carrier] Q.test.carrier),
      (∀ b, τ b = h.hom.toRingHom b) →
      ∀ b r, Algebra.TensorProduct.map τ (AlgHom.id _ (C.Y.cover.alg W.toTestOverX).obj)
        ((theta C L f).choose (1 ⊗ₜ[W.test.carrier] (b ⊗ₜ[v.w.adicCompletionIntegers H] r))) =
          (theta C Q g).choose (1 ⊗ₜ[W.test.carrier] (b ⊗ₜ[v.w.adicCompletionIntegers H] r)) := by
  let := W.toV.toAlgebra
  let : Algebra W.test.carrier L.test.carrier := f.hom.toRingHom.toAlgebra
  let : Algebra W.test.carrier Q.test.carrier := g.hom.toRingHom.toAlgebra
  intro τ hτ b r
  let i : W.toTestOverX ⟶ L.toTestOverX := f.toHom
  let j : L.toTestOverX ⟶ Q.toTestOverX := h.toHom
  have hij : i ≫ j = g.toHom :=
    TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext he))
  apply (coverBaseChange C.Y.cover g.toHom).injective
  refine (cover_square C.Y.cover i g.toHom j hij τ hτ
    ((theta C L f).choose (1 ⊗ₜ[W.test.carrier] (b ⊗ₜ[v.w.adicCompletionIntegers H] r)))).trans ?_
  refine (congrArg (C.Y.cover.pullbackMap j) ((theta C L f).choose_spec b r)).trans ?_
  refine (map_mul (C.Y.cover.pullbackMap j) _ _).trans
    (Eq.trans ?_ ((theta C Q g).choose_spec b r).symm)
  exact congrArg₂ (· * ·) ((cover_scalar_apply C.Y.cover j _).trans
    (congrArg (algebraMap Q.test.carrier (C.Y.cover.alg Q.toTestOverX).obj) (he b)))
    (mixed_nat C v h r)

end BandComparison

section TranslatedCharts
variable {v : ChartPlace H} {T : TowerParameter v M}
  (S : SplittingCharts T (baseField v) 2) (a : Fˣ)

private def translatedAlgebra : CommAlgCat.FiniteEtale.{u} S.charts.integral.test.carrier :=
  C.Y.cover.alg (S.point.testOverV.scalarAct a).toTestOverX

-- Index the comparison by the chart carriers, so that the restriction algebra
-- structures are exactly those of the exhaustion.
private def bandTheta (m : {m : ℕ // 2 < m}) :
    letI := S.point.toV.toAlgebra
    ((S.charts.mixed m).test.carrier ⊗[S.charts.integral.test.carrier]
      (S.charts.integral.test.carrier ⊗[v.w.adicCompletionIntegers H] (C.localModel v).obj))
      ≃ₐ[(S.charts.mixed m).test.carrier]
        ((S.charts.mixed m).test.carrier ⊗[S.charts.integral.test.carrier]
          (translatedAlgebra C S a).obj) :=
  (theta C ((S.band m).scalarAct a) (resI S a m)).choose

private theorem bandTheta_natural (m k : {m : ℕ // 2 < m}) (h : m ≤ k) :
    letI := S.point.toV.toAlgebra
    ∀ y, Algebra.TensorProduct.map (S.charts.transitionAlg m k h)
      (AlgHom.id _ (translatedAlgebra C S a).obj)
      (bandTheta C S a k (1 ⊗ₜ[S.charts.integral.test.carrier] y)) =
        bandTheta C S a m (1 ⊗ₜ[S.charts.integral.test.carrier] y) := by
  let := S.point.toV.toAlgebra
  intro y
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul b r =>
    let j := bandTransition S m k h
    let φ : LocalTestOverX.Hom ((S.band k).scalarAct a) ((S.band m).scalarAct a) :=
      ⟨scalarEndoMap M a j.toHom, j.comm_toK⟩
    exact theta_generator C (resI S a k) (resI S a m) φ (S.charts.transition_res m k h)
      (S.charts.transitionAlg m k h) (S.charts.transitionAlg_apply m k h) b r

private theorem resI_injective (m) :
    Function.Injective (C.Y.cover.pullbackMap (resI S a m).toHom) := by
  have : Module.Finite S.charts.integral.test.carrier (translatedAlgebra C S a).obj :=
    inferInstanceAs (Module.Finite S.charts.integral.test.carrier (translatedAlgebra C S a))
  have : Algebra.Etale S.charts.integral.test.carrier (translatedAlgebra C S a).obj :=
    inferInstanceAs (Algebra.Etale S.charts.integral.test.carrier (translatedAlgebra C S a))
  intro x y h
  let f := (resI S a m).toHom
  exact S.charts.finite_restriction_injective (translatedAlgebra C S a).obj m
    ((coverBaseChange C.Y.cover f).injective
      ((coverBaseChange_one C.Y.cover f x).trans
        (h.trans (coverBaseChange_one C.Y.cover f y).symm)))

private theorem extend_bands :
    let W := S.point.testOverV.scalarAct a
    letI := W.toV.toAlgebra
    ∃! e : (W.test.carrier ⊗[v.w.adicCompletionIntegers H] (C.localModel v).obj)
        ≃ₐ[W.test.carrier] (C.Y.cover.alg W.toTestOverX).obj,
      ∀ m r, C.Y.cover.pullbackMap (resI S a m).toHom
        (e (1 ⊗ₜ[v.w.adicCompletionIntegers H] r)) =
          C.mixedIso v ((S.band m).scalarAct a) (C.genericValue v ((S.band m).scalarAct a) r) := by
  let A := S.charts.integral.test.carrier
  let V := v.w.adicCompletionIntegers H
  let := S.point.toV.toAlgebra
  let B := (translatedAlgebra C S a).obj
  have : Module.Finite A B :=
    inferInstanceAs (Module.Finite S.charts.integral.test.carrier (translatedAlgebra C S a))
  have : Algebra.Etale A B :=
    inferInstanceAs (Algebra.Etale S.charts.integral.test.carrier (translatedAlgebra C S a))
  have : Module.Finite V (C.localModel v).obj :=
    inferInstanceAs (Module.Finite (v.w.adicCompletionIntegers H) (C.localModel v))
  have : Algebra.Etale V (C.localModel v).obj :=
    inferInstanceAs (Algebra.Etale (v.w.adicCompletionIntegers H) (C.localModel v))
  obtain ⟨e,he,_⟩ := extend_isom S.charts (A ⊗[V] (C.localModel v).obj) B
    (bandTheta C S a) (bandTheta_natural C S a)
  have hx (m) (r : (C.localModel v).obj) :
      C.Y.cover.pullbackMap (resI S a m).toHom (e (1 ⊗ₜ[V] r)) =
        C.mixedIso v ((S.band m).scalarAct a) (C.genericValue v ((S.band m).scalarAct a) r) := by
    let f := resI S a m
    have h := (theta C ((S.band m).scalarAct a) f).choose_spec 1 r
    let L := (S.band m).scalarAct a
    let j := algebraMap L.test.carrier (C.Y.cover.alg L.toTestOverX).obj
    have hj : j (f.hom.toRingHom 1) = 1 :=
      (congrArg j (map_one f.hom.toRingHom)).trans (map_one j)
    refine (coverBaseChange_one C.Y.cover f.toHom (e (1 ⊗ₜ[V] r))).symm.trans ?_
    refine (congrArg (coverBaseChange C.Y.cover f.toHom) (he m (1 ⊗ₜ[V] r))).trans (h.trans ?_)
    exact (congrArg (· * C.mixedIso v L (C.genericValue v L r)) hj).trans (one_mul _)
  let := (S.point.testOverV.scalarAct a).toV.toAlgebra
  let i : {m : ℕ // 2 < m} := ⟨3, by decide⟩
  exact ⟨e, hx, fun d hd ↦ scalarExtension_ext fun r ↦
    resI_injective C S a i ((hd i r).trans (hx i r).symm)⟩

end TranslatedCharts

section Presentations
variable {v : ChartPlace H} {T : TowerParameter v M}
  (S : SplittingCharts T (baseField v) 2) (a : Fˣ)
  {W Z : IntegralLocalTest M v.w}

-- Translating a test only moves the point. Keep the same map of rings
-- when moving a scalar from the source to the target or conversely.
private def untranslate (f : IntegralLocalTest.Hom (W.scalarAct a) Z) :
    IntegralLocalTest.Hom W (Z.scalarAct a⁻¹) := by
  have he : a • W.pt.map f.hom = Z.pt :=
    (scalarAct_map M f.hom a W.pt).symm.trans f.map_pt
  exact ⟨⟨f.hom, (inv_smul_smul a (W.pt.map f.hom)).symm.trans
    (congrArg (a⁻¹ • ·) he)⟩, f.comm_toV⟩

private def translate (f : IntegralLocalTest.Hom W (Z.scalarAct a⁻¹)) :
    IntegralLocalTest.Hom (W.scalarAct a) Z := by
  have he : W.pt.map f.hom = a⁻¹ • Z.pt := f.map_pt
  exact ⟨⟨f.hom, (scalarAct_map M f.hom a W.pt).trans
    ((congrArg (a • ·) he).trans (smul_inv_smul a Z.pt))⟩, f.comm_toV⟩

private theorem translated_unique (f g : IntegralLocalTest.Hom (S.point.testOverV.scalarAct a) W) :
    f = g :=
  IntegralLocalTest.Hom.ext (UniformTateTest.Hom.ext
    (chart_unique S.point (untranslate a f) (untranslate a g)))

open Filter in
private theorem mixed_bound (Q : LocalTestOverX M v.w)
    (f : IntegralLocalTest.Hom S.point.testOverV Q.integral) :
    ∃ m : {m : ℕ // 2 < m}, Factors T Q.integral (closed 2 m.val S.charts.hN m.property) := by
  have h₁ := (S.point.factor_iff Q.integral).mpr ⟨f⟩
  have hπ : (v.π : v.w.adicCompletion H) ≠ 0 :=
    Valued.v.ne_zero_iff.mp (by rw [v.uniformizer]; exact WithZero.exp_ne_zero)
  have hp : IsUnit (Q.integral.toV v.π) := hπ.isUnit.map Q.toK
  obtain ⟨u,hu⟩ := hp.exists_right_inv
  let t := T.root Q.integral 0
  have ht : IsTopologicallyNilpotent t := (T.punctured Q.integral).isTopologicallyNilpotent
  have h : Tendsto (fun m : ℕ ↦ u * t^m) atTop (nhds 0) := by
    simpa only [mul_zero] using! (tendsto_const_nhds (x := u)).mul ht
  obtain ⟨m,hm,hpos⟩ := ((h.eventually_mem (Q.test.isOpen_plus.mem_nhds Q.test.plus.zero_mem)).and
    (eventually_gt_atTop 2)).exists
  refine ⟨⟨m,hpos⟩, ?_⟩
  simp only [closed, Factors, Rat.den_natCast, Rat.num_natCast, Int.toNat_natCast, pow_one]
  exact ⟨hp, h₁, u * t^m, hm, by rw [← mul_assoc, hu, one_mul]⟩

private theorem band_factor (Q : LocalTestOverX M v.w)
    (f : IntegralLocalTest.Hom S.point.testOverV Q.integral) :
    ∃ m, Nonempty (LocalTestOverX.Hom (S.band m) Q) := by
  obtain ⟨m, hm⟩ := mixed_bound S Q f
  obtain ⟨φ⟩ := ((S.mixed m).factor_iff Q.integral).mp hm
  refine ⟨m, ⟨φ.toHom, ?_⟩⟩
  apply IsLocalization.ringHom_ext (nonZeroDivisors (v.w.adicCompletionIntegers H))
  refine RingHom.ext fun b ↦ ?_
  have hc : (S.band m).integral.toV b = (S.mixed m).toV b :=
    (S.charts.mixed m).ext fun i ↦
      (S.scalar_coeff m _ i).trans ((S.mixed m).constants b i).symm
  exact (congrArg φ.hom.toRingHom hc).trans (RingHom.congr_fun φ.comm_toV b)

private theorem translated_factor (L : LocalTestOverX M v.w)
    (f : IntegralLocalTest.Hom (S.point.testOverV.scalarAct a) L.integral) :
    ∃ m, Nonempty (LocalTestOverX.Hom ((S.band m).scalarAct a) L) := by
  obtain ⟨m, ⟨φ⟩⟩ := band_factor S (L.scalarAct a⁻¹) (untranslate a f)
  have he : (S.band m).pt.map φ.hom = a⁻¹ • L.pt := φ.map_pt
  exact ⟨m, ⟨⟨⟨φ.hom, (scalarAct_map M φ.hom a (S.band m).pt).trans
    ((congrArg (a • ·) he).trans (smul_inv_smul a L.pt))⟩, φ.comm_toK⟩⟩⟩

private theorem common_chart (W Z : IntegralLocalTest M v.w) :
    ∃ a : Fˣ, Nonempty (IntegralLocalTest.Hom (S.point.testOverV.scalarAct a) W) ∧
      Nonempty (IntegralLocalTest.Hom (S.point.testOverV.scalarAct a) Z) := by
  obtain ⟨m,hm⟩ := shift_bound T W
  obtain ⟨n,hn⟩ := shift_bound T Z
  have h : ((↑(m*n) : ℕ) : F) ≠ 0 := by exact_mod_cast (m*n).ne_zero
  let a := Units.mk0 _ h
  have ha : (a⁻¹ : Fˣ).val = (↑(m*n) : F)⁻¹ := Units.val_inv_eq_inv_val _
  obtain ⟨f⟩ := (S.point.factor_iff _).mp (hm n a⁻¹ ha)
  obtain ⟨g⟩ := (S.point.factor_iff _).mp (hn m a⁻¹ (by rw [mul_comm n m]; exact ha))
  exact ⟨a, ⟨translate a f⟩, ⟨translate a g⟩⟩

-- Equality on the finite endpoints implies agreement on every mixed target.
private theorem chart_good : ∃! e, Good C (S.point.testOverV.scalarAct a) e := by
  obtain ⟨e,he,huniq⟩ := extend_bands C S a
  refine ⟨e, ?_, fun d hd ↦ huniq d fun m r ↦ hd _ (resI S a m) r⟩
  intro L f r
  obtain ⟨m, ⟨φ⟩⟩ := translated_factor S a L f
  let i := resI S a m
  let j : IntegralLocalTest.Hom ((S.band m).scalarAct a).integral L.integral :=
    ⟨φ.toHom, RingHom.ext fun b ↦ RingHom.congr_fun φ.comm_toK b⟩
  rw [translated_unique S a f (icomp i j)]
  exact (cover_comp_apply C.Y.cover i.toHom j.toHom _).trans
    ((congrArg (C.Y.cover.pullbackMap j.toHom) (he m r)).trans (mixed_nat C v φ r))

end Presentations

section IntegralDescent
variable {v : ChartPlace H} {T : TowerParameter v M}
  (S : SplittingCharts T (baseField v) 2) {U W Z : IntegralLocalTest M v.w}

private theorem change_comp (f : IntegralLocalTest.Hom U W) (g : IntegralLocalTest.Hom W Z) (e) :
    changeIso C g (changeIso C f e) = changeIso C (icomp f g) e := by
  let := Z.toV.toAlgebra
  refine scalarExtension_ext fun r ↦ ?_
  rw [change_one, change_one, change_one]
  exact (cover_comp_apply C.Y.cover f.toHom g.toHom _).symm

private theorem change_tmul (f : IntegralLocalTest.Hom W Z) (e)
    (b : W.test.carrier) (r : (C.localModel v).obj) :
    letI := W.toV.toAlgebra
    letI := Z.toV.toAlgebra
    C.Y.cover.pullbackMap f.toHom (e (b ⊗ₜ[v.w.adicCompletionIntegers H] r)) =
      changeIso C f e (f.hom.toRingHom b ⊗ₜ[v.w.adicCompletionIntegers H] r) := by
  let := W.toV.toAlgebra
  let := Z.toV.toAlgebra
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, Algebra.smul_def, map_mul,
    cover_scalar_apply, ← change_one]
  symm
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, Algebra.smul_def]

-- Two presentations admit a common source. From there the maps into W
-- agree, and the two intermediate values are forced by chart uniqueness.
private theorem presentation_independent {a b : Fˣ}
    (f : IntegralLocalTest.Hom (S.point.testOverV.scalarAct a) W)
    (g : IntegralLocalTest.Hom (S.point.testOverV.scalarAct b) W)
    {e d} (he : Good C (S.point.testOverV.scalarAct a) e)
    (hd : Good C (S.point.testOverV.scalarAct b) d) :
    changeIso C f e = changeIso C g d := by
  obtain ⟨c, ⟨i⟩, ⟨j⟩⟩ := common_chart S (S.point.testOverV.scalarAct a)
    (S.point.testOverV.scalarAct b)
  obtain ⟨p,hp,_⟩ := chart_good C S c
  have hi := (chart_good C S a).unique he (good_change C i hp)
  have hj := (chart_good C S b).unique hd (good_change C j hp)
  rw [hi, hj, change_comp, change_comp, translated_unique S c (icomp i f) (icomp j g)]

private theorem presentation_value (W : IntegralLocalTest M v.w) :
    ∃ e, Good C W e ∧ ∀ (a : Fˣ) (f : IntegralLocalTest.Hom (S.point.testOverV.scalarAct a) W)
      (d), Good C (S.point.testOverV.scalarAct a) d → changeIso C f d = e := by
  obtain ⟨a, ⟨f⟩, _⟩ := common_chart S W W
  obtain ⟨d,hd,_⟩ := chart_good C S a
  exact ⟨changeIso C f d, good_change C f hd, fun _ g _ hp ↦
    presentation_independent C S g f hp hd⟩

private theorem family_good {d : C.IntegralFamily v} (hd : C.ExtendsMixed v d)
    (W : IntegralLocalTest M v.w) : Good C W (d W) := by
  intro L f r
  have h := hd.natural f 1 r
  rw [map_one] at h
  exact h.trans (hd.agreement L r)

private theorem family_change {d : C.IntegralFamily v} (hd : C.ExtendsMixed v d)
    (f : IntegralLocalTest.Hom W Z) : changeIso C f (d W) = d Z := by
  let := Z.toV.toAlgebra
  refine scalarExtension_ext fun r ↦ ?_
  have h := hd.natural f 1 r
  rw [map_one] at h
  exact (change_one C f (d W) r).trans h

end IntegralDescent

end IntegralExtension

/-- Paper: Complete Lemma IV.1.4.2.2 (iv:endpoint), p. 387. The given mixed
identification extends uniquely across π = 0 with the finite étale V-model. -/
theorem existsUnique_integralIso : ∃! f, C.ExtendsMixed v f := by
  obtain ⟨T⟩ := towerParameter_nonempty v M
  obtain ⟨S⟩ := splittingCharts_nonempty T (LocalChart.baseField v) 2 (by decide)
  choose e he using presentation_value C S
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · intro W Z f b r
    obtain ⟨a, ⟨i⟩, _⟩ := common_chart S W W
    obtain ⟨d,hd,_⟩ := chart_good C S a
    have h : changeIso C f (e W) = e Z := by
      rw [← (he W).2 a i d hd, change_comp]
      exact (he Z).2 a (icomp i f) d hd
    rw [← h]
    exact change_tmul C f (e W) b r
  · intro L r
    let i : IntegralLocalTest.Hom L.integral L.integral :=
      ⟨𝟙 L.integral.toTestOverX, RingHom.id_comp _⟩
    refine Eq.trans ?_ ((he L.integral).1 L i r)
    exact (RingHom.congr_fun (C.Y.cover.pullbackMap_id L.integral.toTestOverX) _).symm
  · intro d hd
    funext W
    obtain ⟨a, ⟨i⟩, _⟩ := common_chart S W W
    exact (family_change C hd i).symm.trans
      ((he W).2 a i _ (family_good C hd _))

/-- Paper: Complete IV.1.4.2, p. 387. The local identification used to
prescribe sections on the integral puncture. -/
@[expose] def integralIso : C.IntegralFamily v := (C.existsUnique_integralIso v).exists.choose

theorem integralIso_spec : C.ExtendsMixed v (C.integralIso v) :=
  (C.existsUnique_integralIso v).exists.choose_spec

/-- The two successive extensions agree with the initial identification on
the entire nonempty invertible-log locus. -/
theorem integralIso_on_log (W : InvertibleLogTest M v.w) (r : (C.localModel v).obj) :
    letI := W.toLocalTestOverX.integral.toV.toAlgebra
    C.integralIso v W.toLocalTestOverX.integral (1 ⊗ₜ[v.w.adicCompletionIntegers H] r) =
      invertibleLogIso M v.w v.p v.prime v.above C.Y C.P C.e W
        (C.genericValue v W.toLocalTestOverX r) := by
  refine ((C.integralIso_spec v).agreement W.toLocalTestOverX r).trans ?_
  exact DFunLike.congr_fun (C.mixedIso_on_log v W) _

/-- Paper: Complete IV.1.4.2, p. 387. The normalization over B is finite. -/
theorem normalization_finite :
    Module.Finite (𝓞 H) (integralClosure (𝓞 H) C.P.V.unop.obj) := by
  obtain ⟨I, _, L, _, _, e, hL⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod H C.P.V.unop.obj).mp inferInstance
  let (i : I) : Algebra (𝓞 H) (L i) := ((algebraMap H (L i)).comp (algebraMap (𝓞 H) H)).toAlgebra
  have (i : I) : IsScalarTower (𝓞 H) H (L i) := .of_algebraMap_eq' rfl
  have (i : I) : Module.Finite (𝓞 H) (integralClosure (𝓞 H) (L i)) :=
    have : FiniteDimensional H (L i) := (hL i).1
    have := (hL i).2
    IsIntegralClosure.finite (𝓞 H) H (L i) _
  let f (i : I) := ((Pi.evalAlgHom H L i).comp e.toAlgHom).restrictScalars (𝓞 H)
  let φ := AlgHom.pi fun i ↦ (f i).mapIntegralClosure
  refine Module.Finite.of_injective φ.toLinearMap fun x y h ↦ Subtype.ext (e.injective ?_)
  funext i
  exact congrArg Subtype.val (congrFun h i)

section

open scoped AdicCompletionExtension

/-- The integral and generic semilocal decompositions identify the completed normalization. -/
private theorem integralClosure_completion_field {R K L : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (w : HeightOneSpectrum R) :
    ∃ e : (w.adicCompletionIntegers K ⊗[R] integralClosure R L) ≃ₐ[w.adicCompletionIntegers K]
        integralClosure (w.adicCompletionIntegers K) (w.adicCompletion K ⊗[K] L),
      ∀ s : integralClosure R L, (e (1 ⊗ₜ[R] s)).val = 1 ⊗ₜ[K] s.val := by
  let V := w.adicCompletionIntegers K
  let B := integralClosure R L
  let Kv := w.adicCompletion K
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  have : IsDedekindDomain B := integralClosure.isDedekindDomain R K L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).2 fun a b h ↦ by
    apply IsFractionRing.injective R K
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R K L,
      IsScalarTower.algebraMap_apply R B L, IsScalarTower.algebraMap_apply R B L, h]
  let I := {v : HeightOneSpectrum B // v.asIdeal.LiesOver w.asIdeal}
  have : Finite I := Finite.of_equiv _ (w.liesOverEquivPrimesOver B).symm
  let Lw (i : I) := i.val.adicCompletion L
  let Ow (i : I) := i.val.adicCompletionIntegers L
  let eK : Kv ⊗[K] L ≃ₐ[Kv] ∀ i, Lw i := w.adicCompletionSemilocalEquiv K B L
  let eV : V ⊗[R] B ≃ₐ[V] ∀ i, Ow i := w.adicCompletionIntegersSemilocalEquiv K B L
  let j (i : I) : Ow i ≃ₐ[V] integralClosure V (Lw i) :=
    IsIntegralClosure.equiv V (Ow i) (Lw i) (integralClosure V (Lw i))
  let q := (eK.restrictScalars V).mapIntegralClosure.trans (integralClosurePiAlgEquiv V Lw)
  let e := eV.trans ((AlgEquiv.piCongrRight j).trans q.symm)
  refine ⟨e, fun s ↦ eK.injective ?_⟩
  funext i
  have hq (x : integralClosure V (Kv ⊗[K] L)) : (q x i).val = eK x.val i :=
    (integralClosurePiAlgEquiv_apply V Lw ((eK.restrictScalars V).mapIntegralClosure x) i).trans
      (congrFun (AlgEquiv.coe_mapIntegralClosure (eK.restrictScalars V) x) i)
  rw [← hq]
  have he : q (e (1 ⊗ₜ[R] s)) = (AlgEquiv.piCongrRight j) (eV (1 ⊗ₜ[R] s)) :=
    q.apply_symm_apply _
  rw [he, AlgEquiv.piCongrRight_apply]
  have hc := w.adicCompletionIntegersSemilocalEquiv_fieldCompatibility
    (K := K) (B := B) (L := L) (1 ⊗ₜ[R] s)
  rw [HeightOneSpectrum.adicCompletionIntegersSemilocalToField_tmul] at hc
  exact (IsIntegralClosure.algebraMap_equiv V (Ow i) (Lw i) (integralClosure V (Lw i))
    (eV (1 ⊗ₜ[R] s) i)).trans (congrFun hc.symm i)

/-- Completion commutes with integral closure in a finite étale generic algebra. -/
private theorem integralClosure_completion {R K E : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing E] [Algebra K E]
    [Algebra R E] [IsScalarTower R K E] [Algebra.Etale K E] (w : HeightOneSpectrum R) :
    ∃ e : (w.adicCompletionIntegers K ⊗[R] integralClosure R E) ≃ₐ[w.adicCompletionIntegers K]
        integralClosure (w.adicCompletionIntegers K) (w.adicCompletion K ⊗[K] E),
      ∀ s : integralClosure R E, (e (1 ⊗ₜ[R] s)).val = 1 ⊗ₜ[K] s.val := by
  classical
  let V := w.adicCompletionIntegers K
  let Kv := w.adicCompletion K
  obtain ⟨I, _, L, _, _, d, hL⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K E).mp inferInstance
  let := Fintype.ofFinite I
  let (i : I) : Algebra R (L i) := ((algebraMap K (L i)).comp (algebraMap R K)).toAlgebra
  have (i : I) : IsScalarTower R K (L i) := .of_algebraMap_eq' rfl
  have hd (i : I) := by
    have : FiniteDimensional K (L i) := (hL i).1
    have := (hL i).2
    exact integralClosure_completion_field (K := K) (L := L i) w
  choose j hj using hd
  let dR := (d.restrictScalars R).mapIntegralClosure.trans (integralClosurePiAlgEquiv R L)
  let eV := (Algebra.TensorProduct.congr (AlgEquiv.refl : V ≃ₐ[V] V) dR).trans
    (Algebra.TensorProduct.piRight R V V (fun i ↦ integralClosure R (L i)))
  let eK := (Algebra.TensorProduct.congr (AlgEquiv.refl : Kv ≃ₐ[Kv] Kv) d).trans
    (Algebra.TensorProduct.piRight K Kv Kv L)
  let q := (eK.restrictScalars V).mapIntegralClosure.trans
    (integralClosurePiAlgEquiv V (fun i ↦ Kv ⊗[K] L i))
  let e := eV.trans ((AlgEquiv.piCongrRight j).trans q.symm)
  refine ⟨e, fun s ↦ eK.injective ?_⟩
  funext i
  have hq (x : integralClosure V (Kv ⊗[K] E)) : (q x i).val = eK x.val i :=
    (integralClosurePiAlgEquiv_apply V (fun i ↦ Kv ⊗[K] L i)
      ((eK.restrictScalars V).mapIntegralClosure x) i).trans
      (congrFun (AlgEquiv.coe_mapIntegralClosure (eK.restrictScalars V) x) i)
  rw [← hq]
  have he : q (e (1 ⊗ₜ[R] s)) = (AlgEquiv.piCongrRight j) (eV (1 ⊗ₜ[R] s)) :=
    q.apply_symm_apply _
  rw [he, AlgEquiv.piCongrRight_apply]
  simp only [eK, eV, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply,
    Algebra.TensorProduct.piRight_tmul]
  have hr : (dR s i).val = d s.val i :=
    (integralClosurePiAlgEquiv_apply R L ((d.restrictScalars R).mapIntegralClosure s) i).trans
      (congrFun (AlgEquiv.coe_mapIntegralClosure (d.restrictScalars R) s) i)
  exact (hj i (dR s i)).trans (congrArg (fun x : L i ↦ (1 : Kv) ⊗ₜ[K] x) hr)

end

/-- Paper: Complete IV.1.4.2, p. 387. The normalization over B is étale
by unramifiedness at every finite place. -/
theorem normalization_etale :
    Algebra.Etale (𝓞 H) (integralClosure (𝓞 H) C.P.V.unop.obj) := by
  let A := integralClosure (𝓞 H) C.P.V.unop.obj
  have : Module.Finite (𝓞 H) A := C.normalization_finite
  have : Algebra.FinitePresentation (𝓞 H) A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Module.IsTorsionFree (𝓞 H) C.P.V.unop.obj :=
    Module.IsTorsionFree.trans_faithfulSMul (𝓞 H) H C.P.V.unop.obj
  have : Module.IsTorsionFree (𝓞 H) A := Subalgebra.instIsTorsionFree A
  have : Algebra.FormallyUnramified (𝓞 H) A := by
    constructor
    refine (subsingleton_iff_forall_subsingleton_adicCompletionIntegers_tensor
      H Ω[A⁄𝓞 H] (RingOfIntegers.not_isField H)).mpr fun w ↦ ?_
    obtain ⟨v, rfl, _⟩ := chartPlace_exists w
    obtain ⟨e, _⟩ := integralClosure_completion (K := H) (E := C.P.V.unop.obj) v.w
    have := C.unramified_at v
    let V := v.w.adicCompletionIntegers H
    have : Algebra.Etale V (V ⊗[𝓞 H] A) := Algebra.Etale.of_equiv e.symm
    let _ : Algebra A (V ⊗[𝓞 H] A) := Algebra.TensorProduct.rightAlgebra
    exact (KaehlerDifferential.tensorKaehlerEquivBase (𝓞 H) V A (V ⊗[𝓞 H] A)).subsingleton
  exact Algebra.Etale.of_formallyUnramified_of_flat (S := A)

/-- Paper: Complete IV.1.4.2, p. 387. P_B together with its equivariant
inclusion into P_H on rings, identifying the integral closure and the
generic fibre. The D-action is on the finite étale B-scheme. -/
structure Normalization where
  P : Action (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ
  ι : P.V.unop.obj →ₐ[𝓞 H] C.P.V.unop.obj
  injective : Function.Injective ι
  image : ∀ r, r ∈ Set.range ι ↔ IsIntegral (𝓞 H) r
  equivariant : ∀ a r, ι (((P.ρ a).asHom.unop).hom.hom r) =
    ((C.P.ρ a).asHom.unop).hom.hom (ι r)
  generic : (H ⊗[𝓞 H] P.V.unop.obj) ≃ₐ[H] C.P.V.unop.obj
  generic_spec : ∀ r, generic (1 ⊗ₜ[𝓞 H] r) = ι r

/-- Paper: Complete IV.1.4.2, p. 387. The scalar action extends over
the normalization. -/
theorem normalization_nonempty : Nonempty C.Normalization := by
  let E := C.P.V.unop.obj
  let A := integralClosure (𝓞 H) E
  have : Module.Finite (𝓞 H) A := C.normalization_finite
  have : Algebra.Etale (𝓞 H) A := C.normalization_etale
  let σ (a : Fˣ) : E →ₐ[H] E := ((C.P.ρ a).asHom.unop).hom.hom
  let τ (a : Fˣ) : A →ₐ[𝓞 H] A := ((σ a).restrictScalars (𝓞 H)).mapIntegralClosure
  let P : Action (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ :=
    { V := op (CommAlgCat.FiniteEtale.of (𝓞 H) A)
      ρ :=
        { toFun := fun a ↦ End.of (CommAlgCat.FiniteEtale.ofHom (τ a)).op
          map_one' := by
            have h : σ 1 = AlgHom.id H E :=
              congrArg (fun x : End C.P.V ↦ x.asHom.unop.hom.hom) (map_one C.P.ρ)
            have hτ : τ 1 = AlgHom.id (𝓞 H) A :=
              AlgHom.ext fun r ↦ Subtype.ext (DFunLike.congr_fun h r.val)
            exact congrArg (fun f ↦ End.of (CommAlgCat.FiniteEtale.ofHom f).op) hτ
          map_mul' := fun a b ↦ by
            have h : σ (a * b) = (σ b).comp (σ a) :=
              congrArg (fun x : End C.P.V ↦ x.asHom.unop.hom.hom) (map_mul C.P.ρ a b)
            have hτ : τ (a * b) = (τ b).comp (τ a) :=
              AlgHom.ext fun r ↦ Subtype.ext (DFunLike.congr_fun h r.val)
            exact congrArg (fun f ↦ End.of (CommAlgCat.FiniteEtale.ofHom f).op) hτ } }
  have : Algebra.IsIntegral H E := inferInstanceAs (Algebra.IsIntegral H C.P.V.unop.obj)
  have := integralClosure_isLocalization (𝓞 H) H E
  have : Algebra.IsPushout (𝓞 H) H A E :=
    (Algebra.isPushout_of_isLocalization (nonZeroDivisors (𝓞 H)) H A E).symm
  let generic := Algebra.IsPushout.equiv (𝓞 H) H A E
  have hgeneric (r : A) : generic (1 ⊗ₜ[𝓞 H] r) = A.val r := by
    simp only [generic, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    rfl
  refine ⟨{
    P := P
    ι := A.val
    injective := Subtype.val_injective
    image := ?_
    equivariant := fun _ _ ↦ rfl
    generic := generic
    generic_spec := hgeneric }⟩
  intro r
  exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.property, fun hr ↦ ⟨⟨r, hr⟩, rfl⟩⟩

variable {C} (P : C.Normalization)

/-- Paper: Complete IV.1.4.2, p. 387. Integral global coefficients map
to the finite étale V-model by the same scalar extension. -/
theorem Normalization.integral_at (v : ChartPlace H) (s : P.P.V.unop.obj) :
    IsIntegral (v.w.adicCompletionIntegers H)
      ((1 : v.w.adicCompletion H) ⊗ₜ[H] P.ι s) := by
  have hs := (P.image (P.ι s)).mp ⟨s, rfl⟩
  let f : C.P.V.unop.obj →ₐ[H] (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj) :=
    Algebra.TensorProduct.includeRight
  refine hs.map_of_comp_eq (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H))
    f.toRingHom (RingHom.ext fun b ↦ ?_)
  have hV : algebraMap (v.w.adicCompletionIntegers H) (v.w.adicCompletion H)
      (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b) =
        algebraMap (𝓞 H) (v.w.adicCompletion H) b := rfl
  simp only [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply, f, hV,
    IsScalarTower.algebraMap_apply (𝓞 H) H (v.w.adicCompletion H),
    IsScalarTower.algebraMap_apply (𝓞 H) H C.P.V.unop.obj]
  rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  rfl

/-- The canonical map on integral coefficients at w. -/
@[expose] def Normalization.atPlace (v : ChartPlace H) (s : P.P.V.unop.obj) :
    (C.localModel v).obj :=
  ⟨(1 : v.w.adicCompletion H) ⊗ₜ[H] P.ι s, P.integral_at v s⟩

/-- Paper: Complete IV.1.4.2, p. 387. The base change of P_B to V is
the local model, with the specified inclusion on generators. -/
theorem Normalization.baseChange (v : ChartPlace H) :
    ∃! e : (v.w.adicCompletionIntegers H ⊗[𝓞 H] P.P.V.unop.obj)
        ≃ₐ[v.w.adicCompletionIntegers H] (C.localModel v).obj,
      ∀ s, e (1 ⊗ₜ[𝓞 H] s) = P.atPlace v s := by
  let j := P.ι.codRestrict (integralClosure (𝓞 H) C.P.V.unop.obj)
    (fun s ↦ (P.image _).mp ⟨s, rfl⟩)
  have hj : Function.Bijective j := by
    refine ⟨fun _ _ h ↦ P.injective (congrArg Subtype.val h), fun t ↦ ?_⟩
    obtain ⟨s, hs⟩ := (P.image t.val).mpr t.property
    exact ⟨s, Subtype.ext hs⟩
  obtain ⟨e, he⟩ := integralClosure_completion (K := H) (E := C.P.V.unop.obj) v.w
  let V := v.w.adicCompletionIntegers H
  let d := (Algebra.TensorProduct.congr (AlgEquiv.refl : V ≃ₐ[V] V)
    (AlgEquiv.ofBijective j hj)).trans e
  have hd (s : P.P.V.unop.obj) : d (1 ⊗ₜ[𝓞 H] s) = P.atPlace v s :=
    Subtype.ext (he (j s))
  exact ⟨d, hd, fun _ hf ↦ scalarExtension_ext fun s ↦ (hf s).trans (hd s).symm⟩

section

/-- On the local normalization the action respects global generators and the mixed comparison. -/
private theorem Normalization.localAction (v : ChartPlace H) (a : Fˣ) :
    ∃ α : (C.localModel v).obj ≃ₐ[v.w.adicCompletionIntegers H] (C.localModel v).obj,
      (∀ s, α (P.atPlace v s) = P.atPlace v (((P.P.ρ a).asHom.unop).hom.hom s)) ∧
      ∀ (W : LocalTestOverX M v.w) (r : (C.localModel v).obj),
        C.Y.act a W.toTestOverX (C.mixedIso v (W.scalarAct a)
          (C.genericValue v (W.scalarAct a) r)) = C.mixedIso v W (C.genericValue v W (α r)) := by
  let K := v.w.adicCompletion H
  let V := v.w.adicCompletionIntegers H
  let iso := (C.P.ρAut a).asIso.unop
  let σ : C.P.V.unop.obj ≃ₐ[H] C.P.V.unop.obj :=
    { iso.hom.hom.hom with
      invFun := iso.inv.hom.hom
      left_inv := fun x ↦ congrArg (fun f : C.P.V.unop ⟶ C.P.V.unop ↦ f.hom x) iso.hom_inv_id
      right_inv := fun x ↦ congrArg (fun f : C.P.V.unop ⟶ C.P.V.unop ↦ f.hom x) iso.inv_hom_id }
  let τ := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) σ
  refine ⟨(τ.restrictScalars V).mapIntegralClosure, fun s ↦ ?_, fun W r ↦ ?_⟩
  · exact Subtype.ext (congrArg (fun y ↦ (1 : K) ⊗ₜ[H] y) (P.equivariant a s).symm)
  · let := W.instAlgebraH
    let j : K →ₐ[H] W.test.carrier := { W.toK with commutes' := fun _ ↦ rfl }
    let f := Algebra.TensorProduct.map j (AlgHom.id H C.P.V.unop.obj)
    let L := (C.Y.act a W.toTestOverX).toRingHom.comp
      ((C.mixedIso v (W.scalarAct a)).toRingHom.comp f.toRingHom)
    let R := (C.mixedIso v W).toRingHom.comp (f.toRingHom.comp τ.toRingHom)
    have h (x : K ⊗[H] C.P.V.unop.obj) : L x = R x := by
      induction x using TensorProduct.inductionOn with
      | tmul b s => exact C.mixedIso_equivariant v W a (j b) s
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    exact h r.val

/-- Pull back the translated family along the inverse coefficient action.
It agrees with the original family on the mixed locus, so uniqueness identifies them. -/
private theorem integralIso_intertwines (v : ChartPlace H) (a : Fˣ)
    (α : (C.localModel v).obj ≃ₐ[v.w.adicCompletionIntegers H] (C.localModel v).obj)
    (hα : ∀ (W : LocalTestOverX M v.w) (r : (C.localModel v).obj),
      C.Y.act a W.toTestOverX (C.mixedIso v (W.scalarAct a)
        (C.genericValue v (W.scalarAct a) r)) = C.mixedIso v W (C.genericValue v W (α r)))
    (W : IntegralLocalTest M v.w) (r : (C.localModel v).obj) :
    letI := W.toV.toAlgebra
    letI := (W.scalarAct a).toV.toAlgebra
    C.Y.act a W.toTestOverX
        (C.integralIso v (W.scalarAct a) (1 ⊗ₜ[v.w.adicCompletionIntegers H] r)) =
      C.integralIso v W (1 ⊗ₜ[v.w.adicCompletionIntegers H] α r) := by
  let V := v.w.adicCompletionIntegers H
  let f : C.IntegralFamily v := fun Z ↦
    letI := Z.toV.toAlgebra
    let θ : (Z.test.carrier ⊗[V] (C.localModel v).obj) ≃ₐ[Z.test.carrier]
        (C.Y.cover.alg ⟨Z.test, a • Z.pt⟩).obj := C.integralIso v (Z.scalarAct a)
    (Algebra.TensorProduct.congr (AlgEquiv.refl : Z.test.carrier ≃ₐ[Z.test.carrier] Z.test.carrier)
      α.symm).trans (θ.trans (C.Y.act a Z.toTestOverX))
  have hf : C.ExtendsMixed v f := by
    constructor
    · intro U Z φ b s
      let := (U.scalarAct a).toV.toAlgebra
      let ψ : IntegralLocalTest.Hom (U.scalarAct a) (Z.scalarAct a) :=
        ⟨scalarEndoMap M a φ.toHom, φ.comm_toV⟩
      exact (C.Y.act_natural a φ.toHom
        (C.integralIso v (U.scalarAct a) (b ⊗ₜ[V] α.symm s))).symm.trans
          (congrArg (C.Y.act a Z.toTestOverX) ((C.integralIso_spec v).natural ψ b (α.symm s)))
    · intro U s
      refine (congrArg (C.Y.act a U.toTestOverX)
        ((C.integralIso_spec v).agreement (U.scalarAct a) (α.symm s))).trans ?_
      exact (hα U (α.symm s)).trans
        (congrArg (fun x ↦ C.mixedIso v U (C.genericValue v U x)) (α.apply_symm_apply s))
  let := W.toV.toAlgebra
  let := (W.scalarAct a).toV.toAlgebra
  have he : f = C.integralIso v := (C.existsUnique_integralIso v).unique hf (C.integralIso_spec v)
  exact (congrArg (fun x ↦ C.Y.act a W.toTestOverX
    (C.integralIso v (W.scalarAct a) (1 ⊗ₜ[V] x))) (α.symm_apply_apply r).symm).trans
      (congrArg (fun d : C.IntegralFamily v ↦ d W (1 ⊗ₜ[V] α r)) he)

end

/-- Paper: Complete IV.1.4.2, p. 387. On global integral generators,
the local identifications intertwine the prescribed action of every a ∈ Fˣ. -/
theorem Normalization.integralIso_equivariant (v : ChartPlace H)
    (W : IntegralLocalTest M v.w) (a : Fˣ) (s : P.P.V.unop.obj) :
    letI := W.toV.toAlgebra
    letI := (W.scalarAct a).toV.toAlgebra
    C.Y.act a W.toTestOverX
        (C.integralIso v (W.scalarAct a) (1 ⊗ₜ[v.w.adicCompletionIntegers H] P.atPlace v s)) =
      C.integralIso v W (1 ⊗ₜ[v.w.adicCompletionIntegers H]
        P.atPlace v (((P.P.ρ a).asHom.unop).hom.hom s)) := by
  obtain ⟨α, hs, hα⟩ := P.localAction v a
  let := W.toV.toAlgebra
  exact (integralIso_intertwines v a α hα W (P.atPlace v s)).trans
    (congrArg (fun x ↦ C.integralIso v W (1 ⊗ₜ[v.w.adicCompletionIntegers H] x)) (hs s))

end HorizontalComparison

end Masullo.PartIV.Chapter1
