module

public import Masullo.PartIV.Chapter1.LocalCompletionPoints
public import Masullo.PartIV.Chapter1.LargeGenericCovers
public import Masullo.PartIV.Chapter1.ScalarGlobalCFTLocal
import Masullo.PartIV.Chapter1.LocalGlobalDescent_Imports

/-! Complete §IV.1.7 (2026-12-13), completion and continuous descent, p. 394. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalGlobalComparison

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped CategoryTheory.PreGaloisCategory TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "ΠB" => Gal((maximalUnramifiedExtension H) / H)

open ScalarGlobalCFT

/-- Paper: Complete (IV.1.7.1.1) (iv:map1), p. 394. The continuous completion
of the local group receives the completion of the discrete scalars, onto
by density and compactness. We use the same λ as in (IV.1.9.3.1). -/
theorem lambdaV_surjective (v : HeightOneSpectrum (𝓞 F)) :
    Function.Surjective (lambdaV F v) := by
  classical
  intro y
  let t (w : HeightOneSpectrum (𝓞 F)) : Hat (w.adicCompletion F)ˣ :=
    if h : v = w then h ▸ y else 1
  obtain ⟨d, hd⟩ := lambdaAll_surjective F t
  refine ⟨d, ?_⟩
  rw [← lambdaAll_apply, hd]
  simp only [t, dite_true]

section Span

variable {B : Base D} {U W : X M B}

section

private theorem translated_point (d : Fˣ) (W : X M B) :
    (translate D (Units.map (algebraMap F E).toMonoidHom d) W.toIntegralLocalTest).pt =
      d • W.pt := by
  have hpt {S T : IntegralLocalTest M D.w.w} (e : S = T) : HEq S.pt T.pt :=
    e ▸ HEq.rfl
  have hp := hpt (translate_global D d W.toIntegralLocalTest)
  exact eq_of_heq hp

end

/-- Paper: Complete (IV.1.7.1.2) (iv:span), p. 394. Arrows of the middle
action groupoid on the local tests. The label is in discrete Fˣ. -/
structure DiscreteArrow (U W : X M B) where
  d : Fˣ
  φ : U.test ⟶ W.test
  coeff : φ.toRingHom.comp U.coeff = W.coeff
  point : U.pt.map φ = d • W.pt

/-- Paper: Complete (IV.1.7.1.2), p. 394. Left arrow, retaining the global
scalar label and forgetting the extra coefficients. -/
@[expose] def DiscreteArrow.left (f : DiscreteArrow U W) :
    U.toTestOverX ⟶ (scalarEndo M f.d).obj W.toTestOverX :=
  ⟨f.φ, f.point⟩

/-- Paper: Complete (IV.1.7.1.2), p. 394. The two scalar actions agree
on the point in the target of a discrete arrow. -/
theorem DiscreteArrow.translate_point (f : DiscreteArrow U W) :
    U.pt.map f.φ = (translate D (Units.map (algebraMap F E).toMonoidHom f.d)
      W.toIntegralLocalTest).pt := by
  exact f.point.trans (translated_point f.d W).symm

/-- Paper: Complete (IV.1.7.1.2), p. 394. The right arrow on the same
test uses the scalar inclusion, without a continuity condition on the source. -/
@[expose] def DiscreteArrow.right (f : DiscreteArrow U W) :
    LocalCompletion.Arrow ⟨B, ⊤⟩ U W :=
  ⟨Units.map (algebraMap F E).toMonoidHom f.d, Subgroup.mem_top _, f.φ, f.coeff,
    f.translate_point⟩

/-- Paper: Complete (IV.1.7.1.2), p. 394. Identities in the middle
presentation are carried to identity arrows on both sides. -/
theorem DiscreteArrow.identity (U : X M B) :
    ∃ f : DiscreteArrow U U, f.d = 1 ∧ f.left.hom = 𝟙 U.test ∧
      f.right.a = 1 ∧ f.right.φ = 𝟙 U.test := by
  refine ⟨⟨1, 𝟙 U.test, RingHom.id_comp _, ?_⟩, rfl, rfl, map_one _, rfl⟩
  rw [PuncturedTowerPoint.map_id, one_smul]

/-- Paper: Complete (IV.1.7.1.2), p. 394. Compatibility with composition
on both legs, including the scalar labels in the two acting groups. -/
theorem DiscreteArrow.composition {T : X M B} (f : DiscreteArrow U W) (h : DiscreteArrow W T) :
    ∃ j : DiscreteArrow U T, j.d = f.d * h.d ∧ j.left.hom = f.left.hom ≫ h.left.hom ∧
      j.right.a = f.right.a * h.right.a ∧ j.right.φ = f.right.φ ≫ h.right.φ := by
  refine ⟨⟨f.d * h.d, f.φ ≫ h.φ, ?_, ?_⟩, rfl, rfl, map_mul _ _ _, rfl⟩
  · calc
      (h.φ.toRingHom.comp f.φ.toRingHom).comp U.coeff =
          h.φ.toRingHom.comp W.coeff := by rw [RingHom.comp_assoc, f.coeff]
      _ = T.coeff := h.coeff
  · rw [PuncturedTowerPoint.map_comp, f.point, scalarAct_map M, h.point, mul_smul]

section

private theorem localArrow_ext {Q : Presentation D} {U W : X M Q.base}
    {f h : LocalCompletion.Arrow Q U W} (ha : f.a = h.a) (hφ : f.φ = h.φ) : f = h := by
  cases f
  cases h
  cases ha
  cases hφ
  rfl

private theorem discreteArrow_ext {f h : DiscreteArrow U W}
    (hd : f.d = h.d) (hφ : f.φ = h.φ) : f = h := by
  cases f
  cases h
  cases hd
  cases hφ
  rfl

end

/-- The global scalar label of an arrow in the dense subgroup exists uniquely. -/
theorem discreteArrow_unique (f : LocalCompletion.Arrow (Zv B) U W) :
    ∃! h : DiscreteArrow U W, h.right = (denseMap B).onArrow f := by
  obtain ⟨d, hd⟩ := (show f.a ∈ D.denseScalars from f.allowed)
  have hpoint := translated_point d W
  rw [hd] at hpoint
  let h : DiscreteArrow U W := ⟨d, f.φ, f.coeff, f.point.trans hpoint⟩
  have hh : h.right = (denseMap B).onArrow f := localArrow_ext hd rfl
  refine ⟨h, hh, fun j hj ↦ discreteArrow_ext ?_ ?_⟩
  · apply Units.map_injective (RingHom.injective (algebraMap F E))
    exact congrArg LocalCompletion.Arrow.a (hj.trans hh.symm)
  · exact congrArg LocalCompletion.Arrow.φ (hj.trans hh.symm)

/-- Paper: Complete (IV.1.7.1.2), p. 394. Both local generic fibres
factor through the large locus. The plus ring bounds B and need not bound H. -/
theorem generic_inverts (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (U : X M B) (b : 𝓞 H) (hb : b ≠ 0) : IsUnit (U.test.algebraMapB b) := by
  let bV := algebraMap (𝓞 H) (D.w.w.adicCompletionIntegers H) b
  have hbK : (bV : D.w.w.adicCompletion H) ≠ 0 := by
    intro hz
    exact hb (FaithfulSMul.algebraMap_injective _ _ (Subtype.ext hz))
  have hcoeff : U.coeff (B.ι bV) = U.test.algebraMapB b :=
    (RingHom.congr_fun U.comm bV).trans (RingHom.congr_fun U.commutes b)
  rw [← hcoeff]
  rcases h with rfl | ⟨A, rfl⟩
  · exact hbK.isUnit.map U.coeff
  · exact (hbK.isUnit.map A.inc).map U.coeff

/-- Paper: Complete (IV.1.7.1.2), p. 394. Factorization on objects with
exactly the original test, point and integral structure. -/
@[expose] def toLarge (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (U : X M B) : LargeGenericTest M :=
  ⟨U.toTestOverX, generic_inverts h U⟩

/-- Paper: Complete (IV.1.7.1.2), p. 394. Factorization on the action groupoid with the same scalar and ring map. -/
@[expose] def DiscreteArrow.large (f : DiscreteArrow U W)
    (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    (toLarge h U).toTestOverX ⟶ ((toLarge h W).scalar f.d).toTestOverX := f.left

/-- Paper: Complete IV.1.7.1, p. 394. The section algebras pulled back
by the left leg, before imposing continuity on the dense group. -/
@[expose] def completedFamily (B : Base D) (Y : EquivariantFiniteEtaleCover M) :
    Family M (Zv B) where
  alg U := Y.cover.alg U.toTestOverX
  pull {_U W} f :=
    let h := (discreteArrow_unique f).exists.choose
    (Y.act h.d W.toTestOverX).toAlgHom.toRingHom.comp (Y.cover.pullbackMap h.left)

/-- Paper: Complete IV.1.7.1, p. 394. The pullback uses the original descent
isomorphisms on each discrete arrow. -/
theorem completedFamily_pull (Y : EquivariantFiniteEtaleCover M)
    (f : LocalCompletion.Arrow (Zv B) U W) (h : DiscreteArrow U W)
    (hf : h.right = (denseMap B).onArrow f) (z : (Y.cover.alg U.toTestOverX).obj) :
    (completedFamily B Y).pull f z =
      Y.act h.d W.toTestOverX (Y.cover.pullbackMap h.left z) := by
  let hu := discreteArrow_unique f
  have e : hu.exists.choose = h := hu.unique hu.exists.choose_spec hf
  change Y.act hu.exists.choose.d W.toTestOverX
    (Y.cover.pullbackMap hu.exists.choose.left z) = _
  rw [e]

end Span

/-- Paper: Complete (IV.1.7.1.3) (iv:vv), p. 394. Take the full subcategory
of global covers with continuous descent on the completed tower. The test
is continuity on the section algebras in their finite module topologies. -/
@[expose] def continuousAtPlace (M : IntegralModel c) (D : Place g) :
    ObjectProperty (EquivariantFiniteEtaleCover M) :=
  fun Y ↦ (completedFamily (integral D) Y).ContinuousAction

section

variable {R A L : Type*} [CommRing R] [IsDomain R] [CommRing A] [Nontrivial A]
  [Algebra R A] [CommRing L] [Algebra R L] [Module.Finite R L] [Algebra.Etale R L]

-- The summand cut out by e has constant rank over the domain R. Its rank can
-- therefore be read at any prime of any nonzero test algebra A.
private theorem splitIdempotent_detected {e : L} (he : IsIdempotentElem e)
    (hz : (1 ⊗ₜ[R] e : A ⊗[R] L) = 0) : e = 0 := by
  let I : Ideal L := Ideal.span {1 - e}
  let Q := L ⧸ I
  have : IsLocalization.Away e Q := IsLocalization.away_of_isIdempotentElem he
    Ideal.mk_ker Ideal.Quotient.mk_surjective
  have : Algebra.Etale L Q := Algebra.Etale.of_isLocalizationAway e
  have : Algebra.Etale R Q := Algebra.Etale.comp R L Q
  let q : L →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  have : Module.Finite R Q := Module.Finite.of_surjective q.toLinearMap
    (Ideal.Quotient.mkₐ_surjective R I)
  have : Module.FinitePresentation R Q := .of_finite_of_finitePresentation R Q
  have hq : q e = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (1 - e))
    exact (sub_eq_zero.mp ((map_sub q 1 e).symm.trans h)).symm.trans (map_one q)
  have h1 := congrArg (Algebra.TensorProduct.map (AlgHom.id R A) q) hz
  rw [Algebra.TensorProduct.map_tmul, map_one, hq, ← Algebra.TensorProduct.one_def, map_zero] at h1
  have : Subsingleton (A ⊗[R] Q) := subsingleton_of_zero_eq_one h1.symm
  let p : PrimeSpectrum A := Classical.choice inferInstance
  have hrank := congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := A)
    (M := A ⊗[R] Q)) p
  rw [Module.rankAtStalk_baseChange, Pi.zero_apply] at hrank
  let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : Module.rankAtStalk Q η = 0 :=
    (Module.rankAtStalk_eq_of_le_of_finite_of_flat Q
      (show η ≤ p.comap (algebraMap R A) from bot_le)).trans hrank
  have : Subsingleton Q := (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) (M := Q)).mp
    (funext fun x ↦ (Module.rankAtStalk_eq_of_le_of_finite_of_flat Q
      (show η ≤ x from bot_le)).symm.trans hη)
  have hh : 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _ : q 1 = 0)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hh
  have hm := congrArg (e * ·) ha
  rw [mul_one, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul] at hm
  exact hm

-- Apply the rank argument to the complement of the equalizer of two sheet maps.
private theorem constants_detect_maps [Algebra.FormallyUnramified R L] {f g : L →ₐ[R] L}
    (h : ∀ z, (1 ⊗ₜ[R] f z : A ⊗[R] L) = 1 ⊗ₜ[R] g z) : f = g := by
  let ι : L →ₐ[R] A ⊗[R] L := Algebra.TensorProduct.includeRight
  have hfg : ι.comp f = ι.comp g := AlgHom.ext h
  let e := Algebra.FormallyUnramified.equalizerIdempotent f g
  have he : IsIdempotentElem (1 - e) :=
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent f g).one_sub
  have hι : ι e = 1 := by
    rw [show e = Algebra.FormallyUnramified.equalizerIdempotent f g from rfl,
      Algebra.FormallyUnramified.map_equalizerIdempotent, hfg,
      Algebra.FormallyUnramified.equalizerIdempotent_self]
  have hzero : (1 ⊗ₜ[R] (1 - e) : A ⊗[R] L) = 0 :=
    show ι (1 - e) = 0 by rw [map_sub, map_one, hι, sub_self]
  exact Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.mp
    (sub_eq_zero.mp (splitIdempotent_detected he hzero)).symm

end

section

variable {B : Base D} {U W : X M B}
  (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ)

private theorem action_pull_tmul (a : LocalCompletion.Arrow (Zv B) U W)
    (h : DiscreteArrow U W) (hh : h.right = (denseMap B).onArrow a)
    (b : U.test.carrier) (z : P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    (completedFamily B ((pullbackToQuotient M).obj P)).pull a (b ⊗ₜ[𝓞 H] z) =
      a.φ.toRingHom b ⊗ₜ[𝓞 H] (P.ρ h.d).asHom.unop.hom.hom z := by
  let _ := U.test.algebraMapB.toAlgebra
  let _ := W.test.algebraMapB.toAlgebra
  have hφ : h.φ = a.φ := congrArg LocalCompletion.Arrow.φ hh
  refine (completedFamily_pull ((pullbackToQuotient M).obj P) a h hh _).trans ?_
  rw [← hφ]
  rfl

private theorem base_faithful (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField H) Ω] : (baseFiberFunctor H Ω).Faithful := by
  let _ : Algebra (𝓞 H) Ω := ((algebraMap (HorizontalField H) Ω).comp
    ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
  let L := CommAlgCat.FiniteEtale.baseChange.{0} (𝓞 H) Ω
  have hinj : Function.Injective (algebraMap (𝓞 H) Ω) :=
    (algebraMap (HorizontalField H) Ω).injective.comp
      ((algebraMap H (HorizontalField H)).injective.comp (IsFractionRing.injective (𝓞 H) H))
  have : L.Faithful := ⟨fun {A B} f g e ↦ by
    ext x
    have he := congrArg (fun k : L.obj A ⟶ L.obj B ↦
      k.hom.hom ((1 : Ω) ⊗ₜ[𝓞 H] x)) e
    change (Algebra.TensorProduct.map (AlgHom.id Ω Ω) f.hom.hom) (1 ⊗ₜ[𝓞 H] x) =
      (Algebra.TensorProduct.map (AlgHom.id Ω Ω) g.hom.hom) (1 ⊗ₜ[𝓞 H] x) at he
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at he
    exact Algebra.TensorProduct.includeRight_injective hinj he⟩
  exact Functor.Faithful.of_iso (CommAlgCat.FiniteEtale.fiberIsoBaseChangeFiber (𝓞 H) Ω Ω).symm

private def scalarRange (D : Place g) : Fˣ ≃* D.denseScalars :=
  MonoidHom.ofInjective (Units.map_injective (algebraMap F (D.v.adicCompletion F)).injective)

private theorem stable_pull_tmul {U : X M (integral D)} (S : Stable (Zv (integral D)) U)
    (s : S.group) (b : U.test.carrier) (z : P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    (completedFamily (integral D) ((pullbackToQuotient M).obj P)).pull (S.act s)
        (b ⊗ₜ[𝓞 H] z) =
      (S.act s).φ.toRingHom b ⊗ₜ[𝓞 H]
        (P.ρ ((scalarRange D).symm s.val)).asHom.unop.hom.hom z := by
  let _ := U.test.algebraMapB.toAlgebra
  obtain ⟨h, hh⟩ := (discreteArrow_unique (S.act s)).exists
  have he : scalarRange D h.d = s.val := by
    apply Subtype.ext
    exact (congrArg LocalCompletion.Arrow.a hh).trans (S.scalar s)
  have hd := (scalarRange D).eq_symm_apply.mpr he
  rw [action_pull_tmul P (S.act s) h hh b z, hd]

private theorem analytic_of_aut_continuous
    [TopologicalSpace Fˣ] [TopologicalSpace (Aut P.V)] [DiscreteTopology (Aut P.V)]
    (ce : Continuous (scalarRange D).symm) (h : Continuous P.ρAut) :
    continuousAtPlace M D ((pullbackToQuotient M).obj P) := by
  intro U S x
  let _ := U.test.algebraMapB.toAlgebra
  let _ : TopologicalSpace (U.test.carrier ⊗[𝓞 H] P.V.unop.obj) :=
    moduleTopology U.test.carrier (U.test.carrier ⊗[𝓞 H] P.V.unop.obj)
  let _ := ModuleTopology.continuousAdd U.test.carrier (U.test.carrier ⊗[𝓞 H] P.V.unop.obj)
  let _ := ModuleTopology.continuousSMul U.test.carrier (U.test.carrier ⊗[𝓞 H] P.V.unop.obj)
  let pull (s : S.group) : (U.test.carrier ⊗[𝓞 H] P.V.unop.obj) →+*
      (U.test.carrier ⊗[𝓞 H] P.V.unop.obj) :=
    (completedFamily (integral D) ((pullbackToQuotient M).obj P)).pull (S.act s)
  change Continuous (fun s ↦ pull s x)
  induction x using TensorProduct.inductionOn with
  | tmul b z =>
    have cs : Continuous (fun s : S.group ↦ (scalarRange D).symm s.val) :=
      ce.comp (continuous_subtypeVal (p := fun x ↦ x ∈ S.group))
    have hc := (continuous_of_discreteTopology (f := fun t : Aut P.V ↦
      (1 : U.test.carrier) ⊗ₜ[𝓞 H] t.asIso.hom.unop.hom.hom z)).comp
        (h.comp cs)
    refine ((S.continuous b).smul hc).congr fun s ↦ ?_
    have hsmul (r : U.test.carrier) (w : P.V.unop.obj) :
        r • ((1 : U.test.carrier) ⊗ₜ[𝓞 H] w) = r ⊗ₜ[𝓞 H] w := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (hsmul ((S.act s).φ.toRingHom b)
      ((P.ρ ((scalarRange D).symm s.val)).asHom.unop.hom.hom z)).trans
        (stable_pull_tmul P S s b z).symm
  | add x y hx hy =>
    exact (hx.add hy).congr fun s ↦ (map_add ((completedFamily (integral D)
      ((pullbackToQuotient M).obj P)).pull (S.act s)) x y).symm

-- On one nonzero stable test the images of 1 ⊗ z separate the finite group
-- of coefficient automorphisms. The test stabilizer is open in the dense scalars.
private theorem aut_continuous_of_analytic
    [TopologicalSpace Fˣ] [IsTopologicalGroup Fˣ] [Finite (Aut P.V)]
    [TopologicalSpace (Aut P.V)] [DiscreteTopology (Aut P.V)]
    (e : Fˣ ≃ₜ D.denseScalars) (he : e.toEquiv = (scalarRange D).toEquiv)
    (h : continuousAtPlace M D ((pullbackToQuotient M).obj P)) : Continuous P.ρAut := by
  obtain ⟨U, S, _, _, Y, _, _, _, _, hY, _⟩ :=
    (stable_examples (D := D) M (B := integral D) (Or.inl rfl)).2.1
  have : Nontrivial U.test.carrier := (algebraMap U.test.carrier (Y.alg U).obj).domain_nontrivial
  let _ := U.test.algebraMapB.toAlgebra
  let A := U.test.carrier
  let T := A ⊗[𝓞 H] P.V.unop.obj
  let _ : TopologicalSpace T := moduleTopology A T
  have : Module.FinitePresentation A T := .of_finite_of_finitePresentation A T
  have : Module.Projective A T := Module.Flat.projective_of_finitePresentation
  obtain ⟨_, _, j, _, hj, _⟩ := Module.Finite.exists_comp_eq_id_of_projective A T
  have : T2Space T := .of_injective_continuous hj (IsModuleTopology.continuous_of_linearMap j)
  have hinj : Function.Injective (fun t : Aut P.V ↦ fun z : P.V.unop.obj ↦
      (1 : A) ⊗ₜ[𝓞 H] t.asIso.hom.unop.hom.hom z) := by
    intro t u htu
    apply Aut.ext
    apply Iso.ext
    apply Quiver.Hom.unop_inj
    ext1
    ext1
    exact constants_detect_maps (fun z ↦ congrFun htu z)
  have hEmb := (continuous_of_discreteTopology (f := fun t : Aut P.V ↦ fun z : P.V.unop.obj ↦
    (1 : A) ⊗ₜ[𝓞 H] t.asIso.hom.unop.hom.hom z)).isClosedEmbedding hinj
  have hc : Continuous (fun s : S.group ↦ P.ρAut ((scalarRange D).symm s.val)) := by
    apply hEmb.isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro z
    have hz : @Continuous S.group T _ (moduleTopology A T) (fun s : S.group ↦
        ((completedFamily (integral D) ((pullbackToQuotient M).obj P)).pull (S.act s)
          ((1 : A) ⊗ₜ[𝓞 H] z) : T)) := h U S _
    refine Continuous.congr (Y := T) hz fun s ↦ ?_
    exact (stable_pull_tmul P S s 1 z).trans
      (congrArg (fun b : A ↦ b ⊗ₜ[𝓞 H] (P.ρ ((scalarRange D).symm s.val)).asHom.unop.hom.hom z)
        (map_one (S.act s).φ.toRingHom))
  let jS : S.group → Fˣ := e.symm ∘ Subtype.val
  have hjS : Topology.IsOpenEmbedding jS :=
    e.symm.isOpenEmbedding.comp S.isOpen.isOpenEmbedding_subtypeVal
  have hj1 : jS 1 = 1 := by
    have hj' (s : S.group) : jS s = (scalarRange D).symm s.val := by
      exact congrArg (fun k : Fˣ ≃ D.denseScalars ↦ k.symm s.val) he
    rw [hj']
    exact map_one (scalarRange D).symm
  have hc' : Continuous (P.ρAut ∘ jS) := hc.congr fun s ↦
    congrArg (fun k : Fˣ ≃ D.denseScalars ↦ P.ρAut (k.symm s.val)) he.symm
  apply continuous_of_tendsto_nhds_one P.ρAut
  rw [← hj1, ← hjS.map_nhds_eq, Filter.tendsto_map'_iff]
  simpa only [Function.comp_apply, hj1, map_one] using hc'.tendsto 1

private theorem sheets_detect_aut [TopologicalSpace Fˣ]
    [TopologicalSpace (Aut P.V)] [DiscreteTopology (Aut P.V)]
    (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField H) Ω] :
    Finite (Aut P.V) ∧ (Continuous P.ρAut ↔
      ∀ x : (baseFiberFunctor H Ω).obj P.V,
        @Continuous Fˣ _ _ ⊥ (fun a ↦ (baseFiberFunctor H Ω).map (P.ρ a).asHom x)) := by
  let J := baseFiberFunctor H Ω
  have : J.Faithful := base_faithful Ω
  let _ : TopologicalSpace (J.obj P.V) := ⊥
  have := discreteTopology_bot (J.obj P.V)
  let eval (t : Aut P.V) (x : J.obj P.V) := J.map t.asIso.hom x
  have hinj : Function.Injective eval := by
    intro t u h
    apply Aut.ext
    apply Iso.ext
    apply J.map_injective
    ext x
    exact congrFun h x
  have : Finite (Aut P.V) := Finite.of_injective eval hinj
  have he := (continuous_of_discreteTopology (f := eval)).isClosedEmbedding hinj
  refine ⟨inferInstance, ?_⟩
  rw [he.isEmbedding.continuous_iff, continuous_pi_iff]
  rfl

end

/-- Paper: Complete IV.1.7.1, p. 394. Continuity on the tower is equivalent
to continuity of each orbit of a sheet, with the induced v-adic topology
on Fˣ and the discrete topology on the finite fibre. -/
theorem continuous_iff_sheets (M : IntegralModel c) (D : Place g)
    (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField H) Ω]
    (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ) :
    continuousAtPlace M D ((pullbackToQuotient M).obj P) ↔
      ∀ x : (baseFiberFunctor H Ω).obj P.V,
        @Continuous Fˣ _ (TopologicalSpace.induced
          (Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom) inferInstance) ⊥
          (fun a ↦ (baseFiberFunctor H Ω).map (P.ρ a).asHom x) := by
  let m := Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom
  let _ : TopologicalSpace Fˣ := .induced m inferInstance
  have := isTopologicalGroup_induced m
  let _ : TopologicalSpace (Aut P.V) := ⊥
  have := discreteTopology_bot (Aut P.V)
  obtain ⟨hf, hs⟩ := sheets_detect_aut P Ω
  have hi : Topology.IsInducing (scalarRange D) :=
    Topology.IsInducing.subtypeVal.of_comp_iff.mp ⟨rfl⟩
  let e := (scalarRange D).toEquiv.toHomeomorphOfIsInducing hi
  exact (Iff.intro (aut_continuous_of_analytic P e rfl)
    (analytic_of_aut_continuous P e.continuous_invFun)).trans hs

section

private theorem baseChangeHom_one_tmul {U V : TestOverX M} (φ : U ⟶ V)
    {R : CommAlgCat.FiniteEtale.{0} U.test.carrier}
    {S : CommAlgCat.FiniteEtale.{0} V.test.carrier} (ψ : R.obj →+* S.obj)
    (hψ : ψ.comp (algebraMap U.test.carrier R.obj) =
      (algebraMap V.test.carrier S.obj).comp φ.hom.toRingHom) (z : R.obj) :
    letI := φ.hom.toRingHom.toAlgebra
    baseChangeHom M φ ψ hψ (1 ⊗ₜ[U.test.carrier] z) = ψ z := by
  let _ := φ.hom.toRingHom.toAlgebra
  let _ := ((algebraMap V.test.carrier S.obj).comp φ.hom.toRingHom).toAlgebra
  have := IsScalarTower.of_algebraMap_eq
    (R := U.test.carrier) (S := V.test.carrier) (A := S.obj) (fun _ ↦ rfl)
  have h : baseChangeHom M φ ψ hψ (1 ⊗ₜ[U.test.carrier] z) =
      algebraMap V.test.carrier S.obj 1 * ψ z :=
    Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
  rw [h, map_one, one_mul]

variable {B : Base D} {U W T : X M B} (Y : EquivariantFiniteEtaleCover M)

private theorem completed_cartesian (f : LocalCompletion.Arrow (Zv B) U W) :
    Cartesian (R := (completedFamily B Y).alg U) (S := (completedFamily B Y).alg W)
      f ((completedFamily B Y).pull f) := by
  obtain ⟨h, hh⟩ := (discreteArrow_unique f).exists
  -- Translating the point leaves the test ring for base change unchanged.
  let φ : U.toTestOverX ⟶ (⟨W.test, h.d • W.pt⟩ : TestOverX M) := h.left
  let ψ := Y.cover.pullbackMap φ
  have hc : Cartesian (R := Y.cover.alg U.toTestOverX) (S := Y.cover.alg W.toTestOverX)
      h.right ((Y.act h.d W.toTestOverX).toAlgHom.toRingHom.comp ψ) := by
    let e := AlgEquiv.ofBijective (baseChangeHom M φ ψ (Y.cover.pullbackMap_algebraMap φ))
      (Y.cover.isBaseChange φ)
    refine ⟨e.trans (Y.act h.d W.toTestOverX), fun z ↦ ?_⟩
    exact congrArg (Y.act h.d W.toTestOverX)
      (baseChangeHom_one_tmul φ ψ (Y.cover.pullbackMap_algebraMap φ) z)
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
  apply RingHom.ext
  intro z
  change (Y.cover.alg U.toTestOverX).obj at z
  have he := DFunLike.congr_fun (Y.cover.pullbackMap_comp h.left
    (scalarEndoOneIso M U.toTestOverX).hom) z
  rw [hid, Y.cover.pullbackMap_id] at he
  exact (completedFamily_pull Y f h hh z).trans
    ((Y.act_one U.toTestOverX (Y.cover.pullbackMap h.left z)).trans he.symm)

private theorem completed_composition (f : LocalCompletion.Arrow (Zv B) U W)
    (h : LocalCompletion.Arrow (Zv B) W T) (j : LocalCompletion.Arrow (Zv B) U T)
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
    change j'.φ ≫ 𝟙 T.test = f'.φ ≫ h'.φ
    exact (Category.comp_id _).trans hleft
  apply RingHom.ext
  intro z
  change (Y.cover.alg U.toTestOverX).obj at z
  have hp₁ := DFunLike.congr_fun (Y.cover.pullbackMap_comp j'.left
    (scalarEndoMulIso M f'.d h'.d T.toTestOverX).hom) z
  have hp₂ := DFunLike.congr_fun (Y.cover.pullbackMap_comp f'.left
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

/-- Paper: Complete IV.1.7.1, p. 394. On the full subcategory the discrete pullback satisfies continuous descent. -/
theorem completed_descent (Y : (continuousAtPlace M D).FullSubcategory) :
    (completedFamily (integral D) Y.obj).Descent :=
  ⟨completed_cartesian Y.obj, completed_identity Y.obj, completed_composition Y.obj, Y.property⟩

/-- Pullback of morphisms intertwines all the dense scalar arrows. -/
theorem completed_natural {Y Y' : (continuousAtPlace M D).FullSubcategory}
    (f : Y ⟶ Y') {U W : X M (integral D)} (a : LocalCompletion.Arrow (Zv (integral D)) U W)
    (z : (Y'.obj.cover.alg U.toTestOverX).obj) :
    f.hom.toCoverHom.app W.toTestOverX ((completedFamily (integral D) Y'.obj).pull a z) =
      (completedFamily (integral D) Y.obj).pull a (f.hom.toCoverHom.app U.toTestOverX z) := by
  obtain ⟨h, hh⟩ := (discreteArrow_unique a).exists
  exact (congrArg (f.hom.toCoverHom.app W.toTestOverX)
    (completedFamily_pull Y'.obj a h hh z)).trans
    ((f.hom.comm h.d W.toTestOverX (Y'.obj.cover.pullbackMap h.left z)).symm.trans
      ((congrArg (Y.obj.act h.d W.toTestOverX) (f.hom.toCoverHom.naturality h.left z)).trans
        (completedFamily_pull Y.obj a h hh (f.hom.toCoverHom.app U.toTestOverX z)).symm))

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. The left leg on the
continuous subcategory, before extension from the dense subgroup. -/
@[expose] def completeCovers (M : IntegralModel c) (D : Place g) :
    (continuousAtPlace M D).FullSubcategory ⥤ Cover M (Zv (integral D)) where
  obj Y := ⟨completedFamily (integral D) Y.obj, completed_descent Y⟩
  map f := ⟨fun U ↦ f.hom.toCoverHom.app U.toTestOverX, completed_natural f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. Extend along the right
leg using the equivalence of Proposition IV.1.6.2.1. -/
def extendCovers (M : IntegralModel c) (D : Place g) :
    (continuousAtPlace M D).FullSubcategory ⥤ Cover M (Z D) :=
  letI := dense M (B := integral D) (Or.inl rfl)
  completeCovers M D ⋙ ((denseMap (integral D)).restrict M).inv

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. The extended functor recovers the completed descent data naturally. -/
theorem extendCovers_spec (M : IntegralModel c) (D : Place g) :
    Nonempty (extendCovers M D ⋙ (denseMap (integral D)).restrict M ≅ completeCovers M D) := by
  let R := (denseMap (integral D)).restrict M
  let _ : R.IsEquivalence := dense M (B := integral D) (Or.inl rfl)
  exact ⟨Functor.associator (completeCovers M D) R.inv R ≪≫
    Functor.isoWhiskerLeft (completeCovers M D) R.asEquivalence.counitIso ≪≫
    (completeCovers M D).rightUnitor⟩

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. Exactness on finite covers. -/
theorem extendCovers_exact (M : IntegralModel c) (D : Place g) :
    Limits.PreservesFiniteLimits (extendCovers M D) ∧
    Limits.PreservesFiniteColimits (extendCovers M D) := by sorry

section Global

variable (M : IntegralModel c) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete IV.1.7.1, p. 394. Use the horizontal geometric point
of the integral comparison of Corollary IV.1.2.5.1. -/
@[expose] def globalFiber : EquivariantFiniteEtaleCover M ⥤ FintypeCat.{0} :=
  letI := (horizontalRingHomFromGeneric c Ω).toAlgebra
  horizontalFiberFunctor M Ω

/-- Paper: Complete IV.1.7.1, p. 394. The existing coordinates on the
global group, with unramified coefficient extension and discrete scalars. -/
@[expose] def globalCoordinates : Aut (globalFiber M Ω) →ₜ* ΠB × Dhat :=
  integralPiToProd M Ω

/-- Paper: Complete (IV.1.7.1.3), p. 394. The restricted fibre functor. -/
@[expose] def vFiber (D : Place g) := (continuousAtPlace M D).ι ⋙ globalFiber M Ω

/-- Paper: Complete (IV.1.7.1.3), p. 394. The quotient homomorphism
induced by the inclusion of the full category of continuous covers. -/
@[expose] def quotient (D : Place g) : Aut (globalFiber M Ω) →ₜ* Aut (vFiber M Ω D) :=
  induced (continuousAtPlace M D).ι (Iso.refl (vFiber M Ω D))

/-- Paper: Complete (IV.1.7.1.3), p. 394. The quotient has uniquely
specified coordinates, acting by λ_v on the scalar factor alone. -/
theorem existsUnique_vCoordinates (D : Place g) :
    ∃! e : Aut (vFiber M Ω D) ≃ₜ* ΠB × Hat (D.v.adicCompletion F)ˣ, ∀ γ,
      e (quotient M Ω D γ) =
        ((globalCoordinates M Ω γ).1, lambdaV F D.v (globalCoordinates M Ω γ).2) := by sorry

/-- Paper: Complete (IV.1.7.1.3), p. 394. Restriction is surjective. -/
theorem quotient_surjective (D : Place g) : Function.Surjective (quotient M Ω D) := by
  obtain ⟨e, he, _⟩ := existsUnique_vCoordinates M Ω D
  intro β
  obtain ⟨d, hd⟩ := lambdaV_surjective D.v (e β).2
  have hs : Function.Surjective (globalCoordinates M Ω) := (integralPiToProd_spec M Ω).1.surjective
  obtain ⟨γ, hγ⟩ := hs ((e β).1, d)
  refine ⟨γ, e.injective ?_⟩
  rw [he, hγ, hd]

/-- Paper: Complete (IV.1.7.1.3), p. 394. Π⁽ᵛ⁾ in product coordinates. -/
def vCoordinates (D : Place g) : Aut (vFiber M Ω D) ≃ₜ* ΠB × Hat (D.v.adicCompletion F)ˣ :=
  (existsUnique_vCoordinates M Ω D).exists.choose

/-- Paper: Complete (IV.1.7.1.3), p. 394. The completed product formula on the actual global group. -/
theorem vCoordinates_apply (D : Place g) (γ : Aut (globalFiber M Ω)) :
    vCoordinates M Ω D (quotient M Ω D γ) =
      ((globalCoordinates M Ω γ).1, lambdaV F D.v (globalCoordinates M Ω γ).2) :=
  (existsUnique_vCoordinates M Ω D).exists.choose_spec γ

end Global

end Masullo.PartIV.Chapter1.LocalGlobalComparison
