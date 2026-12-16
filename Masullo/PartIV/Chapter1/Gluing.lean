module

public import Masullo.PartIV.Chapter1.GluingDescent
import Masullo.PartIV.Chapter1.Gluing_Imports

/-! Complete IV.1.5.1 (2026-12-13), conclusion of Theorem IV.1.1.1.1 (pp. 377, 389–390). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

/-- Paper: Complete Theorem IV.1.1.1.1 (iv:main), p. 377, equation
(IV.1.1.1.3). Essential surjectivity by gluing and full faithfulness by
the scheme of maps give the integral quotient equivalence. -/
theorem gluing_integralQuotient_pullback_isEquivalence (M : IntegralModel c) :
    (pullbackToQuotient M).IsEquivalence := by
  obtain ⟨h⟩ := gluing_fullyFaithful M
  exact { faithful := h.faithful, full := h.full, essSurj := gluing_essentiallySurjective M }

section

open scoped PreGaloisCategory

private theorem gluing_aut_of_equivalence {A B : Type*} [Category* A] [Category* B]
    (L : A ⥤ B) [L.IsEquivalence] {S : B ⥤ FintypeCat.{u}} {T : A ⥤ FintypeCat.{u}}
    (e : L ⋙ S ≅ T) :
    ∃ f : Aut S ≃ₜ* Aut T, ∀ γ P,
      (f γ).asIso.hom.app P = e.inv.app P ≫ γ.asIso.hom.app (L.obj P) ≫ e.hom.app P := by
  let W := (Functor.whiskeringLeft A B FintypeCat.{u}).obj L
  let f := ((Functor.FullyFaithful.ofFullyFaithful W).autMulEquivOfFullyFaithful S).trans
    (Aut.autMulEquivOfIso e)
  have hc : Continuous f := by
    rw [continuous_induced_rng]
    refine continuous_pi fun P ↦ ?_
    let k : Aut (S.obj (L.obj P)) → Aut (T.obj P) := Aut.autMulEquivOfIso (e.app P)
    exact (continuous_of_discreteTopology (f := k)).comp
      ((continuous_apply (L.obj P)).comp (continuous_induced_dom :
        Continuous (PreGaloisCategory.autEmbedding S)))
  exact ⟨{ toMulEquiv := f
           continuous_toFun := hc
           continuous_invFun := hc.continuous_symm_of_equiv_compact_to_t2
             (f := f.toEquiv) }, fun _ _ ↦ rfl⟩

end

section Fibre

variable (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
variable [Algebra (HorizontalField H) Ω]

/-- Paper: Complete IV.1.5.1, p. 390. The geometric fibre at the order
in h after pullback is the coefficient fibre with the action forgotten.
The comparison restricts a geometric point along s ↦ 1 ⊗ s. -/
theorem gluing_fibre_comparison :
    ∃ e : pullbackToQuotient M ⋙ horizontalFiberFunctor M Ω ≅
        Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω,
      ∀ (P : Action (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ)
        (x : ((pullbackToQuotient M ⋙ horizontalFiberFunctor M Ω).obj P))
        (s : P.V.unop.obj),
        letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
        letI : Algebra (𝓞 H) Ω :=
          ((algebraMap (HorizontalField H) Ω).comp
            ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
        let y : P.V.unop.obj →ₐ[𝓞 H] Ω := e.hom.app P x
        let x' : ((evalHorizontalOp M).obj ((pullbackToQuotient M).obj P)).unop.obj
          →ₐ[HorizontalField H] Ω := x
        y s = x' ((1 : HorizontalField H) ⊗ₜ[𝓞 H] s) := by
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let _ : Algebra (𝓞 H) Ω :=
    ((algebraMap (HorizontalField H) Ω).comp
      ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
  let _ : IsScalarTower (𝓞 H) (HorizontalField H) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨NatIso.ofComponents (fun P ↦ FintypeCat.equivEquivIso
    (AlgHom.liftEquiv (𝓞 H) (HorizontalField H) P.V.unop.obj Ω).symm) ?_, ?_⟩
  · intro P Q f
    ext x
    apply AlgHom.ext
    intro s
    let fAlg : Q.V.unop.obj →ₐ[𝓞 H] P.V.unop.obj := f.hom.unop.hom.hom
    let xAlg : (HorizontalField H ⊗[𝓞 H] P.V.unop.obj) →ₐ[HorizontalField H] Ω := x
    change xAlg (Algebra.TensorProduct.map (AlgHom.id (HorizontalField H) (HorizontalField H))
      fAlg (1 ⊗ₜ[𝓞 H] s)) = xAlg (1 ⊗ₜ[𝓞 H] fAlg s)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  · intros
    rfl

/-- Paper: Complete IV.1.5.1, p. 390. Transport of fibre automorphisms
across the equivalence is topological and acts by the given comparison. -/
theorem gluing_transport_aut
    (e : pullbackToQuotient M ⋙ horizontalFiberFunctor M Ω ≅
      Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω) :
    ∃ f : Aut (horizontalFiberFunctor M Ω) ≃ₜ*
        Aut (Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω),
      ∀ γ P, (f γ).asIso.hom.app P = e.inv.app P ≫
        γ.asIso.hom.app ((pullbackToQuotient M).obj P) ≫ e.hom.app P := by
  let _ := gluing_integralQuotient_pullback_isEquivalence M
  exact gluing_aut_of_equivalence (pullbackToQuotient M) e

end Fibre

section

open ProfiniteGrp ProfiniteCompletion
open scoped PreGaloisCategory

variable {D : Type u} [Group D] {C : Type*} [Category* C]

local notation "Dhat" => completion (GrpCat.of D)
local notation "η" => etaFn (GrpCat.of D)

-- Extend each finite permutation coordinate and use closedness of naturality.
private theorem gluing_extend_aut (T : C ⥤ FintypeCat.{u}) (r : D →* Aut T) :
    ∃ l : Dhat →ₜ* Aut T, ∀ a, l (η a) = r a := by
  let rX (X : C) := ((Pi.evalMonoidHom _ X).comp (PreGaloisCategory.autEmbedding T)).comp r
  let lX (X : C) :=
    (lift (P := ProfiniteGrp.of (Aut (T.obj X))) (GrpCat.ofHom (rX X))).hom
  let g := MonoidHom.pi fun X ↦ (lX X).toMonoidHom
  have hg : Continuous g := continuous_pi fun X ↦ (lX X).continuous
  have hη (a : D) : g (η a) = PreGaloisCategory.autEmbedding T (r a) :=
    funext fun X ↦ ConcreteCategory.congr_hom
      (lift_eta (P := ProfiniteGrp.of (Aut (T.obj X))) (GrpCat.ofHom (rX X))) a
  have hr (z : Dhat) : g z ∈ Set.range (PreGaloisCategory.autEmbedding T) := by
    refine (denseRange (GrpCat.of D)).induction_on z
      ((PreGaloisCategory.autEmbedding_range_isClosed T).preimage hg) ?_
    intro a
    exact ⟨r a, (hη a).symm⟩
  choose l hl using hr
  have hi := PreGaloisCategory.autEmbedding_injective T
  exact ⟨{ toFun := l
           map_one' := hi (by rw [hl, map_one, map_one])
           map_mul' := fun a b ↦ hi (by rw [hl, map_mul, map_mul, hl, hl])
           continuous_toFun := continuous_induced_rng.mpr
             ((show PreGaloisCategory.autEmbedding T ∘ l = g from funext hl) ▸ hg) },
    fun a ↦ hi ((hl _).trans (hη a))⟩

private def gluing_base_aut (S : C ⥤ FintypeCat.{u}) :
    Aut S →ₜ* Aut (Action.forget C D ⋙ S) where
  __ := ((Functor.whiskeringLeft _ _ _).obj (Action.forget C D)).mapAut S
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun P ↦ (continuous_apply P.V).comp (continuous_induced_dom :
      Continuous (PreGaloisCategory.autEmbedding S))

private def gluing_discrete_aut (S : C ⥤ FintypeCat.{u}) :
    D →* Aut (Action.forget C D ⋙ S) where
  toFun a := Aut.of (NatIso.ofComponents
    (fun P ↦ S.mapIso (P.ρAut a).asIso) (fun f ↦ by
      dsimp only [Functor.comp_map, Action.forget_map, Functor.mapIso_hom]
      rw [← S.map_comp, ← S.map_comp]
      exact congrArg S.map (f.comm a).symm))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext P
    exact (congrArg (fun f : Aut P.V ↦ S.map f.asIso.hom) (map_one P.ρAut)).trans (S.map_id _)
  map_mul' a b := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext P
    exact (congrArg (fun f : Aut P.V ↦ S.map f.asIso.hom) (map_mul P.ρAut a b)).trans
      (S.map_comp _ _)

private theorem gluing_coefficient_map (S : C ⥤ FintypeCat.{u}) :
    ∃ e : Aut S × Dhat →ₜ*
      Aut (Action.forget C D ⋙ S),
      ∀ γ a P, (e (γ, η a)).asIso.hom.app P =
        γ.asIso.hom.app P.V ≫ S.map (P.ρ a).asHom := by
  obtain ⟨l, hl⟩ := gluing_extend_aut _ (gluing_discrete_aut (D := D) S)
  let b := gluing_base_aut (D := D) S
  have hcomm (γ : Aut S) (z : Dhat) : Commute (b γ) (l z) := by
    refine (denseRange (GrpCat.of D)).induction_on (p := fun z ↦ b γ * l z = l z * b γ) z
      (isClosed_eq (continuous_const.mul l.continuous) (l.continuous.mul continuous_const)) ?_
    intro a
    rw [hl]
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext P
    exact γ.asIso.hom.naturality (P.ρ a).asHom
  let f := b.toMonoidHom.noncommCoprod l.toMonoidHom hcomm
  refine ⟨{ toMonoidHom := f
            continuous_toFun := (b.continuous.comp continuous_fst).mul
              (l.continuous.comp continuous_snd) }, fun γ a P ↦ ?_⟩
  change ((b γ * l (η a)).asIso.hom.app P) = _
  rw [hl]
  exact (γ.asIso.hom.naturality (P.ρ a).asHom)

end

section

open ProfiniteGrp ProfiniteCompletion
open scoped PreGaloisCategory

variable {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]

-- A point of a finite product of algebras factors through one summand.
private theorem gluing_pi_factor {A I : Type*} [CommRing A] [Algebra R A] [Fintype I]
    (φ : (I → A) →ₐ[R] Ω) :
    ∃ i, φ = (φ.comp (AlgHom.pi fun _ : I ↦ AlgHom.id R A)).comp (Pi.evalAlgHom R _ i) := by
  classical
  let e (i : I) : I → A := Function.update 0 i 1
  have e_mul (i j : I) (hij : i ≠ j) : e i * e j = 0 := by
    funext k
    by_cases h : k = i
    · subst k
      simp only [e, Pi.mul_apply, Function.update_self, Function.update_of_ne hij,
        Pi.zero_apply, mul_zero]
    · simp only [e, Pi.mul_apply, Function.update_of_ne h, Pi.zero_apply, zero_mul]
  have e_sum (x : I → A) : ∑ i, e i * Function.const I (x i) = x := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp only [e, Pi.mul_apply, Function.update_self, Function.const_apply, one_mul]
    · intro j _ h
      simp only [e, Pi.mul_apply, Function.update_of_ne h.symm, Pi.zero_apply, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ k)).elim
  have hex : ∃ i, φ (e i) ≠ 0 := by
    by_contra! h
    have ha := congrArg φ (e_sum 1)
    simp only [map_sum, map_mul, h, zero_mul, Finset.sum_const_zero, map_one] at ha
    exact zero_ne_one ha
  obtain ⟨i, hi⟩ := hex
  have hz (j : I) (hji : j ≠ i) : φ (e j) = 0 := by
    have h := congrArg φ (e_mul j i hji)
    rw [map_mul, map_zero, mul_eq_zero] at h
    exact h.resolve_right hi
  have ho : φ (e i) = 1 := by
    have h := congrArg φ (e_sum 1)
    rw [map_sum, Finset.sum_eq_single i, map_one] at h
    · simpa only [map_mul, Pi.one_apply, Function.const_one, map_one, mul_one] using h
    · intro j _ hji
      rw [map_mul, hz j hji, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  refine ⟨i, AlgHom.ext fun x ↦ ?_⟩
  have h := congrArg φ (e_sum x)
  rw [map_sum, Finset.sum_eq_single i] at h
  · exact h.symm.trans (by rw [map_mul, ho, one_mul]; rfl)
  · intro j _ hji
    rw [map_mul, hz j hji, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

private theorem gluing_fiber_faithful [IsSepClosed Ω]
    (h : Function.Injective (algebraMap R Ω)) :
    (CommAlgCat.FiniteEtale.fiber.{u} R Ω).Faithful := by
  let L := CommAlgCat.FiniteEtale.baseChange.{u} R Ω
  have : L.Faithful := ⟨fun {A B} f g e ↦ by
    ext x
    have he := congrArg (fun k : L.obj A ⟶ L.obj B ↦
      k.hom.hom ((1 : Ω) ⊗ₜ[R] x)) e
    change (Algebra.TensorProduct.map (AlgHom.id Ω Ω) f.hom.hom) (1 ⊗ₜ[R] x) =
      (Algebra.TensorProduct.map (AlgHom.id Ω Ω) g.hom.hom) (1 ⊗ₜ[R] x) at he
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at he
    exact Algebra.TensorProduct.includeRight_injective h he⟩
  exact Functor.Faithful.of_iso (CommAlgCat.FiniteEtale.fiberIsoBaseChangeFiber R Ω Ω).symm

end

section

open ProfiniteGrp ProfiniteCompletion
open scoped PreGaloisCategory

variable (R : Type u) [CommRing R] {Ω : Type u} [Field Ω] [Algebra R Ω]
variable {D : Type u} [Group D]
variable {K J : Type u} [Group K] [Fintype K] [Group J] [Fintype J]

-- By contravariance, reindexing by left translation acts on the sheets by left translation.
private def gluing_regular (q : D →* K) (A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ) :
    Action (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D where
  V := op (CommAlgCat.FiniteEtale.of R (K → A.unop.obj))
  ρ :=
    { toFun a := End.of (CommAlgCat.FiniteEtale.ofHom
        (AlgHom.pi fun k ↦ Pi.evalAlgHom R _ (q a * k))).op
      map_one' := by
        apply End.ext
        apply Quiver.Hom.unop_inj
        ext x k
        change x (q 1 * k) = x k
        rw [map_one, one_mul]
      map_mul' a b := by
        apply End.ext
        apply Quiver.Hom.unop_inj
        ext x k
        change x (q (a * b) * k) = x (q a * (q b * k))
        rw [map_mul, mul_assoc] }

private def gluing_regular_map {q : D →* K} {r : D →* J} {A B : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ}
    (f : K → J) (hf : ∀ a k, f (q a * k) = r a * f k)
    (g : B.unop.obj →ₐ[R] A.unop.obj) :
    gluing_regular R q A ⟶ gluing_regular R r B where
  hom := (CommAlgCat.FiniteEtale.ofHom
    (AlgHom.pi fun k ↦ g.comp (Pi.evalAlgHom R _ (f k)))).op
  comm a := by
    apply Quiver.Hom.unop_inj
    ext x
    funext k
    change g (x (f (q a * k))) = g (x (r a * f k))
    rw [hf]

private def gluing_regular_point {q : D →* K} {A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ}
    (k : K) (x : (CommAlgCat.FiniteEtale.fiber.{u} R Ω).obj A) :
    (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω).obj (gluing_regular R q A) :=
  x.comp (Pi.evalAlgHom R _ k)

private theorem gluing_regular_point_ext {q : D →* K} {A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ}
    (x y : (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω).obj (gluing_regular R q A))
    (hi : x.comp (AlgHom.pi fun _ : K ↦ AlgHom.id R A.unop.obj) =
      y.comp (AlgHom.pi fun _ : K ↦ AlgHom.id R A.unop.obj))
    (hj : x.comp (AlgHom.pi fun i : K ↦ (Algebra.ofId R A.unop.obj).comp (Pi.evalAlgHom R _ i)) =
      y.comp (AlgHom.pi fun i : K ↦ (Algebra.ofId R A.unop.obj).comp (Pi.evalAlgHom R _ i))) : x = y := by
  let x' : (K → A.unop.obj) →ₐ[R] Ω := x
  let y' : (K → A.unop.obj) →ₐ[R] Ω := y
  change x' = y'
  obtain ⟨i, hxi⟩ := gluing_pi_factor x'
  obtain ⟨j, hyj⟩ := gluing_pi_factor y'
  have hij : i = j := by
    classical
    by_contra h
    change x'.comp _ = y'.comp _ at hj
    have he := AlgHom.congr_fun hj (Function.update 0 i 1)
    conv_lhs at he => rw [hxi]
    conv_rhs at he => rw [hyj]
    apply one_ne_zero (α := Ω)
    simpa only [AlgHom.comp_apply, Pi.evalAlgHom_apply, AlgHom.pi_apply,
      Function.update_self, Function.update_of_ne (Ne.symm h), Pi.zero_apply, map_one, map_zero] using he
  change x'.comp _ = y'.comp _ at hi
  exact hxi.trans (by rw [hi, hij]; exact hyj.symm)

local notation "B₀" => (op (CommAlgCat.FiniteEtale.of R R))
local notation "Dhat" => completion (GrpCat.of D)
local notation "η" => etaFn (GrpCat.of D)
local notation "Q" N => D ⧸ (FiniteIndexNormalSubgroup.toSubgroup N)
local notation "quotientMap" N => QuotientGroup.mk' (FiniteIndexNormalSubgroup.toSubgroup N)

private local instance gluing_fintype_quotient (N : FiniteIndexNormalSubgroup D) :
    Fintype (Q N) := Fintype.ofFinite _

private def gluing_split_points (r : D →* K) :
    K ≃ (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω).obj (gluing_regular R r B₀) := by
  refine Equiv.ofBijective (fun k ↦ gluing_regular_point R k (Algebra.ofId R Ω)) ⟨?_, ?_⟩
  · classical
    intro i j h
    by_contra hij
    have he := AlgHom.congr_fun h (Function.update 0 i 1)
    change algebraMap R Ω (Function.update (0 : K → R) i 1 i) =
      algebraMap R Ω (Function.update (0 : K → R) i 1 j) at he
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hij), Pi.zero_apply,
      map_one, map_zero] at he
    exact one_ne_zero he
  · intro x
    let x' : (K → R) →ₐ[R] Ω := x
    obtain ⟨k, hk⟩ := gluing_pi_factor x'
    have h : x'.comp (AlgHom.pi fun _ : K ↦ AlgHom.id R R) = Algebra.ofId R Ω :=
      AlgHom.ext fun s ↦ (x'.commutes s)
    rw [h] at hk
    exact ⟨k, hk.symm⟩

private def gluing_trivial (D : Type u) [Group D] :
    (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ ⥤ Action (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D where
  obj := Action.trivial D
  map f := ⟨f, fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm⟩

private def gluing_restrict
    (β : Aut (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω)) :
    Aut (CommAlgCat.FiniteEtale.fiber.{u} R Ω) :=
  ((Functor.whiskeringLeft _ _ _).obj (gluing_trivial R D)).mapAut
    (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω) β

private theorem gluing_base_split (r : D →* K) (k : K) (γ : Aut (CommAlgCat.FiniteEtale.fiber.{u} R Ω)) :
    γ.asIso.hom.app (gluing_regular R r B₀).V (gluing_split_points R r k) =
      gluing_split_points R r k := by
  let f : B₀ ⟶ (gluing_regular R r B₀).V :=
    (CommAlgCat.FiniteEtale.ofHom (Pi.evalAlgHom R _ k)).op
  have h := ConcreteCategory.congr_hom (γ.asIso.hom.naturality f) (Algebra.ofId R Ω)
  have h₀ : γ.asIso.hom.app B₀ (Algebra.ofId R Ω) = Algebra.ofId R Ω :=
    AlgHom.ext fun _ ↦ AlgHom.commutes _ _
  change γ.asIso.hom.app (gluing_regular R r B₀).V (gluing_split_points R r k) =
    (CommAlgCat.FiniteEtale.fiber R Ω).map f (γ.asIso.hom.app B₀ (Algebra.ofId R Ω)) at h
  rw [h₀] at h
  exact h

private theorem gluing_restrict_map
    (m : Aut (CommAlgCat.FiniteEtale.fiber.{u} R Ω) × Dhat →ₜ*
      Aut (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω))
    (hm : ∀ γ a P, (m (γ, η a)).asIso.hom.app P =
      γ.asIso.hom.app P.V ≫ (CommAlgCat.FiniteEtale.fiber.{u} R Ω).map (P.ρ a).asHom)
    (γ : Aut (CommAlgCat.FiniteEtale.fiber.{u} R Ω)) (z : Dhat) :
    gluing_restrict R (m (γ, z)) = γ := by
  apply (denseRange (GrpCat.of D)).induction_on
    (p := fun z ↦ gluing_restrict R (m (γ, z)) = γ) z
  · apply isClosed_eq _ continuous_const
    apply continuous_induced_rng.mpr
    exact continuous_pi fun A ↦ (continuous_apply (Action.trivial D A)).comp
      ((continuous_induced_dom : Continuous (PreGaloisCategory.autEmbedding (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω))).comp
        (m.continuous.comp (continuous_const.prodMk continuous_id)))
  · intro a
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext A
    change (m (γ, η a)).asIso.hom.app (Action.trivial D A) = _
    rw [hm]
    rw [show (CommAlgCat.FiniteEtale.fiber.{u} R Ω).map ((Action.trivial D A).ρ a).asHom = 𝟙 _ from
      (CommAlgCat.FiniteEtale.fiber R Ω).map_id A, Category.comp_id]
    rfl

private theorem gluing_split_map
    (m : Aut (CommAlgCat.FiniteEtale.fiber.{u} R Ω) × Dhat →ₜ*
      Aut (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω))
    (hm : ∀ γ a P, (m (γ, η a)).asIso.hom.app P =
      γ.asIso.hom.app P.V ≫ (CommAlgCat.FiniteEtale.fiber.{u} R Ω).map (P.ρ a).asHom)
    (γ : Aut (CommAlgCat.FiniteEtale.fiber.{u} R Ω)) (z : Dhat) (N : FiniteIndexNormalSubgroup D) :
    (m (γ, z)).asIso.hom.app (gluing_regular R (quotientMap N) B₀)
      (gluing_split_points R (quotientMap N) 1) = gluing_split_points R (quotientMap N) (z.val N) := by
  let B := gluing_regular R (quotientMap N) B₀
  let x := gluing_split_points (Ω := Ω) R (quotientMap N) 1
  let _ : TopologicalSpace (Q N) := ⊥
  let _ : DiscreteTopology (Q N) := ⟨rfl⟩
  apply (denseRange (GrpCat.of D)).induction_on
    (p := fun z ↦ (m (γ, z)).asIso.hom.app B x = gluing_split_points R (quotientMap N) (z.val N)) z
  · refine isClosed_eq ?_ ?_
    · exact (continuous_id.smul continuous_const).comp
        (m.continuous.comp (continuous_const.prodMk continuous_id))
    · exact (continuous_of_discreteTopology (f := gluing_split_points R (quotientMap N))).comp
        ((continuous_apply N).comp continuous_subtypeVal)
  · intro a
    rw [hm, FintypeCat.comp_apply, gluing_base_split]
    change (gluing_split_points R (quotientMap N)) ((quotientMap N) a * 1) = _
    rw [mul_one]
    rfl

-- The trivial coefficient actions and split quotient actions determine the fibre automorphism.
private theorem gluing_restrict_jointly_injective
    [Functor.Faithful (CommAlgCat.FiniteEtale.fiber.{u} R Ω)]
    (β β' : Aut (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω))
    (h₁ : gluing_restrict R β = gluing_restrict R β')
    (h₂ : ∀ N : FiniteIndexNormalSubgroup D,
      β.asIso.hom.app (gluing_regular R (quotientMap N) B₀) (gluing_split_points R (quotientMap N) 1) =
      β'.asIso.hom.app (gluing_regular R (quotientMap N) B₀) (gluing_split_points R (quotientMap N) 1)) : β = β' := by
  let T := Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω
  classical
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext P
  refine FintypeCat.hom_ext _ _ fun x ↦ ?_
  let xAlg : P.V.unop.obj →ₐ[R] Ω := x
  let r := P.ρAut
  have : Finite (Aut P.V) := Finite.of_injective ((CommAlgCat.FiniteEtale.fiber.{u} R Ω).mapAut P.V) fun a b h ↦
    Aut.ext (Iso.ext ((CommAlgCat.FiniteEtale.fiber.{u} R Ω).map_injective (congrArg (fun f ↦ f.asIso.hom) h)))
  have : Finite (D ⧸ r.ker) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange r).symm.toEquiv
  let N : FiniteIndexNormalSubgroup D := ⟨r.ker, inferInstance, Subgroup.finiteIndex_of_finite_quotient⟩
  let _ : Fintype (Q N) := gluing_fintype_quotient N
  let B := gluing_regular R (quotientMap N) P.V
  let p : B ⟶ Action.trivial D P.V :=
    ⟨(ObjectProperty.homMk (CommAlgCat.ofHom
      (AlgHom.pi fun _ : Q N ↦ AlgHom.id R P.V.unop.obj)) : P.V.unop ⟶ B.V.unop).op,
      fun _ ↦ Quiver.Hom.unop_inj (by ext; rfl)⟩
  let f : B ⟶ gluing_regular R (quotientMap N) B₀ :=
    gluing_regular_map R (A := P.V) (B := B₀) id (fun _ _ ↦ rfl) (Algebra.ofId R P.V.unop.obj)
  let w : B ⟶ P :=
    ⟨(ObjectProperty.homMk (CommAlgCat.ofHom (AlgHom.pi fun k : Q N ↦
      ((QuotientGroup.kerLift r k).asIso.hom.unop).hom.hom)) : P.V.unop ⟶ B.V.unop).op, fun a ↦ by
      apply Quiver.Hom.unop_inj
      ext s
      funext k
      change ((QuotientGroup.kerLift r ((quotientMap N) a * k)).asIso.hom.unop).hom.hom s =
        ((QuotientGroup.kerLift r k).asIso.hom.unop).hom.hom ((P.ρ a).asHom.unop.hom.hom s)
      rw [map_mul, Aut.mul_asIso]
      rfl⟩
  let y : T.obj B := gluing_regular_point (q := quotientMap N) R 1 x
  have hf : T.map f y = gluing_split_points R (quotientMap N) 1 :=
    AlgHom.ext fun s ↦ (show xAlg (algebraMap R P.V.unop.obj (s 1)) = _ from AlgHom.commutes _ _)
  have hw : T.map w y = x := by
    apply AlgHom.ext
    intro s
    change xAlg (((QuotientGroup.kerLift r (1 : Q N)).asIso.hom.unop).hom.hom s) = _
    rw [map_one]
    rfl
  have hy : β.asIso.hom.app B y = β'.asIso.hom.app B y := by
    apply gluing_regular_point_ext R
    · exact (ConcreteCategory.congr_hom (β.asIso.hom.naturality p) y).symm.trans
        ((congrArg (fun γ : Aut (CommAlgCat.FiniteEtale.fiber.{u} R Ω) ↦ γ.asIso.hom.app P.V (T.map p y)) h₁).trans
          (ConcreteCategory.congr_hom (β'.asIso.hom.naturality p) y))
    · have h := (ConcreteCategory.congr_hom (β.asIso.hom.naturality f) y).symm.trans
          ((congrArg (β.asIso.hom.app _) hf).trans ((h₂ N).trans
            (((congrArg (β'.asIso.hom.app _) hf).symm).trans
            (ConcreteCategory.congr_hom (β'.asIso.hom.naturality f) y))))
      exact h
  rw [← hw]
  exact (ConcreteCategory.congr_hom (β.asIso.hom.naturality w) y).trans
    ((congrArg (T.map w) hy).trans
      (ConcreteCategory.congr_hom (β'.asIso.hom.naturality w) y).symm)

private theorem gluing_coefficient_bijective [Functor.Faithful (CommAlgCat.FiniteEtale.fiber.{u} R Ω)]
    (m : Aut (CommAlgCat.FiniteEtale.fiber.{u} R Ω) × Dhat →ₜ*
      Aut (Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω))
    (hm : ∀ γ a P, (m (γ, η a)).asIso.hom.app P =
      γ.asIso.hom.app P.V ≫ (CommAlgCat.FiniteEtale.fiber R Ω).map (P.ρ a).asHom) :
    Function.Bijective m := by
  constructor
  · rintro ⟨γ, z⟩ ⟨γ', z'⟩ h
    refine Prod.ext ((gluing_restrict_map R m hm γ z).symm.trans
      ((congrArg (gluing_restrict R) h).trans (gluing_restrict_map R m hm γ' z'))) ?_
    refine Subtype.ext (funext fun N ↦ (gluing_split_points (Ω := Ω) R (quotientMap N)).injective ?_)
    rw [← gluing_split_map R m hm γ z N, ← gluing_split_map R m hm γ' z' N, h]
  · intro β
    let T := Action.forget (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ D ⋙ CommAlgCat.FiniteEtale.fiber R Ω
    let v (N : FiniteIndexNormalSubgroup D) : Q N :=
      (gluing_split_points R (quotientMap N)).symm
        (β.asIso.hom.app (gluing_regular R (quotientMap N) B₀) (gluing_split_points R (quotientMap N) 1))
    have hv (N : FiniteIndexNormalSubgroup D) : gluing_split_points R (quotientMap N) (v N) =
        β.asIso.hom.app (gluing_regular R (quotientMap N) B₀) (gluing_split_points R (quotientMap N) 1) :=
      (gluing_split_points R (quotientMap N)).apply_symm_apply _
    let z : Dhat := ⟨v, fun M N f ↦ by
      let t := QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id D) f.le
      let w : gluing_regular R (quotientMap M) B₀ ⟶ gluing_regular R (quotientMap N) B₀ :=
        gluing_regular_map R t (fun a k ↦ map_mul t ((quotientMap M) a) k) (AlgHom.id R R)
      have hw (k : Q M) : T.map w (gluing_split_points R (quotientMap M) k) =
          gluing_split_points R (quotientMap N) (t k) := rfl
      change t (v M) = v N
      apply (gluing_split_points (Ω := Ω) R (quotientMap N)).injective
      rw [← hw, hv, ← FintypeCat.comp_apply, ← β.asIso.hom.naturality w,
        FintypeCat.comp_apply, hw, map_one, hv]⟩
    let γ := gluing_restrict R β
    refine ⟨(γ, z), gluing_restrict_jointly_injective R _ _
      (gluing_restrict_map R m hm γ z) fun N ↦ ?_⟩
    exact (gluing_split_map R m hm γ z N).trans (hv N)

end

section Coefficients

variable (F H Ω : Type u) [Field F] [NumberField F] [Field H] [NumberField H]
variable [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField H) Ω]

/-- Paper: Complete IV.1.5.1, p. 390. The base fundamental group,
identified with Gal(Hᵘʳ/H), commutes with every discrete scalar on the fibre. -/
theorem gluing_actions_commute (P : Action (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ)
    (γ : Aut (baseFiberFunctor H Ω)) (a : Fˣ) :
    γ.asIso.hom.app P.V ≫ (baseFiberFunctor H Ω).map (P.ρ a).asHom =
      (baseFiberFunctor H Ω).map (P.ρ a).asHom ≫ γ.asIso.hom.app P.V :=
  (γ.asIso.hom.naturality (P.ρ a).asHom).symm

/-- Paper: Complete IV.1.5.1, p. 390. On the equivariant coefficient
category the two actions give the topological product, specified on the
dense image of discrete Fˣ in its completion over all finite quotients. -/
theorem gluing_coefficient_product :
    ∃ e : Aut (baseFiberFunctor H Ω) ×
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ) ≃ₜ*
        Aut (Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω),
      ∀ (γ : Aut (baseFiberFunctor H Ω)) (a : Fˣ)
        (P : Action (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ),
        (e (γ, ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) a)).asIso.hom.app P =
          γ.asIso.hom.app P.V ≫ (baseFiberFunctor H Ω).map (P.ρ a).asHom := by
  let _ : Algebra (𝓞 H) Ω :=
    ((algebraMap (HorizontalField H) Ω).comp
      ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
  have hinj : Function.Injective (algebraMap (𝓞 H) Ω) :=
    (algebraMap (HorizontalField H) Ω).injective.comp
      ((algebraMap H (HorizontalField H)).injective.comp (IsFractionRing.injective (𝓞 H) H))
  have := gluing_fiber_faithful hinj
  obtain ⟨m, hm⟩ :=
    gluing_coefficient_map (D := Fˣ) (CommAlgCat.FiniteEtale.fiber (𝓞 H) Ω)
  have hb := gluing_coefficient_bijective (𝓞 H) m hm
  exact ⟨{ toMulEquiv := MulEquiv.ofBijective m hb
           continuous_toFun := m.continuous
           continuous_invFun := m.continuous.continuous_symm_of_equiv_compact_to_t2
             (f := Equiv.ofBijective m hb) }, hm⟩

end Coefficients

/-- Paper: Complete Theorem IV.1.1.1.1 (iv:main), p. 377, equation
(IV.1.1.1.4). The geometric point over H((h)) gives the product with
the profinite completion of the discrete scalar group. -/
theorem gluing_integralQuotient_fundamentalGroup_iso
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField H) Ω] :
    Nonempty
      (Aut (horizontalFiberFunctor M Ω) ≃ₜ*
        Aut (baseFiberFunctor H Ω) ×
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)) := by
  obtain ⟨e, _⟩ := gluing_fibre_comparison M Ω
  obtain ⟨f, _⟩ := gluing_transport_aut M Ω e
  obtain ⟨h, _⟩ := gluing_coefficient_product F H Ω
  exact ⟨f.trans h.symm⟩

/-- Paper: Complete IV.1.5.1, p. 390. The same topological product in
the Galois notation of the concluding sentence, unramified at finite places. -/
theorem gluing_unramified_product
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField H) Ω] :
    Nonempty
      (Aut (horizontalFiberFunctor M Ω) ≃ₜ*
        Gal((maximalUnramifiedExtension H) / H) ×
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)) := by
  obtain ⟨e⟩ := gluing_integralQuotient_fundamentalGroup_iso M Ω
  obtain ⟨h⟩ := fundamentalGroup_ringOfIntegers_iso_galoisMaximalUnramified H Ω
  exact ⟨e.trans
    { toMulEquiv := h.toMulEquiv.prodCongr (MulEquiv.refl _)
      continuous_toFun := (h.continuous_toFun.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := (h.continuous_invFun.comp continuous_fst).prodMk continuous_snd }⟩

end Masullo.PartIV.Chapter1
