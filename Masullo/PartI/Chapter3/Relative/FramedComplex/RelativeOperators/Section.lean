module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Comparison

/-! Complete, Corollary I.3.5.5.2, p. 109. Construct the base scalar on
each finite Taylor term of the nerve for E = R using Proposition 6.2.1 of
ADII. The uniqueness argument for sections in §7 must allow identifications
of labels and slots here. We only require a substitution fixing the first
coordinates and commuting with the presentation maps. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "Ht(" A ")" => AdicCompletion (taylorIdeal A) A
local notation "unitH(" A ")" => algebraMap A Ht(A)
local notation "evH(" A ")" => AdicCompletion.evalₐ (taylorIdeal A)
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

section

variable {T : Type} [CommRing T] [Algebra S T] {k l : ℕ}
  (U : FramedPresentation d k T) (V : FramedPresentation d l T)

-- Each mixed residue kills a power of the mapped ideal by §6.2.
private theorem section_separated :
    (⨅ m : ℕ, (U.presentation.a.map U.presentation.polynomial) ^ m) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro z hz
  apply Ideal.mem_bot.mpr
  let W := U.presentation
  let c := CompletionPair.localPolynomial W.toPresentation poly
  let X := OrderRing.localB W.toPresentation poly
  let B := W.toAmbient.Bf W.J
  apply c.mixedEquiv.injective
  erw [map_zero]
  apply Subtype.ext
  funext ar
  let q : W.coeff →+* B ⧸ X.mixedIdeal ar :=
    ((Pi.evalRingHom _ ar).comp X.mixedLimit.val.toRingHom).comp c.mixedEquiv.toRingEquiv.toRingHom
  obtain ⟨m, hm⟩ := U.exists_fromAdic.exists.choose_spec.2 ar
  have hker : (W.a.map W.polynomial)^m ≤ RingHom.ker q := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro p hp
    change W.polynomial p ∈ RingHom.ker q
    apply RingHom.mem_ker.mpr
    erw [← U.exists_fromAdic.exists.choose_spec.1 p]
    apply hm
    exact (AdicCompletion.evalₐ_of _ _ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  exact RingHom.mem_ker.mp (hker ((Ideal.mem_iInf.mp hz) m))

private theorem section_mod {A : Type} [CommRing A] (m : U.presentation.coeff →+* A)
    (I : Ideal A) (hm : ∀ p ∈ U.presentation.a, m (U.presentation.polynomial p) ∈ I)
    (p : P[d+k]) :
    Ideal.Quotient.mk I (m (U.fromAdic (U.sectionMap (U.presentation.ε p)))) =
      Ideal.Quotient.mk I (m (U.presentation.polynomial p)) := by
  let W := U.presentation
  let B := AdicCompletion W.a P[d+k]
  let f := m.comp U.fromAdic.toRingHom
  have hle : W.a.map (algebraMap P[d+k] B) ≤ I.comap f := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change m (U.fromAdic (algebraMap P[d+k] B b)) ∈ I
    erw [U.exists_fromAdic.exists.choose_spec.1]
    exact hm b hb
  have hx : U.sectionMap (W.ε p) - algebraMap P[d+k] B p ∈
      RingHom.ker (AdicCompletion.evalOneₐ W.a).toRingHom := by
    apply RingHom.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr ((U.exists_section.exists.choose_spec.2 p).trans
      (AdicCompletion.evalOneₐ_of _ _).symm)
  rw [AdicCompletion.ker_evalOneₐ_eq_map W.a W.a.fg_of_isNoetherianRing] at hx
  erw [← U.exists_fromAdic.exists.choose_spec.1 p, Ideal.Quotient.eq, ← map_sub, ← map_sub]
  exact hle hx

private theorem section_natural (hg : U.toEtaleFrame = V.toEtaleFrame)
    (g : P[d+k] →ₐ[S] P[d+l])
    (he : V.presentation.ε.comp g = U.presentation.ε)
    (hc : ∀ i : Fin d, g (MvPolynomial.X (Fin.castAdd k i)) = MvPolynomial.X (Fin.castAdd l i))
    (f : U.presentation.coeff →+* V.presentation.coeff)
    (hf : ∀ p, f (U.presentation.polynomial p) = V.presentation.polynomial (g p)) :
    ∀ z, f (U.sectionQ z) = V.sectionQ z := by
  let m : U.presentation.coeff →ₐ[S] V.presentation.coeff :=
    { f with
      commutes' := fun s => (hf (algebraMap S P[d+k] s)).trans
        (congrArg V.presentation.polynomial (g.commutes s)) }
  let u := m.comp (U.fromAdic.comp U.sectionMap)
  let v := V.fromAdic.comp V.sectionMap
  have hcoord : u.comp U.g = v.comp U.g := by
    apply MvPolynomial.algHom_ext
    intro i
    have hgi : U.g (MvPolynomial.X i) = V.g (MvPolynomial.X i) :=
      congrArg (fun E : EtaleFrame d T => E.g (MvPolynomial.X i)) hg
    change f (U.fromAdic (U.sectionMap (U.g (MvPolynomial.X i)))) =
      V.fromAdic (V.sectionMap (U.g (MvPolynomial.X i)))
    erw [U.exists_section.exists.choose_spec.1, hgi, V.exists_section.exists.choose_spec.1,
      U.exists_fromAdic.exists.choose_spec.1, V.exists_fromAdic.exists.choose_spec.1, hf, hc]
  let I := V.presentation.a.map V.presentation.polynomial
  have hle : U.presentation.a ≤ V.presentation.a.comap g := by
    rw [Presentation.a]
    refine sup_le (fun p hp => Ideal.mem_comap.mpr (Ideal.mem_sup_left ?_))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_comap.mpr ?_)))
    · apply RingHom.mem_ker.mpr
      exact (AlgHom.congr_fun he p).trans (RingHom.mem_ker.mp hp)
    · rw [AlgHom.commutes]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hmod (r : T) : Ideal.Quotient.mk I (u r) = Ideal.Quotient.mk I (v r) := by
    obtain ⟨p, rfl⟩ := U.presentation.onto r
    have hm (b : P[d+k]) (hb : b ∈ U.presentation.a) : f (U.presentation.polynomial b) ∈ I := by
      rw [hf]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.mp (hle hb))
    refine (section_mod U f I hm p).trans ?_
    erw [hf, ← AlgHom.congr_fun he p]
    exact (section_mod V (RingHom.id _) I (fun b hb => Ideal.mem_map_of_mem _ hb) (g p)).symm
  have huv : u = v := by
    let : Algebra P[d] T := U.g.toRingHom.toAlgebra
    let : Algebra P[d] V.presentation.coeff := (v.comp U.g).toRingHom.toAlgebra
    let : Algebra.Etale P[d] T := U.etale
    let u' : T →ₐ[P[d]] V.presentation.coeff :=
      { u.toRingHom with commutes' := AlgHom.congr_fun hcoord }
    let v' : T →ₐ[P[d]] V.presentation.coeff :=
      { v.toRingHom with commutes' := fun _ => rfl }
    have eq := Algebra.FormallyUnramified.ext_of_iInf I (section_separated V)
      (g₁ := u') (g₂ := v') hmod
    exact AlgHom.ext fun x => AlgHom.congr_fun eq x
  have hm : m.comp U.sectionQ = V.sectionQ := by
    refine V.exists_sectionQ.unique ?_ V.exists_sectionQ.exists.choose_spec
    intro r
    exact (congrArg m (U.exists_sectionQ.exists.choose_spec r)).trans (AlgHom.congr_fun huv r)
  exact AlgHom.congr_fun hm

end

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. At the smooth
identity algebra every presentation in the nerve is framed by the common block. -/
@[expose] def basePresentation (V : generators F (baseObject R)) (a : SimplexCategory) :
    FramedPresentation d ((a.len + 1) * V.val.card) (S ⊗[ℤ] R) where
  toEtaleFrame := F.lift
  presentation := toric F V a
  coord i := by
    rw [toric_eval, ZFrame.lift_g_X]
    have he := evaluation_base F V a i
    rw [basePolynomial, MvPolynomial.rename_X] at he
    exact he

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The étale
base in the h-completion of one base envelope. -/
@[expose] def stageSection (V : generators F (baseObject R)) (a : SimplexCategory) :
    Ah(R) →+* Ht((toric F V a).habiroEnvelope) :=
  (coefficientEquiv (toric F V a)).toRingHom.comp (basePresentation F V a).sectionQ.toRingHom

/-- The étale section intertwines the usual Jackson operator with
the Taylor extension of the common-coordinate derivative. -/
theorem stageSection_partial (V : generators F (baseObject R)) (a : SimplexCategory)
    (i : Fin d) (r : Ah(R)) :
    adicPartial (stagePartial F V a i) (stageSection F V a r) =
      stageSection F V a (F.lift.partialOp i r) := by
  let G := basePresentation F V a
  exact (coefficientEquiv_partial (toric F V a) (indices F V a (.inl i)) (G.sectionQ r)).trans
    (congrArg (coefficientEquiv (toric F V a)) (G.partial_sectionQ i r))

section

private theorem sectionQ_factor {T : Type} [CommRing T] [Algebra S T] {k : ℕ}
    (U : FramedPresentation d k T) (i : Fin d) :
    U.sectionQ (algebraMap S _ h * U.t i) =
      U.presentation.polynomial (MvPolynomial.C h * MvPolynomial.X (Fin.castAdd k i)) := by
  rw [map_mul, AlgHom.commutes, EtaleFrame.t]
  erw [U.exists_sectionQ.exists.choose_spec, U.exists_section.exists.choose_spec.1,
    U.exists_fromAdic.exists.choose_spec.1, map_mul]
  rfl

private theorem section_map {T : Type} [CommRing T] [Algebra S T] {k l : ℕ}
    (U : FramedPresentation d k T) (V : FramedPresentation d l T)
    (hg : U.toEtaleFrame = V.toEtaleFrame)
    (g : P[d+k] →ₐ[S] P[d+l])
    (he : V.presentation.ε.comp g = U.presentation.ε)
    (hc : ∀ i : Fin d, g (MvPolynomial.X (Fin.castAdd k i)) = MvPolynomial.X (Fin.castAdd l i))
    (f : U.presentation.habiroEnvelope ⟶ V.presentation.habiroEnvelope)
    (hf : ∀ p, f (U.presentation.toHabiroEnvelope (algebraMap P[d+k] _ p)) =
      V.presentation.toHabiroEnvelope (algebraMap P[d+l] _ (g p))) (r) :
    adicMap f (coefficientEquiv U.presentation (U.sectionQ r)) =
      coefficientEquiv V.presentation (V.sectionQ r) := by
  let e := coefficientEquiv V.presentation
  let m := (adicMap f).comp (coefficientEquiv U.presentation).toRingHom
  apply e.symm.injective
  refine (section_natural U V hg g he hc (e.symm.toRingHom.comp m) ?_ r).trans
    (e.symm_apply_apply (V.sectionQ r)).symm
  intro p
  change e.symm (adicMap f (coefficientEquiv U.presentation (U.presentation.polynomial p))) = _
  apply e.symm_apply_eq.mpr
  rw [coefficientEquiv_polynomial, adicMap_of, hf]
  exact (coefficientEquiv_polynomial V.presentation _).symm

private theorem base_eval (V W : generators F (baseObject R))
    (hw : ∀ v ∈ V.val, v ∈ W.val) (θ : a ⟶ b) :
    (toric F W b).ε.comp (MvPolynomial.rename (reindex F (𝟙 _) V W hw θ)) =
      (toric F V a).ε := by
  rw [toric_eval, toric_eval]
  refine (evaluation_substitution F (𝟙 _) V W hw θ).trans ?_
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, evaluation, MvPolynomial.aeval_X, Algebra.TensorProduct.map_tmul]
  rfl

end

/-- The section takes h times each base coordinate to the factor in
the stage's twisted product rule. -/
theorem stageSection_factor (V : generators F (baseObject R)) (a : SimplexCategory) (i : Fin d) :
    stageSection F V a (algebraMap S Ah(R) h * F.lift.t i) =
      unitH((toric F V a).habiroEnvelope)
        (coefficient F V a (basePolynomial F V a (MvPolynomial.C h * MvPolynomial.X i))) := by
  let G := basePresentation F V a
  refine (congrArg (coefficientEquiv G.presentation) (sectionQ_factor G i)).trans ?_
  rw [basePolynomial, map_mul (MvPolynomial.rename _), MvPolynomial.rename_C, MvPolynomial.rename_X]
  exact coefficientEquiv_polynomial G.presentation _

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The base
section is independent of the label set and slot. In particular it has
equal images under the two degree-zero cofaces. -/
theorem stageSection_natural (V W : generators F (baseObject R))
    (hw : ∀ v ∈ V.val, v ∈ W.val) (θ : a ⟶ b) (r : Ah(R)) :
    adicMap (envelopeMap F (𝟙 _) V W hw θ) (stageSection F V a r) = stageSection F W b r := by
  refine section_map (basePresentation F V a) (basePresentation F W b) rfl
    (MvPolynomial.rename (reindex F (𝟙 _) V W hw θ)) (base_eval F V W hw θ) ?_
    (envelopeMap F (𝟙 _) V W hw θ) (envelopeMap_coefficient F (𝟙 _) V W hw θ) r
  intro i
  rw [MvPolynomial.rename_X]
  exact congrArg MvPolynomial.X (reindex_base F (𝟙 _) V W hw θ i)

end Masullo.ADII.Scholze.RelativeNerve
