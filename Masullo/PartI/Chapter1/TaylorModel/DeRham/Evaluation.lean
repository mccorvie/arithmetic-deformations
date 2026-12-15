module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Classical
import TauCeti.RingTheory.DividedPowers.DPMorphism

/-! Proposition I.1.7.2.1, p. 50. Evaluation of the completed polynomial
blocks on the diagonal. The special-fibre comparison in §I.1.4.2 preserves the first
factorial level. This is the PD ideal, so factorial cancellation on the integral
fibre makes the comparison compatible with divided powers. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory Crystalline DividedPowers
open scoped TensorProduct Pointwise
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

section

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
variable (U : ToricPresentation e R) (V : ToricPresentation k R')

/-- Paper: Theorem I.1.4.2.1, p. 39. In the Taylor model, the projection to the classical completed fibre. -/
def specialize : coefficient U →+* complete U.specialEnvelope.object :=
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  let Y := OrderRing.localD U.toPresentation poly
  let q := Ideal.Quotient.mk (Ideal.span {parameter Y.HLimit})
  Y.specialFiberEquiv.toRingEquiv.toRingHom.comp q

/-- The projection kills the parameter of the completed coefficient ring. -/
theorem specialize_parameter :
    specialize U (parameter (OrderRing.localD U.toPresentation poly).HLimit) = 0 := by
  let Y := OrderRing.localD U.toPresentation poly
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  exact (congrArg Y.specialFiberEquiv
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (parameter Y.HLimit)))).trans
      (map_zero _)

/-- Specialization on the polynomial subring is the original coefficient map. -/
theorem specialize_polynomial (p : P[e]) :
    specialize U (U.polynomial p) =
      (pdSystem U.specialEnvelope.object.dividedPowers).of (algebraMap P[e] U.C p) := by
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  exact (OrderRing.localD U.toPresentation poly).specialFiberEquiv.commutes p

private theorem pd_first (D : DividedPowerRing.{0}) :
    (pdSystem D.dividedPowers).level 1 = D.ideal := by
  change ((Nat.factorial 1 : D) • D.dividedPowers.pdFiltration 1 : Ideal D) = _
  rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]

private theorem factorial_regular (n : ℕ) : IsSMulRegular U.C (n.factorial : U.C) := by
  obtain ⟨ι, hi, _⟩ := local_integral_fiber_embedding U.toPresentation poly
  intro x y he
  apply hi
  apply smul_right_injective _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) :
    (n.factorial : ℚ) ≠ 0)
  simpa only [Nat.cast_smul_eq_nsmul, map_nsmul] using congrArg ι he

private theorem completed_polynomial (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[e]) :
    g.completedMap (algebraMap P[e] (completed (U.toAmbient.Bf U.J)) x) =
      algebraMap P[k] (completed (V.toAmbient.Bf V.J)) (g.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hx : algebraMap P[e] (completed (U.toAmbient.Bf U.J)) x =
      toCompletion _ (U.toAmbient.includeFraction U.J p
        (algebraMap P[e] (U.toAmbient.Ef U.J p) x)) := by
    rw [AlgHom.commutes, AlgHom.commutes]
  have hg : (⟨g.localized p (algebraMap P[e] (U.toAmbient.Ef U.J p) x),
      g.maps_fraction p (algebraMap P[e] (U.toAmbient.Ef U.J p) x)⟩ : V.toAmbient.Ef V.J p) =
      algebraMap P[k] (V.toAmbient.Ef V.J p) (g.toRingHom x) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
      (g.maps_denoms p) x
  rw [hx, g.completedMap_apply p, hg, AlgHom.commutes, AlgHom.commutes]

private theorem rho_polynomial (p : P[e]) :
    (OrderRing.localD U.toPresentation poly).rho (algebraMap P[e] (completed (U.toAmbient.Bf U.J)) p) =
      algebraMap P[e] U.C p := by
  obtain ⟨E, he⟩ := U.toPresentation.localRho_factors poly
  change U.toPresentation.localRho _ _ = _
  rw [he, RingHom.comp_apply]
  exact E.commutes p

/-- Paper: Proposition I.1.7.2.1, p. 50. Each presentation map specializes to a
PD morphism. Its factorial completion intertwines the two projections. -/
theorem specialize_natural (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    ∃ t : U.specialEnvelope.object ⟶ V.specialEnvelope.object,
      (∀ p, t (algebraMap P[e] U.C p) = algebraMap P[k] V.C (g.toRingHom p)) ∧
      ∀ z : coefficient U, completeMap t (specialize U z) =
        specialize V (U.localCompletedMap V.toPresentation poly poly g z) := by
  let c := CompletionPair.localPolynomial U.toPresentation poly
  let c' := CompletionPair.localPolynomial V.toPresentation poly
  let hg := U.local_map_H V.toPresentation poly poly g
  obtain ⟨a, ha, hl, he⟩ := c.specialFiberEquiv_natural c' g.completedMap hg
    (PresentationMap.completedMap_parameter _ _ _)
  let a' : U.specialEnvelope.object →+* V.specialEnvelope.object := a
  have hJ : U.specialEnvelope.object.ideal.map a' ≤ V.specialEnvelope.object.ideal := by
    rw [Ideal.map_le_iff_le_comap, ← pd_first, ← pd_first V.specialEnvelope.object]
    exact hl 1
  let t : U.specialEnvelope.object ⟶ V.specialEnvelope.object :=
    DPMorphism.mk' (isDPMorphism_of_isSMulRegular_factorial _ _ hJ (factorial_regular V))
  refine ⟨t, fun p => ?_, he⟩
  let ρ := (OrderRing.localD V.toPresentation poly).rho
  exact (congrArg a (rho_polynomial U p).symm).trans ((RingHom.congr_fun ha _).trans
    ((congrArg ρ (completed_polynomial U V g p)).trans (rho_polynomial V _)))

private theorem special_lift (T : DividedPowerRing.{0}) (p : P[e] →+* T)
    (hh : p (MvPolynomial.C h) = 0) (hp : ∀ x ∈ U.J, p x ∈ T.ideal) :
    ∃ f : U.specialEnvelope.object ⟶ T, f.toRingHom.comp (algebraMap P[e] U.C) = p := by
  let Q := trunc (CommAlgCat.of P[e] P[e]) 1
  have hk : level (parameter (CommAlgCat.of P[e] P[e])) 1 ≤ RingHom.ker p := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hh
  let b : Q →+* T := Ideal.Quotient.lift _ p hk
  have hb : b.comp (algebraMap P[e] Q) = p := Ideal.Quotient.lift_comp_mk _ _ _
  have hc : (U.J.map (algebraMap P[e] Q)).map b ≤ T.ideal := by
    rw [Ideal.map_map, hb, Ideal.map_le_iff_le_comap]
    exact hp
  obtain ⟨f, hf⟩ := exists_lift U.specialEnvelope T b hc
  exact ⟨f, (congrArg (fun u : Q →+* T => u.comp (algebraMap P[e] Q)) hf).trans hb⟩

private theorem special_ext {T : DividedPowerRing.{0}} (f g : U.specialEnvelope.object ⟶ T)
    (he : ∀ p, f (algebraMap P[e] U.C p) = g (algebraMap P[e] U.C p)) : f = g := by
  apply lift_ext
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact he p

end

section

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
variable (U : ToricPresentation e R) (V : ToricPresentation k R')
variable {D E : DividedPowerRing.{0}}

private theorem special_q : algebraMap P[e] U.C (MvPolynomial.C Polynomial.X) = 1 := by
  have hh : algebraMap P[e] U.C (MvPolynomial.C h) = 0 := by
    let Q := trunc (CommAlgCat.of P[e] P[e]) 1
    have he : algebraMap P[e] Q (MvPolynomial.C h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
    exact (congrArg U.specialEnvelope.algebraMap.toRingHom he).trans (map_zero _)
  rwa [h, map_sub, map_one, map_sub, map_one, sub_eq_zero] at hh

private theorem special_ext_X (f g : U.specialEnvelope.object ⟶ D)
    (he : ∀ i, f (algebraMap P[e] U.C (MvPolynomial.X i)) = g (algebraMap P[e] U.C (MvPolynomial.X i))) :
    f = g := by
  apply special_ext
  suffices f.toRingHom.comp (algebraMap P[e] U.C) = g.toRingHom.comp (algebraMap P[e] U.C) from
    RingHom.congr_fun this
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · exact ((congrArg f.toRingHom (special_q U)).trans (map_one _)).trans
        ((congrArg g.toRingHom (special_q U)).trans (map_one _)).symm
  · exact he

/-- For substitutions it suffices to check the square of PD maps on the
variables before completion. -/
theorem specialize_square (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (v : Fin e → Fin k) (hg : g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom)
    (s : U.specialEnvelope.object ⟶ D) (t : V.specialEnvelope.object ⟶ E) (r : D ⟶ E)
    (hv : ∀ i, r (s (algebraMap P[e] U.C (MvPolynomial.X i))) =
      t (algebraMap P[k] V.C (MvPolynomial.X (v i)))) (z : coefficient U) :
    completeMap r (completeMap s (specialize U z)) =
      completeMap t (specialize V (U.localCompletedMap V.toPresentation poly poly g z)) := by
  obtain ⟨a, ha, hmap⟩ := specialize_natural U V g
  have he : s ≫ r = a ≫ t := by
    apply special_ext_X
    intro i
    change r (s _) = t (a _)
    rw [ha, hg]
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X] using hv i
  rw [← hmap]
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    ((completeMap_comp s r).symm.trans ((congrArg completeMap he).trans (completeMap_comp a t)))) _

end

section

variable (A : SmoothZ) (V : generatingSets A.obj)
local notation "U" => stage A V
local notation "d" => V.val.card

private def toSpecial : (S ⊗[ℤ] A.obj) →+* A.obj :=
  (fiberEquiv A).toRingHom.comp (Ideal.Quotient.mk _)

private theorem toSpecial_q :
    toSpecial A (algebraMap S (S ⊗[ℤ] A.obj) Polynomial.X) = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one (toSpecial A), ← map_sub, ← map_one (algebraMap S (S ⊗[ℤ] A.obj)), ← map_sub]
  exact (congrArg (fiberEquiv A)
    (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self (algebraMap S (S ⊗[ℤ] A.obj) h)))).trans (map_zero _)

/-- Paper: Proposition I.1.7.2.1, p. 50. Send each block to the corresponding
copy of A. The diagonal ideal receives the kernel of the joint evaluation. -/
theorem exists_stagePD (n : ℕ) :
    ∃ t : ((U).blocks n).specialEnvelope.object ⟶ (envelope A n).object,
      ∀ (j : Fin (n+1)) (i : Fin d),
        t (algebraMap P[(n+1)*d] ((U).blocks n).C (MvPolynomial.X (finProdFinEquiv (j,i)))) =
          vertex A j (V.val.equivFin.symm i).val := by
  let T := (envelope A n).object
  let x (i : Fin ((n+1)*d)) : T :=
    vertex A (finProdFinEquiv.symm i).1 (V.val.equivFin.symm (finProdFinEquiv.symm i).2).val
  let c := (algebraMap ℤ T).comp (Polynomial.evalRingHom (1 : ℤ))
  let p := MvPolynomial.eval₂Hom c x
  let q := Ideal.Quotient.mk T.ideal
  let a := (vertex A (0 : Fin (n+1))).comp (toSpecial A)
  let B := (U).blocks n
  have he : q.comp p = (q.comp a).comp B.ε.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · change q (p (MvPolynomial.C Polynomial.X)) = q (a (B.ε (MvPolynomial.C Polynomial.X)))
        rw [MvPolynomial.eval₂Hom_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        simp only [a, c, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X,
          toSpecial_q, map_one]
    · intro i
      change q (p (MvPolynomial.X i)) = q (a (B.ε (MvPolynomial.X i)))
      rw [MvPolynomial.eval₂Hom_X', show B.ε = (U).blockEval n from (U).blocks_eval n,
        ToricPresentation.blockEval, MvPolynomial.aeval_X]
      have hl (j : Fin d) : toSpecial A ((U).ε (MvPolynomial.X j)) =
          (V.val.equivFin.symm j).val := stage_label A V j
      rw [RingHom.comp_apply, hl]
      exact vertex_mod _ _ _
  have hh : p (MvPolynomial.C h) = 0 := by
    simp only [p, MvPolynomial.eval₂Hom_C, c, RingHom.comp_apply, Polynomial.coe_evalRingHom,
      h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
  have hc : ∀ y ∈ B.J, p y ∈ T.ideal := by
    intro y hy
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (RingHom.congr_fun he y).trans ((congrArg (q.comp a) (show B.ε y = 0 from hy)).trans
      (map_zero _))
  obtain ⟨t, ht⟩ := special_lift B T p hh hc
  refine ⟨t, fun j i => (RingHom.congr_fun ht _).trans ?_⟩
  simp only [p, MvPolynomial.eval₂Hom_X', x, Equiv.symm_apply_apply]

/-- Paper: Proposition I.1.7.2.1, p. 50. Evaluation before factorial completion. -/
def stagePD (n : ℕ) := (exists_stagePD A V n).choose

/-- The block variable indexed by j and i evaluates to label i at vertex j. -/
theorem stagePD_X (n : ℕ) (j : Fin (n+1)) (i : Fin d) :
    stagePD A V n (algebraMap P[(n+1)*d] ((U).blocks n).C
      (MvPolynomial.X (finProdFinEquiv (j,i)))) = vertex A j (V.val.equivFin.symm i).val :=
  (exists_stagePD A V n).choose_spec j i

/-- Paper: Proposition I.1.7.2.1, p. 50. Specialize the finite stage and evaluate
the classical PD variables, in that order. -/
@[expose] def evaluate (n : ℕ) :
    coefficient ((U).blocks n) →+* complete (envelope A n).object :=
  (completeMap (stagePD A V n)).hom.toRingHom.comp (specialize ((U).blocks n))

/-- The completed evaluation sends each polynomial variable to the compatible
system of residues of its label in the prescribed vertex. -/
theorem evaluate_X (n : ℕ) (j : Fin (n+1)) (i : Fin d) :
    evaluate A V n (((U).blocks n).polynomial (MvPolynomial.X (finProdFinEquiv (j,i)))) =
      (pdSystem (envelope A n).object.dividedPowers).of (vertex A j (V.val.equivFin.symm i).val) := by
  refine (congrArg (completeMap (stagePD A V n)).hom.toRingHom
    (specialize_polynomial ((U).blocks n) (MvPolynomial.X (finProdFinEquiv (j,i))))).trans ?_
  exact (pdMap_of (stagePD A V n).isDPMorphism _).trans
    (congrArg (pdSystem (envelope A n).object.dividedPowers).of (stagePD_X A V n j i))

/-- Evaluation commutes with every map of blocks, including folds. -/
theorem evaluate_block {n m : ℕ} (u : Fin (n+1) → Fin (m+1))
    (z : coefficient ((U).blocks n)) :
    map (𝟙 A) u (evaluate A V n z) = evaluate A V m ((U).blockMap u z) := by
  let B := (U).blocks n
  let C := (U).blocks m
  have hg := B.exists_rename C (ToricPresentation.blockIndex u) ((U).blockIndex_eval u)
  refine specialize_square B C hg.choose _ hg.choose_spec (stagePD A V n) (stagePD A V m)
    (reindex (𝟙 A) u) ?_ z
  intro i
  obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [B, C, ToricPresentation.blockIndex, Equiv.symm_apply_apply, stagePD_X, reindex_vertex]
  rfl

end

section

variable {A B : SmoothZ}

/-- Paper: Proposition I.1.7.2.1, p. 50. Naturality for an arbitrary ring map and
any admissible enlargement of the target generating set, even if labels coalesce. -/
theorem evaluate_stageMap (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (a : SimplexCategory)
    (z : (finiteCech (stage A V)).obj a) :
    map f (id : Fin (a.len+1) → _) (evaluate A V a.len z) =
      evaluate B W a.len ((stageMap f V W hw).app a z) := by
  obtain ⟨g, hg, he⟩ := substitution_spec (stage A V) (stage B W) _ (labelMap f V W hw)
    (labelMap_eval f V W hw) a
  have hz := RingHom.congr_fun he z
  refine Eq.trans ?_ (congrArg (evaluate B W a.len) hz.symm)
  refine specialize_square _ _ g _ hg (stagePD A V a.len) (stagePD B W a.len) (reindex f id) ?_ z
  intro t
  obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective t
  have hl : (W.val.equivFin.symm (labelMap f V W hw i)).val = f.hom.hom (V.val.equivFin.symm i).val :=
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply
      ⟨(f.hom.hom (V.val.equivFin.symm i).val), hw _ (V.val.equivFin.symm i).property⟩)
  simp only [stagePD_X, Equiv.symm_apply_apply, reindex_vertex, hl, id_eq]

end

section

-- The scalar map to any classical envelope factors through q = 1.
private theorem scalar_compat {T : Type} [CommRing T] (p : Sh →+* T)
    (hp : p (algebraMap S Sh h) = 0) (s : Sh) :
    p s = (completedBaseAug s : T) := by
  let I : Ideal S := Ideal.span {h}
  have hk : RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom ≤ RingHom.ker p := by
    rw [AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton h), Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    exact hp
  let L := AdicCompletion.evalOneₐ I
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (L s)
  have he : p s = p (algebraMap S Sh a) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply RingHom.mem_ker.mp
    apply hk
    change L (s - algebraMap S Sh a) = 0
    rw [map_sub, sub_eq_zero]
    exact ha.symm.trans (L.commutes a).symm
  have hq : (p.comp (algebraMap S Sh)) Polynomial.X = 1 := by
    have hh : (p.comp (algebraMap S Sh)) (Polynomial.X - 1) = 0 := hp
    rwa [map_sub, map_one, sub_eq_zero] at hh
  have hf : p.comp (algebraMap S Sh) =
      (algebraMap ℤ T).comp (Polynomial.evalRingHom (1 : ℤ)) := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · rw [hq, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one]
  have hs : completedBaseAug s = Polynomial.eval 1 a := by
    let ev := Polynomial.evalRingHom (1 : ℤ)
    have hd : I ≤ RingHom.ker ev := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
      simp only [SetLike.mem_coe, RingHom.mem_ker, ev, h, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, sub_self]))
    exact congrArg (Ideal.Quotient.lift I ev (fun _ hx => hd hx)) ha.symm
  rw [he, hs]
  exact RingHom.congr_fun hf a

private theorem specialize_scalar {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (s : Sh) :
    specialize U (algebraMap Sh (coefficient U) s) =
      algebraMap Sh (complete U.specialEnvelope.object) s := by
  refine scalar_compat ((specialize U).comp (algebraMap Sh (coefficient U))) ?_ s
  let Y := OrderRing.localD U.toPresentation poly
  let B := U.toAmbient.Bf U.J
  let f := ((algebraMap P[e] B).comp (algebraMap S P[e])).toIntAlgHom
  have hf : Ideal.span {h} ≤ (Ideal.span {parameter B}).comap f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))
  have he := AdicCompletion.mapₐ_of f hf h
  have ht : toCompletion B (parameter B) = parameter (completed B) :=
    (toCompletion B).commutes (algebraMap S P[e] h)
  exact (congrArg (specialize U) (congrArg Y.HSystem.of (he.trans ht))).trans
    (specialize_parameter U)

end

open Limits

section

variable (A : SmoothZ) (V : generatingSets A.obj)

/-- Paper: Proposition I.1.7.2.1, p. 50. The strict cosimplicial map on one
finite presentation, with the classical target regarded over the completed base. -/
def stageEvaluation : finiteCech (stage A V) ⟶ nerve A where
  app a := CommAlgCat.ofHom (R := Sh)
    (X := (coefficient ((stage A V).blocks a.len) : Type))
    (Y := (complete (envelope A a.len).object : Type))
    (show coefficient ((stage A V).blocks a.len) →ₐ[Sh] complete (envelope A a.len).object from
      { evaluate A V a.len with
        commutes' := fun s =>
          (congrArg (completeMap (stagePD A V a.len)).hom.toRingHom (specialize_scalar ((stage A V).blocks a.len) s)).trans
            ((completeMap (stagePD A V a.len)).hom.commutes s) })
  naturality := by
    intro a b u
    ext z
    exact (evaluate_block A V u.toOrderHom z).symm

/-- The map in each cosimplicial degree specializes and then evaluates the labels. -/
theorem stageEvaluation_app (a : SimplexCategory) (x : (finiteCech (stage A V)).obj a) :
    (stageEvaluation A V).app a x = evaluate A V a.len x := by
  unfold stageEvaluation
  rfl

end

/-- The stage comparisons intertwine all admissible substitutions. -/
theorem stageEvaluation_natural {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    stageMap f V W hw ≫ stageEvaluation B W = stageEvaluation A V ≫ diagram.map f := by
  apply NatTrans.ext
  funext a
  ext z
  exact (evaluate_stageMap f V W hw a z).symm

section

private def evaluationCocone (A : SmoothZ) : Cocone (stages A) where
  pt := nerve A
  ι := {
    app := stageEvaluation A
    naturality := by
      intro V W u
      exact (stageEvaluation_natural (𝟙 A) V W (fun _ hx => leOfHom u hx)).trans
        (congrArg (stageEvaluation A V ≫ ·) (diagram.map_id A)) }

end

/-- Paper: Proposition I.1.7.2.1, p. 50. The strict map to the classical nerve
on the common algebra. The action on every stage is fixed by evaluation. -/
def commonEvaluation : commonFunctor ⟶ diagram where
  app A := colimit.desc (stages A) (evaluationCocone A)
  naturality := by
    intro A B f
    apply colimit.hom_ext
    intro V
    obtain ⟨W, hw⟩ := exists_targetStage f V
    change colimit.ι (stages A) V ≫ commonMap f ≫ _ = _
    erw [← Category.assoc, ι_commonMap f V W hw, Category.assoc, colimit.ι_desc,
      ← Category.assoc, colimit.ι_desc]
    exact stageEvaluation_natural f V W hw

/-- The colimit comparison restricts to the specified map at every stage. -/
theorem ι_commonEvaluation (A : SmoothZ) (V : generatingSets A.obj) :
    colimit.ι (stages A) V ≫ commonEvaluation.app A = stageEvaluation A V :=
  colimit.ι_desc (evaluationCocone A) V

end Masullo.ADII.Affine.ClassicalCech
