module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Section

/-! The extra degeneracy at a chart with no fibre variables.
The first block goes to the completed étale section. The other blocks
retain their labels. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable (E : (smoothAlgebras R).FullSubcategory)
variable (G : CompatibleFrame F E)

open _root_.Masullo.ADII.Affine.ClassicalCech
open MvPolynomial (C X rename_C rename_X eval₂Hom eval₂Hom_X' eval₂Hom_C)
local notation "D(" V "," a ")" => Crystalline.DividedPowerEnvelope.object (ordinary F V a)
local notation "P(" V "," a ")" => pdCompletion D(V,a)
local notation "B(" V "," a ")" =>
  MvPolynomial (Fin ((SimplexCategory.len a) + 1) × {v // v ∈ Subtype.val V}) (MvPolynomial (Fin d) ℤ)

open SimplexCategory Crystalline
variable (V : generators F E)

section
variable (a : SimplexCategory)

private theorem stage_ext {T : DividedPowerRing.{0}} {f g : D(V,a) ⟶ T}
    (hc : ∀ p, f ((ordinary F V a).algebraMap.toRingHom p) =
      g ((ordinary F V a).algebraMap.toRingHom p)) : f = g := by
  let p := f.toRingHom.comp (ordinary F V a).algebraMap.toRingHom
  have hp : (RingHom.ker (evaluation₀ F V a)).map p ≤ T.ideal := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono (ordinary F V a).algebraMap.ideal_comp).trans f.isDPMorphism.ideal_comp
  exact (ordinary_lift_unique F V a T p hp).unique (fun _ => rfl) (fun x => (hc x).symm)

private theorem ext_cont {T : DividedPowerRing.{0}} {f g : P(V,a) ⟶ pdCompletion T}
    (hf : FactorialContinuous f) (hg : FactorialContinuous g)
    (hc : ∀ p, f (coeff F E V a (C p)) = g (coeff F E V a (C p)))
    (hx : ∀ j v, f (coeff F E V a (X (j,v))) = g (coeff F E V a (X (j,v)))) : f = g := by
  refine pdCompletion_hom_ext hf hg (stage_ext F E V a ?_)
  have he : f.toRingHom.comp (coeff F E V a) = g.toRingHom.comp (coeff F E V a) :=
    MvPolynomial.ringHom_ext hc fun jv => hx jv.1 jv.2
  exact fun p => RingHom.congr_fun he p

private def evalRaw : D(V,a) ⟶ botDPRing E.obj :=
  (ordinary_lift_unique F V a (botDPRing E.obj) (evaluation₀ F V a)
    (Ideal.map_le_iff_le_comap.mpr le_rfl)).choose

private theorem evalRaw_apply (p : B(V,a)) :
    evalRaw F E V a ((ordinary F V a).algebraMap.toRingHom p) = evaluation₀ F V a p :=
  (ordinary_lift_unique F V a (botDPRing E.obj) (evaluation₀ F V a)
    (Ideal.map_le_iff_le_comap.mpr le_rfl)).choose_spec.1 p

private def resHom : P(V,a) →+* E.obj :=
  (Ideal.Quotient.lift _ (evalRaw F E V a).toRingHom
    (Ideal.map_le_iff_le_comap.mp (evalRaw F E V a).isDPMorphism.ideal_comp)).comp
      (pdResidue D(V,a))

private theorem res_coeff (p : B(V,a)) :
    resHom F E V a (coeff F E V a p) = evaluation₀ F V a p := by
  refine Eq.trans ?_ (evalRaw_apply F E V a p)
  exact congrArg (Ideal.Quotient.lift _ (evalRaw F E V a).toRingHom
    (Ideal.map_le_iff_le_comap.mp (evalRaw F E V a).isDPMorphism.ideal_comp))
      (pdResidue_toPDCompletion D(V,a) _)

private theorem res_mem : (P(V,a)).ideal ≤ RingHom.ker (resHom F E V a) := by
  intro x hx
  have he := RingHom.mem_ker.mp ((ker_pdResidue D(V,a)).symm ▸ hx :
    x ∈ RingHom.ker (pdResidue D(V,a)))
  exact RingHom.mem_ker.mpr ((congrArg (Ideal.Quotient.lift _ (evalRaw F E V a).toRingHom
    (Ideal.map_le_iff_le_comap.mp (evalRaw F E V a).isDPMorphism.ideal_comp)) he).trans
    (map_zero _))

private theorem res_section (x : E.obj) :
    resHom F E V a (sectionPD F E G V a x) = x := by
  have e : (resHom F E V a).comp ((sectionPD F E G V a).comp (evaluation₀ F V a)) =
      evaluation₀ F V a := by
    apply MvPolynomial.ringHom_ext
    · intro p
      have hc : evaluation₀ F V a (C p) = algebraMap R E.obj (F.x p) :=
        eval₂Hom_C _ _ _
      exact (congrArg (resHom F E V a)
        ((congrArg (sectionPD F E G V a) hc).trans (sectionPD_base F E G V a p))).trans
          (res_coeff F E V a _)
    · rintro ⟨j,v⟩
      have h := RingHom.mem_ker.mp (res_mem F E V a (sectionPD_label F E G V a j v))
      rw [map_sub, sub_eq_zero, res_coeff] at h
      exact (congrArg (fun z => resHom F E V a (sectionPD F E G V a z))
        (show evaluation₀ F V a (X (j,v)) = v.val from eval₂Hom_X' _ _ _)).trans h
  obtain ⟨p,rfl⟩ := evaluation₀_surjective F V a x
  exact RingHom.congr_fun e p

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Evaluation on the
diagonal retracts the section even when the label set is empty. -/
theorem sectionPD_injective : Function.Injective (sectionPD F E G V a) :=
  Function.LeftInverse.injective (show Function.LeftInverse (resHom F E V a)
    (sectionPD F E G V a) from res_section F E G V a)

end

section
variable (n : ℕ)

private def foldPoly : B(V,⦋n+1⦌) →+* P(V,⦋n⦌) :=
  eval₂Hom ((coeff F E V ⦋n⦌).comp C)
    (fun jv => Fin.cases (sectionPD F E G V ⦋n⦌ jv.2.val)
      (fun k => coeff F E V ⦋n⦌ (X (k,jv.2))) jv.1)

private theorem foldPoly_mem :
    (RingHom.ker (evaluation₀ F V ⦋n+1⦌)).map (foldPoly F E G V n) ≤ (P(V,⦋n⦌)).ideal := by
  let q := Ideal.Quotient.mk (P(V,⦋n⦌)).ideal
  have he : q.comp (foldPoly F E G V n) =
      q.comp ((sectionPD F E G V ⦋n⦌).comp (evaluation₀ F V ⦋n+1⦌)) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      have hc : evaluation₀ F V ⦋n+1⦌ (C p) = algebraMap R E.obj (F.x p) :=
        eval₂Hom_C _ _ _
      have ht : foldPoly F E G V n (C p) = coeff F E V ⦋n⦌ (C p) := eval₂Hom_C _ _ _
      exact congrArg q (ht.trans ((sectionPD_base F E G V ⦋n⦌ p).symm.trans
        (congrArg (sectionPD F E G V ⦋n⦌) hc.symm)))
    · rintro ⟨j,v⟩
      have hv : evaluation₀ F V ⦋n+1⦌ (X (j,v)) = v.val := eval₂Hom_X' _ _ _
      have ht : foldPoly F E G V n (X (j,v)) =
          Fin.cases (sectionPD F E G V ⦋n⦌ v.val)
            (fun k => coeff F E V ⦋n⦌ (X (k,v))) j := eval₂Hom_X' _ _ _
      refine (congrArg q ht).trans (Eq.trans ?_ (congrArg q
        (congrArg (sectionPD F E G V ⦋n⦌) hv.symm)))
      refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · rw [Fin.cases_succ]
        exact (Ideal.Quotient.eq.mpr (sectionPD_label F E G V ⦋n⦌ k v)).symm
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  apply Ideal.mem_comap.mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (RingHom.congr_fun he p).trans (by
    change q (sectionPD F E G V ⦋n⦌ (evaluation₀ F V ⦋n+1⦌ p)) = 0
    rw [RingHom.mem_ker.mp hp, map_zero, map_zero])

private def foldRaw : D(V,⦋n+1⦌) ⟶ P(V,⦋n⦌) :=
  (ordinary_lift_unique F V _ _ _ (foldPoly_mem F E G V n)).choose

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Fold vertex zero onto
the section and number the remaining vertices from zero. -/
def fold : P(V,⦋n+1⦌) ⟶ P(V,⦋n⦌) := liftPD (foldRaw F E G V n)

private theorem fold_coeff (p : B(V,⦋n+1⦌)) :
    fold F E G V n (coeff F E V ⦋n+1⦌ p) = foldPoly F E G V n p :=
  (liftPD_apply_of (foldRaw F E G V n) ((ordinary F V _).algebraMap.toRingHom p)).trans
    ((ordinary_lift_unique F V _ _ _ (foldPoly_mem F E G V n)).choose_spec.1 p)

private theorem fold_C (p : MvPolynomial (Fin d) ℤ) :
    fold F E G V n (coeff F E V ⦋n+1⦌ (C p)) = coeff F E V ⦋n⦌ (C p) :=
  (fold_coeff F E G V n _).trans (eval₂Hom_C _ _ _)

private theorem fold_X_zero (v : V.val) :
    fold F E G V n (coeff F E V ⦋n+1⦌ (X (0,v))) = sectionPD F E G V ⦋n⦌ v.val := by
  rw [fold_coeff, foldPoly, eval₂Hom_X']
  rfl

private theorem fold_X_succ (k : Fin (n+1)) (v : V.val) :
    fold F E G V n (coeff F E V ⦋n+1⦌ (X (k.succ,v))) = coeff F E V ⦋n⦌ (X (k,v)) := by
  rw [fold_coeff, foldPoly, eval₂Hom_X']
  rfl

end

section
variable {a b : SimplexCategory}
private def move (θ : a ⟶ b) : P(V,a) ⟶ P(V,b) :=
  pdCompletionFunctor.map (ordinaryMap F (𝟙 E) V V (fun _ h => h) θ)

private theorem move_apply (θ : a ⟶ b) (x : P(V,a)) :
    move F E V θ x = (pdStage F V).map θ x :=
  RingHom.congr_fun (pdCompletionFunctor_map (ordinaryMap F (𝟙 E) V V (fun _ h => h) θ)) x

private theorem move_C (θ : a ⟶ b) (p : MvPolynomial (Fin d) ℤ) :
    move F E V θ (coeff F E V a (C p)) = coeff F E V b (C p) := by
  refine (move_apply F E V θ _).trans
    ((completeMap_coefficient F (𝟙 E) V V (fun _ h => h) θ (C p)).trans ?_)
  exact congrArg (pdCoefficient F V b) (MvPolynomial.rename_C _ _)

private theorem move_X (θ : a ⟶ b) (j : Fin (a.len+1)) (v : V.val) :
    move F E V θ (coeff F E V a (X (j,v))) = coeff F E V b (X (θ.toOrderHom j,v)) := by
  refine (move_apply F E V θ _).trans
    ((completeMap_coefficient F (𝟙 E) V V (fun _ h => h) θ (X (j,v))).trans ?_)
  exact congrArg (pdCoefficient F V b) (MvPolynomial.rename_X _ _)

private theorem move_section (θ : a ⟶ b) (x : E.obj) :
    move F E V θ (sectionPD F E G V a x) = sectionPD F E G V b x :=
  (move_apply F E V θ _).trans (sectionPD_map F E G V V (𝟙 V) θ x)

end
section
variable (n : ℕ)

private theorem move_cont {a b : SimplexCategory} (θ : a ⟶ b) :
    FactorialContinuous (move F E V θ) :=
  liftPD_continuous _

private theorem fold_cont : FactorialContinuous (fold F E G V n) :=
  liftPD_continuous _

private theorem fold_move_zero :
    move F E V (δ (0 : Fin (n+2))) ≫ fold F E G V n = 𝟙 _ := by
  refine ext_cont F E V ⦋n⦌ ((fold_cont F E G V n).comp (move_cont F E V _))
    (fun k => ⟨k, fun _ _ h => h⟩) ?_ ?_
  · intro p
    exact (congrArg (fold F E G V n) (move_C F E V _ p)).trans (fold_C F E G V n p)
  · intro j v
    refine (congrArg (fold F E G V n) (move_X F E V _ j v)).trans ?_
    change fold F E G V n (coeff F E V ⦋n+1⦌ (X ((0 : Fin (n+2)).succAbove j, v))) = _
    rw [Fin.zero_succAbove]
    exact fold_X_succ F E G V n j v

private theorem fold_move_succ (i : Fin (n+2)) :
    move F E V (δ i.succ) ≫ fold F E G V (n+1) =
      fold F E G V n ≫ move F E V (δ i) := by
  refine ext_cont F E V ⦋n+1⦌ ((fold_cont F E G V _).comp (move_cont F E V _))
    ((move_cont F E V _).comp (fold_cont F E G V n)) ?_ ?_
  · intro p
    change fold F E G V _ (move F E V _ _) = move F E V _ (fold F E G V n _)
    rw [move_C, fold_C, fold_C, move_C]
  · intro j v
    change Fin (n+2) at j
    refine Fin.cases ?_ (fun k => ?_) j
    · refine (congrArg (fold F E G V _) (move_X F E V _ 0 v)).trans ?_
      change fold F E G V _ (coeff F E V ⦋n+2⦌ (X (i.succ.succAbove 0,v))) =
        move F E V (δ i) (fold F E G V n (coeff F E V ⦋n+1⦌ (X (0,v))))
      rw [Fin.succ_succAbove_zero, fold_X_zero, fold_X_zero, move_section]
    · refine (congrArg (fold F E G V _) (move_X F E V _ k.succ v)).trans ?_
      change fold F E G V _ (coeff F E V ⦋n+2⦌ (X (i.succ.succAbove k.succ,v))) =
        move F E V (δ i) (fold F E G V n (coeff F E V ⦋n+1⦌ (X (k.succ,v))))
      rw [Fin.succ_succAbove_succ, fold_X_succ, fold_X_succ, move_X]
      rfl

end
section

private theorem kills_ideal {T : DividedPowerRing.{0}} (f : T →+* T)
    (hf : T.ideal ≤ RingHom.ker f) : T.dividedPowers.IsDPMorphism T.dividedPowers f := by
  constructor
  · exact Ideal.map_le_iff_le_comap.mpr fun x hx =>
      Ideal.mem_comap.mpr ((RingHom.mem_ker.mp (hf hx)).symm ▸ T.ideal.zero_mem)
  · intro n x hx
    rw [RingHom.mem_ker.mp (hf hx)]
    by_cases hn : n = 0
    · subst n
      rw [T.dividedPowers.dpow_zero hx, T.dividedPowers.dpow_zero T.ideal.zero_mem, map_one]
    · rw [T.dividedPowers.dpow_eval_zero hn]
      exact (RingHom.mem_ker.mp (hf (T.dividedPowers.dpow_mem hn hx))).symm

private def collapse : P(V,⦋0⦌) ⟶ P(V,⦋0⦌) :=
  DividedPowers.DPMorphism.mk' (kills_ideal (T := P(V,⦋0⦌))
    ((sectionPD F E G V ⦋0⦌).comp (resHom F E V ⦋0⦌)) (by
      intro x hx
      exact RingHom.mem_ker.mpr ((congrArg (sectionPD F E G V ⦋0⦌)
        (RingHom.mem_ker.mp (res_mem F E V ⦋0⦌ hx))).trans (map_zero _))))

private theorem collapse_cont : FactorialContinuous (collapse F E G V) := by
  intro n
  refine ⟨1, fun x y h => ?_⟩
  have hs : resHom F E V ⦋0⦌ x = resHom F E V ⦋0⦌ y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply RingHom.mem_ker.mp
    apply res_mem
    exact (mem_pdCompletion_ideal_iff _ _).mpr (sub_eq_zero.mpr h)
  exact congrArg (fun t : P(V,⦋0⦌) => t.val n) (congrArg (sectionPD F E G V ⦋0⦌) hs)

private theorem fold_move_one :
    move F E V (δ (1 : Fin 2)) ≫ fold F E G V 0 = collapse F E G V := by
  refine ext_cont F E V ⦋0⦌ ((fold_cont F E G V _).comp (move_cont F E V _))
    (collapse_cont F E G V) ?_ ?_
  · intro p
    refine (congrArg (fold F E G V 0) (move_C F E V _ p)).trans
      ((fold_C F E G V 0 p).trans ?_)
    have hc : evaluation₀ F V ⦋0⦌ (C p) = algebraMap R E.obj (F.x p) :=
      eval₂Hom_C _ _ _
    exact (sectionPD_base F E G V ⦋0⦌ p).symm.trans (congrArg (sectionPD F E G V ⦋0⦌)
      ((res_coeff F E V ⦋0⦌ _).trans hc).symm)
  · intro j v
    obtain rfl : j = 0 := Fin.eq_zero (show Fin 1 from j)
    refine (congrArg (fold F E G V 0) (move_X F E V _ 0 v)).trans ?_
    have hv : evaluation₀ F V ⦋0⦌ (X (0,v)) = v.val := eval₂Hom_X' _ _ _
    exact (fold_X_zero F E G V 0 v).trans (congrArg (sectionPD F E G V ⦋0⦌)
      ((res_coeff F E V ⦋0⦌ _).trans hv).symm)

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Equalizing the two
cofaces at a finite stage is equivalent to coming from the étale section. -/
theorem stage_equalizer (x : P(V,⦋0⦌)) :
    (pdStage F V).map (δ (0 : Fin 2)) x = (pdStage F V).map (δ (1 : Fin 2)) x ↔
      ∃ t, sectionPD F E G V ⦋0⦌ t = x := by
  constructor
  · intro h
    refine ⟨resHom F E V ⦋0⦌ x, ?_⟩
    have he := (move_apply F E V (δ (0 : Fin 2)) x).trans
      (h.trans (move_apply F E V _ x).symm)
    exact (ConcreteCategory.congr_hom (fold_move_one F E G V).symm x).trans
      ((congrArg (fold F E G V 0) he.symm).trans
        (ConcreteCategory.congr_hom (fold_move_zero F E G V 0) x))
  · rintro ⟨t, rfl⟩
    exact (sectionPD_map F E G V V (𝟙 V) (δ (0 : Fin 2)) t).trans
      (sectionPD_map F E G V V (𝟙 V) (δ (1 : Fin 2)) t).symm

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Alternating differential
on a single factorially completed stage. -/
def alt (n : ℕ) (x : P(V,⦋n⦌)) : P(V,⦋n+1⦌) :=
  ∑ i : Fin (n+2), (-1 : ℤ)^i.val • move F E V (δ i) x

/-- The differential uses the same maps as the colimit presentation. -/
theorem alt_apply (n : ℕ) (x : P(V,⦋n⦌)) :
    alt F E V n x = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (pdStage F V).map (δ i) x := by
  unfold alt
  exact Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ)^i.val • ·) (move_apply F E V (δ i) x)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The extra degeneracy
contracts the alternating complex in every positive degree. -/
theorem fold_identity (n : ℕ) (x : P(V,⦋n+1⦌)) :
    fold F E G V (n+1) (alt F E V (n+1) x) +
      alt F E V n (fold F E G V n x) = x := by
  have h0 : (fold F E G V (n+1)).toRingHom (move F E V (δ (0 : Fin (n+3))) x) = x :=
    ConcreteCategory.congr_hom (fold_move_zero F E G V (n+1)) x
  have hs (i : Fin (n+2)) :
      (fold F E G V (n+1)).toRingHom (move F E V (δ i.succ) x) =
        move F E V (δ i) (fold F E G V n x) :=
    ConcreteCategory.congr_hom (fold_move_succ F E G V n i) x
  change (fold F E G V (n+1)).toRingHom _ + _ = _
  simp only [alt, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, h0, hs, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, neg_add_cancel_right]

end Masullo.ADII.Scholze.RelativeTotal.Framed
