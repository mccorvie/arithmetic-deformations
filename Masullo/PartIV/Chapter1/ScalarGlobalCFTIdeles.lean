module

public import Masullo.PartIV.Chapter1.ScalarGlobalCFTCompletion
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Units.Signature.Integer
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import Masullo.PartIV.Chapter1.ScalarGlobalCFTIdeles_Imports

/-! Principal idèles and the two valuation sequences of Complete §IV.1.9.1.
The topology on units of the finite adèle ring is the restricted product topology.
The units of ℤ give the two signs. The groups of ideals and global scalars are discrete. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.ScalarGlobalCFT

open NumberField IsDedekindDomain
open ProfiniteGrp.ProfiniteCompletion
open scoped nonZeroDivisors WithZero

variable (F : Type) [Field F] [NumberField F]

local notation "Ifin" => (FiniteAdeleRing (𝓞 F) F)ˣ
local notation "Uf" => FiniteAdeleRing.integralUnits (𝓞 F) F
local notation "Dhat" => completion (GrpCat.of Fˣ)
local notation "IF" => IdeleGroup (𝓞 F) F
local notation "Signs" => ({w : InfinitePlace F // w.IsReal} → ℤˣ)
local notation "JF" => (FractionalIdeal (𝓞 F)⁰ F)ˣ
local notation "PF" => MonoidHom.range (toPrincipalIdeal (𝓞 F) F)
local notation "jfin" => FiniteAdeleRing.unitEmbedding (𝓞 F) F
local notation "ord" => FiniteAdeleRing.toFractionalIdeal (R := 𝓞 F) (K := F)
local notation "unitsToD" => Units.map (RingHom.toMonoidHom (algebraMap (𝓞 F) F))

section

private theorem finite_ideles_totallyDisconnected : TotallyDisconnectedSpace Ifin := by
  suffices TotallySeparatedSpace Ifin by infer_instance
  refine totallySeparatedSpace_iff_exists_isClopen.mpr fun x y hxy ↦ ?_
  obtain ⟨v, hv⟩ := not_forall.mp fun h : ∀ v : HeightOneSpectrum (𝓞 F),
      (FiniteAdeleRing.unitsProj F v x : v.adicCompletion F) =
        (FiniteAdeleRing.unitsProj F v y : v.adicCompletion F) ↦
    hxy (Units.ext (by
      apply RestrictedProduct.ext
      intro w
      exact (FiniteAdeleRing.coe_unitsProj_apply w x).symm.trans
        ((h w).trans (FiniteAdeleRing.coe_unitsProj_apply w y))))
  let a (z : Ifin) : v.adicCompletion F := FiniteAdeleRing.unitsProj F v z
  have ha : Continuous a :=
    Units.continuous_val.comp (FiniteAdeleRing.continuous_unitsProj (K := F) v)
  let ν : Valuation (v.adicCompletion F) ℤᵐ⁰ := Valued.v
  let r := ν.restrict (a y - a x)
  have hr : 0 < r := (Valuation.restrict_pos_iff ν _).mpr
    (ν.pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hv h.symm))
  refine ⟨(fun z ↦ a z - a x) ⁻¹' {z | Valued.v.restrict z < r},
    (Valued.isClopen_ball _ r).preimage (ha.sub continuous_const), ?_, ?_⟩
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_self, map_zero, hr]
  · exact lt_irrefl r

private theorem int_unit_eq_of_eq_one_iff {u v : ℤˣ} (h : u = 1 ↔ v = 1) : u = v := by
  by_cases hu : u = 1
  · exact hu.trans (h.mp hu).symm
  · exact ((Int.units_eq_one_or u).resolve_left hu).trans
      ((Int.units_eq_one_or v).resolve_left (fun hv ↦ hu (h.mpr hv))).symm

private def real_completion_sign {w : InfinitePlace F} (hw : w.IsReal) :
    w.Completionˣ →ₜ* ℤˣ :=
  let e := Units.mapContinuousMulEquiv (InfinitePlace.Completion.continuousMulEquivRealOfIsReal hw)
  let : DiscreteTopology (ℝˣ ⧸ Units.posSubgroup ℝ) :=
    QuotientGroup.discreteTopology_iff.mpr Units.isOpen_posSubgroup_real
  ⟨(Units.signEquiv ℝ).toMonoidHom.comp ((QuotientGroup.mk' _).comp e.toMulEquiv.toMonoidHom),
    (continuous_of_discreteTopology (f := Units.signEquiv ℝ)).comp
      (QuotientGroup.continuous_mk.comp e.continuous)⟩

private theorem real_completion_sign_eq_one {w : InfinitePlace F} (hw : w.IsReal)
    (u : w.Completionˣ) :
    real_completion_sign F hw u = 1 ↔
      0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (u : w.Completion) := by
  let e := Units.mapContinuousMulEquiv (InfinitePlace.Completion.continuousMulEquivRealOfIsReal hw)
  have he : (e u : ℝ) = InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (u : w.Completion) := InfinitePlace.Completion.continuousMulEquivRealOfIsReal_apply hw u
  exact (Units.signEquiv_mk_eq_one_iff (e u)).trans (iff_of_eq (congrArg (0 < ·) he))

end

/-- Paper: Complete (IV.1.9.1.2), p. 402. The finite integral idèles are the product
of the local integer units, by the actual component projections. -/
theorem finiteUnits_product :
    ∃ e : Uf ≃ₜ* (∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletionIntegers F).unitGroup),
      ∀ u v, (e u v).val = FiniteAdeleRing.unitsProj F v u.val := by
  let p (v : HeightOneSpectrum (𝓞 F)) :=
    ((FiniteAdeleRing.unitsProj F v).comp (Uf).subtype).codRestrict
      (v.adicCompletionIntegers F).unitGroup fun u ↦
        (Valuation.mem_unitGroup_iff _ Valued.v _).mpr <| by
          rw [MonoidHom.comp_apply, FiniteAdeleRing.coe_unitsProj_apply]
          exact FiniteAdeleRing.mem_integralUnits_iff.mp u.property v
  let f := MonoidHom.pi p
  have hcont : Continuous f := continuous_pi fun v ↦
    ((FiniteAdeleRing.continuous_unitsProj (K := F) v).comp continuous_subtypeVal).subtype_mk _
  have hb : Function.Bijective f := by
    constructor
    · intro u t h
      apply Subtype.ext
      apply Units.ext
      apply RestrictedProduct.ext
      intro v
      exact (FiniteAdeleRing.coe_unitsProj_apply v u.val).symm.trans <|
        (congrArg (fun a ↦ ((a v).val : v.adicCompletion F)) h).trans
          (FiniteAdeleRing.coe_unitsProj_apply v t.val)
    · intro t
      let y := FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 F) F
      let z : RestrictedProduct (fun v : HeightOneSpectrum (𝓞 F) ↦ (v.adicCompletion F)ˣ)
          (fun v ↦ (Submonoid.ofClass (v.adicCompletionIntegers F)).units) Filter.cofinite :=
        ⟨fun v ↦ (t v).val, Filter.Eventually.of_forall fun v ↦
          HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
            ((Valuation.mem_unitGroup_iff _ Valued.v _).mp (t v).property)⟩
      have hz (v : HeightOneSpectrum (𝓞 F)) :
          FiniteAdeleRing.unitsProj F v (y.symm z) = (t v).val := by
        apply Units.ext
        rw [FiniteAdeleRing.coe_unitsProj_apply,
          FiniteAdeleRing.unitsContinuousMulEquiv_symm_apply_apply]
        rfl
      refine ⟨⟨y.symm z, FiniteAdeleRing.mem_integralUnits_iff.mpr fun v ↦ ?_⟩, ?_⟩
      · rw [← FiniteAdeleRing.coe_unitsProj_apply, hz]
        exact (Valuation.mem_unitGroup_iff _ Valued.v _).mp (t v).property
      · exact funext fun v ↦ Subtype.ext (hz v)
  let : CompactSpace Uf := isCompact_iff_compactSpace.mp (TauCeti.isCompact_integralUnits (𝓞 F) F)
  let e := ContinuousMulEquiv.ofBijectiveOfCompact f hcont hb
  exact ⟨e, fun u v ↦ by
    rw [ContinuousMulEquiv.coe_ofBijectiveOfCompact]
    rfl⟩

/-- Paper: Complete (IV.1.9.1.2), p. 402. The principal idèle after quotienting the
infinite components by their identity component, retaining every real sign. -/
@[expose] def j : Fˣ →* Ifin × Signs :=
  (jfin).prod TauCeti.GlobalNumberFields.signHom

section

private def idele_component_map : IF →ₜ* Ifin × Signs :=
  let s (w : {w : InfinitePlace F // w.IsReal}) :=
    (real_completion_sign F w.property).comp
      ⟨w.val.ideleInfiniteCoord, w.val.continuous_ideleInfiniteCoord⟩
  ⟨(IdeleGroup.toFiniteIdele (𝓞 F) F).prod (MonoidHom.pi fun w ↦ (s w).toMonoidHom),
    (IdeleGroup.continuous_toFiniteIdele (𝓞 F) F).prodMk
      (continuous_pi fun w ↦ (s w).continuous)⟩

private theorem idele_component_sign_eq_one (x : IF) (w : {w : InfinitePlace F // w.IsReal}) :
    (idele_component_map F x).2 w = 1 ↔
      0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.property
        (w.val.ideleInfiniteCoord x : w.val.Completion) :=
  real_completion_sign_eq_one F w.property _

private theorem idele_component_kernel :
    (idele_component_map F).toMonoidHom.ker = Subgroup.connectedComponentOfOne IF := by
  classical
  have : TotallyDisconnectedSpace Ifin := finite_ideles_totallyDisconnected F
  let f := idele_component_map F
  refine le_antisymm ?_ ?_
  · intro x hx
    have hfx : f x = 1 := hx
    have hxfin : IdeleGroup.toFiniteIdele (𝓞 F) F x = 1 := congrArg Prod.fst hfx
    rw [← IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele x, hxfin, map_one, mul_one]
    refine Subgroup.prod_mem _ fun w _ ↦
      TauCeti.GlobalNumberFields.ofCompletion_mem_connectedComponentOfOne w _ fun hw ↦ ?_
    exact (idele_component_sign_eq_one F x ⟨w, hw⟩).mp
      (congrArg (fun z : Ifin × Signs ↦ z.2 ⟨w, hw⟩) hfx)
  · intro x hx
    have hmap := Subgroup.map_connectedComponentOfOne_le (f := f.toMonoidHom) f.continuous
      ⟨x, hx, rfl⟩
    exact MonoidHom.mem_ker.mpr (by
      simpa only [Subgroup.connectedComponentOfOne_eq_bot, Subgroup.mem_bot] using hmap)

private theorem idele_component_section :
    ∃ s : Ifin × Signs → IF, Continuous s ∧ Function.RightInverse s (idele_component_map F) := by
  let f := idele_component_map F
  obtain ⟨a, ha⟩ := (TauCeti.GlobalNumberFields.signHom_surjective (K := F)).hasRightInverse
  let b (s : Signs) := IdeleGroup.unitEmbedding (𝓞 F) F (a s)
  let i := IdeleGroup.ofFiniteIdele (𝓞 F) F
  have hb (s : Signs) : (f (b s)).2 = s := by
    funext w
    refine Eq.trans ?_ (congrFun (ha s) w)
    apply int_unit_eq_of_eq_one_iff
    rw [idele_component_sign_eq_one, InfinitePlace.ideleInfiniteCoord_unitEmbedding,
      Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      InfinitePlace.Completion.extensionEmbeddingOfIsReal_algebraMap,
      TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff]
  have hi (z : Ifin) : (f (i z)).2 = 1 := by
    funext w
    apply (idele_component_sign_eq_one F (i z) w).mpr
    rw [InfinitePlace.ideleInfiniteCoord_ofFiniteIdele, Units.val_one, map_one]
    exact zero_lt_one
  let t (y : Ifin × Signs) := b y.2 * i ((f (b y.2)).1⁻¹ * y.1)
  have hcont : Continuous (fun y : Ifin × Signs ↦ b y.2) :=
    (continuous_of_discreteTopology (f := b)).comp continuous_snd
  refine ⟨t, hcont.mul ((IdeleGroup.continuous_ofFiniteIdele (𝓞 F) F).comp
    (((continuous_fst.comp (f.continuous.comp hcont)).inv).mul continuous_fst)), fun y ↦ ?_⟩
  refine (f.map_mul _ _).trans (Prod.ext ?_ ?_)
  · exact congrArg (fun z ↦ (f (b y.2)).1 * z)
      (IdeleGroup.toFiniteIdele_ofFiniteIdele (𝓞 F) F ((f (b y.2)).1⁻¹ * y.1)) |>.trans
      (mul_inv_cancel_left _ _)
  · exact congrArg₂ (· * ·) (hb y.2) (hi _) |>.trans (mul_one y.2)

end

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. After dividing out the
connected component of one, an idèle retains its finite part and its real signs. -/
theorem idele_components :
    ∃ e : (IF ⧸ Subgroup.connectedComponentOfOne IF) ≃ₜ* Ifin × Signs,
      ∀ x : IF, (e (QuotientGroup.mk x)).1 = IdeleGroup.toFiniteIdele (𝓞 F) F x ∧
        ∀ w : {w : InfinitePlace F // w.IsReal},
          ((e (QuotientGroup.mk x)).2 w = 1 ↔ 0 <
            InfinitePlace.Completion.extensionEmbeddingOfIsReal w.property (x.val.1 w.val)) :=
  by
    let C := Subgroup.connectedComponentOfOne IF
    let f := idele_component_map F
    have hker : f.toMonoidHom.ker = C := idele_component_kernel F
    let q := f.quotientLift C hker.ge
    obtain ⟨s, hsc, hs⟩ := idele_component_section F
    have hqs (y : Ifin × Signs) : q (QuotientGroup.mk (s y)) = y :=
      (ContinuousMonoidHom.quotientLift_mk _ _ _ _).trans (hs y)
    have hq : Function.Injective q := by
      rw [injective_iff_map_eq_one]
      intro x
      refine QuotientGroup.induction_on x fun a ha ↦ (QuotientGroup.eq_one_iff a).mpr ?_
      rw [← hker]
      exact (ContinuousMonoidHom.quotientLift_mk _ _ _ a).symm.trans ha
    let e := MulEquiv.ofBijective q ⟨hq, fun y ↦ ⟨_, hqs y⟩⟩
    have h_inv : (e.symm : _ → _) = QuotientGroup.mk ∘ s := funext fun y ↦
      e.injective ((e.apply_symm_apply y).trans (hqs y).symm)
    have hcont : Continuous (e.symm : _ → _) := h_inv ▸ (QuotientGroup.continuous_mk.comp hsc)
    let E : (IF ⧸ C) ≃ₜ* Ifin × Signs := ⟨e, q.continuous, hcont⟩
    have hE (x : IF) : E (QuotientGroup.mk x) = f x :=
      ContinuousMonoidHom.quotientLift_mk f C hker.ge x
    refine ⟨E, fun x ↦ ⟨congrArg Prod.fst (hE x), fun w ↦ ?_⟩⟩
    rw [hE, idele_component_sign_eq_one, InfinitePlace.coe_ideleInfiniteCoord]

section

private theorem hat_idele_component_equiv
    (e : (IF ⧸ Subgroup.connectedComponentOfOne IF) ≃ₜ* Ifin × Signs) :
    ∃ E : Hat IF ≃ₜ* Hat Ifin × Signs, ∀ x : IF,
      E (eta IF x) = (eta Ifin (e (QuotientGroup.mk x)).1, (e (QuotientGroup.mk x)).2) := by
  let C := Subgroup.connectedComponentOfOne IF
  let q := e.toContinuousMonoidHom.comp (Subgroup.quotientMkContinuousMonoidHom C)
  have hq_apply (x : IF) : q x = e (QuotientGroup.mk x) := by
    simp only [q, ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMulEquiv.coe_toContinuousMonoidHom, Subgroup.quotientMkContinuousMonoidHom_apply]
    rfl
  let u : IF →ₜ* Hat IF := ⟨eta IF, continuous_eta IF⟩
  let toHat : Ifin × Signs →ₜ* Hat Ifin × Signs :=
    (⟨eta Ifin, continuous_eta Ifin⟩ : Ifin →ₜ* Hat Ifin).prodMap (ContinuousMonoidHom.id Signs)
  let f := lift (toHat.comp q)
  have hf (x : IF) : f (eta IF x) = toHat (q x) := lift_eta _ x
  have hu : C ≤ u.toMonoidHom.ker := fun x hx ↦ MonoidHom.mem_ker.mpr (by
    have h := Subgroup.map_connectedComponentOfOne_le (f := u.toMonoidHom) u.continuous
      ⟨x, hx, rfl⟩
    simpa only [Subgroup.connectedComponentOfOne_eq_bot, Subgroup.mem_bot] using h)
  let v := (u.quotientLift C hu).comp e.symm.toContinuousMonoidHom
  have hv (x : IF) : v (q x) = eta IF x := by
    rw [hq_apply]
    exact (congrArg (u.quotientLift C hu) (e.symm_apply_apply (QuotientGroup.mk x))).trans
      (ContinuousMonoidHom.quotientLift_mk _ _ _ _)
  let a := v.comp (ContinuousMonoidHom.inl Ifin Signs)
  let g (y : Hat Ifin × Signs) := lift a y.1 * v (1, y.2)
  have hg (y : Ifin × Signs) : g (toHat y) = v y := by
    calc
      _ = v (y.1, 1) * v (1, y.2) :=
        congrArg (· * v (1, y.2)) (lift_eta a y.1)
      _ = _ := (v.map_mul _ _).symm.trans (congrArg v (Prod.fst_mul_snd y))
  have hgc : Continuous g := ((lift a).continuous.comp continuous_fst).mul
    (v.continuous.comp (continuous_const.prodMk continuous_snd))
  have hgf : Function.LeftInverse g f := by
    apply congrFun ((denseRange_eta IF).equalizer (hgc.comp f.continuous) continuous_id ?_)
    funext x
    exact (congrArg g (hf x)).trans ((hg (q x)).trans (hv x))
  have hfg : Function.RightInverse g f := by
    have hd : DenseRange toHat := (denseRange_eta Ifin).prodMap denseRange_id
    have hq : Function.Surjective q := fun y ↦ by
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e.symm y)
      exact ⟨x, (hq_apply x).trans ((congrArg e hx).trans (e.apply_symm_apply y))⟩
    apply congrFun (hd.equalizer (f.continuous.comp hgc) continuous_id ?_)
    funext y
    obtain ⟨x, rfl⟩ := hq y
    exact (congrArg f ((hg (q x)).trans (hv x))).trans (hf x)
  have hfb : Function.Bijective f := ⟨hgf.injective, hfg.surjective⟩
  let E := ContinuousMulEquiv.ofBijectiveOfCompact f f.continuous hfb
  have hcoe : (E : _ → _) = f :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact f f.continuous hfb
  exact ⟨E, fun x ↦ (congrFun hcoe _).trans ((hf x).trans (congrArg toHat (hq_apply x)))⟩

end

/-- Paper: Complete IV.1.9.1, p. 402. Completing full idèles keeps the completed
finite part and the signs. This specifies the isomorphism on the dense image. -/
theorem existsUnique_signSplit :
    ∃! e : Hat IF ≃ₜ* Hat Ifin × Signs, ∀ x : IF,
      (e (eta IF x)).1 = eta Ifin (IdeleGroup.toFiniteIdele (𝓞 F) F x) ∧
      ∀ w : {w : InfinitePlace F // w.IsReal},
        ((e (eta IF x)).2 w = 1 ↔ 0 <
          InfinitePlace.Completion.extensionEmbeddingOfIsReal w.property (x.val.1 w.val)) :=
  by
    obtain ⟨e, he⟩ := idele_components F
    obtain ⟨E, hE⟩ := hat_idele_component_equiv F e
    have hEval (x : IF) :
        (E (eta IF x)).1 = eta Ifin (IdeleGroup.toFiniteIdele (𝓞 F) F x) ∧
          ∀ w : {w : InfinitePlace F // w.IsReal}, ((E (eta IF x)).2 w = 1 ↔
            0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.property (x.val.1 w.val)) :=
      ⟨(congrArg Prod.fst (hE x)).trans (congrArg (eta Ifin) (he x).1), fun w ↦ by
        rw [hE]
        exact (he x).2 w⟩
    refine ⟨E, hEval, fun E' hE' ↦ DFunLike.coe_injective ?_⟩
    refine (denseRange_eta IF).equalizer E'.continuous E.continuous (funext fun x ↦ ?_)
    exact Prod.ext ((hE' x).1.trans (hEval x).1.symm) (funext fun w ↦
      int_unit_eq_of_eq_one_iff (((hE' x).2 w).trans ((hEval x).2 w).symm))

/-- Paper: Complete IV.1.9.1, p. 402. Canonical splitting of the completed idèles. -/
def signSplit : Hat IF ≃ₜ* Hat Ifin × Signs :=
  (existsUnique_signSplit F).exists.choose

/-- Paper: Complete IV.1.9.1, p. 402. Evaluation at a full idèle computes its
finite projection and tests positivity in each real completion. -/
theorem signSplit_apply (x : IF) :
    (signSplit F (eta IF x)).1 = eta Ifin (IdeleGroup.toFiniteIdele (𝓞 F) F x) ∧
    ∀ w : {w : InfinitePlace F // w.IsReal},
      ((signSplit F (eta IF x)).2 w = 1 ↔ 0 <
        InfinitePlace.Completion.extensionEmbeddingOfIsReal w.property (x.val.1 w.val)) :=
  (existsUnique_signSplit F).exists.choose_spec x

/-- Paper: Complete (IV.1.9.1.3), p. 402. The map on completions induced by the
principal idèles, with the discrete topology on the source before completion. -/
def jHat : Dhat →ₜ* Hat IF :=
  (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv Fˣ _).symm
    ((eta IF).comp (IdeleGroup.unitEmbedding (𝓞 F) F))

/-- Paper: Complete (IV.1.9.1.3), p. 402. Both coordinates of the completed diagonal. -/
theorem jHat_apply (a : Fˣ) :
    signSplit F (jHat F (etaFn (GrpCat.of Fˣ) a)) =
      (eta Ifin (j F a).1, (j F a).2) := by
  rw [jHat, TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn,
    MonoidHom.comp_apply]
  obtain ⟨hfin, hsign⟩ := signSplit_apply F (IdeleGroup.unitEmbedding (𝓞 F) F a)
  refine Prod.ext (hfin.trans ?_) (funext fun w ↦ int_unit_eq_of_eq_one_iff ?_)
  · rw [IdeleGroup.toFiniteIdele_unitEmbedding]
    rfl
  · refine (hsign w).trans ?_
    rw [← InfinitePlace.coe_ideleInfiniteCoord, InfinitePlace.ideleInfiniteCoord_unitEmbedding,
      Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      InfinitePlace.Completion.extensionEmbeddingOfIsReal_algebraMap]
    exact (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff a w).symm

/-- Paper: Complete (IV.1.9.1.4), p. 402. The completed principal map with signs omitted. -/
def jFiniteHat : Dhat →ₜ* Hat Ifin :=
  (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv Fˣ _).symm ((eta Ifin).comp jfin)

/-- Paper: Complete (IV.1.9.1.4), p. 402. Omitting the signs projects to the first factor. -/
theorem jFiniteHat_apply (d : Dhat) : jFiniteHat F d = (signSplit F (jHat F d)).1 := by
  refine congrFun ((ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Fˣ)).equalizer
    (jFiniteHat F).continuous
    (continuous_fst.comp ((signSplit F).continuous.comp (jHat F).continuous)) ?_) d
  funext a
  exact (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn Fˣ (Hat Ifin)
    ((eta Ifin).comp jfin) a).trans (congrArg Prod.fst (jHat_apply F a)).symm

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The left vertical map in the diagram
of valuation sequences sends a global unit to the corresponding finite integral idèle. -/
@[expose] def diagonalUnits : (𝓞 F)ˣ →* Uf :=
  ((jfin).comp unitsToD).codRestrict Uf
    (fun u ↦ FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u)

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The valuation diagram commutes. -/
theorem valuation_diagram (u : (𝓞 F)ˣ) (a : Fˣ) :
    (diagonalUnits F u).val = jfin (unitsToD u) ∧
    ord (jfin a) = toPrincipalIdeal (𝓞 F) F a := by
  exact ⟨rfl, FiniteAdeleRing.toFractionalIdeal_unitEmbedding a⟩

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The two discrete ideal
groups are free abelian. -/
theorem ideal_groups_free : Module.Free ℤ (Additive ↥PF) ∧ Module.Free ℤ (Additive JF) :=
  by
    let c (I : Additive JF) := Finsupp.ofSupportFinite
      (fun v : HeightOneSpectrum (𝓞 F) ↦ FractionalIdeal.count F v I.toMul.val)
      (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I.toMul.val))
    have hc (I : Additive JF) (v : HeightOneSpectrum (𝓞 F)) :
        c I v = FractionalIdeal.count F v I.toMul.val := rfl
    let f : Additive JF →+ (HeightOneSpectrum (𝓞 F) →₀ ℤ) :=
      { toFun := c
        map_zero' := by
          ext v
          exact FractionalIdeal.count_one F v
        map_add' := fun I J ↦ by
          ext v
          rw [Finsupp.add_apply, hc, hc, hc, toMul_add, Units.val_mul,
            FractionalIdeal.count_mul F v I.toMul.ne_zero J.toMul.ne_zero] }
    have hf : Function.Injective f := fun I J h ↦
      FractionalIdeal.units_ext_count fun v ↦ congrArg (fun z : _ →₀ ℤ ↦ z v) h
    have : Module.Free ℤ (Additive JF) :=
      Module.Free.of_injective_of_projective_of_isPrincipalIdealRing f.toIntLinearMap hf
    exact ⟨Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
      (PF).subtype.toAdditive.toIntLinearMap (PF).subtype_injective, this⟩

section

private theorem exists_section_of_free {G A : Type*} [CommGroup G] [CommGroup A]
    [Module.Free ℤ (Additive A)] (p : G →* A) (hp : Function.Surjective p) :
    ∃ s : A →* G, Function.RightInverse s p := by
  let q := p.toAdditive.toIntLinearMap
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  exact ⟨s.toAddMonoidHom.toMultiplicative, fun a ↦
    DFunLike.congr_fun hs (Additive.ofMul a)⟩

end

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The discrete principal valuation
sequence is split exact, with quotient the principal fractional ideals. -/
theorem principal_valuation_split :
    Function.Injective unitsToD ∧ (unitsToD).range = (toPrincipalIdeal (𝓞 F) F).ker ∧
      ∃ s : PF →* Fˣ, Function.RightInverse s (toPrincipalIdeal (𝓞 F) F).rangeRestrict :=
  by
    have : Module.Free ℤ (Additive ↥PF) := (ideal_groups_free F).1
    refine ⟨Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 F) F), ?_,
      exists_section_of_free _ (MonoidHom.rangeRestrict_surjective _)⟩
    have h : (ord).comp jfin = toPrincipalIdeal (𝓞 F) F :=
      MonoidHom.ext FiniteAdeleRing.toFractionalIdeal_unitEmbedding
    rw [← h, ← MonoidHom.comap_ker, FiniteAdeleRing.ker_toFractionalIdeal]
    exact (FiniteAdeleRing.comap_unitEmbedding_integralUnits (𝓞 F) F).symm

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The finite idèle valuation
sequence is split exact, with open kernel and discrete ideal quotient. -/
theorem finite_valuation_split :
    IsOpen (Uf : Set Ifin) ∧ (ord).ker = Uf ∧
      ∃ s : JF →* Ifin, Function.RightInverse s ord := by
  have : Module.Free ℤ (Additive JF) := (ideal_groups_free F).2
  exact ⟨TauCeti.isOpen_integralUnits (𝓞 F) F, FiniteAdeleRing.ker_toFractionalIdeal,
    exists_section_of_free _ FiniteAdeleRing.toFractionalIdeal_surjective⟩

section

private theorem split_retraction {A B C : Type*} [Group A] [CommGroup B] [Group C]
    (i : A →* B) (p : B →* C) (s : C →* B) (hi : Function.Injective i)
    (he : i.range = p.ker) (hs : Function.RightInverse s p) :
    ∃ r : B →* A, Function.LeftInverse r i ∧ ∀ b, i (r b) * s (p b) = b := by
  let t : B →* B := MonoidHom.id B * (s.comp p)⁻¹
  have ht (b : B) : t b = b * (s (p b))⁻¹ := rfl
  have hmem (b : B) : t b ∈ i.range := by
    rw [he, MonoidHom.mem_ker, ht, map_mul, map_inv, hs, mul_inv_cancel]
  let e := MulEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  let r := e.symm.toMonoidHom.comp (t.codRestrict i.range hmem)
  have hr (b : B) : i (r b) = t b :=
    congrArg Subtype.val (e.apply_symm_apply ⟨t b, hmem b⟩)
  refine ⟨r, fun a ↦ hi ?_, fun b ↦ by rw [hr, ht, inv_mul_cancel_right]⟩
  have hpa : p (i a) = 1 := MonoidHom.mem_ker.mp (he ▸ ⟨a, rfl⟩)
  rw [hr, ht, hpa, map_one, inv_one, mul_one]

private def discreteCompletionMap {A B : Type*} [Group A] [Group B] (f : A →* B) :
    completion (GrpCat.of A) →ₜ* completion (GrpCat.of B) :=
  (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv A _).symm
    ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of B)).hom.comp f)

private theorem discreteCompletionMap_eta {A B : Type*} [Group A] [Group B]
    (f : A →* B) (a : A) :
    discreteCompletionMap f (etaFn (GrpCat.of A) a) = etaFn (GrpCat.of B) (f a) :=
  TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn A _ _ a

private theorem discrete_completion_split_exact {A B C : Type*}
    [Group A] [CommGroup B] [Group C] (i : A →* B) (p : B →* C)
    (hi : Function.Injective i) (he : i.range = p.ker)
    (s : C →* B) (hs : Function.RightInverse s p) :
    Function.Injective (discreteCompletionMap i) ∧
      (discreteCompletionMap i).toMonoidHom.range = (discreteCompletionMap p).toMonoidHom.ker ∧
      Function.Surjective (discreteCompletionMap p) := by
  obtain ⟨r, hr, hrep⟩ := split_retraction i p s hi he hs
  let i' := discreteCompletionMap i
  let p' := discreteCompletionMap p
  let r' := discreteCompletionMap r
  let s' := discreteCompletionMap s
  have hri : Function.LeftInverse r' i' := by
    apply congrFun ((ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of A)).equalizer
      (r'.continuous.comp i'.continuous) continuous_id ?_)
    funext a
    simp only [Function.comp_apply, ContinuousMonoidHom.coe_toContinuousMap, i', r',
      id_eq, discreteCompletionMap_eta, hr a]
  have hps : Function.RightInverse s' p' := by
    apply congrFun ((ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of C)).equalizer
      (p'.continuous.comp s'.continuous) continuous_id ?_)
    funext c
    simp only [Function.comp_apply, ContinuousMonoidHom.coe_toContinuousMap, s', p',
      id_eq, discreteCompletionMap_eta, hs c]
  refine ⟨hri.injective, le_antisymm ?_ ?_, hps.surjective⟩
  · rintro _ ⟨a, rfl⟩
    apply congrFun ((ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of A)).equalizer
      (p'.continuous.comp i'.continuous) continuous_const ?_) a
    funext b
    have hb : p (i b) = 1 := MonoidHom.mem_ker.mp (he ▸ ⟨_, rfl⟩ : i b ∈ p.ker)
    simp only [Function.comp_apply, ContinuousMonoidHom.coe_toContinuousMap, i', p',
      discreteCompletionMap_eta, hb]
    exact map_one (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of C)).hom
  · intro b hb
    have hrep' : (fun x ↦ i' (r' x) * s' (p' x)) = id :=
      (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of B)).equalizer
        ((i'.continuous.comp r'.continuous).mul (s'.continuous.comp p'.continuous))
        continuous_id (funext fun x ↦ by
          simp only [i', r', s', p', Function.comp_apply, discreteCompletionMap_eta, id_eq]
          exact ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of B)).hom.map_mul _ _).symm.trans
            (congrArg (etaFn (GrpCat.of B)) (hrep x)))
    have hpb : p' b = 1 := hb
    have hbr : i' (r' b) = b := by
      simpa only [hpb, map_one, mul_one, id_eq] using congrFun hrep' b
    exact ⟨r' b, hbr⟩

end

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The top valuation row is still
exact after completing all three discrete groups. -/
theorem principal_valuation_completed :
    let i := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv (𝓞 F)ˣ Dhat).symm
      ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Fˣ)).hom.comp unitsToD)
    let p := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv Fˣ
      (completion (GrpCat.of ↥PF))).symm
      ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of ↥PF)).hom.comp
        (toPrincipalIdeal (𝓞 F) F).rangeRestrict)
    Function.Injective i ∧ i.toMonoidHom.range = p.toMonoidHom.ker ∧ Function.Surjective p :=
  by
    obtain ⟨hi, he, s, hs⟩ := principal_valuation_split F
    rw [← MonoidHom.ker_rangeRestrict] at he
    exact discrete_completion_split_exact _ _ hi he s hs

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The completed bottom row has
kernel the original profinite unit product. The valuation map is specified before
completion on every finite idèle. -/
theorem finite_valuation_completed :
    let i := (eta Ifin).comp (Uf).subtype
    ∃ p : Hat Ifin →ₜ* completion (GrpCat.of JF),
      (∀ x, p (eta Ifin x) = etaFn (GrpCat.of JF) (ord x)) ∧
      Function.Injective i ∧ i.range = p.toMonoidHom.ker ∧ Function.Surjective p :=
  by
    intro i
    obtain ⟨_, he, s, hs⟩ := finite_valuation_split F
    have hei : (Uf).subtype.range = (ord).ker := (Uf).range_subtype.trans he.symm
    obtain ⟨r, hr, hrep⟩ := split_retraction (Uf).subtype ord s (Uf).subtype_injective hei hs
    let : TopologicalSpace JF := ⊥
    let : DiscreteTopology JF := ⟨rfl⟩
    have hord : Continuous ord := (TauCeti.isLocallyConstant_toFractionalIdeal (𝓞 F) F).continuous
    have hrcont : Continuous r := by
      refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
      have hc : Continuous (fun x ↦ x * (s (ord x))⁻¹) :=
        continuous_id.mul ((continuous_of_discreteTopology.comp hord).inv)
      exact hc.congr fun x ↦ (eq_mul_inv_iff_mul_eq.mpr (hrep x)).symm
    have : TotallyDisconnectedSpace Ifin := finite_ideles_totallyDisconnected F
    let : CompactSpace Uf := isCompact_iff_compactSpace.mp (TauCeti.isCompact_integralUnits (𝓞 F) F)
    let r' := lift (⟨r, hrcont⟩ : Ifin →ₜ* Uf)
    let p₀ : Ifin →ₜ* completion (GrpCat.of JF) :=
      ⟨((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of JF)).hom.comp ord),
        (continuous_of_discreteTopology (f := etaFn (GrpCat.of JF))).comp hord⟩
    let p := lift p₀
    let s' := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv JF _).symm
      ((eta Ifin).comp s)
    have hp (x : Ifin) : p (eta Ifin x) = etaFn (GrpCat.of JF) (ord x) := lift_eta p₀ x
    have hs' (a : JF) : s' (etaFn (GrpCat.of JF) a) = eta Ifin (s a) :=
      TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn JF _ _ a
    have hr' (x : Ifin) : r' (eta Ifin x) = r x := lift_eta _ x
    have hri : Function.LeftInverse r' i := fun u ↦ (hr' u.val).trans (hr u)
    have hps : Function.RightInverse s' p := by
      apply congrFun ((ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of JF)).equalizer
        (p.continuous.comp s'.continuous) continuous_id ?_)
      funext a
      simp only [Function.comp_apply, ContinuousMonoidHom.coe_toContinuousMap, hs', hp, hs a,
        id_eq]
    refine ⟨p, hp, hri.injective, le_antisymm ?_ ?_, hps.surjective⟩
    · rintro _ ⟨u, rfl⟩
      have hu : ord u.val = 1 := MonoidHom.mem_ker.mp (he.symm ▸ u.property)
      exact (hp u.val).trans (hu ▸ map_one (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of JF)).hom)
    · intro x hx
      have h : (fun y ↦ i (r' y) * s' (p y)) = id :=
        (denseRange_eta Ifin).equalizer
          (((continuous_eta Ifin).comp (continuous_subtypeVal.comp r'.continuous)).mul
            (s'.continuous.comp p.continuous)) continuous_id (funext fun y ↦ by
              simp only [Function.comp_apply, hr', hp, hs', id_eq]
              exact ((eta Ifin).map_mul _ _).symm.trans (congrArg (eta Ifin) (hrep y)))
      have hx' : p x = 1 := hx
      exact ⟨r' x, by simpa only [hx', map_one, mul_one, id_eq] using congrFun h x⟩

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. Finite index in the principal
ideals implies finite index in all fractional ideals. -/
theorem principal_finiteIndex (S : Subgroup ↥PF) (hS : S.FiniteIndex) :
    (S.map (PF).subtype).FiniteIndex := by
  have : Finite (JF ⧸ PF) := Finite.of_equiv (ClassGroup (𝓞 F)) (ClassGroup.equiv F).toEquiv
  have hP : (PF).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨by rw [Subgroup.index_map_subtype]
            exact mul_ne_zero hS.index_ne_zero hP.index_ne_zero⟩

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. Completion preserves the inclusion
of principal ideals in all fractional ideals. -/
theorem principalHat_injective :
    Function.Injective
      ((TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv ↥PF
        (completion (GrpCat.of JF))).symm
          ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of JF)).hom.comp (PF).subtype)) :=
  by
    open TauCeti.ProfiniteCompletion in
    refine injective_continuousMonoidHom_of_forall_exists_nhds_one_comap_le _ _ ?_
    intro H
    let S := H.toSubgroup.map (PF).subtype
    have : S.FiniteIndex := principal_finiteIndex F H.toSubgroup inferInstance
    let L := FiniteIndexNormalSubgroup.ofSubgroup S
    let U := (coordinateHom JF L).ker
    refine ⟨(U : Set (completion (GrpCat.of JF))),
      (isOpen_ker_coordinateHom JF L).mem_nhds U.one_mem, ?_⟩
    intro a ha
    rw [SetLike.mem_coe, continuousMonoidHomEquiv_symm_apply_etaFn] at ha
    have haL : (PF).subtype a ∈ L := (etaFn_mem_ker_coordinateHom_iff JF L).mp ha
    obtain ⟨b, hb, hba⟩ := Subgroup.mem_map.mp
      (show (PF).subtype a ∈ S from haL)
    exact (PF).subtype_injective hba ▸ hb

section

/- Chevalley's power criterion. Choose a prime v of norm q away from n and put
m = n(q - 1). In a common finite Galois extension write u = x^m for each unit u.
Chebotarev supplies congruences forcing every commutator to fix x. The extra
congruence at v makes Frobenius τ at v fix x^n. Since τ raises σ(x)/x to its
q-th power, x^q / τ(x) is Galois invariant and its n-th power is u. -/

attribute [local instance] Units.mulDistribMulActionRight

-- A Frobenius fixes a d-th root x of a unit congruent to one if d divides q - 1.
private theorem frob_fixes_radical {R B G : Type} [CommRing R] [CommRing B] [IsDomain B]
    [Algebra R B] [Group G] [MulSemiringAction G B] [SMulCommClass G R B]
    {Q : Ideal B} {σ : G} (hσ : IsArithFrobAt R σ Q) {d : ℕ} (hd : (d : B) ∉ Q)
    (hdq : d ∣ Nat.card (R ⧸ Q.under R) - 1) (x : Bˣ)
    (hfix : σ • (x ^ d) = x ^ d) (hx : x.val ^ d - 1 ∈ Q) : σ • x = x := by
  have hpow : (σ • x / x) ^ d = 1 := by
    rw [div_pow, ← smul_pow', hfix, div_eq_one]
  apply div_eq_one.mp
  apply Units.ext
  apply TauCeti.eq_one_of_pow_eq_one_of_sub_one_mem hd
  · rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  · have hmod := Ideal.Quotient.eq.mpr hx
    rw [map_pow, map_one] at hmod
    have hcong : Ideal.Quotient.mk Q (σ • x.val) = Ideal.Quotient.mk Q x.val := by
      rw [← MulSemiringAction.toAlgHom_apply R, hσ.mk_apply,
        ← Nat.sub_add_cancel hσ.card_pos, pow_succ, ← Nat.mul_div_cancel' hdq,
        pow_mul, hmod, one_pow, one_mul]
    apply Ideal.Quotient.eq.mp
    rw [div_eq_mul_inv, Units.val_mul, Units.coe_smul, map_mul, hcong, ← map_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]

-- For m = n(q - 1), descend x^q / τ(x), where τ acts on μ_m by the q-th power.
private theorem radical_descent {R B G : Type} [CommRing R] [CommRing B]
    [Algebra R B] [FaithfulSMul R B] [Group G] [MulSemiringAction G B]
    [SMulCommClass G R B] [Algebra.IsInvariant R B G]
    {n q m : ℕ} (hn : n ≠ 0) (hq : 1 ≤ q) (hm : m = n * (q - 1))
    (u : Rˣ) (x : Bˣ) (hx : x.val ^ m = algebraMap R B u.val)
    (τ : G) (ht : τ • (x ^ n) = x ^ n)
    (hact : ∀ z : Bˣ, z ^ m = 1 → τ • z = z ^ q)
    (hcomm : ∀ σ : G, σ • τ • x = τ • σ • x) :
    ∃ y : Rˣ, y ^ n = u := by
  let y := x ^ q / (τ • x)
  have hy (σ : G) : σ • y = y := by
    have hz : (σ • x / x) ^ m = 1 := by
      rw [div_pow, ← smul_pow', div_eq_one]
      apply Units.ext
      rw [Units.coe_smul, Units.val_pow_eq_pow_val, hx, smul_algebraMap]
    have h := hact _ hz
    rw [smul_div', div_pow] at h
    dsimp only [y]
    rw [smul_div', smul_pow', hcomm]
    exact (div_eq_div_iff_mul_eq_mul).mpr (by
      rw [mul_comm (x ^ q)]
      exact (div_eq_div_iff_mul_eq_mul.mp h).symm)
  obtain ⟨b, hb⟩ := Algebra.IsInvariant.isInvariant (A := R) (G := G) y.val
    (fun σ ↦ congrArg Units.val (hy σ))
  have hyp : y ^ n = x ^ m := by
    dsimp only [y]
    rw [div_pow, ← smul_pow', ht, pow_right_comm, hm, pow_mul,
      ← Nat.sub_add_cancel hq, pow_succ, mul_div_cancel_right, Nat.add_sub_cancel]
  have hb' : b ^ n = u.val := by
    apply FaithfulSMul.algebraMap_injective R B
    rw [map_pow, hb, ← Units.val_pow_eq_pow_val, hyp, Units.val_pow_eq_pow_val, hx]
  exact ⟨((isUnit_pow_iff hn).mp (hb' ▸ u.isUnit : IsUnit (b ^ n))).unit,
    Units.ext ((Units.val_pow_eq_pow_val _ _).trans hb')⟩

-- Only finitely many radicals are needed, by Dirichlet's unit theorem.
private theorem unit_radical_field (m : ℕ) (hm : m ≠ 0) :
    ∃ L : FiniteGaloisIntermediateField F (AlgebraicClosure F),
      (∃ ζ : L, IsPrimitiveRoot ζ m) ∧
      ∀ u : (𝓞 F)ˣ, ∃ x : L, x ^ m = algebraMap F L (u.val : F) := by
  classical
  let H := (powMonoidHom (α := (𝓞 F)ˣ) m).range
  have : H.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hm
  have : Finite ((𝓞 F)ˣ ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp this
  have : NeZero m := ⟨hm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) m
  choose r hr using fun a : (𝓞 F)ˣ ⧸ H ↦ IsAlgClosed.exists_pow_nat_eq
    (algebraMap F (AlgebraicClosure F) (a.out.val : F)) (Nat.pos_of_ne_zero hm)
  let s := insert ζ (Set.range r)
  have : Finite s := ((Set.finite_range r).insert ζ).to_subtype
  let L := FiniteGaloisIntermediateField.adjoin F s
  have hL := FiniteGaloisIntermediateField.subset_adjoin F s
  let z : L := ⟨ζ, hL (Set.mem_insert ζ _)⟩
  let i := L.toIntermediateField.val
  have hz : IsPrimitiveRoot (i z) m := hζ
  refine ⟨L, ⟨z, hz.of_map_of_injective i.injective⟩, fun u ↦ ?_⟩
  let a : (𝓞 F)ˣ ⧸ H := u
  obtain ⟨v, hv⟩ := QuotientGroup.eq.mp (QuotientGroup.out_eq' a :
    (a.out : (𝓞 F)ˣ ⧸ H) = (u : (𝓞 F)ˣ ⧸ H))
  have huv : a.out * v ^ m = u :=
    (congrArg (a.out * ·) hv).trans (mul_inv_cancel_left _ _)
  let b : L := ⟨r a, hL (Set.mem_insert_of_mem _ (Set.mem_range_self a))⟩
  have hb : b ^ m = algebraMap F L (a.out.val : F) := by
    apply i.injective
    exact (map_pow i b m).trans ((hr a).trans (i.commutes _).symm)
  refine ⟨b * algebraMap F L (v.val : F), ?_⟩
  rw [mul_pow, hb, ← huv]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, RingOfIntegers.coe_eq_algebraMap,
    map_mul, map_pow]

variable {F} {L : Type} [Field L] [NumberField L] [Algebra F L] [IsGalois F L]

private theorem integral_unit_radical {m : ℕ} (hm : m ≠ 0) (u : (𝓞 F)ˣ)
    (hr : ∃ x : L, x ^ m = algebraMap F L (u.val : F)) :
    ∃ x : (𝓞 L)ˣ, x.val ^ m = algebraMap (𝓞 F) (𝓞 L) u.val := by
  obtain ⟨b, hb⟩ := hr
  have hi : IsIntegral ℤ b := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hm)
    rw [hb]
    exact (RingOfIntegers.isIntegral_coe u.val).map (IsScalarTower.toAlgHom ℤ F L)
  let a : 𝓞 L := ⟨b, hi⟩
  have ha : a ^ m = algebraMap (𝓞 F) (𝓞 L) u.val := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 F) F L]
    exact hb
  have hu : IsUnit (a ^ m) := ha.symm ▸ u.isUnit.map (algebraMap (𝓞 F) (𝓞 L))
  exact ⟨((isUnit_pow_iff hm).mp hu).unit, ha⟩

-- Choose one prime for each automorphism, avoiding the residue characteristics dividing m.
private theorem frobenius_level (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] [IsGalois F L] (m : ℕ) (hm : m ≠ 0) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ ∀ σ : L ≃ₐ[F] L, ∃ Q : Ideal (𝓞 L),
      IsArithFrobAt (𝓞 F) σ Q ∧ (m : 𝓞 L) ∉ Q ∧ I ≤ Q.under (𝓞 F) := by
  classical
  have h (σ : L ≃ₐ[F] L) : ∃ Q : Ideal (𝓞 L), IsArithFrobAt (𝓞 F) σ Q ∧
      (m : 𝓞 L) ∉ Q ∧ Q.under (𝓞 F) ≠ ⊥ := by
    obtain ⟨v, hv, hvm⟩ := ((Chebotarev.infinite_frobeniusPrimeSet F L (ConjClasses.mk σ)).sdiff
      (TauCeti.finite_setOf_mem_asIdeal (Nat.cast_ne_zero.mpr hm : (m : 𝓞 F) ≠ 0))).nonempty
    obtain ⟨⟨Q, _, _⟩, hQ⟩ := Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
    refine ⟨Q, hQ, fun hmem ↦ hvm ((Ideal.mem_of_liesOver Q v.asIdeal _).mpr ?_), ?_⟩
    · rwa [map_natCast]
    · rw [← Q.over_def v.asIdeal]
      exact v.ne_bot
  choose Q hQ using h
  let := Fintype.ofFinite (L ≃ₐ[F] L)
  refine ⟨∏ σ, (Q σ).under (𝓞 F), Finset.prod_ne_zero_iff.mpr fun σ _ ↦ (hQ σ).2.2,
    fun σ ↦ ⟨Q σ, (hQ σ).1, (hQ σ).2.1, Ideal.prod_le_inf.trans ?_⟩⟩
  exact Finset.inf_le (Finset.mem_univ σ)

-- Every commutator fixes μ_m. At its chosen prime, the residue field order is
-- therefore one modulo m, so the commutator fixes x as well.
private theorem radical_commute {m : ℕ} (hm : m ≠ 0) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ m)
    {I : Ideal (𝓞 F)} (hI : ∀ σ : L ≃ₐ[F] L, ∃ Q : Ideal (𝓞 L),
      IsArithFrobAt (𝓞 F) σ Q ∧ (m : 𝓞 L) ∉ Q ∧ I ≤ Q.under (𝓞 F))
    {u : (𝓞 F)ˣ} (hu : u.val - 1 ∈ I) {x : (𝓞 L)ˣ}
    (hx : x.val ^ m = algebraMap (𝓞 F) (𝓞 L) u.val) (σ τ : L ≃ₐ[F] L) :
    σ • τ • x = τ • σ • x := by
  have hpow (g : L ≃ₐ[F] L) : ∃ k : ℕ, g • ζ = ζ ^ k := by
    obtain ⟨Q, hg, hQ, -⟩ := hI g
    exact ⟨_, hg.apply_of_pow_eq_one hζ.pow_eq_one hQ⟩
  let g := (τ * σ)⁻¹ * (σ * τ)
  have hgζ : g • ζ = ζ := by
    obtain ⟨a, ha⟩ := hpow σ
    obtain ⟨b, hb⟩ := hpow τ
    dsimp only [g]
    rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, hb, ha, smul_pow', smul_pow',
      ha, hb, pow_right_comm]
  obtain ⟨Q, hg, hQ, hle⟩ := hI g
  have hdiv : m ∣ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) - 1 := by
    apply hζ.dvd_of_pow_eq_one
    apply mul_right_cancel₀ (hζ.ne_zero hm)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hg.card_pos]
    exact (hg.apply_of_pow_eq_one hζ.pow_eq_one hQ).symm.trans hgζ
  have he : g • x = x := by
    refine frob_fixes_radical hg hQ hdiv x (Units.ext ?_) ?_
    · rw [Units.coe_smul, Units.val_pow_eq_pow_val, hx, smul_algebraMap]
    · rw [hx, ← map_one (algebraMap (𝓞 F) (𝓞 L)), ← map_sub]
      exact hle hu
  dsimp only [g] at he
  rwa [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul] at he

private theorem unit_power_level_aux {n : ℕ} (hn : n ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (hv : (n : 𝓞 F) ∉ v.asIdeal) {m : ℕ} (hm : m = n * (Ideal.absNorm v.asIdeal - 1))
    {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ m)
    (hr : ∀ u : (𝓞 F)ˣ, ∃ x : L, x ^ m = algebraMap F L (u.val : F)) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ ∀ u : (𝓞 F)ˣ, u.val - 1 ∈ I → ∃ y : (𝓞 F)ˣ, y ^ n = u := by
  let d := Ideal.absNorm v.asIdeal - 1
  have hq := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hd : (d : 𝓞 F) ∉ v.asIdeal := by
    dsimp only [d]
    intro h
    have hh := v.asIdeal.sub_mem v.asIdeal.absNorm_mem h
    rw [Nat.cast_sub hq.le, Nat.cast_one, sub_sub_cancel] at hh
    exact v.isPrime.one_notMem hh
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact mul_ne_zero hn (Nat.sub_pos_of_lt hq).ne'
  obtain ⟨I, hI, hlev⟩ := frobenius_level F L m hm0
  obtain ⟨⟨Q, hQ, hQv⟩⟩ : Nonempty (v.asIdeal.primesOver (𝓞 L)) := inferInstance
  obtain ⟨τ, ht⟩ := NumberField.exists_isArithFrobAt F Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  have havoid (k : ℕ) (hk : (k : 𝓞 F) ∉ v.asIdeal) : (k : 𝓞 L) ∉ Q :=
    fun h ↦ hk ((Ideal.mem_of_liesOver Q v.asIdeal _).mpr (by rwa [map_natCast]))
  have hmQ : (m : 𝓞 L) ∉ Q := havoid m (by
    rw [hm, Nat.cast_mul]
    exact v.isPrime.mul_notMem hv hd)
  have hcard : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = Ideal.absNorm v.asIdeal := by
    rw [← Q.over_def v.asIdeal, Ideal.absNorm_apply]
    rfl
  refine ⟨I * v.asIdeal, mul_ne_zero hI v.ne_bot, fun u hu ↦ ?_⟩
  obtain ⟨x, hx⟩ := integral_unit_radical hm0 u (hr u)
  refine radical_descent hn hq.le hm u x hx τ ?_ ?_
    (fun σ ↦ radical_commute hm0 hζ hlev (Ideal.mul_le_left hu) hx σ τ)
  · refine frob_fixes_radical ht (havoid d hd) (by rw [hcard]) _ (Units.ext ?_) ?_
    · rw [← pow_mul, ← hm, Units.coe_smul, Units.val_pow_eq_pow_val, hx, smul_algebraMap]
    · rw [Units.val_pow_eq_pow_val, ← pow_mul, ← hm, hx,
        ← map_one (algebraMap (𝓞 F) (𝓞 L)), ← map_sub]
      exact (Ideal.mem_of_liesOver Q v.asIdeal _).mp (Ideal.mul_le_right hu)
  · intro z hz
    apply Units.ext
    rw [Units.coe_smul, Units.val_pow_eq_pow_val, ← hcard]
    exact ht.apply_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val, hz, Units.val_one]) hmQ

private theorem unit_power_level (F : Type) [Field F] [NumberField F] (n : ℕ) (hn : n ≠ 0) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ ∀ u : (𝓞 F)ˣ, u.val - 1 ∈ I → ∃ y : (𝓞 F)ˣ, y ^ n = u := by
  obtain ⟨v, -, hv⟩ := ((Chebotarev.infinite_frobeniusPrimeSet F F 1).sdiff
    (TauCeti.finite_setOf_mem_asIdeal (Nat.cast_ne_zero.mpr hn : (n : 𝓞 F) ≠ 0))).nonempty
  let m := n * (Ideal.absNorm v.asIdeal - 1)
  have hm : m ≠ 0 := mul_ne_zero hn
    (Nat.sub_pos_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have : NeZero m := ⟨hm⟩
  obtain ⟨L, ⟨ζ, hζ⟩, hr⟩ := unit_radical_field F m hm
  let : NumberField L := NumberField.of_module_finite F L
  exact unit_power_level_aux hn v hv rfl hζ.toInteger_isPrimitiveRoot hr

end

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. Every finite-index subgroup
of global units contains a principal congruence subgroup of nonzero level.
Standard result: Chevalley [Chev], Theorem 1, p. 36.
Chevalley's n-th-power formulation implies this statement by taking n to be the index of S. -/
theorem chevalley_units (S : Subgroup (𝓞 F)ˣ) (hS : S.FiniteIndex) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ ∀ u : (𝓞 F)ˣ, (u.val - 1) ∈ I → u ∈ S := by
  obtain ⟨I, hI, h⟩ := unit_power_level F S.index hS.index_ne_zero
  refine ⟨I, hI, fun u hu ↦ ?_⟩
  obtain ⟨y, rfl⟩ := h u hu
  exact S.pow_index_mem y

section

open TauCeti.GlobalNumberFields

private theorem diagonal_mem_finite_congruence (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (u : (𝓞 F)ˣ) :
    IdeleGroup.ofFiniteIdele (𝓞 F) F (diagonalUnits F u).val ∈
      ideleCongruenceSubgroup (Modulus.ofIdeal I hI) ↔ u.val - 1 ∈ I := by
  let x := unitsToD u
  let m := Modulus.ofIdeal I hI
  let y := IdeleGroup.ofFiniteIdele (𝓞 F) F (diagonalUnits F u).val
  let z := IdeleGroup.unitEmbedding (𝓞 F) F x
  have hloc (v : HeightOneSpectrum (𝓞 F)) : v.ideleFiniteCoord y = v.ideleFiniteCoord z :=
    (v.ideleFiniteCoord_ofFiniteIdele_unitEmbedding x).trans (v.ideleFiniteCoord_unitEmbedding x).symm
  have hnone (w : {w : InfinitePlace F // w.IsReal}) : w ∉ m.infinitePart := by
    rw [Modulus.ofIdeal_infinitePart]
    exact Finset.notMem_empty w
  have hiff : y ∈ ideleCongruenceSubgroup m ↔ z ∈ ideleCongruenceSubgroup m := by
    simp only [mem_ideleCongruenceSubgroup_iff, hloc]
    exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂, fun w hw ↦ (hnone w hw).elim⟩,
      fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂, fun w hw ↦ (hnone w hw).elim⟩⟩
  refine hiff.trans (unitEmbedding_mem_ideleCongruenceSubgroup_iff.trans ?_)
  constructor
  · rintro ⟨t, ht, htu⟩
    have h : t = u := (principal_valuation_split F).1 htu
    exact (mem_unitsCongruenceSubgroup_ofIdeal_iff hI).mp (h ▸ ht)
  · intro hu
    exact ⟨u, (mem_unitsCongruenceSubgroup_ofIdeal_iff hI).mpr hu, rfl⟩

end

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The extension of the diagonal
of global units into the finite local units is injective. -/
theorem unitHat_injective :
    ∃ i : completion (GrpCat.of (𝓞 F)ˣ) →ₜ* Uf,
      (∀ u, i (etaFn (GrpCat.of (𝓞 F)ˣ) u) = diagonalUnits F u) ∧ Function.Injective i :=
  by
    open TauCeti.GlobalNumberFields TauCeti.ProfiniteCompletion in
    have : TotallyDisconnectedSpace Ifin := finite_ideles_totallyDisconnected F
    let : CompactSpace Uf := isCompact_iff_compactSpace.mp (TauCeti.isCompact_integralUnits (𝓞 F) F)
    let i := (continuousMonoidHomEquiv (𝓞 F)ˣ Uf).symm (diagonalUnits F)
    have hi (u : (𝓞 F)ˣ) : i (etaFn (GrpCat.of (𝓞 F)ˣ) u) = diagonalUnits F u :=
      continuousMonoidHomEquiv_symm_apply_etaFn (𝓞 F)ˣ Uf _ u
    refine ⟨i, hi, injective_continuousMonoidHom_of_forall_exists_nhds_one_comap_le _ _ ?_⟩
    intro S
    obtain ⟨I, hI, hS⟩ := chevalley_units F S.toSubgroup inferInstance
    let m := Modulus.ofIdeal I hI
    let k := (IdeleGroup.ofFiniteIdele (𝓞 F) F).comp (Uf).subtype
    let U := (ideleCongruenceSubgroup m).comap k
    have hU : IsOpen (U : Set Uf) := (isOpen_ideleCongruenceSubgroup m).preimage
      ((IdeleGroup.continuous_ofFiniteIdele (𝓞 F) F).comp continuous_subtypeVal)
    refine ⟨(U : Set Uf), hU.mem_nhds U.one_mem, fun u hu ↦ ?_⟩
    rw [hi] at hu
    exact hS u ((diagonal_mem_finite_congruence F I hI u).mp hu)

/-- Joint test over the rationals. Minus one is detected by a finite congruence,
the finite unit map and both coordinates of the completed principal map. -/
theorem ideles_nonvacuous :
    (⊥ : Subgroup (𝓞 ℚ)ˣ).FiniteIndex ∧
    (⊤ : Subgroup ↥(toPrincipalIdeal (𝓞 ℚ) ℚ).range).FiniteIndex ∧
    diagonalUnits ℚ (-1) ≠ 1 ∧ (j ℚ (-1)).2 ≠ 1 ∧
    let d := etaFn (GrpCat.of ℚˣ) (-1)
    jFiniteHat ℚ d ≠ 1 ∧ (signSplit ℚ (jHat ℚ d)).2 ≠ 1 := by
  have : Finite (𝓞 ℚ)ˣ :=
    Finite.of_equiv ℤˣ (Units.mapEquiv Rat.ringOfIntegersEquiv.symm.toMulEquiv).toEquiv
  let I : Ideal (𝓞 ℚ) := Ideal.span {(3 : 𝓞 ℚ)}
  have hI : I ≠ ⊥ := by
    intro h
    have h3 := congrArg Rat.ringOfIntegersEquiv (Ideal.span_singleton_eq_bot.mp h)
    norm_num at h3
  have h3 : (-1 : (𝓞 ℚ)ˣ).val - 1 ∉ I := by
    intro h
    have hd := map_dvd Rat.ringOfIntegersEquiv (Ideal.mem_span_singleton.mp h)
    have hn : ¬ (3 : ℤ) ∣ -1 - 1 := by decide
    exact hn (by simpa only [map_ofNat, map_sub, Units.val_neg, Units.val_one,
      map_neg, map_one] using hd)
  have hdiag : diagonalUnits ℚ (-1) ≠ 1 := by
    intro h
    apply h3
    apply (diagonal_mem_finite_congruence ℚ I hI (-1)).mp
    rw [h, Subgroup.coe_one, map_one]
    exact Subgroup.one_mem _
  have hsign : (j ℚ (-1)).2 ≠ 1 := by
    intro h
    let w : {w : InfinitePlace ℚ // w.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
    have hw := (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff (-1 : ℚˣ) w).mp
      (congrFun h w)
    simp only [Units.val_neg, Units.val_one, map_neg, map_one] at hw
    exact (not_lt_of_ge (neg_nonpos.mpr zero_le_one)) hw
  refine ⟨inferInstance, inferInstance, hdiag, hsign, ?_, ?_⟩
  · rw [jFiniteHat_apply, jHat_apply]
    obtain ⟨_, _, hi, _, _⟩ := finite_valuation_completed ℚ
    have ha : (diagonalUnits ℚ (-1)).val = (j ℚ (-1)).1 :=
      (valuation_diagram ℚ (-1) 1).1.trans
        (congrArg (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ)
          (Units.map_neg_one (algebraMap (𝓞 ℚ) ℚ)))
    intro h
    exact hdiag (hi ((congrArg (eta ((FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)) ha).trans
      (h.trans (map_one _).symm)))
  · rw [jHat_apply]
    exact hsign

end Masullo.PartIV.Chapter1.ScalarGlobalCFT
