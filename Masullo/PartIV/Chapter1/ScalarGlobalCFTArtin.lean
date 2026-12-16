module

public import Masullo.PartIV.Chapter1.ScalarGlobalCFTIdeles
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.FieldArtinMap
import Masullo.PartIV.Chapter1.ScalarGlobalCFTArtin_Imports

/-! The two Artin exact sequences of Complete §IV.1.9.1.
The absolute symbol is specified by TauCeti's global class formation. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.ScalarGlobalCFT

open NumberField IsDedekindDomain
open ProfiniteGrp.ProfiniteCompletion
open scoped nonZeroDivisors

variable (F : Type) [Field F] [NumberField F]

local notation "Ifin" => (FiniteAdeleRing (𝓞 F) F)ˣ
local notation "Uf" => FiniteAdeleRing.integralUnits (𝓞 F) F
local notation "Dhat" => completion (GrpCat.of Fˣ)
local notation "IF" => IdeleGroup (𝓞 F) F
local notation "CF" => IdeleClassGroup (𝓞 F) F
local notation "Signs" => ({w : InfinitePlace F // w.IsReal} → ℤˣ)
local notation "Gab" => Field.absoluteGaloisGroupAbelianization F
open TauCeti.ClassFieldTheory

section

private theorem artin_factors_finite (N : OpenNormalSubgroup CF) [N.toSubgroup.FiniteIndex] :
    ∃ q : Gab →ₜ* CF ⧸ N.toSubgroup,
      ∀ c, q (absoluteGlobalArtinMap F c) = QuotientGroup.mk c := by
  obtain ⟨V, _, hV⟩ := globalAbelianExistence N.isOpen
  let L := classField F V
  let r := TauCeti.decompositionRestrict F F L
  let f := r.comp (absoluteGlobalArtinMap F)
  have hf (c : CF) : f c = (globalArtinMap F L IsSepClosed.lift (.ofMul c)).toMul :=
    decompositionRestrict_absoluteGlobalArtinMap_apply F L c
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨c, hc⟩ := surjective_globalArtinMap F L IsSepClosed.lift (.ofMul z)
    exact ⟨c.toMul, by rw [hf, ofMul_toMul, hc, toMul_ofMul]⟩
  have hk : f.ker ≤ (QuotientGroup.mk' N.toSubgroup).ker := by
    intro c hc
    rwa [MonoidHom.mem_ker, hf, toMul_eq_one, globalArtinMap_eq_zero_iff,
      ← globalNormSubgroup_eq_range_classField, hV, ← QuotientGroup.eq_one_iff,
      ← QuotientGroup.mk'_apply, ← MonoidHom.mem_ker] at hc
  let p := f.liftOfSurjective hs ⟨QuotientGroup.mk' N.toSubgroup, hk⟩
  let q := p.comp r
  have hd : DiscreteTopology (CF ⧸ N.toSubgroup) :=
    QuotientGroup.discreteTopology_iff.mpr N.isOpen
  have hq : IsOpen (q.ker : Set Gab) :=
    Subgroup.isOpen_mono (fun g hg ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one])
      (TauCeti.isOpen_ker_decompositionRestrict (K := F) (F := F) (L := L))
  exact ⟨⟨q, q.continuous_of_isOpen_ker hq⟩, fun c ↦
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs)
      ⟨QuotientGroup.mk' N.toSubgroup, hk⟩ c⟩

end

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The Artin symbol of the global
class formation gives the isomorphism on the completed idèle class group.
The equality transports Mathlib's algebraic closure to the separable closure.
Reference: Milne [Mil], Chapter V, Theorems 5.3 and 5.5, cited on p. 402.
Provable from TauCeti. -/
theorem existsUnique_classReciprocity :
    ∃! e : Hat CF ≃ₜ* Gab, ∀ c : CF,
      (TauCeti.absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr
        (e (eta CF c)) =
      ((globalClassFormation F).absoluteArtinMap (globalGroundEquiv F (.ofMul c))).toMul :=
  by
    let r : CF →ₜ* Gab := ⟨absoluteGlobalArtinMap F, continuous_absoluteGlobalArtinMap F⟩
    let g := lift r
    have hg (c : CF) : g (eta CF c) = absoluteGlobalArtinMap F c := lift_eta r c
    let t := (TauCeti.absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr
    have hd : DenseRange (absoluteGlobalArtinMap F) := by
      have h := (globalClassFormation F).denseRange_absoluteArtinMap
      have hground : Function.Surjective ((globalGroundEquiv F) ∘ Additive.ofMul) :=
        (globalGroundEquiv F).surjective.comp Additive.ofMul.surjective
      have hcomp : DenseRange ((globalClassFormation F).absoluteArtinMap ∘
          (globalGroundEquiv F) ∘ Additive.ofMul) := by
        simpa only [DenseRange, Set.range_comp, hground.range_eq, Set.image_univ] using h
      have ht := t.symm.surjective.denseRange.comp hcomp t.symm.continuous
      have heq : (t.symm ∘ (globalClassFormation F).absoluteArtinMap ∘
          (globalGroundEquiv F) ∘ Additive.ofMul) = absoluteGlobalArtinMap F := by
        funext c
        apply t.injective
        exact (t.apply_symm_apply _).trans
          (topologicalAbelianizationCongr_absoluteGlobalArtinMap F c).symm
      exact congrArg DenseRange heq ▸ ht
    have hs : Function.Surjective g := by
      have hc := (isCompact_range g.continuous).isClosed
      have hd' : DenseRange g := DenseRange.of_comp
        ((show (g ∘ eta CF) = absoluteGlobalArtinMap F from funext hg) ▸ hd)
      exact Set.range_eq_univ.mp (hc.closure_eq.symm.trans hd'.closure_range)
    have hi : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      funext N
      have : N.val.toSubgroup.FiniteIndex := N.property
      obtain ⟨q, hq⟩ := artin_factors_finite F N.val
      have hc : Continuous (fun z : Hat CF ↦ (z.val N : CF ⧸ N.val.toSubgroup)) := by
        exact (continuous_apply N).comp
          (continuous_subtypeVal (p := fun r ↦ r ∈ (reductions CF).range.topologicalClosure))
      have hp : (fun z : Hat CF ↦ z.val N) = fun z ↦ q (g z) :=
        (denseRange_eta CF).equalizer hc (q.continuous.comp g.continuous)
          (funext fun c ↦ (hq c).symm.trans (congrArg q (hg c)).symm)
      exact (congrFun hp x).trans ((congrArg q hxy).trans (congrFun hp y).symm)
    let m := MulEquiv.ofBijective g ⟨hi, hs⟩
    let e : Hat CF ≃ₜ* Gab :=
      ⟨m, g.continuous, g.continuous.continuous_symm_of_equiv_compact_to_t2 (f := m.toEquiv)⟩
    have he (c : CF) : t (e (eta CF c)) =
        ((globalClassFormation F).absoluteArtinMap (globalGroundEquiv F (.ofMul c))).toMul :=
      (congrArg t (hg c)).trans (topologicalAbelianizationCongr_absoluteGlobalArtinMap F c)
    refine ⟨e, he, fun e' he' ↦ ?_⟩
    apply DFunLike.ext'
    exact (denseRange_eta CF).equalizer e'.continuous e.continuous
      (funext fun c ↦ t.injective ((he' c).trans (he c).symm))

/-- Paper: Complete IV.1.9.1, p. 402. Global reciprocity on the completed idèle
classes, with arithmetic Frobenius at unramified places. -/
def classReciprocity : Hat CF ≃ₜ* Gab := (existsUnique_classReciprocity F).exists.choose

/-- Paper: Complete IV.1.9.1, p. 402. The normalization on every idèle class. -/
theorem classReciprocity_apply (c : CF) :
    (TauCeti.absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr
      (classReciprocity F (eta CF c)) =
    ((globalClassFormation F).absoluteArtinMap (globalGroundEquiv F (.ofMul c))).toMul :=
  (existsUnique_classReciprocity F).exists.choose_spec c

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. Pass from completed idèles to
completed idèle classes. -/
def toClass : Hat IF →ₜ* Hat CF :=
  lift (M := IF) (P := Hat CF)
    ⟨(eta CF).comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)),
      (continuous_eta CF).comp QuotientGroup.continuous_mk⟩

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. On the dense image the
projection is the ordinary idèle class map followed by completion. -/
theorem toClass_apply (x : IF) :
    toClass F (eta IF x) = eta CF (QuotientGroup.mk x) := by
  exact lift_eta _ x

/-- Paper: Complete (IV.1.9.1.3), p. 402. The Artin homomorphism on full completed idèles. -/
@[expose] def artin : Hat IF →ₜ* Gab :=
  (classReciprocity F).toContinuousMonoidHom.comp (toClass F)

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. Before completion the map is
global reciprocity applied to the idèle class. -/
theorem artin_apply (x : IF) :
    artin F (eta IF x) = classReciprocity F (eta CF (QuotientGroup.mk x)) :=
  congrArg (classReciprocity F) (toClass_apply F x)

section

private theorem jHat_eta (a : Fˣ) :
    jHat F (etaFn (GrpCat.of Fˣ) a) = eta IF (IdeleGroup.unitEmbedding (𝓞 F) F a) := by
  apply (signSplit F).injective
  rw [jHat_apply]
  obtain ⟨hf, hs⟩ := signSplit_apply F (IdeleGroup.unitEmbedding (𝓞 F) F a)
  rw [IdeleGroup.toFiniteIdele_unitEmbedding] at hf
  refine Prod.ext hf.symm (funext fun w ↦ ?_)
  have hw := hs w
  rw [← InfinitePlace.coe_ideleInfiniteCoord, InfinitePlace.ideleInfiniteCoord_unitEmbedding,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_algebraMap] at hw
  have h := (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff a w).trans hw.symm
  by_cases hu : (j F a).2 w = 1
  · exact hu.trans (h.mp hu).symm
  · exact ((Int.units_eq_one_or _).resolve_left hu).trans
      ((Int.units_eq_one_or _).resolve_left (fun hv ↦ hu (h.mpr hv))).symm

end

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The closed image of the
completed diagonal is the closure of the principal idèles in the completion. -/
theorem jHat_range :
    (jHat F).toMonoidHom.range =
      ((eta IF).comp (IdeleGroup.unitEmbedding (𝓞 F) F)).range.topologicalClosure := by
  apply SetLike.coe_injective
  have hc : Continuous ((jHat F).toMonoidHom : Dhat → Hat IF) := (jHat F).continuous
  have h := image_closure_of_isCompact (s := Set.range (etaFn (GrpCat.of Fˣ)))
    isClosed_closure.isCompact hc.continuousOn
  have he : (jHat F).toMonoidHom ∘ etaFn (GrpCat.of Fˣ) =
      (eta IF).comp (IdeleGroup.unitEmbedding (𝓞 F) F) := funext (jHat_eta F)
  rw [(ProfiniteGrp.ProfiniteCompletion.denseRange _).closure_range, Set.image_univ,
    ← Set.range_comp, he] at h
  exact h

section

private theorem toClass_ker :
    (jHat F).toMonoidHom.range = (toClass F).toMonoidHom.ker := by
  refine le_antisymm ?_ ?_
  · rw [jHat_range]
    refine Subgroup.topologicalClosure_minimal _ ?_
      (isClosed_eq (toClass F).continuous continuous_const)
    rintro _ ⟨a, rfl⟩
    have h : QuotientGroup.mk (IdeleGroup.unitEmbedding (𝓞 F) F a) = (1 : CF) :=
      (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    exact MonoidHom.mem_ker.mpr ((toClass_apply F _).trans
      ((congrArg (eta CF) h).trans (map_one (eta CF))))
  -- The quotient by the completed diagonal factors through the completed class group.
  let N := (jHat F).toMonoidHom.range
  have : IsMulCommutative (Hat IF) :=
    inferInstanceAs (IsMulCommutative ↥(reductions IF).range.topologicalClosure)
  have hclosed : IsClosed (N : Set (Hat IF)) := (isCompact_range (jHat F).continuous).isClosed
  let q : Hat IF →ₜ* Hat IF ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  let f := q.toMonoidHom.comp (eta IF)
  have hN : IdeleGroup.principalSubgroup (𝓞 F) F ≤ f.ker := by
    rintro _ ⟨a, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨etaFn (GrpCat.of Fˣ) a, jHat_eta F a⟩
  let b := QuotientGroup.lift _ f hN
  have hb : Continuous b := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (q.continuous.comp (continuous_eta IF))
  let c : CF →ₜ* Hat IF ⧸ N := ⟨b, hb⟩
  let g := lift c
  have hg : (g ∘ toClass F) = q := (denseRange_eta IF).equalizer
    (g.continuous.comp (toClass F).continuous) q.continuous (funext fun x ↦
      (congrArg g (toClass_apply F x)).trans
        ((lift_eta c (QuotientGroup.mk x)).trans (QuotientGroup.lift_mk' _ hN x)))
  intro x hx
  apply (QuotientGroup.eq_one_iff x).mp
  exact (congrFun hg x).symm.trans ((congrArg g (MonoidHom.mem_ker.mp hx)).trans (map_one g))

end

/-- Paper: Complete (IV.1.9.1.4), p. 402. The Artin symbol of the idèle equal to
minus one at the selected real place and one at all other places. -/
@[expose] def realConjugation (w : {w : InfinitePlace F // w.IsReal}) : Gab :=
  artin F (eta IF (IdeleGroup.ofCompletion (𝓞 F) F w.val (-1)))

section

private theorem real_completion_symbol (w : InfinitePlace F) (hw : w.IsReal) :
    ∃ (e : AlgebraicClosure w.Completion ≃+* ℂ)
      (τ : Gal(AlgebraicClosure w.Completion/w.Completion)),
      (∀ x, e (algebraMap w.Completion (AlgebraicClosure w.Completion) x) =
        (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw x : ℂ)) ∧
      (∀ x, e (τ x) = star (e x)) ∧
      QuotientGroup.mk (τ : Field.absoluteGaloisGroup w.Completion) = infiniteArtinAt w (-1) := by
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let r := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  let e := IsAlgClosure.equivOfEquiv (AlgebraicClosure w.Completion) ℂ r
  have he (x : w.Completion) :
      e (algebraMap w.Completion (AlgebraicClosure w.Completion) x) =
        (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw x : ℂ) := by
    rw [show e = _ from rfl, IsAlgClosure.equivOfEquiv_algebraMap,
      InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
    rfl
  let s := (e.trans (starRingAut : ℂ ≃+* ℂ)).trans e.symm
  have hs (x : AlgebraicClosure w.Completion) : e (s x) = star (e x) := e.apply_symm_apply _
  let τ : Gal(AlgebraicClosure w.Completion/w.Completion) :=
    { toRingEquiv := s
      map_smul' := fun c x ↦ by
        have hc : s (algebraMap w.Completion (AlgebraicClosure w.Completion) c) =
            algebraMap w.Completion (AlgebraicClosure w.Completion) c :=
          e.injective (by rw [hs, he]; exact Complex.conj_ofReal _)
        rw [Algebra.smul_def, Algebra.smul_def]
        exact (map_mul s _ _).trans (congrArg (fun y ↦ y * s x) hc) }
  have hτ (x : AlgebraicClosure w.Completion) : e (τ x) = star (e x) :=
    e.apply_symm_apply _
  have hne : (QuotientGroup.mk (τ : Field.absoluteGaloisGroup w.Completion) :
      Field.absoluteGaloisGroupAbelianization w.Completion) ≠ 1 := by
    intro h
    have hτ1 : τ = 1 := eq_one_of_mk_eq_one w h
    apply TauCeti.conjAe_ne_one
    apply AlgEquiv.ext
    intro z
    simpa only [Complex.conjAe_coe, starRingEnd_apply, hτ1, AlgEquiv.one_apply,
      RingEquiv.apply_symm_apply] using (hτ (e.symm z)).symm
  have hloc : infiniteArtinAt w (-1) ≠ 1 := by
    intro h
    have hp := (infiniteArtinAt_eq_one_iff_of_isReal w hw (-1)).mp h
    rw [Units.val_neg, Units.val_one, map_neg, map_one] at hp
    exact (by norm_num : ¬ (0 : ℝ) < -1) hp
  exact ⟨e, τ, he, hτ, eq_of_ne_one_fieldAbsoluteGaloisGroupAbelianization w hne hloc⟩

private theorem gab_ext {x y : Gab}
    (h : ∀ V : OpenNormalSubgroup (TauCeti.AbsoluteGaloisGroup F),
      TauCeti.decompositionRestrict F F (classField F V) x =
        TauCeti.decompositionRestrict F F (classField F V) y) : x = y := by
  let t := (TauCeti.absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr
  apply t.injective
  apply Additive.ofMul.injective
  refine NormalLayer.eq_of_forall_abelianizationRestrict_eq fun V ↦ ?_
  let ι := (classField F V).val
  rw [← fixingOpenNormalSubgroup_classField V]
  apply (MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr).injective
  rw [← decompositionRestrict_ofMul ι, ← decompositionRestrict_ofMul ι]
  exact congrArg Additive.ofMul (h V)

end

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The real Artin symbol is the
class of complex conjugation at that real embedding.
Reference: Milne [Mil], Chapter V, §5, cited on p. 402. Provable from TauCeti. -/
theorem realConjugation_spec (w : {w : InfinitePlace F // w.IsReal}) :
    ∃ (ι : AlgebraicClosure F →+* ℂ) (σ : Gal(AlgebraicClosure F/F)),
      (∀ x : F, ι (algebraMap F (AlgebraicClosure F) x) =
        (InfinitePlace.embedding_of_isReal w.property x : ℂ)) ∧
      (∀ x, ι (σ x) = star (ι x)) ∧
      realConjugation F w = QuotientGroup.mk (σ : Field.absoluteGaloisGroup F) :=
  by
    let K := w.val.Completion
    obtain ⟨e, τ, he, hτ, hloc⟩ := real_completion_symbol F w.val w.property
    let j : AlgebraicClosure F →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
    let : Algebra (AlgebraicClosure F) (AlgebraicClosure K) := j.toRingHom.toAlgebra
    have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure K) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
    let σ : Gal(AlgebraicClosure F/F) := Field.absoluteGaloisGroup.mapOfAlgebra F K τ
    have hσ (x : AlgebraicClosure F) : j (σ x) = τ (j x) :=
      TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes F K τ x
    refine ⟨e.toRingHom.comp j.toRingHom, σ, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
    · show e (j (algebraMap F (AlgebraicClosure F) x)) = _
      rw [j.commutes, IsScalarTower.algebraMap_apply F K (AlgebraicClosure K), he,
        InfinitePlace.Completion.extensionEmbeddingOfIsReal_algebraMap]
    · exact (congrArg e (hσ x)).trans (hτ (j x))
    · let x := IdeleGroup.ofCompletion (𝓞 F) F w.val (-1)
      have hglobal : realConjugation F w = absoluteGlobalArtinMap F (QuotientGroup.mk x) := by
        apply (TauCeti.absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr.injective
        rw [realConjugation, artin_apply, classReciprocity_apply,
          topologicalAbelianizationCongr_absoluteGlobalArtinMap]
      rw [hglobal]
      apply gab_ext F
      intro V
      let L := classField F V
      let ι := (classField F V).val
      let k := (separableClosure F (AlgebraicClosure F)).val.comp ι
      let σL := k.restrictNormalHom σ
      have hσL (a : L) : k (σL a) = σ (k a) := AlgHom.restrictNormalHom_commutes k σ a
      calc
        _ = (globalArtinMap F L ι (.ofMul (QuotientGroup.mk x))).toMul := by
          exact congrArg Additive.toMul (DFunLike.congr_fun
            (decompositionRestrict_comp_absoluteGlobalArtinMap F L ι) (.ofMul (QuotientGroup.mk x)))
        _ = infiniteLocalArtinAt F L w.val (-1) :=
          congrArg Additive.toMul (globalArtinMap_infiniteLocal F L ι w.val (-1))
        _ = Group.Abelianization.of σL :=
          infiniteLocalArtinAt_eq_of_mk_eq_infiniteArtinAt w.val τ hloc (j.comp k) σL
            (fun a ↦ (congrArg j (hσL a)).trans (hσ (k a)))
        _ = _ := (TauCeti.decompositionRestrict_mk k σ σL hσL).symm

/-- Paper: Complete (IV.1.9.1.4), p. 402. Subgroup generated by the real
complex conjugations in the topological abelianization. -/
@[expose] def realSubgroup : Subgroup Gab :=
  Subgroup.closure (Set.range (realConjugation F))

/-- Paper: Complete Theorem IV.1.9.1.1, p. 402. The image of the entire sign
factor is precisely the subgroup generated by the real conjugations. -/
theorem realSubgroup_eq :
    realSubgroup F =
      ((artin F).comp ((signSplit F).symm.toContinuousMonoidHom.comp
        (ContinuousMonoidHom.inr (Hat Ifin) Signs))).toMonoidHom.range := by
  classical
  let f := (artin F).comp ((signSplit F).symm.toContinuousMonoidHom.comp
    (ContinuousMonoidHom.inr (Hat Ifin) Signs))
  have hf (w : {w : InfinitePlace F // w.IsReal}) :
      f (Pi.mulSingle w (-1)) = realConjugation F w := by
    let x := IdeleGroup.ofCompletion (𝓞 F) F w.val (-1)
    obtain ⟨hfin, hsign⟩ := signSplit_apply F x
    have h : signSplit F (eta IF x) = (1, Pi.mulSingle w (-1)) := by
      refine Prod.ext ?_ (funext fun v ↦ ?_)
      · simpa only [x, IdeleGroup.toFiniteIdele_ofCompletion, map_one] using hfin
      · have hv := hsign v
        by_cases h : v = w
        · subst v
          have hc : w.val.ideleInfiniteCoord x = -1 :=
            InfinitePlace.ideleInfiniteCoord_ofCompletion_self w.val (-1)
          have hv' : x.val.1 w.val = -1 :=
            (InfinitePlace.coe_ideleInfiniteCoord w.val x).symm.trans (congrArg Units.val hc)
          rw [hv', map_neg, map_one] at hv
          have hm : (Pi.mulSingle w (-1) : Signs) w = -1 := Pi.mulSingle_eq_same w (-1)
          exact ((Int.units_eq_one_or _).resolve_left
            (fun h1 ↦ (by norm_num : ¬ (0 : ℝ) < -1) (hv.mp h1))).trans hm.symm
        · have hc : v.val.ideleInfiniteCoord x = 1 :=
            InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne v.val
              (fun h' ↦ h (Subtype.ext h')) (-1)
          have hv' : x.val.1 v.val = 1 :=
            (InfinitePlace.coe_ideleInfiniteCoord v.val x).symm.trans (congrArg Units.val hc)
          rw [hv', map_one] at hv
          have hm : (Pi.mulSingle w (-1) : Signs) v = 1 := Pi.mulSingle_eq_of_ne h (-1)
          exact (hv.mpr zero_lt_one).trans hm.symm
    exact congrArg (artin F) ((signSplit F).symm_apply_eq.mpr h.symm)
  refine le_antisymm ?_ ?_
  · rw [realSubgroup, Subgroup.closure_le]
    rintro _ ⟨w, rfl⟩
    exact ⟨_, hf w⟩
  · rintro _ ⟨s, rfl⟩
    have hs : (∏ w, Pi.mulSingle w (s w)) = s := Finset.univ_prod_mulSingle s
    rw [← hs, map_prod]
    refine Subgroup.prod_mem _ fun w _ ↦ ?_
    rcases Int.units_eq_one_or (s w) with h | h
    · rw [h, Pi.mulSingle_one, map_one]
      exact Subgroup.one_mem _
    · have hm : f.toMonoidHom (Pi.mulSingle w (-1)) = realConjugation F w := hf w
      rw [h, hm]
      exact Subgroup.subset_closure ⟨w, rfl⟩

/-- Paper: Complete (IV.1.9.1.4), p. 402. Reciprocity without signs, with
target the quotient by the subgroup generated by real complex conjugations. -/
def finiteArtin : Hat Ifin →ₜ* Gab ⧸ realSubgroup F :=
  let q : Gab →ₜ* Gab ⧸ realSubgroup F :=
    ⟨QuotientGroup.mk' (realSubgroup F), QuotientGroup.continuous_mk⟩
  q.comp ((artin F).comp ((signSplit F).symm.toContinuousMonoidHom.comp
    (ContinuousMonoidHom.inl (Hat Ifin) Signs)))

/-- Paper: Complete (IV.1.9.1.4), p. 402. The two exact sequences commute
under projection away from the signs and quotient by the real conjugations. -/
theorem finiteArtin_apply (x : Hat IF) :
    finiteArtin F (signSplit F x).1 = QuotientGroup.mk (artin F x) := by
  let z := signSplit F x
  let p := (artin F).comp (signSplit F).symm.toContinuousMonoidHom
  let q := QuotientGroup.mk' (realSubgroup F)
  have hq : q (p (1, z.2)) = 1 := (QuotientGroup.eq_one_iff _).mpr (by
    rw [realSubgroup_eq]
    exact ⟨z.2, rfl⟩)
  have hz : (z.1, 1) * (1, z.2) = z := Prod.ext (mul_one _) (one_mul _)
  calc
    finiteArtin F (signSplit F x).1 = q (p (z.1, 1)) := rfl
    _ = q (p ((z.1, 1) * (1, z.2))) := by rw [map_mul, map_mul, hq, mul_one]
    _ = q (p z) := congrArg (q ∘ p) hz
    _ = QuotientGroup.mk (artin F x) :=
      congrArg (q ∘ artin F) ((signSplit F).symm_apply_apply x)

section

local notation "JF" => (FractionalIdeal (𝓞 F)⁰ F)ˣ
local notation "PF" => MonoidHom.range (toPrincipalIdeal (𝓞 F) F)
local notation "Phat" => completion (GrpCat.of ↥PF)
local notation "Jhat" => completion (GrpCat.of JF)

private theorem jFiniteHat_injective : Function.Injective (jFiniteHat F) := by
  let u := Units.map (RingHom.toMonoidHom (algebraMap (𝓞 F) F))
  let i := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv (𝓞 F)ˣ Dhat).symm
    ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Fˣ)).hom.comp u)
  let p := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv Fˣ Phat).symm
    ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of ↥PF)).hom.comp
      (toPrincipalIdeal (𝓞 F) F).rangeRestrict)
  let k := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv ↥PF Jhat).symm
    ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of JF)).hom.comp (PF).subtype)
  let l : Uf →ₜ* Hat Ifin :=
    ⟨(eta Ifin).comp (Uf).subtype, (continuous_eta Ifin).comp continuous_subtypeVal⟩
  have hi : i.toMonoidHom.range = p.toMonoidHom.ker := (principal_valuation_completed F).2.1
  obtain ⟨q, hq, hl, _, _⟩ := finite_valuation_completed F
  obtain ⟨v, hv, hv_inj⟩ := unitHat_injective F
  have hj (a : Fˣ) :
      jFiniteHat F (etaFn (GrpCat.of Fˣ) a) =
        eta Ifin (FiniteAdeleRing.unitEmbedding (𝓞 F) F a) := by
    rw [jFiniteHat_apply, jHat_apply]
    rfl
  have hright : (q ∘ jFiniteHat F) = k ∘ p := by
    refine (ProfiniteGrp.ProfiniteCompletion.denseRange _).equalizer
      (q.continuous.comp (jFiniteHat F).continuous) (k.continuous.comp p.continuous)
      (funext fun a ↦ ?_)
    simp only [Function.comp_apply, hj, hq, (valuation_diagram F 1 a).2, p, k,
      TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn,
      MonoidHom.comp_apply]
    exact (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn ↥PF Jhat
      ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of JF)).hom.comp (PF).subtype)
      ((toPrincipalIdeal (𝓞 F) F).rangeRestrict a)).symm
  have hleft : (jFiniteHat F ∘ i) = l ∘ v := by
    refine (ProfiniteGrp.ProfiniteCompletion.denseRange _).equalizer
      ((jFiniteHat F).continuous.comp i.continuous) (l.continuous.comp v.continuous)
      (funext fun a ↦ ?_)
    simp only [Function.comp_apply, i,
      TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn,
      MonoidHom.comp_apply, hv, l, ContinuousMonoidHom.coe_mk, Subgroup.coe_subtype,
      (valuation_diagram F a 1).1]
    exact hj (u a)
  refine (injective_iff_map_eq_one (jFiniteHat F)).mpr fun d hd ↦ ?_
  have hp : p d = 1 := principalHat_injective F (show k (p d) = k 1 from
    (congrFun hright d).symm.trans (by simp only [Function.comp_apply, hd, map_one]))
  have hd' : d ∈ i.toMonoidHom.range := hi.symm ▸ (MonoidHom.mem_ker.mpr hp)
  obtain ⟨a, ha⟩ := hd'
  have hl' : Function.Injective l := hl
  have hla : l (v a) = l (v 1) := by
    rw [map_one, map_one]
    exact (congrFun hleft a).symm.trans ((congrArg (jFiniteHat F) ha).trans hd)
  exact ha.symm.trans (by rw [hv_inj (hl' hla), map_one])

end

/-- Paper: Complete Theorem IV.1.9.1.1, (IV.1.9.1.3), p. 402. The completed
diagonal is injective, with image the kernel of the surjective Artin map.
Here the middle group is displayed in finite and real-sign coordinates. -/
theorem signed_artin_exact :
    let i := (signSplit F).toContinuousMonoidHom.comp (jHat F)
    let p := (artin F).comp (signSplit F).symm.toContinuousMonoidHom
    Function.Injective i ∧ i.toMonoidHom.range = p.toMonoidHom.ker ∧ Function.Surjective p := by
  have ht : Function.Surjective (toClass F) := by
    have he : (toClass F ∘ eta IF) = eta CF ∘ QuotientGroup.mk := funext (toClass_apply F)
    have hd : DenseRange (toClass F) := by
      refine DenseRange.of_comp (g := eta IF) ?_
      rw [he]
      exact (denseRange_eta CF).comp QuotientGroup.mk_surjective.denseRange (continuous_eta CF)
    exact Set.range_eq_univ.mp
      ((isCompact_range (toClass F).continuous).isClosed.closure_eq.symm.trans hd.closure_range)
  have hmem (x : Hat IF) : artin F x = 1 ↔ x ∈ (jHat F).toMonoidHom.range := by
    rw [toClass_ker]
    exact map_eq_one_iff (classReciprocity F) (classReciprocity F).injective
  refine ⟨fun a b h ↦ jFiniteHat_injective F ?_, Subgroup.ext fun z ↦ ?_,
    ((classReciprocity F).surjective.comp ht).comp (signSplit F).symm.surjective⟩
  · exact (jFiniteHat_apply F a).trans
      ((congrArg Prod.fst h).trans (jFiniteHat_apply F b).symm)
  · constructor
    · rintro ⟨d, rfl⟩
      exact MonoidHom.mem_ker.mpr
        ((congrArg (artin F) ((signSplit F).symm_apply_apply (jHat F d))).trans
          ((hmem (jHat F d)).mpr ⟨d, rfl⟩))
    · intro hz
      obtain ⟨d, hd⟩ := (hmem ((signSplit F).symm z)).mp (MonoidHom.mem_ker.mp hz)
      exact ⟨d, (congrArg (signSplit F) hd).trans ((signSplit F).apply_symm_apply z)⟩

/-- Paper: Complete Theorem IV.1.9.1.1, (IV.1.9.1.4), p. 402. Even with the
signs omitted, the completed principal map is injective. Its image is the
kernel of the surjective finite Artin map modulo the real conjugations. -/
theorem finite_artin_exact :
    Function.Injective (jFiniteHat F) ∧
    (jFiniteHat F).toMonoidHom.range = (finiteArtin F).toMonoidHom.ker ∧
    Function.Surjective (finiteArtin F) := by
  let e := signSplit F
  let i := e.toContinuousMonoidHom.comp (jHat F)
  let p := (artin F).comp e.symm.toContinuousMonoidHom
  let q := QuotientGroup.mk' (realSubgroup F)
  obtain ⟨_, hker, hsurj⟩ := signed_artin_exact F
  have hrel (z : Hat Ifin × Signs) : finiteArtin F z.1 = q (p z) :=
    (congrArg (fun y : Hat Ifin × Signs ↦ finiteArtin F y.1) (e.apply_symm_apply z)).symm.trans
      (finiteArtin_apply F (e.symm z))
  have hi (d : Dhat) : jFiniteHat F d = (i d).1 := jFiniteHat_apply F d
  refine ⟨jFiniteHat_injective F, Subgroup.ext fun a ↦ ?_, fun y ↦ ?_⟩
  · constructor
    · rintro ⟨d, rfl⟩
      have hd : i d ∈ p.toMonoidHom.ker := hker ▸ (show i d ∈ i.toMonoidHom.range from ⟨d, rfl⟩)
      exact MonoidHom.mem_ker.mpr ((congrArg (finiteArtin F) (hi d)).trans
        ((hrel (i d)).trans ((congrArg q (MonoidHom.mem_ker.mp hd)).trans (map_one q))))
    · intro ha
      have ha' : p (a, 1) ∈ realSubgroup F :=
        (QuotientGroup.eq_one_iff _).mp ((hrel (a, 1)).symm.trans (MonoidHom.mem_ker.mp ha))
      rw [realSubgroup_eq] at ha'
      obtain ⟨s, hs⟩ := ha'
      have hs' : p (1, s) = p (a, 1) := hs
      have he : (a, 1) * (1, s)⁻¹ = (a, s⁻¹) := by
        rw [Prod.inv_mk, Prod.mk_mul_mk, inv_one, mul_one, one_mul]
      have hp : p (a, s⁻¹) = 1 := by rw [← he, map_mul, map_inv, hs', mul_inv_cancel]
      have hm : (a, s⁻¹) ∈ i.toMonoidHom.range := hker.symm ▸ (MonoidHom.mem_ker.mpr hp)
      obtain ⟨d, hd⟩ := hm
      exact ⟨d, (hi d).trans (congrArg Prod.fst hd)⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z, hz⟩ := hsurj g
    exact ⟨z.1, (hrel z).trans (congrArg q hz)⟩

/-- Joint test of the class map, global reciprocity, real conjugation and the
signless quotient. Over the rationals the real symbol is nontrivial and there
are also finite idèles with symbol outside the real subgroup. -/
theorem artin_nonvacuous :
    ∃ (w : {w : InfinitePlace ℚ // w.IsReal})
      (x : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ),
      realConjugation ℚ w ≠ 1 ∧ realConjugation ℚ w ∈ realSubgroup ℚ ∧
      finiteArtin ℚ (eta _ x) ≠ 1 ∧
      let y := eta _ (IdeleGroup.ofFiniteIdele (𝓞 ℚ) ℚ x)
      toClass ℚ y ≠ 1 ∧ classReciprocity ℚ (toClass ℚ y) = artin ℚ y := by
  let c : Field.absoluteGaloisGroup ℚ →ₜ* (ZMod 5)ˣ :=
    ⟨TauCeti.localModularCyclotomicCharacter ℚ 5,
      TauCeti.continuous_localModularCyclotomicCharacter ℚ 5⟩
  let χ := TopologicalAbelianization.lift c
  have hχ (w : {w : InfinitePlace ℚ // w.IsReal}) : χ (realConjugation ℚ w) = -1 := by
    obtain ⟨ι, σ, _, hσ, hreal⟩ := realConjugation_spec ℚ w
    have hc : ComplexEmbedding.IsConj ι σ := by
      rw [ComplexEmbedding.IsConj]
      exact RingHom.ext fun x ↦ (hσ x).symm
    exact (congrArg χ hreal).trans ((TopologicalAbelianization.lift_mk c σ).trans
      (TauCeti.localModularCyclotomicCharacter_eq_neg_one_of_isConj 5 hc))
  let θ := (powMonoidHom 2).comp χ.toMonoidHom
  have hθ : realSubgroup ℚ ≤ θ.ker := by
    rw [realSubgroup, Subgroup.closure_le]
    rintro _ ⟨w, rfl⟩
    apply MonoidHom.mem_ker.mpr
    exact (congrArg (fun z : (ZMod 5)ˣ ↦ z ^ 2) (hχ w)).trans
      (show (-1 : (ZMod 5)ˣ) ^ 2 = 1 by decide)
  let d := QuotientGroup.lift (realSubgroup ℚ) θ hθ
  have hd : Continuous d := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (χ.continuous.pow 2)
  have hsurj : Function.Surjective c :=
    TauCeti.surjective_localModularCyclotomicCharacter_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5))
  let u : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  obtain ⟨σ, hσ⟩ := hsurj u
  let g : Field.absoluteGaloisGroupAbelianization ℚ := QuotientGroup.mk σ
  have hg : d (QuotientGroup.mk g) ≠ 1 := by
    have h : χ g = u := (TopologicalAbelianization.lift_mk c σ).trans hσ
    have hv : d (QuotientGroup.mk g) = u ^ 2 :=
      (QuotientGroup.lift_mk' _ hθ g).trans (congrArg (fun z : (ZMod 5)ˣ ↦ z ^ 2) h)
    rw [hv]
    decide
  obtain ⟨a, ha⟩ := (finite_artin_exact ℚ).2.2 (QuotientGroup.mk g)
  obtain ⟨x, hx⟩ : ∃ x : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, d (finiteArtin ℚ (eta _ x)) ≠ 1 := by
    by_contra! h
    have he := (denseRange_eta ((FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)).equalizer
      (hd.comp (finiteArtin ℚ).continuous) (continuous_const (y := (1 : (ZMod 5)ˣ))) (funext h)
    exact hg ((congrArg d ha).symm.trans (congrFun he a))
  let w : {w : InfinitePlace ℚ // w.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  have hw : realConjugation ℚ w ≠ 1 := fun h ↦
    (by decide : (-1 : (ZMod 5)ˣ) ≠ 1)
      ((hχ w).symm.trans ((congrArg χ h).trans (map_one χ)))
  have hx' : finiteArtin ℚ (eta _ x) ≠ 1 := fun h ↦
    hx ((congrArg d h).trans (map_one d))
  refine ⟨w, x, hw, Subgroup.subset_closure ⟨w, rfl⟩, hx', ?_, rfl⟩
  let y := eta _ (IdeleGroup.ofFiniteIdele (𝓞 ℚ) ℚ x)
  have hy : (signSplit ℚ y).1 = eta _ x := by
    simpa only [IdeleGroup.toFiniteIdele_ofFiniteIdele] using
      (signSplit_apply ℚ (IdeleGroup.ofFiniteIdele (𝓞 ℚ) ℚ x)).1
  intro h
  apply hx'
  rw [← hy, finiteArtin_apply]
  have hart : artin ℚ y = 1 := (congrArg (classReciprocity ℚ) h).trans (map_one _)
  rw [hart, QuotientGroup.mk_one]

end Masullo.PartIV.Chapter1.ScalarGlobalCFT
