module

public import Masullo.PartIV.Chapter1.ScalarGlobalCFTArtin
public import Masullo.PartIV.Chapter1.GeometricGenericFibre
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import Masullo.PartIV.Chapter1.ScalarGlobalCFTGeometry_Imports

/-! The three scalar kernels and the coefficient and scalar factors in Complete
§§IV.1.9.1–IV.1.9.2. All abelianizations divide by the closed commutator subgroup. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.ScalarGlobalCFT

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

section Coefficients

variable (H : Type) [Field H] [NumberField H]

local notation "CH" => IdeleClassGroup (𝓞 H) H
local notation "Ih" => (FiniteAdeleRing (𝓞 H) H)ˣ
local notation "Uh" => FiniteAdeleRing.integralUnits (𝓞 H) H

/-- Paper: Complete Proposition IV.1.9.2.1, p. 403. The finite narrow class group
has the discrete topology. -/
scoped instance instNarrowClassTopology : TopologicalSpace (NarrowClassGroup H) := ⊥
scoped instance instNarrowClassDiscrete : DiscreteTopology (NarrowClassGroup H) := ⟨rfl⟩

/-- Paper: Complete Proposition IV.1.9.2.1, p. 403. The image in the completed
class group of a finite idèle extended by one at all infinite places. -/
def finiteClass : Ih →ₜ* Hat CH :=
  (toClass H).comp
    ⟨(eta _).comp (IdeleGroup.ofFiniteIdele (𝓞 H) H),
      (continuous_eta _).comp (IdeleGroup.continuous_ofFiniteIdele (𝓞 H) H)⟩

/-- Paper: Complete Proposition IV.1.9.2.1, p. 403. The map used on
local units takes the class of the idèle with trivial infinite part. -/
theorem finiteClass_apply (x : Ih) :
    finiteClass H x = eta CH (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 H) H x)) :=
  toClass_apply H (IdeleGroup.ofFiniteIdele (𝓞 H) H x)

section NarrowProjectionConstruction

open TauCeti.GlobalNumberFields

private theorem mem_narrowCongrOne_iff (x : IdeleGroup (𝓞 H) H) :
    x ∈ ideleCongrOneSubgroup (narrowModulus H) ↔
      ∀ w : {w : InfinitePlace H // w.IsReal},
        0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.property (x.val.1 w.val) := by
  rw [mem_ideleCongrOneSubgroup_iff]
  have hfinite (v : HeightOneSpectrum (𝓞 H)) : ¬ v.asIdeal ∣ (narrowModulus H).finitePart := by
    rw [← Modulus.mem_support_iff, narrowModulus_support]
    exact Finset.notMem_empty v
  simp only [hfinite, false_implies, implies_true, InfinitePlace.coe_ideleInfiniteCoord,
    mem_narrowModulus_infinitePart, true_implies, true_and]

private theorem ofFiniteIdele_mem_narrowCongrOne (x : Ih) :
    IdeleGroup.ofFiniteIdele (𝓞 H) H x ∈ ideleCongrOneSubgroup (narrowModulus H) := by
  rw [mem_narrowCongrOne_iff H]
  intro v
  rw [← InfinitePlace.coe_ideleInfiniteCoord, InfinitePlace.ideleInfiniteCoord_ofFiniteIdele,
    Units.val_one, map_one]
  exact zero_lt_one

private theorem finiteClass_toFiniteIdele (z : IdeleGroup (𝓞 H) H)
    (hz : z ∈ ideleCongrOneSubgroup (narrowModulus H)) :
    finiteClass H (IdeleGroup.toFiniteIdele (𝓞 H) H z) = eta CH (QuotientGroup.mk z) := by
  let f := IdeleGroup.toFiniteIdele (𝓞 H) H z
  let w := IdeleGroup.ofFiniteIdele (𝓞 H) H f
  have hw := ofFiniteIdele_mem_narrowCongrOne H f
  have hη : eta (IdeleGroup (𝓞 H) H) w = eta (IdeleGroup (𝓞 H) H) z := by
    apply (signSplit H).injective
    apply Prod.ext
    · rw [(signSplit_apply H w).1, (signSplit_apply H z).1,
        IdeleGroup.toFiniteIdele_ofFiniteIdele]
    · funext v
      exact ((signSplit_apply H w).2 v |>.mpr ((mem_narrowCongrOne_iff H w).mp hw v)).trans
        (((signSplit_apply H z).2 v).mpr ((mem_narrowCongrOne_iff H z).mp hz v)).symm
  rw [finiteClass_apply, ← toClass_apply H w, hη, toClass_apply]

private theorem denseRange_finiteClass : DenseRange (finiteClass H) := by
  refine (denseRange_eta CH).mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, ha⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup (narrowModulus H) y
  let z := IdeleGroup.unitEmbedding (𝓞 H) H a * y
  have hzy : (QuotientGroup.mk z : CH) = QuotientGroup.mk y := by
    let mk := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 H) H)
    have ha' : mk (IdeleGroup.unitEmbedding (𝓞 H) H a) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    show mk (IdeleGroup.unitEmbedding (𝓞 H) H a * y) = mk y
    rw [map_mul, ha', one_mul]
  exact ⟨_, (finiteClass_toFiniteIdele H z ha).trans (congrArg (eta CH) hzy)⟩

private def narrowClassOfIdeleClass : CH →ₜ* NarrowClassGroup H :=
  let p := narrowEquivNarrowClassGroup (K := H)
  let q := rayClassQuotient (narrowModulus H)
  ⟨p.toMonoidHom.comp q, (p.toMonoidHom.comp q).continuous_of_isOpen_ker <| by
    have hker := MonoidHom.ker_comp_of_injective q p.toMonoidHom p.injective
    exact hker.symm ▸ (ker_rayClassQuotient (narrowModulus H)).symm ▸ isOpen_raySubgroup _⟩

private theorem narrowClassOfIdeleClass_ofFiniteIdele (x : Ih) :
    narrowClassOfIdeleClass H (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 H) H x)) =
      NarrowClassGroup.mk (FiniteAdeleRing.toFractionalIdeal x) := by
  have hx := ofFiniteIdele_mem_narrowCongrOne H x
  change narrowEquivNarrowClassGroup
    (rayClassQuotient _ (QuotientGroup.mk _)) = _
  rw [rayClassQuotient_mk_of_mem hx, narrowEquivNarrowClassGroup_rayClassMk]
  exact congrArg (NarrowClassGroup.mk ∘ FiniteAdeleRing.toFractionalIdeal)
    (IdeleGroup.toFiniteIdele_ofFiniteIdele _ _ x)

end NarrowProjectionConstruction

/-- Paper: Complete Proposition IV.1.9.2.1, p. 403. With infinite components
positive, pass to the narrow class of the fractional ideal of finite valuations.
This determines the projection on the completed class group by weak approximation. -/
theorem existsUnique_narrowProjection :
    ∃! p : Hat CH →ₜ* NarrowClassGroup H, ∀ x : Ih,
      p (finiteClass H x) = NarrowClassGroup.mk (FiniteAdeleRing.toFractionalIdeal x) :=
  by
    refine ⟨lift (narrowClassOfIdeleClass H), ?_, ?_⟩
    · intro x
      rw [finiteClass_apply, lift_eta, narrowClassOfIdeleClass_ofFiniteIdele]
    · intro q hq
      apply DFunLike.ext'
      apply (denseRange_finiteClass H).equalizer q.continuous
        (lift (narrowClassOfIdeleClass H)).continuous
      funext x
      show q (finiteClass H x) = lift (narrowClassOfIdeleClass H) (finiteClass H x)
      rw [hq, finiteClass_apply, lift_eta, narrowClassOfIdeleClass_ofFiniteIdele]

/-- Paper: Complete Proposition IV.1.9.2.1, p. 403. Projection to fractional ideals
modulo the ideals generated by totally positive elements. -/
def narrowProjection : Hat CH →ₜ* NarrowClassGroup H :=
  (existsUnique_narrowProjection H).exists.choose

/-- Paper: Complete Proposition IV.1.9.2.1, p. 403. Its value on finite idèles. -/
theorem narrowProjection_apply (x : Ih) :
    narrowProjection H (finiteClass H x) =
      NarrowClassGroup.mk (FiniteAdeleRing.toFractionalIdeal x) :=
  (existsUnique_narrowProjection H).exists.choose_spec x

section NarrowProjectionKernel

open TauCeti.GlobalNumberFields

private theorem finiteClass_principal_of_totallyPositive (a : Hˣ)
    (ha : IsTotallyPositive (a : H)) :
    finiteClass H (FiniteAdeleRing.unitEmbedding (𝓞 H) H a) = 1 := by
  let z := IdeleGroup.unitEmbedding (𝓞 H) H a
  have hz : z ∈ ideleCongrOneSubgroup (narrowModulus H) :=
    unitEmbedding_mem_ideleCongrOneSubgroup_iff.mpr (isCongrOne_narrowModulus_iff.mpr ha)
  have hz' : (QuotientGroup.mk z : CH) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  rw [← IdeleGroup.toFiniteIdele_unitEmbedding, finiteClass_toFiniteIdele H z hz, hz', map_one]

private theorem finiteClass_mem_unitsImage_of_narrowProjection_eq_one (x : Ih)
    (hx : narrowProjection H (finiteClass H x) = 1) :
    finiteClass H x ∈ (Uh).map (finiteClass H).toMonoidHom := by
  rw [narrowProjection_apply, NarrowClassGroup.mk_eq_one_iff, mem_narrowPrincipalSubgroup] at hx
  obtain ⟨a, ha, hax⟩ := hx
  let y := FiniteAdeleRing.unitEmbedding (𝓞 H) H a
  have hy : finiteClass H y = 1 := finiteClass_principal_of_totallyPositive H a ha
  refine Subgroup.mem_map.mpr ⟨y⁻¹ * x, ?_, ?_⟩
  · rw [← FiniteAdeleRing.ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv,
      FiniteAdeleRing.toFractionalIdeal_unitEmbedding, hax, inv_mul_cancel]
  · show finiteClass H (y⁻¹ * x) = finiteClass H x
    rw [map_mul, map_inv, hy, inv_one, one_mul]

end NarrowProjectionKernel

/-- Paper: Complete Proposition IV.1.9.2.1, p. 403. For the coefficient factor
the quotient is by precisely the image of the product of finite local units.
Reference: Milne [Mil], Chapter V, Example 1.8(b) and §5, cited on p. 403.
Provable from TauCeti. -/
theorem narrowProjection_exact :
    (narrowProjection H).toMonoidHom.ker =
      (Uh).map (finiteClass H).toMonoidHom ∧ Function.Surjective (narrowProjection H) :=
  by
    let p := narrowProjection H
    let S := (Uh).map (finiteClass H).toMonoidHom
    have hS : IsClosed (S : Set (Hat CH)) :=
      ((TauCeti.isCompact_integralUnits (𝓞 H) H).image (finiteClass H).continuous).isClosed
    have hp : IsOpen (p ⁻¹' {1}) :=
      (isOpen_discrete ({1} : Set (NarrowClassGroup H))).preimage p.continuous
    constructor
    · apply le_antisymm
      · intro z hz
        by_contra hzS
        obtain ⟨x, hx⟩ := (denseRange_finiteClass H).exists_mem_open
          (hp.inter hS.isOpen_compl) ⟨z, hz, hzS⟩
        exact hx.2 (finiteClass_mem_unitsImage_of_narrowProjection_eq_one H x hx.1)
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hz
        have hx' : x ∈ (FiniteAdeleRing.toFractionalIdeal (R := 𝓞 H) (K := H)).ker := by
          rw [FiniteAdeleRing.ker_toFractionalIdeal]
          exact hx
        show p (finiteClass H x) = 1
        rw [narrowProjection_apply, MonoidHom.mem_ker.mp hx', map_one]
    · intro c
      obtain ⟨I, rfl⟩ := NarrowClassGroup.mk_surjective c
      obtain ⟨x, rfl⟩ := FiniteAdeleRing.toFractionalIdeal_surjective I
      exact ⟨finiteClass H x, narrowProjection_apply H x⟩

/-- A test that distinguishes the narrow class group from the ordinary one.
In ℚ(√3) the ideal (√3) has no totally positive generator, since a unit of
norm minus one would solve x² − 3y² = −1, impossible modulo three. -/
theorem narrowProjection_nontrivial :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (a : Kˣ),
      Module.finrank ℚ K = 2 ∧ a.val ^ 2 = 3 ∧
      let x := FiniteAdeleRing.unitEmbedding (𝓞 K) K a
      let c := narrowProjection K (finiteClass K x)
      c ≠ 1 ∧ NarrowClassGroup.toClassGroup c = 1 := by
  let : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ))) := ⟨by
    apply (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr
    intro q hq
    apply Int.prime_three.not_isSquare
    apply Rat.isSquare_intCast_iff.mp
    exact ⟨q, by simpa only [Int.cast_ofNat, pow_two] using hq.symm⟩⟩
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ))
  obtain ⟨θ, hmin, hgen⟩ :=
    TauCeti.NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_adjoinRoot
      (3 : ℤ) (3 : ℚ) (by norm_num)
  let a : Kˣ := Units.mk0 (θ : K) (coe_gen_ne_zero hmin)
  refine ⟨K, inferInstance, inferInstance, a, finrank_rat_eq_two hmin hgen, ?_, ?_⟩
  · simpa only [a, Units.val_mk0, map_ofNat] using coe_gen_sq hmin
  · dsimp only
    rw [narrowProjection_apply, FiniteAdeleRing.toFractionalIdeal_unitEmbedding,
      ← NarrowClassGroup.mkPrincipal_apply]
    refine ⟨?_, NarrowClassGroup.toClassGroup_mkPrincipal a⟩
    intro ha
    have ha' := (NarrowClassGroup.mk_eq_one_iff (K := K)).mp
      ((NarrowClassGroup.mkPrincipal_apply a).symm.trans ha)
    obtain ⟨b, hb, hba⟩ := mem_narrowPrincipalSubgroup.mp ha'
    have hrel : toPrincipalIdeal (𝓞 K) K (a * b⁻¹) = 1 := by
      rw [map_mul, map_inv, hba, mul_inv_cancel]
    obtain ⟨u, hu⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp hrel
    have hab : algebraMap (𝓞 K) K (u : 𝓞 K) * (b : K) = (a : K) := by
      have h := congrArg Units.val (congrArg (· * b) hu)
      rwa [inv_mul_cancel_right, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass] at h
    have hunit := (Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)))
    have hnu : Algebra.norm ℚ ((u : 𝓞 K) : K) = 1 := by
      rcases hunit with h | h
      · rw [← Algebra.coe_norm_int, h, Int.cast_one]
      · exact False.elim (TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd
          (p := 3) hmin hgen Int.prime_three.squarefree (by decide) (by decide) (u : 𝓞 K)
          (by rw [← Algebra.coe_norm_int, h, Int.cast_neg, Int.cast_one]))
    have hint : IsIntegral ℚ (θ : K) := θ.isIntegral_coe.tower_top
    let pb := PowerBasis.ofAdjoinEqTop' hint hgen
    have hgen' : pb.gen = (θ : K) := PowerBasis.ofAdjoinEqTop'_gen hint hgen
    have hdim : pb.dim = 2 := by
      rw [← pb.natDegree_minpoly, hgen', minpoly_rat_quadratic hmin, Polynomial.natDegree_X_pow_sub_C]
    have hna : Algebra.norm ℚ (a : K) = -3 := by
      show Algebra.norm ℚ (θ : K) = _
      rw [← hgen', Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hdim, hgen',
        minpoly_rat_quadratic hmin]
      norm_num [Polynomial.coeff_X_pow]
    have hpos := norm_pos_of_isTotallyPositive b.ne_zero hb
    have h := congrArg (Algebra.norm ℚ) hab
    rw [map_mul, hnu, one_mul, hna] at h
    rw [h] at hpos
    exact (by decide : ¬ (0 : ℚ) < -3) hpos

end Coefficients

section IntegralCoefficients

open IntermediateField TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K]

local notation "k" => AlgebraicClosure K
local notation "U" => maximalUnramifiedExtension K

private theorem finiteUnramified_iff (L : IntermediateField K k) :
    IsFiniteUnramifiedSubextension K L ↔ FiniteDimensional K L ∧
      ∀ v : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  constructor
  · rintro ⟨hfin, h⟩
    have : FiniteDimensional K L := hfin
    have : NumberField L := NumberField.of_module_finite K L
    refine ⟨hfin, fun v ↦ (Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain' v.ne_bot).mpr ?_⟩
    intro P hP hPover
    exact h ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  · rintro ⟨hfin, h⟩
    have : FiniteDimensional K L := hfin
    have : NumberField L := NumberField.of_module_finite K L
    refine ⟨hfin, fun w ↦ ?_⟩
    let P := w.asIdeal
    have hP : P.IsPrime := w.isPrime
    let v : HeightOneSpectrum (𝓞 K) :=
      ⟨P.under (𝓞 K), Ideal.IsPrime.under (𝓞 K) P, Ideal.under_ne_bot _ w.ne_bot⟩
    exact h v P hP ⟨rfl⟩

-- Pass to a finite normal closure so both fields can be tested against the same inertia groups.
private theorem unramifiedIn_sup_iff (L M : IntermediateField K k)
    [FiniteDimensional K L] [FiniteDimensional K M] (v : HeightOneSpectrum (𝓞 K)) :
    Algebra.IsUnramifiedIn (𝓞 ↥(L ⊔ M)) v.asIdeal ↔
      Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal := by
  let T := normalClosure K ↥(L ⊔ M) k
  have : NumberField T := NumberField.of_module_finite K T
  have hT : L ⊔ M ≤ T := le_normalClosure _
  have hl : L ≤ T := le_sup_left.trans hT
  have hm : M ≤ T := le_sup_right.trans hT
  have hres {X : IntermediateField K k} (h : X ≤ T) :
      Algebra.IsUnramifiedIn (𝓞 (IntermediateField.restrict h)) v.asIdeal ↔
        Algebra.IsUnramifiedIn (𝓞 X) v.asIdeal :=
    ((RingOfIntegers.mapAlgEquiv (restrictAlgEquiv h)).isUnramifiedIn_iff _).symm
  rw [← hres hT, restrict_sup hl hm, Ideal.isUnramifiedIn_sup_iff, hres hl, hres hm]

private theorem finiteUnramified_sup (L M : IntermediateField K k)
    (hL : IsFiniteUnramifiedSubextension K L) (hM : IsFiniteUnramifiedSubextension K M) :
    IsFiniteUnramifiedSubextension K (L ⊔ M) := by
  obtain ⟨hLf, hLu⟩ := (finiteUnramified_iff L).mp hL
  obtain ⟨hMf, hMu⟩ := (finiteUnramified_iff M).mp hM
  have : FiniteDimensional K L := hLf
  have : FiniteDimensional K M := hMf
  exact (finiteUnramified_iff _).mpr ⟨inferInstance, fun v ↦
    (unramifiedIn_sup_iff L M v).mpr ⟨hLu v, hMu v⟩⟩

private theorem finiteUnramified_of_le {L M : IntermediateField K k}
    (hle : L ≤ M) (hM : IsFiniteUnramifiedSubextension K M) :
    IsFiniteUnramifiedSubextension K L := by
  obtain ⟨hfin, hunr⟩ := (finiteUnramified_iff M).mp hM
  have : FiniteDimensional K M := hfin
  have : FiniteDimensional K L :=
    .of_injective (inclusion hle).toLinearMap (inclusion hle).injective
  refine (finiteUnramified_iff _).mpr ⟨inferInstance, fun v ↦ ?_⟩
  have h := hunr v
  rw [← sup_eq_right.mpr hle, unramifiedIn_sup_iff] at h
  exact h.1

-- A simple field in the supremum is already contained in a finite compositum.
private theorem finiteUnramified_adjoin_of_mem (x : k) (hx : x ∈ U) :
    IsFiniteUnramifiedSubextension K K⟮x⟯ := by
  classical
  let S := {L : IntermediateField K k // IsFiniteUnramifiedSubextension K L}
  let f : S → IntermediateField K k := Subtype.val
  have hU : U ≤ ⨆ L, f L := by
    rw [maximalUnramifiedExtension_def]
    exact iSup₂_le fun L hL ↦ le_iSup (f := f) ⟨L, hL⟩
  obtain ⟨s, hs⟩ := (adjoin_simple_isCompactElement x).exists_finset_of_le_iSup f
    ((adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)).trans hU)
  apply finiteUnramified_of_le hs
  clear hs
  induction s using Finset.induction_on with
  | empty =>
      rw [← Finset.sup_eq_iSup, Finset.sup_empty]
      refine (finiteUnramified_iff _).mpr ⟨inferInstance, fun v ↦ ?_⟩
      have : Algebra.FormallyUnramified (𝓞 K) (𝓞 (⊥ : IntermediateField K k)) :=
        .of_surjective (Algebra.ofId (𝓞 K) _)
          (RingOfIntegers.mapAlgEquiv (botEquiv K k)).symm.surjective
      intro P _ _
      infer_instance
  | insert L s _ ih =>
      rw [Finset.iSup_insert]
      exact finiteUnramified_sup _ _ L.property ih

local notation "NH" => narrowHilbertClassField K
local notation "UA" => maximalAbelianExtension K U

private theorem narrowHilbert_lift_le : IntermediateField.lift NH ≤ U := by
  let e := liftAlgEquiv NH
  have : FiniteDimensional K (IntermediateField.lift NH) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  rw [maximalUnramifiedExtension_def]
  refine le_iSup₂_of_le (IntermediateField.lift NH)
    ((finiteUnramified_iff _).mpr ⟨inferInstance, fun v ↦ ?_⟩) le_rfl
  apply ((RingOfIntegers.mapAlgEquiv e).isUnramifiedIn_iff _).mp
  apply (Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain' v.ne_bot).mpr
  intro P hP hPover
  exact isUnramifiedAt_narrowHilbertClassField K
    ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩

-- Compare both fields inside the algebraic closure, retaining their given embeddings.
private theorem unramifiedAbelian_lift_eq :
    IntermediateField.lift UA = IntermediateField.lift NH := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hf, hu⟩ := finiteUnramified_adjoin_of_mem x (lift_le UA hx)
    have : FiniteDimensional K K⟮x⟯ := hf
    have : NumberField K⟮x⟯ := NumberField.of_module_finite K _
    have hle : K⟮x⟯ ≤ IntermediateField.lift UA :=
      adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
    have : IsAbelianGalois K K⟮x⟯ :=
      .of_algHom ((liftAlgEquiv UA).symm.toAlgHom.comp (inclusion hle))
    let i := inclusion (le_separableClosure K k K⟮x⟯)
    have hi := (fieldRange_le_narrowHilbertClassField_iff i).mpr hu
    let y : K⟮x⟯ := ⟨x, mem_adjoin_simple_self K x⟩
    exact (mem_lift (i y)).mpr (hi (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩))
  · have h := narrowHilbert_lift_le (K := K)
    have : IsAbelianGalois K (restrict h) :=
      .of_algHom (((liftAlgEquiv NH).trans (restrictAlgEquiv h)).symm.toAlgHom)
    rw [← lift_restrict h]
    exact lift_le_lift_iff.mpr (le_maximalAbelianExtension _)

private theorem unramifiedAbelian_equiv [Normal K U] :
    ∃ e : TopologicalAbelianization Gal(U/K) ≃ₜ* Gal(NH/K),
      ∀ σ : Gal(k/K), e (QuotientGroup.mk (AlgEquiv.restrictNormalHom U σ)) =
        AlgEquiv.restrictNormalHom NH (absoluteGaloisGroupRestrictEquiv K σ) := by
  let f : UA ≃ₐ[K] NH := (liftAlgEquiv UA).trans
    ((equivOfEq unramifiedAbelian_lift_eq).trans (liftAlgEquiv NH).symm)
  have hf (x : UA) : (f x).val.val = x.val.val := rfl
  refine ⟨(topologicalAbelianizationEquivMaximalAbelianExtension K U).trans
    f.autCongrContinuousMulEquiv, fun σ ↦ ?_⟩
  rw [ContinuousMulEquiv.trans_apply,
    AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk,
    AlgEquiv.autCongrContinuousMulEquiv_apply, AlgEquiv.autCongr_apply]
  apply AlgEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  apply Subtype.ext
  apply Subtype.ext
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, f.symm_apply_apply, hf,
    AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply,
    AlgEquiv.restrictNormalHom_apply, coe_absoluteGaloisGroupRestrictEquiv_apply, hf]

local notation "CK" => IdeleClassGroup (𝓞 K) K

private theorem narrowArtin_restrict (c : CK) :
    (narrowHilbertClassArtinEquiv K).symm ((NH).abelianizationRestrictNormal
      ((absoluteGaloisGroupRestrictEquiv K).topologicalAbelianizationCongr
        (classReciprocity K (eta CK c)))) =
      narrowEquivNarrowClassGroup (rayClassQuotient (narrowModulus K) c) := by
  rw [classReciprocity_apply, MulEquiv.symm_apply_eq,
    narrowHilbertClassArtinEquiv_narrowEquivNarrowClassGroup, rayClassArtinEquiv_apply]
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    ((globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c))).toMul
  have ha := globalArtinMap_eq_of_mk_eq_absoluteArtinMap K NH (NH).val (c := c) g
    (congrArg Additive.ofMul hg)
  rw [← hg, abelianizationRestrictNormal_mk]
  symm
  apply Group.Abelianization.of_injective
  rw [of_rayClassArtinMap_rayClassQuotient _ (NH).val, ha, toMul_ofMul, restrictNormalHom_val]

private theorem integralCoefficient_equiv [Normal K U] :
    ∃ e : TopologicalAbelianization Gal(U/K) ≃ₜ* NarrowClassGroup K,
      ∀ σ : Gal(k/K), e (QuotientGroup.mk (AlgEquiv.restrictNormalHom U σ)) =
        narrowProjection K ((classReciprocity K).symm
          (QuotientGroup.mk (σ : Field.absoluteGaloisGroup K))) := by
  let n : Gal(NH/K) ≃ₜ* NarrowClassGroup K :=
    { (narrowHilbertClassArtinEquiv K).symm with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let t := (absoluteGaloisGroupRestrictEquiv K).topologicalAbelianizationCongr
  let p := n.toContinuousMonoidHom.comp ((NH).abelianizationRestrictNormal.comp
    (t.toContinuousMonoidHom.comp (classReciprocity K).toContinuousMonoidHom))
  -- The finite idèles determine the projection on the completion by density.
  have hp : narrowProjection K = p := by
    refine (existsUnique_narrowProjection K).unique (narrowProjection_apply K) (fun x ↦ ?_)
    rw [finiteClass_apply]
    exact (narrowArtin_restrict _).trans (narrowClassOfIdeleClass_ofFiniteIdele K x)
  have hp' (z : Hat CK) :
      narrowProjection K z = n ((NH).abelianizationRestrictNormal (t (classReciprocity K z))) :=
    DFunLike.congr_fun hp z
  obtain ⟨e, he⟩ := unramifiedAbelian_equiv (K := K)
  refine ⟨e.trans n, fun σ ↦ ?_⟩
  rw [ContinuousMulEquiv.trans_apply, he, hp', (classReciprocity K).apply_symm_apply]
  have ht := (absoluteGaloisGroupRestrictEquiv K).topologicalAbelianizationCongr_mk σ
  exact congrArg n ((congrArg (NH).abelianizationRestrictNormal ht).trans
    (abelianizationRestrictNormal_mk _ _)).symm

end IntegralCoefficients

open Masullo.ADIII CategoryTheory NumberField
open ProfiniteGrp.ProfiniteCompletion
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

local notation "PiAr" => Aut (genericFiberFunctor F H H Ω)
local notation "PiGeom" => Aut (genericFiberFunctor F H (AlgebraicClosure H) Ω)
local notation "PiInt" => Aut (horizontalFiberFunctor M Ω)
local notation "Dhat" => completion (GrpCat.of Fˣ)
local notation "PiB" => Gal((maximalUnramifiedExtension H) / H)
local notation "baseAlg" => RingHom.toAlgebra (horizontalRingHomFromGeneric c Ω)

/-- Paper: Complete (IV.1.9.1.5), p. 403. Parameter inertia is normal in the
geometric group, so one can form the quotient by its actual image. -/
theorem inertia_normal (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    (inertiaToGeomPi F H Ω r).toMonoidHom.range.Normal := by
  rw [(geomGenericPi_exact_seq F H Ω r).2.2.2]
  infer_instance

/-- Paper: Complete (IV.1.9.1.1), p. 402. The scalar projection identifies
the geometric group modulo parameter inertia with the completed discrete scalars. -/
theorem geometric_scalar_quotient (_M : IntegralModel c)
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    let I := (inertiaToGeomPi F H Ω r).toMonoidHom.range
    letI : I.Normal := inertia_normal (F := F) (H := H) Ω r
    ∃ e : (PiGeom ⧸ I) ≃ₜ* Dhat, ∀ γ : PiGeom,
      e (QuotientGroup.mk γ) = genericPiToScalar F H (AlgebraicClosure H) Ω γ := by
  dsimp only
  let : (inertiaToGeomPi F H Ω r).toMonoidHom.range.Normal := inertia_normal Ω r
  obtain ⟨_, _, hsurj, hker⟩ := geomGenericPi_exact_seq F H Ω r
  let p := genericPiToScalar F H (AlgebraicClosure H) Ω
  let e := p.quotientKerEquivOfSurjective hsurj
  refine ⟨(Subgroup.quotientContinuousMulEquivOfEq hker).trans e, fun γ ↦ ?_⟩
  rw [ContinuousMulEquiv.trans_apply, Subgroup.quotientContinuousMulEquivOfEq_mk,
    p.quotientKerEquivOfSurjective_apply_mk]

section ScalarArtinKernel

variable (F)

private theorem scalarArtinKernel_equiv :
    ∃ e : Dhat ≃ₜ* (artin F).toMonoidHom.ker, ∀ d, (e d).val = jHat F d := by
  obtain ⟨hinj, hker, _⟩ := signed_artin_exact F
  let s := signSplit F
  let p := (artin F).comp s.symm.toContinuousMonoidHom
  let i := s.toContinuousMonoidHom.comp (jHat F)
  have hp (x : Hat (IdeleGroup (𝓞 F) F)) : p (s x) = artin F x := by
    show artin F (s.symm (s x)) = artin F x
    rw [s.symm_apply_apply]
  have hm (d : Dhat) : jHat F d ∈ (artin F).toMonoidHom.ker := by
    have hd : s (jHat F d) ∈ p.toMonoidHom.ker := hker ▸ ⟨d, rfl⟩
    exact MonoidHom.mem_ker.mpr ((hp (jHat F d)).symm.trans (MonoidHom.mem_ker.mp hd))
  let f : Dhat →ₜ* (artin F).toMonoidHom.ker :=
    ⟨(jHat F).toMonoidHom.codRestrict _ hm, (jHat F).continuous.subtype_mk hm⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact hinj (congrArg (fun x : (artin F).toMonoidHom.ker ↦ s x.val) hab)
    · intro x
      have hx : s x.val ∈ p.toMonoidHom.ker :=
        MonoidHom.mem_ker.mpr ((hp x.val).trans (MonoidHom.mem_ker.mp x.property))
      obtain ⟨d, hd⟩ : s x.val ∈ i.toMonoidHom.range := hker.symm ▸ hx
      exact ⟨d, Subtype.ext (s.injective hd)⟩
  refine ⟨ContinuousMulEquiv.ofBijectiveOfCompact f f.continuous hf, fun d ↦ ?_⟩
  exact congrArg Subtype.val (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) d)

end ScalarArtinKernel

/-- Paper: Complete (IV.1.9.1.5), p. 403. The geometric group modulo parameter
inertia maps isomorphically onto the Artin kernel by the completed scalar map. -/
theorem geometric_artin_kernel (_M : IntegralModel c) (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    let I := (inertiaToGeomPi F H Ω r).toMonoidHom.range
    letI : I.Normal := inertia_normal (F := F) (H := H) Ω r
    ∃ e : (PiGeom ⧸ I) ≃ₜ* (artin F).toMonoidHom.ker, ∀ γ : PiGeom,
      (e (QuotientGroup.mk γ)).val =
        jHat F (genericPiToScalar F H (AlgebraicClosure H) Ω γ) := by
  dsimp only
  let : (inertiaToGeomPi F H Ω r).toMonoidHom.range.Normal := inertia_normal Ω r
  obtain ⟨e, he⟩ := geometric_scalar_quotient Ω _M r
  obtain ⟨f, hf⟩ := scalarArtinKernel_equiv F
  exact ⟨e.trans f, fun γ ↦ (hf (e (QuotientGroup.mk γ))).trans (congrArg (jHat F) (he γ))⟩

section ProductKernel

private theorem productKernel_equiv {G A B : Type*} [Group G] [Group A] [Group B]
    [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace B] [CompactSpace G]
    [T1Space A] [T2Space B]
    (p : G →ₜ* A) (q : G →ₜ* B) (hpq : Function.Bijective (p.prod q)) :
    ∃ e : p.toMonoidHom.ker ≃ₜ* B, ∀ x, e x = q x.val := by
  let : CompactSpace p.toMonoidHom.ker :=
    isCompact_iff_compactSpace.mp p.isClosed_ker.isCompact
  let f := q.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype p.toMonoidHom.ker)
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply hpq.injective
      exact Prod.ext ((MonoidHom.mem_ker.mp x.property).trans
        (MonoidHom.mem_ker.mp y.property).symm) hxy
    · intro b
      obtain ⟨x, hx⟩ := hpq.surjective (1, b)
      exact ⟨⟨x, MonoidHom.mem_ker.mpr (congrArg Prod.fst hx)⟩, congrArg Prod.snd hx⟩
  exact ⟨ContinuousMulEquiv.ofBijectiveOfCompact f f.continuous hf, fun x ↦
    congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact f f.continuous hf) x⟩

end ProductKernel

/-- Paper: Complete (IV.1.9.1.5), p. 403. The kernel of the action on the generic
coefficients is identified with the Artin kernel by the same scalar map. -/
theorem arithmetic_artin_kernel (_M : IntegralModel c) :
    ∃ e : (arithPiToGal F H H Ω).toMonoidHom.ker ≃ₜ* (artin F).toMonoidHom.ker, ∀ γ,
      (e γ).val = jHat F (genericPiToScalar F H H Ω γ.val) := by
  obtain ⟨e, he⟩ := productKernel_equiv (arithPiToGal F H H Ω) (genericPiToScalar F H H Ω)
    (arithGenericPi_H_isHomeomorph_and_bijective F H Ω).1
  obtain ⟨f, hf⟩ := scalarArtinKernel_equiv F
  exact ⟨e.trans f, fun γ ↦ (hf (e γ)).trans (congrArg (jHat F) (he γ))⟩

/-- Paper: Complete (IV.1.9.1.5), p. 403. On the integral quotient the
coefficient projection is to the Galois group unramified at every finite place,
the model for Π_B from Theorem IV.1.1.1.1. -/
theorem integral_artin_kernel :
    letI : Algebra (HorizontalField H) Ω := baseAlg
    let p := (ContinuousMonoidHom.fst PiB Dhat).comp (integralPiToProd M Ω)
    ∃ e : p.toMonoidHom.ker ≃ₜ* (artin F).toMonoidHom.ker, ∀ γ,
      (e γ).val = jHat F (integralPiToProd M Ω γ.val).2 := by
  let : Algebra (HorizontalField H) Ω := baseAlg
  have ht2 : T2Space PiB := krullTopology_t2
  have : T1Space PiB := @T2Space.t1Space PiB _ ht2
  let φ := integralPiToProd M Ω
  let p := (ContinuousMonoidHom.fst PiB Dhat).comp φ
  let q := (ContinuousMonoidHom.snd PiB Dhat).comp φ
  have hpq : Function.Bijective (p.prod q) := (integralPiToProd_spec M Ω).1
  obtain ⟨e, he⟩ := productKernel_equiv p q hpq
  obtain ⟨f, hf⟩ := scalarArtinKernel_equiv F
  exact ⟨e.trans f, fun γ ↦ (hf (e γ)).trans (congrArg (jHat F) (he γ))⟩

section ProductAbelianization

private theorem scalarCompletion_isMulCommutative : IsMulCommutative Dhat := by
  let f := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Fˣ)).hom
  have hd : DenseRange f := ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of Fˣ)
  have h := hd.topologicalClosure_map_commutator
  rw [commutator_eq_bot, Subgroup.map_bot] at h
  apply (commutator_eq_bot_iff Dhat).mp
  refine le_antisymm ((Subgroup.le_topologicalClosure _).trans ?_) bot_le
  apply le_of_eq
  apply SetLike.coe_injective
  rw [← h, Subgroup.coe_topologicalClosure_bot, closure_singleton, Subgroup.coe_bot]

private theorem productAbelianization_equiv {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [CompactSpace A] [CompactSpace B] [T2Space B] [IsMulCommutative B] :
    ∃ e : TopologicalAbelianization (A × B) ≃ₜ* TopologicalAbelianization A × B, ∀ x : A × B,
      e (QuotientGroup.mk x) = (QuotientGroup.mk x.1, x.2) := by
  let N := (commutator A).topologicalClosure
  let p : A →ₜ* TopologicalAbelianization A :=
    ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  let q := p.prodMap (ContinuousMonoidHom.id B)
  have hq : Function.Surjective q := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
    exact ⟨(x, b), rfl⟩
  have hc : commutator (A × B) = (commutator A).prod ⊥ := by
    rw [commutator_def (A × B), ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod,
      ← commutator_def A, ← commutator_def B, commutator_eq_bot (G := B)]
  have hk : (commutator (A × B)).topologicalClosure = q.toMonoidHom.ker := by
    ext x
    have hmem : x ∈ q.toMonoidHom.ker ↔ x.1 ∈ N ∧ x.2 = 1 := by
      rw [MonoidHom.mem_ker]
      show (QuotientGroup.mk (s := N) x.1, x.2) = (1, 1) ↔ _
      rw [Prod.mk.injEq, QuotientGroup.eq_one_iff]
    rw [hmem, ← SetLike.mem_coe, hc, Subgroup.topologicalClosure_coe, Subgroup.coe_prod,
      closure_prod_eq]
    simp only [Subgroup.coe_bot, closure_singleton, Set.mem_prod, Set.mem_singleton_iff,
      ← Subgroup.topologicalClosure_coe, SetLike.mem_coe, N]
  refine ⟨(Subgroup.quotientContinuousMulEquivOfEq hk).trans
    (q.quotientKerEquivOfSurjective hq), fun x ↦ ?_⟩
  rw [ContinuousMulEquiv.trans_apply, Subgroup.quotientContinuousMulEquivOfEq_mk,
    ContinuousMonoidHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

end ProductAbelianization

/-- Paper: Complete Proposition IV.1.9.2.1, (IV.1.9.2.1), p. 403. The arithmetic
generic abelianization has the completed idèle classes of H as coefficient factor,
via reciprocity for H, and the completed scalars of F as second factor. -/
theorem arithmetic_abelianization (_M : IntegralModel c) :
    ∃ e : TopologicalAbelianization PiAr ≃ₜ* Hat (IdeleClassGroup (𝓞 H) H) × Dhat,
      ∀ γ : PiAr, e (QuotientGroup.mk γ) =
        ((classReciprocity H).symm
          (QuotientGroup.mk (arithPiToGal F H H Ω γ : Field.absoluteGaloisGroup H)),
          genericPiToScalar F H H Ω γ) := by
  let p : PiAr →ₜ* Field.absoluteGaloisGroup H × Dhat := arithPiToProd F H H Ω
  let ep := ContinuousMulEquiv.ofBijectiveOfCompact p p.continuous
    (arithGenericPi_H_isHomeomorph_and_bijective F H Ω).1
  have : IsMulCommutative Dhat := scalarCompletion_isMulCommutative (F := F)
  obtain ⟨e, he⟩ := productAbelianization_equiv (A := Field.absoluteGaloisGroup H) (B := Dhat)
  let f := (classReciprocity H).symm.prodCongr (ContinuousMulEquiv.refl Dhat)
  refine ⟨ep.topologicalAbelianizationCongr.trans (e.trans f), fun γ ↦ ?_⟩
  have hep : ep γ = p γ := congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) γ
  have hp : p γ = (arithPiToGal F H H Ω γ, genericPiToScalar F H H Ω γ) := rfl
  rw [ContinuousMulEquiv.trans_apply, ep.topologicalAbelianizationCongr_mk,
    ContinuousMulEquiv.trans_apply, he, hep, hp]
  exact (ContinuousMulEquiv.prodCongr_apply _ _ _).trans
    (Prod.ext rfl (ContinuousMulEquiv.refl_apply _ _))

/-- Paper: Complete Proposition IV.1.9.2.1, (IV.1.9.2.1), p. 403. The integral
abelianization has coefficient factor Cl⁺(H). Evaluation after the surjection
from the arithmetic generic group specifies the map between the two lines of the
display, including the unchanged scalar factor. -/
theorem integral_abelianization :
    letI : Algebra (HorizontalField H) Ω := baseAlg
    ∃ e : TopologicalAbelianization PiInt ≃ₜ* NarrowClassGroup H × Dhat,
      ∀ γ : PiAr, e (QuotientGroup.mk (genericToIntegralPi M H Ω γ)) =
        (narrowProjection H ((classReciprocity H).symm
          (QuotientGroup.mk (arithPiToGal F H H Ω γ : Field.absoluteGaloisGroup H))),
          genericPiToScalar F H H Ω γ) := by
  let : Algebra (HorizontalField H) Ω := baseAlg
  have : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
  have : IsGalois H (maximalUnramifiedExtension H) := ⟨⟩
  let p := integralPiToProd M Ω
  let ep := ContinuousMulEquiv.ofBijectiveOfCompact p p.continuous (integralPiToProd_spec M Ω).1
  have : IsMulCommutative Dhat := scalarCompletion_isMulCommutative (F := F)
  obtain ⟨e, he⟩ := productAbelianization_equiv (A := PiB) (B := Dhat)
  obtain ⟨a, ha⟩ := integralCoefficient_equiv (K := H)
  let f := a.prodCongr (ContinuousMulEquiv.refl Dhat)
  refine ⟨ep.topologicalAbelianizationCongr.trans (e.trans f), fun γ ↦ ?_⟩
  have hep (x : PiInt) : ep x = p x :=
    congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) x
  rw [ContinuousMulEquiv.trans_apply, ep.topologicalAbelianizationCongr_mk,
    ContinuousMulEquiv.trans_apply, he, hep, (integralPiToProd_spec M Ω).2.2 γ]
  exact (ContinuousMulEquiv.prodCongr_apply _ _ _).trans
    (Prod.ext (ha _) (ContinuousMulEquiv.refl_apply _ _))

/-- Paper: Complete Proposition IV.1.9.2.1, (IV.1.9.2.1), p. 403. The canonical
map to the geometric abelianization is already a topological group isomorphism. -/
theorem geometric_abelianization (_M : IntegralModel c) :
    ∃ e : PiGeom ≃ₜ* TopologicalAbelianization PiGeom, ∀ γ, e γ = QuotientGroup.mk γ :=
  by
    obtain ⟨r⟩ := exists_compatibleZRoots (AlgebraicClosure H) Ω
    have hcomm : commutator PiGeom = ⊥ :=
      (commutator_eq_bot_iff _).mpr (IsMulCommutative.of_comm (geomGenericPi_exact_seq F H Ω r).1)
    let N := (commutator PiGeom).topologicalClosure
    have hN : N = ⊥ := by
      apply SetLike.coe_injective
      simp only [N, hcomm, Subgroup.coe_topologicalClosure_bot, closure_singleton, Subgroup.coe_bot]
    let p : PiGeom →ₜ* TopologicalAbelianization PiGeom :=
      ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
    have hp : Function.Bijective p := by
      refine ⟨(MonoidHom.ker_eq_bot_iff p.toMonoidHom).mp ?_, QuotientGroup.mk'_surjective N⟩
      rw [QuotientGroup.ker_mk', hN]
    exact ⟨ContinuousMulEquiv.ofBijectiveOfCompact p p.continuous hp, fun γ ↦
      congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact p p.continuous hp) γ⟩

/-- Paper: Complete Proposition IV.1.9.2.1, p. 403. In product coordinates the
kernel on both factors together consists exactly of the image of local units
of H in the first factor, with trivial F-scalar. -/
theorem abelianization_map_kernel (_M : IntegralModel c) :
    let p := (MonoidHom.fst (Hat (IdeleClassGroup (𝓞 H) H)) Dhat)
    let q := (MonoidHom.snd (Hat (IdeleClassGroup (𝓞 H) H)) Dhat)
    (((narrowProjection H).toMonoidHom.comp p).prod q).ker =
      (FiniteAdeleRing.integralUnits (𝓞 H) H).map
        ((finiteClass H).toMonoidHom.prod (1 : (FiniteAdeleRing (𝓞 H) H)ˣ →* Dhat)) :=
  by
    dsimp only
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_map]
    show (narrowProjection H x.1, x.2) = (1, 1) ↔
      ∃ u ∈ FiniteAdeleRing.integralUnits (𝓞 H) H, (finiteClass H u, 1) = x
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h₁, h₂⟩
      have h : x.1 ∈ (narrowProjection H).toMonoidHom.ker := MonoidHom.mem_ker.mpr h₁
      rw [(narrowProjection_exact H).1] at h
      obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp h
      exact ⟨u, hu, Prod.ext hux h₂.symm⟩
    · rintro ⟨u, hu, hux⟩
      have h : x.1 ∈ (FiniteAdeleRing.integralUnits (𝓞 H) H).map (finiteClass H).toMonoidHom :=
        Subgroup.mem_map.mpr ⟨u, hu, congrArg Prod.fst hux⟩
      rw [← (narrowProjection_exact H).1] at h
      exact ⟨MonoidHom.mem_ker.mp h, (congrArg Prod.snd hux).symm⟩

section RationalGeometry

private theorem rationalNarrowClass_eq_one (x : NarrowClassGroup ℚ) : x = 1 := by
  let : Fintype (ClassGroup (𝓞 ℚ)) := instFintypeClassGroupOfIsPrincipalIdealRing
  have : Subsingleton (ClassGroup (𝓞 ℚ)) :=
    Fintype.card_le_one_iff_subsingleton.mp (card_classGroup_eq_one (R := 𝓞 ℚ)).le
  have hx : x ∈ (NarrowClassGroup.toClassGroup (K := ℚ)).ker :=
    MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  rw [NarrowClassGroup.toClassGroup_ker] at hx
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
  rcases lt_or_gt_of_ne a.ne_zero with ha | ha
  · rw [← NarrowClassGroup.mkPrincipal_neg]
    apply NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive
    simpa only [Units.val_neg, Rat.cast_id] using
      (isTotallyPositive_ratCast (K := ℚ) (neg_pos.mpr ha))
  · apply NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive
    simpa only [Rat.cast_id] using (isTotallyPositive_ratCast (K := ℚ) ha)

private theorem rationalFiniteClass_unit_ne_one :
    ∃ u : FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ,
      finiteClass ℚ u.val ≠ 1 ∧ narrowProjection ℚ (finiteClass ℚ u.val) = 1 := by
  obtain ⟨_, x, _, _, _, hx, _⟩ := artin_nonvacuous
  have hp := rationalNarrowClass_eq_one (narrowProjection ℚ (finiteClass ℚ x))
  have hx' : finiteClass ℚ x ∈ (narrowProjection ℚ).toMonoidHom.ker :=
    MonoidHom.mem_ker.mpr hp
  rw [(narrowProjection_exact ℚ).1] at hx'
  obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp hx'
  exact ⟨⟨u, hu⟩, fun h ↦ hx (hux.symm.trans h), rationalNarrowClass_eq_one _⟩

end RationalGeometry

/-- A joint instance of the geometric, arithmetic, integral and idèlic hypotheses
over ℚ, with nontrivial inertia and a nonidentity common scalar. -/
theorem geometry_nonvacuous :
    let k := AlgebraicClosure ℚ
    let L := AlgebraicClosure (HorizontalField k)
    ∃ (g₀ : Ground ℚ ℚ) (c₀ : CoherentGenerators g₀) (M₀ : IntegralModel c₀)
      (r : CompatibleZRoots k L) (ζ : ParameterInertia ℚ)
      (γ : Aut (genericFiberFunctor ℚ ℚ k L))
      (u : FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ),
      inertiaToGeomPi ℚ ℚ L r ζ ≠ 1 ∧
      jHat ℚ (genericPiToScalar ℚ ℚ k L γ) ≠ 1 ∧
      genericPiMap ℚ ℚ ℚ k L γ ≠ 1 ∧ genericToIntegralPi M₀ k L γ ≠ 1 ∧
      finiteClass ℚ u.val ≠ 1 ∧ narrowProjection ℚ (finiteClass ℚ u.val) = 1 := by
  let k := AlgebraicClosure ℚ
  let L := AlgebraicClosure (HorizontalField k)
  obtain ⟨g, c, M, _, _, r, _, _, _, _, _, hjoint⟩ := jointGeneric
  obtain ⟨_, _, _, _, _, _, _, _, γ, hγ, hInt, _⟩ := hjoint
  obtain ⟨⟨ζ, hζ, _, _⟩, _, _⟩ := geometricGenericFibre_nonvacuous
  obtain ⟨u, hu, hp⟩ := rationalFiniteClass_unit_ne_one
  have hi := (geomGenericPi_exact_seq ℚ ℚ L r).2.1
  refine ⟨g, c, M, r, ζ, γ, u, ?_, ?_, ?_, hInt, hu, hp⟩
  · exact fun h ↦ hζ (hi (h.trans (map_one _).symm))
  · obtain ⟨e, he⟩ := scalarArtinKernel_equiv ℚ
    intro h
    apply hγ
    apply e.injective
    apply Subtype.ext
    rw [he, he, h, map_one]
  · let : Algebra (HorizontalField ℚ) L := (horizontalRingHomFromGeneric c L).toAlgebra
    let α := horizontalToGenericFiberIso M L
    let f (δ : Aut (genericFiberFunctor ℚ ℚ ℚ L)) :=
      Aut.of (α ≪≫ Functor.isoWhiskerLeft
        (restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c) δ.asIso ≪≫ α.symm)
    intro h
    have heq := congrArg f (h.trans (map_one (genericPiMap ℚ ℚ ℚ k L)).symm)
    exact hInt (heq.trans (map_one (genericToIntegralPi M k L)))

end Masullo.PartIV.Chapter1.ScalarGlobalCFT
