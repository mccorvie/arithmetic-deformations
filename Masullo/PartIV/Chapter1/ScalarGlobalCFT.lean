module

public import Masullo.PartIV.Chapter1.ScalarGlobalCFTGeometry
public import Masullo.PartIV.Chapter1.ScalarGlobalCFTLocal
public import Masullo.PartIV.Chapter1.ScalarGlobalCFTExamples
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
import Masullo.PartIV.Chapter1.ScalarGlobalCFT_Imports

/-! Complete §IV.1.9, The scalar action and global class field theory (pp. 401–404).

* `ScalarGlobalCFTCompletion`, `ScalarGlobalCFTIdeles` and `ScalarGlobalCFTArtin`
  give the continuous completion, principal maps and Artin exact sequences.
* `ScalarGlobalCFTGeometry` gives the three geometric descriptions of the
  kernel and the abelianizations, with coefficients in H and scalars in F.
* `ScalarGlobalCFTLocal` gives the local projections and their kernels.
* `ScalarGlobalCFTExamples` treats ℚ and the distinction from the Kummer limit.

This module records compatibility with local reciprocity and the comparisons
from the integral quotient in the coordinates of §IV.1.2. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.ScalarGlobalCFT

open NumberField IsDedekindDomain TauCeti.ClassFieldTheory

section LocalReciprocity

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "Kv" => HeightOneSpectrum.adicCompletion F v

/-- Paper: Complete IV.1.9.3, p. 403. The comparison uses local reciprocity
with the scalar character of (IV.1.7.1.5), normalized in Proposition IV.1.7.2.1.
Reference: Milne [Mil], Chapter I, Theorems 1.1 and 1.4, cited in IV.1.7.1.
Provable from TauCeti. -/
theorem existsUnique_localReciprocity :
    ∃! e : Hat (Kv)ˣ ≃ₜ* Field.absoluteGaloisGroupAbelianization Kv,
      ∀ a : (Kv)ˣ, e (eta _ a) = artinMap Kv a := by
  let f := lift (⟨artinMap Kv, continuous_artinMap Kv⟩ :
    (Kv)ˣ →ₜ* Field.absoluteGaloisGroupAbelianization Kv)
  have hf (a : (Kv)ˣ) : f (eta _ a) = artinMap Kv a := lift_eta _ a
  let g := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv (Kv)ˣ (Hat (Kv)ˣ)).symm
    (eta _)
  let e := profiniteCompletionArtinEquiv Kv
  have he (a : (Kv)ˣ) : e.symm (artinMap Kv a) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Kv)ˣ) a := by
    rw [ContinuousMulEquiv.symm_apply_eq]
    exact ((profiniteCompletionArtinEquiv_apply Kv _).trans
      (profiniteCompletionArtinMap_etaFn Kv a)).symm
  let inverse := g.comp e.symm.toContinuousMonoidHom
  have hleft : Function.LeftInverse inverse f := by
    refine congr_fun ((denseRange_eta (Kv)ˣ).equalizer
      (inverse.continuous.comp f.continuous) continuous_id ?_)
    funext a
    simp only [inverse, ContinuousMonoidHom.coe_comp, Function.comp_apply, hf,
      ContinuousMulEquiv.coe_toContinuousMonoidHom, he, g,
      TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
  have hsurj : Function.Surjective f := by
    have hd : Dense (Set.range f) := by
      refine (denseRange_artinMap Kv).mono ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨eta _ a, hf a⟩
    have hc : IsClosed (Set.range f) := (map_continuous f).isClosedMap.isClosed_range
    exact Set.range_eq_univ.mp (hc.closure_eq.symm.trans hd.closure_eq)
  have hbij : Function.Bijective f := ⟨hleft.injective, hsurj⟩
  let alg := ContinuousMulEquiv.ofBijectiveOfCompact f (map_continuous f) hbij
  have halg (a : (Kv)ˣ) : alg (eta _ a) = artinMap Kv a :=
    (congr_fun (ContinuousMulEquiv.coe_ofBijectiveOfCompact f (map_continuous f) hbij)
      (eta _ a)).trans (hf a)
  refine ⟨alg, halg, fun other hother ↦ ?_⟩
  exact ContinuousMulEquiv.ext (congr_fun ((denseRange_eta (Kv)ˣ).equalizer
    other.continuous alg.continuous (funext fun a ↦ (hother a).trans (halg a).symm)))

/-- Paper: Complete IV.1.9.3, p. 403. The local reciprocity isomorphism in
the direction from the completed multiplicative group to the abelianized Galois group. -/
def localReciprocity : Hat (Kv)ˣ ≃ₜ* Field.absoluteGaloisGroupAbelianization Kv :=
  (existsUnique_localReciprocity F v).exists.choose

/-- Paper: Complete IV.1.9.3, p. 403. On local field elements the completed
isomorphism is the arithmetic Artin symbol. -/
theorem localReciprocity_apply (a : (Kv)ˣ) :
    localReciprocity F v (eta _ a) = artinMap Kv a :=
  (existsUnique_localReciprocity F v).exists.choose_spec a

section

private theorem decompositionRestrict_map_mk {K L E : Type} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [FiniteDimensional K E] [Normal K E]
    (σ : Field.absoluteGaloisGroup L) :
    TauCeti.decompositionRestrict K K E
        (QuotientGroup.mk (Field.absoluteGaloisGroup.map (algebraMap K L) σ)) =
      TauCeti.decompositionRestrict K L E (QuotientGroup.mk σ) := by
  -- Use the ground algebra chosen by `map` before choosing the lift of the closures.
  let f := algebraMap K L
  conv_rhs => rw [← toAlgebra_algebraMap (R := K) (S := L)]
  let := f.toAlgebra
  let i : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let := j.toAlgebra
  let τ : Gal(AlgebraicClosure K/K) := Field.absoluteGaloisGroup.map f σ
  have hτ (x : AlgebraicClosure K) : j (τ x) = σ.toRingEquiv (j x) :=
    TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K L σ x
  rw [TauCeti.decompositionRestrict_mk i τ (i.restrictNormalHom τ)
    (i.restrictNormalHom_commutes τ)]
  exact (TauCeti.decompositionRestrict_mk (j.comp i) σ (i.restrictNormalHom τ)
    fun x ↦ (congrArg j (i.restrictNormalHom_commutes τ x)).trans (hτ (i x))).symm

end

/-- Paper: Complete IV.1.9.1, p. 402. The restriction of global reciprocity
to a finite component is the local symbol transported by the decomposition map.
The choice of lift disappears in the abelian quotient.
Reference: Milne [Mil], Chapter V, §5, cited on p. 402. Provable from TauCeti. -/
theorem global_local_artin (a : (Kv)ˣ) (σ : Field.absoluteGaloisGroup Kv)
    (hσ : QuotientGroup.mk σ = artinMap Kv a) :
    artin F (eta _ (IdeleGroup.ofAdicCompletion (𝓞 F) F v a)) =
      QuotientGroup.mk (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ) := by
  rw [artin_apply]
  apply (TauCeti.absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr.injective
  rw [classReciprocity_apply, ← topologicalAbelianizationCongr_absoluteGlobalArtinMap]
  apply Additive.ofMul.injective
  refine NormalLayer.eq_of_forall_isAbelianClassFieldLayer_abelianizationRestrict_eq fun V _ ↦ ?_
  let ι := (classField F V).val
  rw [← fixingOpenNormalSubgroup_classField V]
  apply (MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr).injective
  rw [← decompositionRestrict_ofMul ι, ← decompositionRestrict_ofMul ι]
  apply Additive.toMul.injective
  simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    decompositionRestrict_absoluteGlobalArtinMap_apply, globalArtinMap_local,
    decompositionRestrict_map_mk, localArtinAt_apply, hσ]

end LocalReciprocity

open Masullo.ADIII CategoryTheory NumberField
open ProfiniteGrp.ProfiniteCompletion
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

local notation "PiInt" => Aut (horizontalFiberFunctor M Ω)
local notation "Dhat" => completion (GrpCat.of Fˣ)
local notation "PiB" => Gal((maximalUnramifiedExtension H) / H)
local notation "baseAlg" => RingHom.toAlgebra (horizontalRingHomFromGeneric c Ω)

-- TODO(later): needs §IV.1.7 to supply the genuine pullback map (IV.1.7.1.6)
-- satisfying the coordinate characterization of Proposition IV.1.7.2.1.

/-- Paper: Complete IV.1.9.3, p. 403. In the coordinates of (IV.1.9.1.1)
the formula forgets the coefficient action, takes the v-component of
the scalars, then applies local reciprocity.
Deviation: This coordinate specialization supplies the family for the sanity witness
pending the construction of the pullback map (IV.1.7.1.6) in §IV.1.7. -/
def coordinateComparison (v : HeightOneSpectrum (𝓞 F)) :
    letI : Algebra (HorizontalField H) Ω := baseAlg
    PiInt →ₜ* Field.absoluteGaloisGroupAbelianization (v.adicCompletion F) :=
  letI : Algebra (HorizontalField H) Ω := baseAlg
  (localReciprocity F v).toContinuousMonoidHom.comp
    ((lambdaV F v).comp ((ContinuousMonoidHom.snd PiB Dhat).comp (integralPiToProd M Ω)))

/-- Paper: Complete IV.1.9.3, p. 403. The coordinate specialization matches the
formula of Proposition IV.1.7.2.1. -/
theorem coordinateComparison_apply :
    letI : Algebra (HorizontalField H) Ω := baseAlg
    ∀ (v : HeightOneSpectrum (𝓞 F)) (γ : PiInt),
      (localReciprocity F v).symm (coordinateComparison M Ω v γ) =
        lambdaV F v (integralPiToProd M Ω γ).2 := by
  let : Algebra (HorizontalField H) Ω := baseAlg
  intro v γ
  exact (localReciprocity F v).symm_apply_apply (lambdaV F v (integralPiToProd M Ω γ).2)

/-- Paper: Complete IV.1.9.3, p. 403. Any family of comparison maps matching the
Proposition IV.1.7.2.1 coordinate formula jointly surjects onto the product of
local abelianized Galois groups. -/
theorem geometricComparison_surjective
    (φ : letI : Algebra (HorizontalField H) Ω := baseAlg
      ∀ v : HeightOneSpectrum (𝓞 F),
        PiInt →ₜ* Field.absoluteGaloisGroupAbelianization (v.adicCompletion F))
    (hφ : letI : Algebra (HorizontalField H) Ω := baseAlg
      ∀ (v : HeightOneSpectrum (𝓞 F)) (γ : PiInt),
        (localReciprocity F v).symm (φ v γ) = lambdaV F v (integralPiToProd M Ω γ).2) :
    letI : Algebra (HorizontalField H) Ω := baseAlg
    Function.Surjective (fun (γ : PiInt) (v : HeightOneSpectrum (𝓞 F)) ↦ φ v γ) := by
  let : Algebra (HorizontalField H) Ω := baseAlg
  intro y
  obtain ⟨d, hd⟩ := lambdaAll_surjective F (fun v ↦ (localReciprocity F v).symm (y v))
  obtain ⟨γ, hγ⟩ := (integralPiToProd_spec M Ω).1.2 ((1 : PiB), d)
  refine ⟨γ, funext fun v ↦ (localReciprocity F v).symm.injective ?_⟩
  rw [hφ, hγ, ← lambdaAll_apply]
  exact congr_fun hd v

/-- Paper: Complete IV.1.9.3, p. 403. Any family of comparison maps matching the
Proposition IV.1.7.2.1 coordinate formula has common kernel Π_B × ker λ in the
integral coordinates of Corollary IV.1.2.5.1. -/
theorem geometricComparison_common_kernel
    (φ : letI : Algebra (HorizontalField H) Ω := baseAlg
      ∀ v : HeightOneSpectrum (𝓞 F),
        PiInt →ₜ* Field.absoluteGaloisGroupAbelianization (v.adicCompletion F))
    (hφ : letI : Algebra (HorizontalField H) Ω := baseAlg
      ∀ (v : HeightOneSpectrum (𝓞 F)) (γ : PiInt),
        (localReciprocity F v).symm (φ v γ) = lambdaV F v (integralPiToProd M Ω γ).2) :
    letI : Algebra (HorizontalField H) Ω := baseAlg
    (⨅ v : HeightOneSpectrum (𝓞 F), (φ v).toMonoidHom.ker).map
      (integralPiToProd M Ω).toMonoidHom =
        (⊤ : Subgroup PiB).prod (lambdaAll F).toMonoidHom.ker := by
  let : Algebra (HorizontalField H) Ω := baseAlg
  ext x
  rw [Subgroup.mem_map, Subgroup.mem_prod]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨Subgroup.mem_top _, MonoidHom.mem_ker.mpr (funext fun v ↦ ?_)⟩
    have hv : φ v γ = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hγ v)
    have hcoord : lambdaAll F (integralPiToProd M Ω γ).2 v = 1 := by
      rw [lambdaAll_apply, ← hφ, hv, map_one]
    exact hcoord
  · rintro ⟨-, hx⟩
    obtain ⟨γ, hγ⟩ := (integralPiToProd_spec M Ω).1.2 x
    refine ⟨γ, Subgroup.mem_iInf.mpr fun v ↦ MonoidHom.mem_ker.mpr ?_, hγ⟩
    have hcoord : φ v γ = 1 := by
      apply (localReciprocity F v).symm.injective
      rw [hφ, hγ, ← lambdaAll_apply, map_one]
      exact congr_fun (MonoidHom.mem_ker.mp hx) v
    exact hcoord

section

private theorem exists_rationalArtin_nontrivial :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (a : (v.adicCompletion ℚ)ˣ),
      artin ℚ (eta _ (IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v a)) ≠ 1 ∧
        artinMap (v.adicCompletion ℚ) a ≠ 1 := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let places := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  let v := places.symm p
  have hv : Ideal.absNorm v.asIdeal = 2 := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg (fun q : Nat.Primes ↦ q.val) (places.apply_symm_apply p)
  let E := CyclotomicField 3 ℚ
  have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {3} ℚ E := CyclotomicField.isCyclotomicExtension 3 ℚ
  have := IsCyclotomicExtension.isAbelianGalois {3} ℚ E
  let ι : E →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  obtain ⟨a, -, ha⟩ := exists_isUniformizer_primeIdeleClass_eq ℚ v
  have hn : (3 : 𝓞 ℚ) ∉ v.asIdeal :=
    Rat.HeightOneSpectrum.natCast_notMem_asIdeal_of_absNorm_eq 3 hv (by decide)
  have hprime : globalArtinMap ℚ E ι
      (.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 ℚ) ℚ v a)) ≠ 0 := by
    intro h
    rw [← ha] at h
    have hmod := (globalArtinMap_rat_cyclotomic_prime_eq_zero_iff ι v hn).mp h
    rw [hv] at hmod
    exact (by decide : (2 : ZMod 3) ≠ 1) hmod
  refine ⟨v, a, ?_, ?_⟩
  · rw [artin_apply, ← IdeleClassGroup.ofAdicCompletion_apply]
    have hc : classReciprocity ℚ (eta _ (IdeleClassGroup.ofAdicCompletion (𝓞 ℚ) ℚ v a)) =
        absoluteGlobalArtinMap ℚ (IdeleClassGroup.ofAdicCompletion (𝓞 ℚ) ℚ v a) := by
      apply (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).topologicalAbelianizationCongr.injective
      rw [classReciprocity_apply, topologicalAbelianizationCongr_absoluteGlobalArtinMap]
    rw [hc]
    intro h
    have hr := congrArg (TauCeti.decompositionRestrict ℚ ℚ E) h
    rw [map_one, decompositionRestrict_absoluteGlobalArtinMap_apply] at hr
    exact hprime (Additive.toMul.injective hr)
  · intro h
    apply hprime
    rw [IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local, localArtinAt_apply,
      h, map_one, ofMul_one]

end

/-- Joint sanity test for the global and local Artin maps and the coordinate
specialization over ℚ. A nontrivial local symbol is seen on an integral cover,
and there are nontrivial scalars invisible to every comparison. -/
theorem comparison_nonvacuous :
    let L := AlgebraicClosure (HorizontalField (AlgebraicClosure ℚ))
    ∃ (g₀ : Ground ℚ ℚ) (c₀ : CoherentGenerators g₀) (M₀ : IntegralModel c₀)
      (v : HeightOneSpectrum (𝓞 ℚ)) (a : (v.adicCompletion ℚ)ˣ)
      (σ : Field.absoluteGaloisGroup (v.adicCompletion ℚ)),
      letI : Algebra (HorizontalField ℚ) L := (horizontalRingHomFromGeneric c₀ L).toAlgebra
      QuotientGroup.mk σ = artinMap (v.adicCompletion ℚ) a ∧
      artin ℚ (eta _ (IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v a)) ≠ 1 ∧
      ∃ γ δ : Aut (horizontalFiberFunctor M₀ L),
        coordinateComparison M₀ L v γ = localReciprocity ℚ v (eta _ a) ∧
        coordinateComparison M₀ L v γ ≠ 1 ∧
        (integralPiToProd M₀ L δ).2 ≠ 1 ∧ ∀ w, coordinateComparison M₀ L w δ = 1 :=
  by
    classical
    let L := AlgebraicClosure (HorizontalField (AlgebraicClosure ℚ))
    obtain ⟨g₀, c₀, M₀, -⟩ := rational_perfectedDisc_nonvacuous
    obtain ⟨v, a, hglobal, hlocal⟩ := exists_rationalArtin_nontrivial
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap (v.adicCompletion ℚ) a)
    refine ⟨g₀, c₀, M₀, v, a, σ, hσ, hglobal, ?_⟩
    let : Algebra (HorizontalField ℚ) L := (horizontalRingHomFromGeneric c₀ L).toAlgebra
    let b := localReciprocity ℚ v (eta _ a)
    have hb : b ≠ 1 := (localReciprocity_apply ℚ v a).trans_ne hlocal
    let y := Function.update (fun w : HeightOneSpectrum (𝓞 ℚ) ↦
      (1 : Field.absoluteGaloisGroupAbelianization (w.adicCompletion ℚ))) v b
    obtain ⟨γ, hγ⟩ := geometricComparison_surjective M₀ L (coordinateComparison M₀ L)
      (coordinateComparison_apply M₀ L) y
    have hγv : coordinateComparison M₀ L v γ = b :=
      (congr_fun hγ v).trans (Function.update_self _ _ _)
    let K := (lambdaAll ℚ).toMonoidHom.ker
    have : Nontrivial K := lambdaAll_kernel_nontrivial ℚ
    obtain ⟨d, hd⟩ := exists_ne (1 : K)
    obtain ⟨δ, hδ⟩ := (integralPiToProd_spec M₀ L).1.2 (1, d.val)
    refine ⟨γ, δ, hγv, hγv.trans_ne hb, ?_, fun w ↦ ?_⟩
    · rw [hδ]
      exact fun h ↦ hd (Subtype.ext h)
    · apply (localReciprocity ℚ w).symm.injective
      rw [coordinateComparison_apply, hδ, ← lambdaAll_apply, map_one]
      exact congr_fun (MonoidHom.mem_ker.mp d.property) w

end Masullo.PartIV.Chapter1.ScalarGlobalCFT
