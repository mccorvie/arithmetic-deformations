module

public import Masullo.PartIV.Chapter1.UniversalCoversIntegral
public import Masullo.PartIV.Chapter1.UniversalCoversObstruction
public import Masullo.PartIV.Chapter1.UniversalCoversGeneric
public import Masullo.PartIV.Chapter1.UniversalCoversLocal
import Masullo.PartIV.Chapter1.UniversalCovers_Imports

/-! Complete (2026-12-13), §IV.1.10 and Chapter 1 Summary, pp. 407–408. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.UniversalCovers

open Masullo.ADIII NumberField CategoryTheory TauCeti
open scoped TensorProduct

open LocalCompletion LocalGlobalComparison ScalarGlobalCFT
open ProfiniteGrp.ProfiniteCompletion

section Puncture

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

/-- Paper: Complete IV.1.10.3, p. 407. The formal sum of a point and its inverse is
zero at every division coordinate. On a nonempty test this does not give a punctured point. -/
theorem deleted_sum (S : UniformTateTest (𝓞 H)) [Nontrivial S.carrier]
    (x : PuncturedTowerPoint M.action S) :
    letI : Algebra (𝓞 H) S.plus := S.plusRingHom.toAlgebra
    letI : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
    letI : CompleteSpace S.plus := S.completeSpace_plus
    letI : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
    let a : ℕ+ → M.law.TopNilpotentPoint S.plus := fun n ↦
      ⟨⟨x.coord n, S.mem_plus_of_isTopologicallyNilpotent (x.isTopologicallyNilpotent n)⟩,
        S.isTopologicallyNilpotent_plus (x.isTopologicallyNilpotent n)⟩
    ¬ ∃ y : PuncturedTowerPoint M.action S,
      ∀ n, y.coord n = (a n + -(a n)).val.val := by
  let _ : Algebra (𝓞 H) S.plus := S.plusRingHom.toAlgebra
  let _ := S.isUniformAddGroup_plus
  let _ := S.completeSpace_plus
  let _ := S.isLinearTopology_plus
  intro a
  rintro ⟨y, h⟩
  have hle : Ideal.span (Set.range y.coord) ≤ ⊥ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨n, rfl⟩
    rw [h, add_neg_cancel]
    exact (rfl : (0 : S.carrier) = 0)
  rw [y.punctured] at hle
  exact top_ne_bot (hle.antisymm bot_le)

/-- Paper: Complete IV.1.10.3, p. 408. A deck transformation over the tower fixes h. -/
theorem deck_fixes_parameter (Y : FiniteEtaleCover M) (δ : Aut Y) (U : TestOverX M) :
    δ.asIso.hom.app U (algebraMap U.test.carrier (Y.alg U).obj (U.pt.coord 1)) =
      algebraMap U.test.carrier (Y.alg U).obj (U.pt.coord 1) :=
  (δ.asIso.hom.app U).commutes _

/-- Paper: Complete IV.1.10.3, p. 408. In scalar descent a = b/n instead substitutes
[b] applied to the nth division. This is the comparison needed for coefficients. -/
theorem scalar_substitution (U : TestOverX M) (a : Fˣ) (b : 𝓞 F) (n : ℕ+)
    (h : algebraMap (𝓞 F) F b = (n : F) * (a : F)) :
    (a • U.pt).coord 1 = U.test.evalFormalEndo (M.action.act b)
      (U.pt.coord (n * 1)) (U.pt.isTopologicallyNilpotent (n * 1)) :=
  scalarAct_coord_of_mul_eq M U.test U.pt a h 1

/-- Paper: Complete IV.1.10.3, p. 408. Necessary comparison data on the pullbacks of a
module on the formal disc. The two algebra structures on the test ring evaluate h at x
and [a]x respectively. This records a requirement, without asserting descent. -/
@[expose] def ScalarComparisons (M : IntegralModel c) (N : Type) [AddCommGroup N]
    [Module (PowerSeries (𝓞 H)) N] : Prop :=
  ∀ (S : UniformTateTest (𝓞 H)) (x : PuncturedTowerPoint M.action S) (a : Fˣ)
    (ev ev' : PowerSeries (𝓞 H) →+* S.carrier),
    (∀ f, HasSum (fun m ↦ S.algebraMapB (PowerSeries.coeff m f) * x.coord 1 ^ m) (ev f)) →
    (∀ f, HasSum (fun m ↦ S.algebraMapB (PowerSeries.coeff m f) *
      (a • x).coord 1 ^ m) (ev' f)) →
    let pull := fun φ : PowerSeries (𝓞 H) →+* S.carrier ↦
      letI := φ.toAlgebra
      ModuleCat.of S.carrier (S.carrier ⊗[PowerSeries (𝓞 H)] N)
    Nonempty (pull ev ≅ pull ev')

/-- Paper: Complete IV.1.10.3, p. 408. A nonzero module with the comparison property. -/
theorem free_comparisons (M : IntegralModel c) :
    ScalarComparisons M (PowerSeries (𝓞 H)) := by
  intro S x a ev ev' _ _ pull
  let iso (φ : PowerSeries (𝓞 H) →+* S.carrier) : pull φ ≅ ModuleCat.of S.carrier S.carrier :=
    letI := φ.toAlgebra
    (Algebra.TensorProduct.rid (PowerSeries (𝓞 H)) S.carrier S.carrier).toLinearEquiv.toModuleIso
  exact ⟨iso ev ≪≫ (iso ev').symm⟩

/-- Paper: Complete IV.1.10.3, p. 408. The Frobenius substitution sends the disc about
a primitive pth root to the disc about 1. The prismatic comparison is recalled from
III.4.4.2.1. The resulting shtuka condition is Definition IV.2.1.2.1. -/
theorem frobenius_disc {K : Type} [NormedField K] [IsUltrametricDist K] (p : ℕ)
    (hp : p.Prime) (ζ : K) (hζ : IsPrimitiveRoot ζ p)
    (q : K) (hq : ‖q - ζ‖ < 1) : ‖q ^ p - 1‖ < 1 := by
  have hz : ‖ζ‖ ≤ 1 := by
    by_contra! h
    have h' := one_lt_pow₀ h hp.ne_zero
    rw [← norm_pow, hζ.pow_eq_one, norm_one] at h'
    exact (lt_irrefl _ h')
  have hq' : ‖q‖ ≤ 1 := by
    have h := (IsUltrametricDist.norm_add_le_max (q - ζ) ζ).trans (max_le hq.le hz)
    rwa [sub_add_cancel] at h
  have aux (n : ℕ) : ‖q ^ n - ζ ^ n‖ < 1 := by
    induction n with
    | zero => rw [pow_zero, pow_zero, sub_self, norm_zero]; exact zero_lt_one
    | succ n ih =>
      rw [show q ^ (n+1) - ζ ^ (n+1) =
        (q - ζ) * q ^ n + (q ^ n - ζ ^ n) * ζ by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
      · exact (mul_le_of_le_one_right (norm_nonneg _) (by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq')).trans_lt hq
      · exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ih
  simpa only [hζ.pow_eq_one] using aux p

end Puncture

section Summary

local notation "kQ" => AlgebraicClosure ℚ
local notation "OmegaQ" => AlgebraicClosure (HorizontalField kQ)
local notation "DhatQ" => completion (GrpCat.of ℚˣ)
local notation "Zhat" => completion (GrpCat.of (Multiplicative ℤ))

section

private theorem neg_subst_idealLog {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (h : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (idealLog c) = (n : ℚ)⁻¹) :
    -(idealLog c).subst (-PowerSeries.X : PowerSeries ℚ) = PowerSeries.log ℚ := by
  have hs : (idealLog c).subst (-PowerSeries.X : PowerSeries ℚ) =
      PowerSeries.rescale (-1 : ℚ) (idealLog c) := by
    rw [PowerSeries.rescale_eq_subst, neg_one_smul]
  rw [hs]
  ext n
  rw [map_neg, PowerSeries.coeff_rescale, PowerSeries.coeff_log]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, idealLog_constantCoeff]
    simp only [↓reduceIte, mul_zero, neg_zero]
  | succ k =>
    rw [h _ (Nat.succ_pos k), pow_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply,
      div_eq_mul_inv]
    ring

end

/-- Paper: Complete IV.1.10 Summary, p. 408. The positive principalizers give the
multiplicative formal group in the coordinate x = −h. Thus −ℓ(−h) = log(1+h). -/
theorem multiplicative_coordinate :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (_ : IntegralModel c),
      (∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) ∧
      groupSeries c = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 ∧
      -(idealLog c).subst (-PowerSeries.X : PowerSeries ℚ) = PowerSeries.log ℚ := by
  obtain ⟨g, c, hπ, _, _, _, hlog, hgroup⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  exact ⟨g, c, M, hπ, hgroup, neg_subst_idealLog hlog⟩

section

local notation "R₀" => 𝓞 ℚ

private theorem section_of_finite_etale (T : Type) [CommRing T] [Algebra R₀ T]
    [Algebra.Etale R₀ T] [Module.Finite R₀ T] [Module.FaithfullyFlat R₀ T] :
    Nonempty (T →ₐ[R₀] R₀) := by
  let : Nontrivial (kQ ⊗[R₀] T) :=
    (Algebra.TensorProduct.includeLeft_injective (R := R₀) (A := kQ) (S := R₀) (B := T)
      (FaithfulSMul.algebraMap_injective R₀ T)).nontrivial
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun kQ (kQ ⊗[R₀] T)
  have : Nonempty (Fin n) := by
    by_contra! h
    exact not_subsingleton (kQ ⊗[R₀] T) e.injective.subsingleton
  let f : kQ ⊗[R₀] T →ₐ[kQ] kQ :=
    (Pi.evalAlgHom kQ (fun _ : Fin n ↦ kQ) (Classical.choice inferInstance)).comp e.toAlgHom
  let j : T →ₐ[R₀] kQ ⊗[R₀] T := Algebra.TensorProduct.includeRight
  let φ : T →ₐ[R₀] kQ :=
    { f.toRingHom.comp j.toRingHom with
      commutes' := fun r ↦ by
        have h : j (algebraMap R₀ T r) =
            algebraMap kQ (kQ ⊗[R₀] T) (algebraMap R₀ kQ r) :=
          (RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
            (R := R₀) (A := kQ) (B := T)) r).symm
        exact (congrArg f h).trans (f.commutes _) }
  let C := φ.range
  let : Module.Finite R₀ C :=
    Module.Finite.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  let : Algebra.FormallyUnramified R₀ C :=
    Algebra.FormallyUnramified.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hR := (Module.Free.bijective_algebraMap_of_finrank_eq_one
    ((RingOfIntegers.rank ℚ).trans (Module.finrank_self ℚ))).2
  let : Algebra.FormallyUnramified ℤ R₀ :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId ℤ R₀) hR
  let : Algebra.FormallyUnramified ℤ C := .comp ℤ R₀ C
  let : Module.Finite ℤ C := Module.Finite.trans R₀ C
  have hUnramified : Algebra.Unramified ℤ C := ⟨inferInstance, inferInstance⟩
  have hC : Function.Bijective (algebraMap ℤ C) :=
    @bijective_algebraMap_int_of_finite_of_unramified C _ _ hUnramified _ _
  let eC := AlgEquiv.ofBijective (Algebra.ofId R₀ C) ⟨
    fun x y h ↦ (IsFractionRing.injective R₀ ℚ) ((algebraMap ℚ kQ).injective
      (congrArg (fun a : C ↦ a.val) h)), fun c ↦ by
      obtain ⟨z, rfl⟩ := hC.2 c
      exact ⟨algebraMap ℤ R₀ z, IsScalarTower.algebraMap_apply ℤ R₀ C z⟩⟩
  exact ⟨eC.symm.toAlgHom.comp φ.rangeRestrict⟩

private theorem split_finite_etale (S : Type) [CommRing S] [Algebra R₀ S]
    [Algebra.Etale R₀ S] [Module.Finite R₀ S] : Algebra.IsFiniteSplit R₀ S := by
  let : Module.Free R₀ S := Module.free_of_finite_type_torsion_free'
  obtain ⟨T, _, _, _, _, _, h⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale
    (S := S) (n := Module.finrank R₀ S) Module.rankAtStalk_eq_finrank_of_free
  obtain ⟨s⟩ := section_of_finite_etale T
  let : Algebra T R₀ := s.toRingHom.toAlgebra
  let : IsScalarTower R₀ T R₀ := IsScalarTower.of_algebraMap_eq fun x ↦ (s.commutes x).symm
  let := h
  let e : R₀ ⊗[T] (T ⊗[R₀] S) ≃ₐ[R₀] S :=
    (Algebra.TensorProduct.cancelBaseChange R₀ T R₀ R₀ S).trans (Algebra.TensorProduct.lid R₀ S)
  exact Algebra.IsFiniteSplit.of_algEquiv e

private theorem product_hom_is_eval {I : Type} [Finite I] (φ : (I → R₀) →ₐ[R₀] R₀) :
    ∃ i, φ = Pi.evalAlgHom R₀ (fun _ : I ↦ R₀) i := by
  let p : PrimeSpectrum (I → R₀) := ⟨RingHom.ker φ.toRingHom, Ideal.comap_isPrime _ _⟩
  obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq p
  refine ⟨i, AlgHom.ext fun x ↦ ?_⟩
  have hx : x - algebraMap R₀ (I → R₀) (x i) ∈ p.asIdeal := by
    rw [← hq]
    change x i - x i ∈ q.asIdeal
    rw [sub_self]
    exact q.asIdeal.zero_mem
  have he : φ (x - algebraMap R₀ (I → R₀) (x i)) = 0 := hx
  rw [map_sub, φ.commutes] at he
  exact sub_eq_zero.mp he

private def rationalProductCover : FintypeCat.{0} ⥤ (CommAlgCat.FiniteEtale.{0} R₀)ᵒᵖ where
  obj X := Opposite.op (CommAlgCat.FiniteEtale.of R₀ (X → R₀))
  map f := (CommAlgCat.FiniteEtale.ofHom
    (AlgHom.pi fun i ↦ Pi.evalAlgHom R₀ _ (f i))).op

private theorem rationalProductCover_isEquivalence : rationalProductCover.IsEquivalence := by
  classical
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro X Y f g hfg
    apply FintypeCat.hom_ext
    intro x
    by_contra h
    have hne : f x ≠ g x := h
    have he := congrArg (fun u : rationalProductCover.obj X ⟶ rationalProductCover.obj Y ↦
      u.unop.hom.hom (Function.update 0 (f x) 1) x) hfg
    change Function.update (0 : Y → R₀) (f x) 1 (f x) =
      Function.update (0 : Y → R₀) (f x) 1 (g x) at he
    exact one_ne_zero (by simpa only [Function.update_self, Function.update_of_ne hne.symm,
      Pi.zero_apply] using he)
  · intro X Y f
    have h (i : X) := product_hom_is_eval
      ((Pi.evalAlgHom R₀ (fun _ : X ↦ R₀) i).comp f.unop.hom.hom)
    choose a ha using h
    refine ⟨FintypeCat.homMk a, Quiver.Hom.unop_inj ?_⟩
    ext x
    funext i
    exact (AlgHom.congr_fun (ha i) x).symm
  · intro S
    have := split_finite_etale S.unop.obj
    obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun R₀ S.unop.obj
    exact ⟨FintypeCat.of (Fin n), ⟨(CommAlgCat.FiniteEtale.isoMk e).op⟩⟩

end

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete IV.1.10 Summary, p. 408. Over ℤ there is only the discrete rational
scalar action on finite sets. -/
theorem rational_integral :
    Nonempty (EquivariantFiniteEtaleCover M ≌ Action FintypeCat.{0} ℚˣ) := by
  let := gluing_integralQuotient_pullback_isEquivalence M
  let := rationalProductCover_isEquivalence
  exact ⟨(pullbackToQuotient M).asEquivalence.symm.trans
    (rationalProductCover.asEquivalence.symm.mapAction ℚˣ)⟩

/-- Paper: Complete IV.1.10 Summary, p. 408. Over ℚ the Galois action commutes with
the rational scalar action. -/
theorem rational_arithmetic :
    Nonempty (Aut (genericFiberFunctor ℚ ℚ ℚ OmegaQ) ≃ₜ*
      Gal(kQ/ℚ) × DhatQ) := by
  exact ⟨ContinuousMulEquiv.ofBijectiveOfCompact (arithPiToProd ℚ ℚ ℚ OmegaQ)
    (arithPiToProd ℚ ℚ ℚ OmegaQ).continuous (arithmetic_product (F := ℚ) (H := ℚ) OmegaQ).1⟩

section ScalarSheets

-- The coefficient comparison in IV.1.2.4.1 is needed over the base field itself,
-- whereas geomToArithPi_formula takes an intermediate field as its target.
private theorem sheet_eval_injective (A B I : Type) [Field A] [Field B] [Algebra A B] :
    Function.Injective (fun i : I ↦ (Algebra.ofId A B).comp (Pi.evalAlgHom A _ i)) := by
  classical
  intro i j h
  by_contra hij
  have he := DFunLike.congr_fun h (Function.update (0 : I → A) i 1)
  apply one_ne_zero (α := B)
  simpa only [AlgHom.comp_apply, Pi.evalAlgHom_apply, Function.update_self,
    Function.update_of_ne (Ne.symm hij), Pi.zero_apply, map_zero, map_one] using he

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {K : Type} [Field K] [Algebra F K] [Algebra H K] [IsScalarTower F H K]

private theorem sheet_scale_map (a : Fˣ) (x : HorizontalField H) :
    zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a)
        (HorizontalField.map (algebraMap H K) x) =
      HorizontalField.map (algebraMap H K)
        (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) x) := by
  have h : Units.map (algebraMap F K).toMonoidHom a =
      Units.map (algebraMap H K).toMonoidHom (Units.map (algebraMap F H).toMonoidHom a) :=
    Units.ext (IsScalarTower.algebraMap_apply F H K _)
  rw [h]
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  rw [zScaleEquiv_coeff]
  let i := algebraMap H K
  let b := Units.map (algebraMap F H).toMonoidHom a
  change ((Units.map i.toMonoidHom b ^ n : Kˣ) : K) *
      i ((HorizontalField.toLaurentSeries H x).coeff n) =
    i ((HorizontalField.toLaurentSeries H (zScaleEquiv b x)).coeff n)
  rw [zScaleEquiv_coeff, map_mul, ← map_zpow, Units.coe_map]
  rfl

-- Extend the sheetwise coefficient map to the tensor product.
private theorem sheet_cover_map (K : Type) [Field K] [Algebra F K] [Algebra H K]
    [IsScalarTower F H K] (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) :
    letI : Algebra (HorizontalField H) (HorizontalField K) :=
      (HorizontalField.map (algebraMap H K)).toAlgebra
    let E := scalarQuotientCover F H N
    let C := scalarQuotientCover F K N
    ∃ v : C ⟶ (genericCoverBaseChange F H K).obj E, ∀ x q,
      v.toAlgHom (1 ⊗ₜ[HorizontalField H] x) q = HorizontalField.map (algebraMap H K) (x q) := by
  let E := scalarQuotientCover F H N
  let C := scalarQuotientCover F K N
  let i := HorizontalField.map (algebraMap H K)
  let _ := i.toAlgebra
  let _ := ((algebraMap (HorizontalField K) C.alg.obj).comp i).toAlgebra
  have : IsScalarTower (HorizontalField H) (HorizontalField K) C.alg.obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let u : E.alg.obj →+* C.alg.obj :=
    RingHom.pi fun q : (GrpCat.of Fˣ) ⧸ N.toSubgroup ↦ i.comp (Pi.evalRingHom _ q)
  let w : E.alg.obj →ₐ[HorizontalField H] C.alg.obj := { u with commutes' := fun _ ↦ rfl }
  let f := Algebra.TensorProduct.liftEquivRight (HorizontalField H) (HorizontalField K)
    E.alg.obj C.alg.obj w
  have hf (r x) : f (r ⊗ₜ[HorizontalField H] x) = algebraMap (HorizontalField K) C.alg.obj r * u x :=
    Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
  have ha (a x) : C.act a (u x) = u (E.act a x) :=
    funext fun q ↦ sheet_scale_map F H (K := K) a (x (QuotientGroup.mk a * q))
  have hf1 (x) : f (1 ⊗ₜ[HorizontalField H] x) = u x := by rw [hf, map_one, one_mul]
  refine ⟨⟨f, fun a x ↦ ?_⟩, fun x q ↦ congrFun (hf1 x) q⟩
  change C.act a (f x) = f (genericBaseChangeAct F E a x)
  induction x using TensorProduct.inductionOn with
  | tmul r x => rw [genericBaseChangeAct_tmul, hf, hf, map_mul, C.act_algebraMap, ha]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

local notation "k" => AlgebraicClosure H
local notation "R" => HorizontalField (AlgebraicClosure H)

-- Naturality at the identity sheet compares the two scalar coordinates modulo N.
private theorem sheet_scalar_base_change [Algebra K (AlgebraicClosure H)]
    [IsScalarTower H K (AlgebraicClosure H)] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] (γ : Aut (genericFiberFunctor F H K Ω)) :
    genericPiToScalar F H H Ω (genericPiMap F H H K Ω γ) = genericPiToScalar F H K Ω γ := by
  let _ := (HorizontalField.map (algebraMap H K)).toAlgebra
  let _ : Algebra (HorizontalField H) Ω :=
    ((algebraMap R Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap R Ω).comp (HorizontalField.map (algebraMap K k))).toAlgebra
  apply Subtype.ext
  funext N
  let Q := (GrpCat.of Fˣ) ⧸ N.toSubgroup
  let E := scalarQuotientCover F H N
  let C := scalarQuotientCover F K N
  let φ (q : Q) : E.alg.obj →ₐ[HorizontalField H] Ω :=
    (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ q)
  let ψ (q : Q) : C.alg.obj →ₐ[HorizontalField K] Ω :=
    (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ q)
  obtain ⟨v, hv⟩ := sheet_cover_map F H K N
  let α := genericFiberBaseChangeIso F H H K Ω
  let T := genericFiberFunctor F H K Ω
  have he (q : Q) : α.inv.app E (T.map v (ψ q)) = φ q := by
    refine AlgHom.ext fun x ↦ ?_
    refine (congrArg (algebraMap (HorizontalField K) Ω) (hv x q)).trans ?_
    apply congrArg (algebraMap R Ω)
    apply (HorizontalField.toLaurentSeries _).injective
    ext n
    exact (IsScalarTower.algebraMap_apply H K k _).symm
  have hφ : α.hom.app E (φ 1) = T.map v (ψ 1) :=
    (FintypeCat.equivEquivIso.symm (α.app E)).eq_symm_apply.mp (he 1).symm
  apply sheet_eval_injective (HorizontalField H) Ω Q
  refine (genericPiToScalar_spec F H H Ω _ N).symm.trans ?_
  let D := (genericCoverBaseChange F H K).obj E
  change α.inv.app E (γ.asIso.hom.app D (α.hom.app E (φ 1))) = _
  rw [hφ]
  have hn := ConcreteCategory.congr_hom (γ.asIso.hom.naturality v) (ψ 1)
  exact (congrArg (α.inv.app E) hn).trans
    ((congrArg (fun y ↦ α.inv.app E (T.map v y))
      (genericPiToScalar_spec F H K Ω γ N)).trans (he _))

end ScalarSheets

/-- Paper: Complete IV.1.10 Summary, p. 408. Parameter inertia over the algebraic closure
is exactly the kernel on passage to the rational generic fibre. -/
theorem rational_inertia (r : CompatibleZRoots kQ OmegaQ) :
    (genericPiMap ℚ ℚ ℚ kQ OmegaQ).toMonoidHom.ker =
      (inertiaToGeomPi ℚ ℚ OmegaQ r).toMonoidHom.range := by
  rw [(geometric_deck OmegaQ r).2.2]
  ext γ
  let f := genericPiMap ℚ ℚ ℚ kQ OmegaQ
  have hGal : arithPiToGal ℚ ℚ ℚ OmegaQ (f γ) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← (iInf_arithPi_range_eq ℚ ℚ OmegaQ).2]
    exact ⟨γ, rfl⟩
  change f γ = 1 ↔ genericPiToScalar ℚ ℚ kQ OmegaQ γ = 1
  rw [← sheet_scalar_base_change ℚ ℚ γ]
  constructor
  · intro h
    exact (congrArg (genericPiToScalar ℚ ℚ ℚ OmegaQ) h).trans (map_one _)
  · intro h
    apply (arithmetic_product (F := ℚ) (H := ℚ) OmegaQ).1.injective
    rw [map_one]
    exact Prod.ext hGal h

/-- Paper: Complete IV.1.10 Summary, p. 408. The completed principal ideles are the
kernel of global reciprocity. -/
theorem rational_principal :
    Function.Injective (jHat ℚ) ∧ (jHat ℚ).toMonoidHom.range = (artin ℚ).toMonoidHom.ker := by
  obtain ⟨hi, h, _⟩ := signed_artin_exact ℚ
  refine ⟨fun _ _ he ↦ hi (congrArg (signSplit ℚ) he), ?_⟩
  ext x
  have hx := SetLike.ext_iff.mp h (signSplit ℚ x)
  change (∃ d, signSplit ℚ (jHat ℚ d) = signSplit ℚ x) ↔
    artin ℚ ((signSplit ℚ).symm (signSplit ℚ x)) = 1 at hx
  rw [ContinuousMulEquiv.symm_apply_apply] at hx
  constructor
  · rintro ⟨d, rfl⟩
    exact hx.mp ⟨d, rfl⟩
  · intro h
    obtain ⟨d, hd⟩ := hx.mpr h
    exact ⟨d, (signSplit ℚ).injective hd⟩

variable {M} {D : Place g} {A : ClosureData D} {p : Points M A} (e : Pinned p)

local notation "Qp" => D.v.adicCompletion ℚ
local notation "Gp" => Gal(AlgebraicClosure Qp / Qp)

/-- Paper: Complete IV.1.10 Summary, p. 408. The three continuous scalar quotients at p,
using the degree isomorphism on the closed fibre. -/
theorem rational_local (e : Pinned p) (w : D.w.w = D.v) :
    Nonempty (Aut p.integralFiber ≃ₜ* Gp × Zhat) ∧
    Nonempty (Aut p.η ≃ₜ* Gp × Gp) ∧ Nonempty (Aut p.pc.fiber ≃ₜ* Gp) := by
  refine ⟨⟨e.overV.trans ((ContinuousMulEquiv.refl _).prodCongr (degree D))⟩, ?_, ⟨e.overC⟩⟩
  have h' := e.overK
  rw [w] at h'
  exact ⟨h'⟩

/-- Paper: Complete IV.1.10 Summary, p. 408. The geometric action on continuous scalar
covers is inverse local reciprocity. -/
theorem rational_geometric_action (σ : Gp) :
    thetaC p (e.overC.symm σ) = (localReciprocity ℚ D.v).symm (ab σ) :=
  scalar_geometric_generic e σ

/-- Paper: Complete IV.1.10 Summary, p. 408. Project the completed principal idele to p,
then apply local Artin. -/
theorem rational_local_artin (γ : Aut (globalFiber M OmegaQ)) :
    reverseMap OmegaQ e γ = localReciprocity ℚ D.v
      (rho ℚ (jHat ℚ (globalCoordinates M OmegaQ γ).2) D.v) := by
  rw [reverseMap_artin, ← lambdaAll_apply]
  rfl

section

private theorem finite_scalar_quotient {G : Type} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] (χ : DhatQ →ₜ* G) (hs : Function.Surjective χ) :
    ∃ (U : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ)) (j : (ℚˣ ⧸ U.toSubgroup) ≃* G),
      ∀ d, j (project U d) = χ d := by
  let χ₀ := χ.toMonoidHom.comp (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of ℚˣ)).hom
  have hd : DenseRange χ₀ :=
    hs.denseRange.comp (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of ℚˣ))
      χ.continuous
  have hs₀ : Function.Surjective χ₀ := fun x ↦ by
    obtain ⟨d, hd⟩ := hd.exists_mem_open (isOpen_discrete {x}) (Set.singleton_nonempty x)
    exact ⟨d, Set.mem_singleton_iff.mp hd⟩
  have : χ₀.ker.FiniteIndex := Subgroup.finiteIndex_ker χ₀
  let U : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ) := FiniteIndexNormalSubgroup.ofSubgroup χ₀.ker
  let j : (ℚˣ ⧸ U.toSubgroup) ≃* G := QuotientGroup.quotientKerEquivOfSurjective (φ := χ₀) hs₀
  have hc : Continuous (fun d ↦ j (project U d)) := by
    let : TopologicalSpace (ℚˣ ⧸ U.toSubgroup) := ⊥
    let : DiscreteTopology (ℚˣ ⧸ U.toSubgroup) := ⟨rfl⟩
    have h : Continuous (project U) :=
      (ProfiniteCompletion.continuous_coordinateHom ℚˣ U).congr fun d ↦
        ProfiniteCompletion.coordinateHom_apply ℚˣ U d
    exact (continuous_of_discreteTopology (f := j)).comp h
  refine ⟨U, j, congrFun ((ProfiniteGrp.ProfiniteCompletion.denseRange
    (G := GrpCat.of ℚˣ)).equalizer hc χ.continuous ?_)⟩
  exact funext fun _ ↦ rfl

private theorem unramified_quadratic (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    ∃ L : FiniteGaloisIntermediateField (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)),
      Nat.card Gal(L / v.adicCompletion ℚ) = 2 := by
  let L := unramifiedExtension (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) 2
  exact ⟨⟨L⟩, natCard_algEquiv_unramifiedExtension (by decide : (2 : ℕ) ≠ 0)⟩

end

/-- Paper: Complete IV.1.10.3, p. 407. A nontrivial matching condition already occurs
on two quadratic quotients. Use the unramified quadratic on G_E and valuation parity
on the rational scalars, so that only two of the four sheets are in the pointed orbit. -/
theorem smaller_orbit (T : Table e) :
    ∃ (L : FiniteGaloisIntermediateField Qp (AlgebraicClosure Qp))
      (U : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ)),
      let q := (AlgEquiv.restrictNormalHom L).comp e.overC.toMulEquiv.toMonoidHom
      Nat.card Gal(L/Qp) = 2 ∧ Nat.card (ℚˣ ⧸ U.toSubgroup) = 2 ∧
      Nat.card (Intermediate.paired p .geom q U).range = 2 ∧
      Nonempty (Intermediate.Component p .geom (T.V₁ L).geometric.regular U) := by
  obtain ⟨L, hL⟩ := unramified_quadratic D.v
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic Gal(L/Qp) := isCyclic_of_prime_card hL
  let : CommGroup Gal(L/Qp) := IsCyclic.commGroup
  let r : Gp →ₜ* Gal(L/Qp) := ⟨AlgEquiv.restrictNormalHom L,
    InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField⟩
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure Qp)
  let q := r.toMonoidHom.comp e.overC.toMulEquiv.toMonoidHom
  let f := (TopologicalAbelianization.lift r).comp
    (thetaAb e.toCoordinates).symm.toContinuousMonoidHom
  have hf (a : Aut p.pc.fiber) : f (thetaC p a) = q a := by
    rw [← thetaAb_apply e.toCoordinates a]
    exact ((congrArg (TopologicalAbelianization.lift r)
      ((thetaAb e.toCoordinates).symm_apply_apply (ab (e.overC a))))).trans
        (TopologicalAbelianization.lift_mk r _)
  have hq : Function.Surjective q := hr.comp e.overC.surjective
  have hfs : Function.Surjective f := fun y ↦ by
    obtain ⟨a, rfl⟩ := hq y
    exact ⟨thetaC p a, hf a⟩
  obtain ⟨U, j, hj⟩ := finite_scalar_quotient (f.comp (lambdaV ℚ D.v))
    (hfs.comp (lambdaV_surjective D.v))
  let J := (Intermediate.paired p .geom q U).range
  have he (z : J) : z.val.1 = j z.val.2 := by
    obtain ⟨x, hx⟩ := z.property
    have h := (IntermediateQuotient.mem_middle p .geom x.val).mp x.property
    change thetaC p x.val.1 = lambdaV ℚ D.v x.val.2 at h
    rw [← hx]
    exact (hf _).symm.trans ((congrArg f h).trans (hj _).symm)
  have hb : Function.Bijective (fun z : J ↦ z.val.1) := by
    constructor
    · intro x y h
      exact Subtype.ext (Prod.ext h (j.injective ((he x).symm.trans (h.trans (he y)))))
    · intro b
      obtain ⟨a, rfl⟩ := hq b
      obtain ⟨d, hd⟩ := lambdaV_surjective D.v (thetaC p a)
      have hx : (a, d) ∈ IntermediateQuotient.middle p .geom :=
        (IntermediateQuotient.mem_middle p .geom (a, d)).mpr hd.symm
      let x : IntermediateQuotient.middle p .geom := ⟨(a, d), hx⟩
      exact ⟨⟨(Intermediate.paired p .geom q U) x, ⟨x, rfl⟩⟩, rfl⟩
  refine ⟨L, U, hL, (Nat.card_congr j.toEquiv).trans hL,
    (Nat.card_congr (Equiv.ofBijective _ hb)).trans hL, ?_⟩
  obtain ⟨C⟩ := Intermediate.components_exist p .geom (fun L ↦ (T.V₁ L).geometric.regular)
    (by intro h; cases h)
  exact ⟨C L U⟩

/-- Paper: Complete IV.1.10.1.2, p. 405. The terminal sheaf receives a map from the
limit, giving an instance of the descent condition. -/
theorem terminal_witness (M : IntegralModel c) :
    Nonempty (FromLimit M ((Functor.const (UniformTateTest (𝓞 ℚ))).obj PUnit.{1})) :=
  ⟨{ app := fun _ _ _ ↦ PUnit.unit
     natural := fun _ _ _ _ _ _ _ ↦ rfl
     descent := fun _ _ _ _ ↦ rfl }⟩

section

private theorem primitive_inertia_coordinate (n : ℕ+) :
    ∃ ζ : ParameterInertia ℚ, IsPrimitiveRoot ((ζ.coord n : kQˣ) : kQ) n := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot kQ (n : ℕ)
  let b : ℕ → kQ := Nat.rec ω fun j x ↦
    (IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos j)).choose
  have step (j : ℕ) : b (j + 1) ^ (j + 1) = b j :=
    (IsAlgClosed.exists_pow_nat_eq (b j) (Nat.succ_pos j)).choose_spec
  let c (m : ℕ+) := b m ^ ((m : ℕ).factorial / (m : ℕ))
  have stable (m : ℕ+) (j : ℕ) (hj : (m : ℕ) ≤ j) :
      b j ^ (j.factorial / (m : ℕ)) = c m := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.dvd_factorial m.pos hj),
        pow_mul, step, ih]
  have hc (m r : ℕ+) : c (m * r) ^ (r : ℕ) = c m := by
    let j : ℕ := (m : ℕ) * (r : ℕ)
    have hj : (m : ℕ) ≤ j := Nat.le_mul_of_pos_right _ r.pos
    have he : (j.factorial / j) * (r : ℕ) = j.factorial / (m : ℕ) := by
      calc
        _ = (j * (j.factorial / j)) / (m : ℕ) := by
          change _ = (((m : ℕ) * (r : ℕ)) * (j.factorial / j)) / (m : ℕ)
          rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ m.pos, Nat.mul_comm]
        _ = _ := by rw [Nat.mul_div_cancel' (Nat.dvd_factorial (show 0 < j from (m * r).pos) le_rfl)]
    exact (pow_mul _ _ _).symm.trans ((congrArg (b j ^ ·) he).trans (stable m j hj))
  have hpow (m : ℕ+) : c m ^ (m : ℕ) = ω := by
    have h := hc 1 m
    rw [one_mul] at h
    exact h.trans (step 0)
  have hm (m : ℕ+) : (c m ^ (n : ℕ)) ^ (m : ℕ) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hpow, hω.pow_eq_one]
  let ζ : ParameterInertia ℚ :=
    { coord := fun m ↦ ⟨Units.mk0 _ (fun h ↦ by
          have hz := hm m
          rw [h, zero_pow m.ne_zero] at hz
          exact zero_ne_one hz),
        (mem_rootsOfUnity _ _).mpr (Units.ext (hm m))⟩
      compat := fun m r ↦ Units.ext (by
        change (c (m * r) ^ (n : ℕ)) ^ (r : ℕ) = c m ^ (n : ℕ)
        rw [← pow_mul, Nat.mul_comm, pow_mul, hc]) }
  refine ⟨ζ, ?_⟩
  change IsPrimitiveRoot (c n ^ (n : ℕ)) n
  rwa [hpow]

private theorem ramification_degree_eq {j : GeometricIndex ℚ ℚ}
    (χ ψ : Ramification j) : χ.n = ψ.n := by
  have divides (χ ψ : Ramification j) : (ψ.n : ℕ) ∣ (χ.n : ℕ) := by
    obtain ⟨ζ, hζ⟩ := primitive_inertia_coordinate ψ.n
    let f : ParameterInertia ℚ →* rootsOfUnity (ψ.n : ℕ) kQ :=
      { toFun := fun a ↦ a.coord ψ.n, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    obtain ⟨y, hy⟩ := (ψ.intersection _).mp ((χ.intersection _).mpr ⟨ζ, rfl⟩)
    have h := (map_pow f ζ (χ.n : ℕ)).symm.trans
      ((congrArg f hy.symm).trans (map_pow f y (ψ.n : ℕ)))
    have hu := congrArg (fun u : rootsOfUnity (ψ.n : ℕ) kQ ↦ ((u : kQˣ) : kQ)) h
    change ((ζ.coord ψ.n : kQˣ) : kQ) ^ (χ.n : ℕ) =
      ((y.coord ψ.n : kQˣ) : kQ) ^ (ψ.n : ℕ) at hu
    have hy₁ : ((y.coord ψ.n : kQˣ) : kQ) ^ (ψ.n : ℕ) = 1 :=
      congrArg Units.val ((mem_rootsOfUnity _ _).mp (y.coord ψ.n).property)
    exact (hζ.pow_eq_one_iff_dvd _).mp (hu.trans hy₁)
  exact Subtype.ext (Nat.dvd_antisymm (divides ψ χ) (divides χ ψ))

private theorem rational_model_at_two :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c) (D : Place g),
      D.w.p = 2 ∧ D.q = 2 ∧ D.w.w = D.v ∧
      (series D M D.π).map (IsLocalRing.residue _) = PowerSeries.X ^ D.q ∧
      -(idealLog c).subst (-PowerSeries.X : PowerSeries ℚ) = PowerSeries.log ℚ := by
  obtain ⟨g, c, v, s, M, hc, hv, hlog, _⟩ := rationalDivisionWitness
  have hπ : c.pi v = 2 := by rw [hc, hv, Nat.cast_ofNat]
  have hprime : Irreducible (2 : v.adicCompletionIntegers ℚ) := by
    simpa only [hπ, map_ofNat] using primeGenerator_uniformizer c s.liesOver
  have hm : (2 : 𝓞 ℚ) ∈ v.asIdeal := by
    by_contra h
    exact hprime.not_isUnit ((v.isUnit_natCast_adicCompletionIntegers_iff 2).mpr h)
  let w : ChartPlace ℚ :=
    ⟨v, 2, Nat.prime_two, hm, 2, v.valued_algebraMap_eq_exp_neg_one_of_irreducible hprime⟩
  let D : Place g := ⟨v, w, s, 2, hprime, map_ofNat s.intMap 2⟩
  have hxi : xiInteger c D = 2 := by
    have he := xiInteger_spec c D
    have hσ : g.sigma (primeIdeal D.v) = 1 := Subsingleton.elim _ _
    change xiInteger c D = _ at he
    dsimp only [normParameter] at he
    rw [hσ, orderOf_one, Finset.prod_range_one, pow_zero] at he
    exact he.trans ((RingOfIntegers.coe_injective (K := ℚ) rfl).trans hπ)
  have hs : series D M D.π = localDiscMap D.w.w (M.action.act 2).toPowerSeries := by
    simpa only [map_ofNat, series, show D.π = 2 from rfl] using
      (completedAction_spec D M).1 (2 : 𝓞 ℚ)
  have hred := xi_reduction c D M
  rw [hxi, PowerSeries.map_comp, RingHom.comp_apply] at hred
  refine ⟨g, c, M, D, rfl, hv, rfl, ?_, neg_subst_idealLog
    (fun n hn ↦ hlog ⟨n, hn⟩)⟩
  rw [hs, localDiscMap, hred]
  exact congrArg (fun n : ℕ ↦ PowerSeries.X ^ n) D.q_spec.2.1.symm

private theorem generic_divisions_linear {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (n : ℕ+) :
    ((HorizontalField.toLaurentSeries (maximalUnramifiedExtension ℚ))
      ((genericPoint M (maximalUnramifiedExtension ℚ)).coord n)).coeff ((1 : ℕ) : ℤ) =
        algebraMap ℚ (maximalUnramifiedExtension ℚ) ((n : ℚ)⁻¹) := by
  let u : IsUnit (PowerSeries.coeff 1 (idealLog c)) := (idealLog_linear c) ▸ isUnit_one
  have hu : u.unit = 1 := Units.ext (u.unit_spec.trans (idealLog_linear c))
  have h0 : (PowerSeries.constantCoeff (((n : ℚ)⁻¹) • (PowerSeries.X : PowerSeries ℚ))) = 0 := by
    rw [PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_X, smul_zero]
  rw [genericPoint_coord, ofPowerSeries_coeff_nat (m := 1), PowerSeries.coeff_map,
    genericCoordSeries, PowerSeries.coeff_one_subst h0, PowerSeries.coeff_one_substInvOfIsUnit]
  change algebraMap ℚ _ (algebraMap ℚ ℚ (↑u.unit⁻¹) *
    PowerSeries.coeff 1 (((n : ℚ)⁻¹) • PowerSeries.X)) = _
  rw [hu, inv_one, Units.val_one, map_one, one_mul, PowerSeries.coeff_smul,
    PowerSeries.coeff_one_X, smul_eq_mul, mul_one]

private theorem rational_integral_system {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) :
    letI := (horizontalRingHomFromGeneric c OmegaQ).toAlgebra
    Nonempty (IntegralSystem M OmegaQ
      ((algebraMap (HorizontalField kQ) OmegaQ).comp (algebraMap kQ (HorizontalField kQ)))) := by
  let : Algebra (HorizontalField ℚ) OmegaQ := (horizontalRingHomFromGeneric c OmegaQ).toAlgebra
  apply integral_exists
  intro x
  change _ = horizontalRingHomFromGeneric c OmegaQ (algebraMap ℚ (HorizontalField ℚ) x)
  rw [horizontalRingHomFromGeneric, RingHom.comp_apply]
  change _ = ((algebraMap (HorizontalField kQ) OmegaQ).comp
    (HorizontalField.map (algebraMap ℚ kQ)))
      ((horizontalLogEquiv c).symm (algebraMap ℚ (HorizontalField ℚ) x))
  rw [(horizontalLogEquiv c).symm.commutes, RingHom.comp_apply]
  apply congrArg (algebraMap (HorizontalField kQ) OmegaQ)
  apply (HorizontalField.toLaurentSeries kQ).injective
  change HahnSeries.ofPowerSeries ℤ kQ (PowerSeries.C (algebraMap ℚ kQ x)) =
    (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C x)).map (algebraMap ℚ kQ)
  rw [HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C]
  ext n
  by_cases h : n = 0
  · subst n
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.map_coeff]
  · simp only [HahnSeries.C_apply, HahnSeries.map_coeff, HahnSeries.coeff_single_of_ne h,
      map_zero]

end

/-- Paper: Complete IV.1.10 Summary, p. 408. Joint example over the rationals at 2.
The test point has distinct divisions, a cubic level has nontrivial inertia, and the
geometric local group has a nontrivial finite quotient. -/
theorem rational_universal_witness :
    ∃ (g₀ : Ground ℚ ℚ) (c₀ : CoherentGenerators g₀) (M₀ : IntegralModel c₀)
      (D₀ : Place g₀) (A₀ : ClosureData D₀) (p₀ : Points M₀ A₀) (e₀ : Pinned p₀)
      (T : Table e₀) (B : DivisionFields A₀) (W : Test ℚ ℚ) (a : Scaling W)
      (y : Atlas M₀ W.S (LocallyConstant DhatQ (𝓞 (maximalUnramifiedExtension ℚ))))
      (r : CompatibleZRoots kQ OmegaQ) (j : GeometricIndex ℚ ℚ)
      (G : Geometric OmegaQ r j),
      D₀.w.p = 2 ∧ D₀.q = 2 ∧ D₀.w.w = D₀.v ∧
      (series D₀ M₀ D₀.π).map (IsLocalRing.residue _) = PowerSeries.X ^ D₀.q ∧
      -(idealLog c₀).subst (-PowerSeries.X : PowerSeries ℚ) = PowerSeries.log ℚ ∧
      y.x.coord 1 ≠ 0 ∧ y.x.coord 1 ≠ y.x.coord 2 ∧
      (∀ d, y.x.map (a.pull d) = (descend W.S d y).x) ∧
      G.χ.n = 3 ∧
      (∃ L, Nonempty (SpecialAlgebra B L) ∧
        1 < Nat.card (p₀.pc.fiber.obj (T.V₁ L).geometric.X.cover)) ∧
      Nonempty (∀ i : Index ℚ ℚ, Arithmetic OmegaQ i) ∧
      (letI := (horizontalRingHomFromGeneric c₀ OmegaQ).toAlgebra
       Nonempty (IntegralSystem M₀ OmegaQ
         ((algebraMap (HorizontalField kQ) OmegaQ).comp (algebraMap kQ (HorizontalField kQ))))) := by
  obtain ⟨g, c, M, D, hp, hq, hw, hstd, hlog⟩ := rational_model_at_two
  obtain ⟨A⟩ := closureData_nonempty D
  obtain ⟨p⟩ := points_nonempty M A
  obtain ⟨e⟩ := pinned_nonempty p
  obtain ⟨T⟩ := table_exists e
  obtain ⟨B⟩ := division_fields_exist A
  obtain ⟨W⟩ := test_nonempty (F := ℚ) (H := ℚ)
  obtain ⟨a⟩ := scaling_exists W
  obtain ⟨y, hy, _, hdescent⟩ := test_map M W a
  obtain ⟨r⟩ := exists_compatibleZRoots kQ OmegaQ
  obtain ⟨j, χ, hn, _⟩ := cubic_witness
  obtain ⟨system⟩ := geometric_exists (F := ℚ) (H := ℚ) OmegaQ r
  let G := system j
  let K := maximalUnramifiedExtension ℚ
  let f (x : W.S.carrier) : K := (HorizontalField.toLaurentSeries K (W.read x 1)).coeff 1
  have hf (n : ℕ+) : f (y.x.coord n) = algebraMap ℚ K ((n : ℚ)⁻¹) := by
    dsimp only [f]
    rw [hy]
    exact generic_divisions_linear M n
  have hf₀ : f 0 = 0 := by simp only [f, map_zero, zero_apply, HahnSeries.coeff_zero]
  refine ⟨g, c, M, D, A, p, e, T, B, W, a, y, r, j, G,
    hp, hq, hw, hstd, hlog, ?_, ?_, fun d ↦ (hdescent d).1,
    (ramification_degree_eq G.χ.toRamification χ.toRamification).trans hn,
    ?_, arithmetic_exists OmegaQ, ?_⟩
  · intro hz
    have h := (hf 1).symm.trans ((congrArg f hz).trans hf₀)
    have hzero := (algebraMap ℚ K).injective (h.trans (map_zero _).symm)
    norm_num at hzero
  · intro hz
    have h := (hf 1).symm.trans ((congrArg f hz).trans (hf 2))
    have hr := (algebraMap ℚ K).injective h
    norm_num at hr
  · obtain ⟨L, hL⟩ := unramified_quadratic D.v
    obtain ⟨S, _⟩ := special_finite B L
    refine ⟨L, ⟨S⟩, ?_⟩
    rw [(norm_degree T L).1, ← IsGalois.card_aut_eq_finrank, hL]
    decide
  · exact rational_integral_system M

end Summary

end Masullo.PartIV.Chapter1.UniversalCovers
