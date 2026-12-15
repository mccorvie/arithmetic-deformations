module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Naturality
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Functoriality
import Masullo.PartI.Chapter1.TaylorModel.BaseResolution
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Unit
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! §§I.1.6.4 and I.3.2.1. Natural degree-zero classes on the two affine diagrams. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine Masullo.ADII.Higher
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "t₀" => algebraMap S Sh h
local notation "SmoothZ" => smoothRings.FullSubcategory

section Residue

open scoped Pointwise
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

/-- The first factorial quotient maps to the ordinary special fibre. -/
private def stageResidue {R : Type} [CommRing R] [Algebra S R] {n : ℕ}
    (U : ToricPresentation n R) : coefficient U →+* R ⧸ Ideal.span {algebraMap S R h} := by
  let B := U.toPresentation
  let X := OrderRing.localD B ⟨n, ⟨AlgEquiv.refl⟩⟩
  let H := X.HSystem
  let f := B.specialAug.comp X.rho
  have hkill (x) (hx : x ∈ H.level 1) : f x = 0 := by
    have hx' : X.rho x ∈ (pdSystem B.specialEnvelope.object.dividedPowers).level 1 := hx.2
    have hm : X.rho x ∈ B.specialEnvelope.object.ideal := by
      change X.rho x ∈ ((1 : ℕ).factorial : B.specialEnvelope.object) •
        B.specialEnvelope.object.dividedPowers.pdFiltration 1 at hx'
      rwa [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one] at hx'
    exact RingHom.mem_ker.mp (B.specialAug_spec.2 hm)
  let proj := (Pi.evalRingHom (fun m => _ ⧸ H.level m) 1).comp H.limit.subtype
  exact (Ideal.quotEquivOfEq (pow_one _)).toRingHom.comp
    ((Ideal.Quotient.lift (H.level 1) f hkill).comp proj)

private theorem stageResidue_polynomial {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) (x : P[n]) :
    stageResidue D (D.polynomial x) = Ideal.Quotient.mk _ (D.ε x) := by
  let B := completed (D.toAmbient.Bf D.J)
  have ha : D.localAugmentation poly (algebraMap P[n] B x) =
      Ideal.Quotient.mk _ (D.ε x) := by
    obtain ⟨E, hE⟩ := D.toPresentation.localRho_factors poly
    change D.specialAug (D.localRho poly (algebraMap P[n] B x)) = _
    rw [hE, RingHom.comp_apply]
    have he : E.toRingEquiv.toRingHom (reduction B 1 (algebraMap P[n] B x)) =
        algebraMap P[n] D.C x := E.commutes x
    exact (congrArg D.specialAug he).trans (RingHom.congr_fun D.specialAug_spec.1 x)
  exact (congrArg (Ideal.quotEquivOfEq (pow_one (Ideal.span {algebraMap S T h}))) ha).trans rfl

private theorem completedScalar_of {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) (p : S) :
    algebraMap Sh (coefficient D) (algebraMap S Sh p) =
      D.polynomial (algebraMap S P[n] p) := by
  let B := D.toAmbient.Bf D.J
  let Y := OrderRing.localD D.toPresentation poly
  let f := ((algebraMap P[n] B).comp (algebraMap S P[n])).toIntAlgHom
  have hf : Ideal.span {h} ≤ (Ideal.span {parameter B}).comap f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))
  have he := AdicCompletion.mapₐ_of f hf p
  exact (congrArg Y.HSystem.of he).trans
    (congrArg Y.HSystem.of ((toCompletion B).commutes (algebraMap S P[n] p)))

private lemma stage_nondivisible {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) [Nontrivial (T ⧸ Ideal.span {algebraMap S T h})]
    (x : coefficient D) : t₀ • x ≠ 1 := by
  intro h1
  rw [Algebra.smul_def, completedScalar_of] at h1
  have he : stageResidue D (D.polynomial (algebraMap S P[n] h)) * stageResidue D x = 1 :=
    (map_mul (stageResidue D) _ x).symm.trans ((congrArg (stageResidue D) h1).trans (map_one _))
  rw [stageResidue_polynomial, AlgHom.commutes,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul] at he
  exact zero_ne_one he

/-- Divisibility in the filtered colimit would already hold at a finite stage. -/
private lemma common_nondivisible (A : SmoothZ) [Nontrivial A.obj]
    (z : (common A).obj ⦋0⦌) : t₀ • z ≠ 1 := by
  let := generatingSets_filtered A
  let F := stages A ⋙ (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋0⦌
  let c : Cocone F := ((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋0⦌).mapCocone
    (colimit.cocone (stages A))
  let hc : IsColimit c := isColimitOfPreserves _ (colimit.isColimit (stages A))
  obtain ⟨V, x, rfl⟩ := Concrete.isColimit_exists_rep F hc z
  intro hz
  have hrep : c.ι.app V (t₀ • x) = c.ι.app V (1 : F.obj V) :=
    ((c.ι.app V).hom.toLinearMap.map_smul t₀ x).trans (hz.trans (map_one (c.ι.app V).hom).symm)
  obtain ⟨W, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq F hc _ _ hrep
  have he : t₀ • (F.map f).hom x = 1 :=
    ((F.map f).hom.toLinearMap.map_smul t₀ x).symm.trans (hfg.trans (map_one (F.map g).hom))
  have := (fiberEquiv A).toRingHom.domain_nontrivial
  exact stage_nondivisible ((stage A W).blocks 0) _ he

end Residue

section DegreeZero

variable {B : Type} [CommRing B]
variable {K L : CochainComplex (ModuleCat.{0} B) ℕ}

private def value (K : CochainComplex (ModuleCat.{0} B) ℕ) :
    K.homology 0 ⟶ K.X 0 := K.isoHomologyπ₀.inv ≫ K.iCycles 0

private lemma value_injective : Function.Injective (value K) :=
  (ModuleCat.mono_iff_injective _).mp (mono_comp K.isoHomologyπ₀.inv (K.iCycles 0))

private lemma value_closed (x : K.homology 0) : K.d 0 1 (value K x) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d 0 1) (K.isoHomologyπ₀.inv x)

private lemma value_map (f : K ⟶ L) (x : K.homology 0) :
    value L (homologyMap f 0 x) = f.f 0 (value K x) := by
  have e : homologyMap f 0 ≫ value L = value K ≫ f.f 0 := by
    rw [value, ← Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality,
      Category.assoc, cyclesMap_i, value, Category.assoc]
  exact ConcreteCategory.congr_hom e x

private lemma value_rep {x : K.X 0} (hx : K.d 0 1 x = 0) :
    ∃ y, value K y = x := by
  have hx' : x ∈ (K.sc 0).g.hom.ker := by
    change K.d 0 ((ComplexShape.up ℕ).next 0) x = 0
    rw [CochainComplex.next]
    exact hx
  let z := (K.sc 0).moduleCatCyclesIso.inv ⟨x, hx'⟩
  refine ⟨K.isoHomologyπ₀.hom z, ?_⟩
  have he : K.isoHomologyπ₀.hom ≫ value K = K.iCycles 0 := K.isoHomologyπ₀.hom_inv_id_assoc _
  exact (ConcreteCategory.congr_hom he z).trans
    (ConcreteCategory.congr_hom (K.sc 0).moduleCatCyclesIso_inv_iCycles ⟨x, hx'⟩)

private lemma not_all_divisible (A : SmoothZ) [Nontrivial A.obj] :
    ¬ ∀ x : (cochains.obj A).homology 0, ∃ y, x = t₀ • y := by
  let u : (cochains.obj A).X 0 := ⟨1, Submodule.mem_top⟩
  have hu : (cochains.obj A).d 0 1 u = 0 := by
    apply Subtype.ext
    change ∑ i : Fin 2, (-1 : ℤ) ^ i.val • (common A).map (SimplexCategory.δ i) 1 = 0
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
      map_one, neg_one_zsmul, add_neg_cancel]
  obtain ⟨x, hx⟩ := value_rep hu
  intro hdiv
  obtain ⟨y, rfl⟩ := hdiv x
  rw [map_smul] at hx
  exact common_nondivisible A (value _ y).val (congrArg Subtype.val hx)

end DegreeZero

section Transport

attribute [local instance] HasDerivedCategory.standard

private def algebraAt {M : DiscreteModel} (T : Totalization M) :=
  algebraFunctor T ⋙ IAlgebra.presentation.functor

private theorem unitComparison {M : DiscreteModel} (T : Totalization M) :
    Nonempty ((algebraFunctor T ⋙ IAlgebra.underlying) ⋙
      homologyFunctor (ModuleCat.{0} Sh) (.up ℤ) 0 ≅
      cochains ⋙ homologyFunctor (ModuleCat.{0} Sh) (.up ℕ) 0) := by
  obtain ⟨e⟩ := underlying_comparison T
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0
  let b := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0
  let a : ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙
      homologyFunctor _ _ 0 ≅ homologyFunctor _ _ 0 :=
    NatIso.ofComponents
      (fun K => K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl)
      (fun f => extendHomologyIso_hom_naturality f _ rfl)
  exact ⟨Functor.isoWhiskerLeft (algebraFunctor T ⋙ IAlgebra.underlying) b.symm ≪≫
    Functor.isoWhiskerRight e H ≪≫
    Functor.isoWhiskerLeft (cochains ⋙ ComplexShape.embeddingUpNat.extendFunctor _) b ≪≫
    Functor.isoWhiskerLeft cochains a⟩

private lemma natural_unit {M : DiscreteModel} (T : Totalization M) :
    ∃ x : ∀ A : SmoothZ, (cochains.obj A).homology 0,
      (∀ {A B : SmoothZ} (f : A ⟶ B), homologyMap (cochains.map f) 0 (x A) = x B) ∧
      ∀ (A : SmoothZ), Nontrivial A.obj → ¬ ∃ y, x A = t₀ • y := by
  obtain ⟨e⟩ := unitComparison T
  let D := algebraAt T
  let u (A : SmoothZ) := (D.obj A).unitClass
  refine ⟨fun A => e.hom.app A (u A), fun {A B} f => ?_, fun A hA => ?_⟩
  · have he := ConcreteCategory.congr_hom (e.hom.naturality f) (u A)
    exact he.symm.trans (congrArg (fun z => e.hom.app B z)
      (ChainAlgebra.unitClass_natural (D.map f)))
  · rintro ⟨y, hy⟩
    let i := (e.app A).toLinearEquiv
    have hu : u A = t₀ • i.symm y := by
      apply i.injective
      rw [map_smul, i.apply_symm_apply]
      exact hy
    apply not_all_divisible A
    intro z
    obtain ⟨w, hw⟩ := ChainAlgebra.divisible_of_unitClass (D.obj A) t₀
      ⟨i.symm y, hu⟩ (i.symm z)
    refine ⟨i w, ?_⟩
    exact (i.apply_symm_apply z).symm.trans ((congrArg i hw).trans (map_smul i t₀ w))

end Transport

section Specialization

private lemma cochain_regular (A : SmoothZ) (n : ℕ) :
    IsSMulRegular ((cochains.obj A).X n) t₀ := by
  intro x y hxy
  exact Subtype.ext (common_h_regular A n (congrArg Subtype.val hxy))

private lemma reduction_nonzero (A : SmoothZ) (x : (cochains.obj A).homology 0)
    (hx : ¬ ∃ y, x = t₀ • y) :
    reductionProjection.app _ (value _ x) ≠ 0 := by
  intro he
  obtain ⟨z, hz⟩ := (reductionProjection_zero_iff _ _).mp he
  have hc : (cochains.obj A).d 0 1 z = 0 := by
    have h := value_closed x
    rw [hz, map_smul] at h
    exact cochain_regular A 1 (h.trans (smul_zero _).symm)
  obtain ⟨y, hy⟩ := value_rep hc
  apply hx
  refine ⟨y, value_injective ?_⟩
  rw [map_smul, hy, hz]

private lemma lift_reduction (A : SmoothZ) (x : (cochains.obj A).homology 0) :
    ∃ y : (reduced.obj A).homology 0, value _ y = reductionProjection.app _ (value _ x) := by
  apply value_rep
  have h := ConcreteCategory.congr_hom (reductionProjection.naturality
    ((cochains.obj A).d 0 1)) (value _ x)
  exact h.symm.trans ((congrArg (fun z => reductionProjection.app _ z) (value_closed x)).trans
    (map_zero (reductionProjection.app _).hom))

private lemma classicalComparison {W : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (i : reduced ⟶ W) (j : deRham ⟶ W)
    (hi : ∀ A, QuasiIso (i.app A)) (hj : ∀ A, QuasiIso (j.app A)) :
    Nonempty (reduced ⋙ homologyFunctor _ _ 0 ≅ deRham ⋙ homologyFunctor _ _ 0) := by
  let H := homologyFunctor (ModuleCat.{0} ℤ) (.up ℕ) 0
  have : ∀ A, IsIso ((Functor.whiskerRight i H).app A) := fun A =>
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp (hi A) 0)
  have : ∀ A, IsIso ((Functor.whiskerRight j H).app A) := fun A =>
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp (hj A) 0)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight i H)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight j H)
  exact ⟨asIso (Functor.whiskerRight i H) ≪≫ (asIso (Functor.whiskerRight j H)).symm⟩

/-- Affine degree-zero sections, compatible with every pullback and nonvanishing on
each nonempty affine. -/
@[expose] def HasUnitSections {B : Type} [CommRing B]
    (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} B) ℕ) : Prop :=
  ∃ u : ∀ A : SmoothZ, (F.obj A).X 0,
    (∀ A, (F.obj A).d 0 1 (u A) = 0) ∧
    (∀ {A B : SmoothZ} (f : A ⟶ B), (F.map f).f 0 (u A) = u B) ∧
    ∀ (A : SmoothZ), Nontrivial A.obj → u A ≠ 0

private lemma unitSections_of_classes {B : Type} [CommRing B]
    (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
    (u : ∀ A : SmoothZ, (F.obj A).homology 0)
    (hn : ∀ {A B : SmoothZ} (f : A ⟶ B), homologyMap (F.map f) 0 (u A) = u B)
    (hu : ∀ (A : SmoothZ), Nontrivial A.obj → u A ≠ 0) : HasUnitSections F := by
  refine ⟨fun A => value _ (u A), fun A => value_closed _, fun {A B} f => ?_, fun A hA he => ?_⟩
  · rw [← value_map, hn]
  · exact hu A hA (value_injective (he.trans (map_zero (value _).hom).symm))

/-- Paper: Theorem I.3.2.1.4, p. 84. The affine multiplicative comparison supplies compatible
degree-zero classes which survive specialization on every nonempty chart. -/
theorem affine_unitSections {M : DiscreteModel} (T : Totalization M)
    {W : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (i : reduced ⟶ W) (j : deRham ⟶ W)
    (hi : ∀ A, QuasiIso (i.app A)) (hj : ∀ A, QuasiIso (j.app A)) :
    HasUnitSections cochains ∧ HasUnitSections deRham := by
  obtain ⟨x, hn, hx⟩ := natural_unit T
  refine ⟨unitSections_of_classes cochains x hn
    (fun A hA he => hx A hA ⟨0, he.trans (smul_zero _).symm⟩), ?_⟩
  choose y hy using fun A => lift_reduction A (x A)
  obtain ⟨e⟩ := classicalComparison i j hi hj
  refine unitSections_of_classes deRham (fun A => e.hom.app A (y A)) (fun {A B} f => ?_)
    (fun A hA he => ?_)
  · have h : homologyMap (reduced.map f) 0 (y A) = y B := by
      apply value_injective
      rw [value_map, hy, hy, ← hn f, value_map]
      exact (ConcreteCategory.congr_hom (reductionProjection.naturality
        ((cochains.map f).f 0)) (value _ (x A))).symm
    exact (ConcreteCategory.congr_hom (e.hom.naturality f) (y A)).symm.trans
      (congrArg (fun z => e.hom.app B z) h)
  · have hz : y A = 0 := (ModuleCat.mono_iff_injective (e.hom.app A)).mp inferInstance
      (he.trans (map_zero (e.hom.app A).hom).symm)
    exact reduction_nonzero A (x A) (hx A hA) ((hy A).symm.trans
      ((congrArg (fun z => value (reduced.obj A) z) hz).trans (map_zero (value _).hom)))

/-- Paper: Theorem I.3.2.1.4, p. 84. The unit on the common algebra is a natural
cycle whose value on each nonempty chart survives reduction modulo h. -/
theorem cochains_unitSections : HasUnitSections cochains := by
  refine ⟨fun _ => ⟨1, Submodule.mem_top⟩, fun A => ?_, fun {A B} f => ?_, fun A hA he => ?_⟩
  · apply Subtype.ext
    change ∑ i : Fin 2, (-1 : ℤ) ^ i.val • (common A).map (SimplexCategory.δ i) 1 = 0
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
      map_one, neg_one_zsmul, add_neg_cancel]
  · apply Subtype.ext
    exact (normalizeMap_apply_val (commonMap f) 0 ⟨1, Submodule.mem_top⟩).trans
      (map_one ((commonMap f).app ⦋0⦌).hom)
  · exact common_nondivisible A 0 ((smul_zero t₀).trans (congrArg Subtype.val he).symm)

/-- Paper: Theorem I.3.2.1.4, p. 84. The empty wedge is a natural closed
degree-zero form, nonzero on each nonempty chart. -/
theorem deRham_unitSections : HasUnitSections deRham := by
  refine ⟨fun A => (1 : A.obj) • exteriorPower.ιMulti A.obj 0
    (fun _ => KaehlerDifferential.D ℤ A.obj 1), fun A => ?_, fun {A B} f => ?_, fun A hA he => ?_⟩
  · refine (KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := ℤ) (B := A.obj)
      0 (fun _ => 1)).trans ?_
    exact (exteriorPower.ιMulti A.obj 1).map_coord_zero 0 (by simp)
  · refine (deRhamMap_smul_ιMulti_D f 0 1 (fun _ => 1)).trans ?_
    simp only [map_one]
    rfl
  · have hx := congrArg (exteriorPower.zeroEquiv A.obj (KaehlerDifferential ℤ A.obj)) he
    simp only [one_smul, exteriorPower.zeroEquiv_ιMulti] at hx
    exact one_ne_zero (hx.trans (map_zero (exteriorPower.zeroEquiv A.obj (KaehlerDifferential ℤ A.obj))))

end Specialization

end Masullo.ADII.Descent
