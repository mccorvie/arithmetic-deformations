module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.DeRham
public import StacksFrontier.Algebra.Homology.KFlat
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Lift
import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.BaseChange
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.Kaehler.Basic

/-!
# Ordinary closed-fibre cochains for the Laurent comparison

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1838).
Complete, equation (II.3.8.4.2), p. 210 (`2:eq:p-etale-scalar`, lines 17471–17482).

First reduce the evaluation of Theorem 5.1.2 modulo IB and compose with
the crystalline comparison of Theorem 5.3.1. Regularity of p on the two
ends allows ordinary reduction of this composite. The target then identifies
with the ordinary mod p forms of the smooth lift, concentrated in degrees
from zero to the number of chart generators.
-/

noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory HomologicalComplex AlgebraicTopology
open scoped Simplicial TensorProduct

universe u

local notation "ι" => ComplexShape.embeddingUpNat
local notation "bc(" q ")" => CochainComplex.extendScalars q

section Reduction

variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]

private def scalarTower (f : S →+* T) (g : T →+* U) (q : S →+* U) (h : g.comp f = q) :
    bc(q) ≅ bc(f) ⋙ bc(g) := by
  subst q
  exact (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm
    (.up ℤ)).symm

private theorem flat_change (q : S →+* T) (hq : q.Flat)
    {X Y : CochainComplex (ModuleCat.{u} S) ℤ} (f : X ⟶ Y) [QuasiIso f] :
    QuasiIso ((bc(q)).map f) := by
  let E := ModuleCat.extendScalars.{u,u,u} q
  let : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let : E.Additive := (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hq
  exact quasiIso_map_of_preservesHomology f E

private theorem flat_terms (q : S →+* T) (M : ModuleCat.{u} S) (h : Module.Flat S M) :
    Module.Flat T ((ModuleCat.extendScalars q).obj M) := by
  let := q.toAlgebra
  exact Module.Flat.baseChange S T M

private theorem extend_flat (K : CochainComplex (ModuleCat.{u} S) ℕ)
    (h : ∀ n, Module.Flat S (K.X n)) (i : ℤ) :
    Module.Flat S ((K.extend ι).X i) := by
  by_cases hi : ∃ n, (ι).f n = i
  · obtain ⟨n, hn⟩ := hi
    have := h n
    exact Module.Flat.of_linearEquiv (K.extendXIso ι hn).toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ι i (fun n hn => hi ⟨n, hn⟩))
    exact Module.Flat.of_retract (0 : (K.extend ι).X i →ₗ[S] S) 0
      (LinearMap.ext fun _ => Subsingleton.elim _ _)

private theorem extend_regular (K : CochainComplex (ModuleCat.{u} S) ℕ)
    (r : S) (h : ∀ n, IsSMulRegular (K.X n) r) (i : ℤ) :
    IsSMulRegular ((K.extend ι).X i) r := by
  by_cases hi : ∃ n, (ι).f n = i
  · obtain ⟨n, hn⟩ := hi
    exact ((K.extendXIso ι hn).toLinearEquiv.isSMulRegular_congr r).mpr (h n)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ι i (fun n hn => hi ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

variable (r : S)
local notation "qᵣ" => Ideal.Quotient.mk (Ideal.span (singleton r : Set S))
local notation "E" => ModuleCat.extendScalars qᵣ
local notation "H" => Functor.mapHomologicalComplex (principalModuleCompletion r) (ComplexShape.up ℕ)

private def reductionIso :
    scalarReduction r ≅ E ⋙ ModuleCat.restrictScalars qᵣ :=
  NatIso.ofComponents
    (fun M => (QuotSMulTop.equivQuotTensor r M).toModuleIso)
    (by
      intro M N f
      apply ModuleCat.hom_ext
      exact QuotSMulTop.equivQuotTensor_naturality r f.hom)

/-- The ordinary quotient by r of the completion is canonically the
ordinary quotient of the original complex, over the quotient ring. -/
private def uncomplete (K : CochainComplex (ModuleCat.{u} S) ℕ) :
    (bc(qᵣ)).obj (((H).obj K).extend ι) ≅ (bc(qᵣ)).obj (K.extend ι) := by
  let u := principalCochainUnit r K
  let F := (E).mapHomologicalComplex (.up ℕ)
  let U' := (ModuleCat.restrictScalars qᵣ).mapHomologicalComplex (.up ℕ)
  let a := Functor.mapHomologicalComplexCompIso (reductionIso r).symm (.up ℕ)
  have h : IsIso (U'.map (F.map u)) := by
    have hu := isIso_reduction_principalCochainUnit r K
    change IsIso ((F ⋙ U').map u)
    rw [← isIso_comp_right_iff _ (a.hom.app _), a.hom.naturality]
    exact (isIso_comp_left_iff _ _).mpr hu
  have : IsIso (F.map u) := isIso_of_reflects_iso _ U'
  exact (mapHomologicalComplexExtendIso E ((H).obj K) ι).symm ≪≫
    ((ι).extendFunctor _).mapIso (asIso (F.map u)).symm ≪≫
    mapHomologicalComplexExtendIso E K ι

/-- Reduce a comparison with completed cochains to a comparison with
ordinary cochains. The codomain of q can be any presentation of S/(r). -/
private theorem reduce_completed (q : S →+* T) (hs : Function.Surjective q)
    (hk : RingHom.ker q = Ideal.span {r})
    {C : CochainComplex (ModuleCat.{u} S) ℤ} (K : CochainComplex (ModuleCat.{u} S) ℕ)
    (f : C ⟶ ((H).obj K).extend ι) [QuasiIso f]
    (hC : ∀ i, IsSMulRegular (C.X i) r)
    (hK : ∀ n, IsSMulRegular (((H).obj K).X n) r) :
    ∃ g : (bc(q)).obj C ⟶ (bc(q)).obj (K.extend ι), QuasiIso g := by
  let e := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)
  have he : e.toRingHom.comp qᵣ = q := RingHom.ext fun _ => rfl
  let a := scalarTower qᵣ e.toRingHom q he
  let b := uncomplete r K
  let t := (bc(qᵣ)).map f ≫ b.hom
  have ht : QuasiIso t :=
    (quasiIso_iff_comp_right _ b.hom).mpr
      (quasiIso_extendScalars_of_regular _ r rfl f hC (extend_regular _ _ hK))
  let g := (bc(e.toRingHom)).map t
  have hg : QuasiIso g := flat_change e.toRingHom (RingHom.Flat.of_bijective e.bijective) t
  refine ⟨(a.app C).hom ≫ g ≫ (a.app (K.extend ι)).inv, ?_⟩
  exact (quasiIso_iff_comp_left _ _).mpr ((quasiIso_iff_comp_right _ _).mpr hg)

end Reduction

section Diagram

variable {S : Type u} [CommRing S] (I : Ideal S)
local notation "U(" R ")" => forget₂ (CommAlgCat R) (AlgCat R) ⋙
  forget₂ (AlgCat R) (ModuleCat R)
local notation "π" => Ideal.Quotient.mk I

/-- Compute ordinary scalar extension by passing to the quotient diagram. -/
private def cochainsQuotient (D : CosimplicialObject (CommAlgCat.{u} S)) :
    (bc(π)).obj (((affineCochains S).obj D).extend ι) ≅
      ((affineCochains (S ⧸ I)).obj (D ⋙ cartierFibre I)).extend ι := by
  let E := ModuleCat.extendScalars.{u,u,u} π
  let : E.Additive := (ModuleCat.extendRestrictScalarsAdj π).left_adjoint_additive
  let a : D ⋙ cartierFibre I ⋙ U(S ⧸ I) ≅ (D ⋙ U(S)) ⋙ E :=
    NatIso.ofComponents
      (fun n => (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (D.obj n) I).toLinearEquiv.toModuleIso)
      (by
        intro m n θ
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl)
  let b := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso E
  let c := b.app (D ⋙ U(S)) ≪≫ (alternatingCofaceMapComplex _).mapIso a.symm
  exact (mapHomologicalComplexExtendIso E ((affineCochains S).obj D) ι).symm ≪≫
    ((ι).extendFunctor _).mapIso c

end Diagram

section Forms

variable {S L T : Type u} [CommRing S] [CommRing L] [CommRing T]
    [Algebra S L] [Algebra.Smooth S L]

local notation "Ω" => KaehlerDifferential.deRhamComplex S L

private theorem forms_flat (n : ℕ) : Module.Flat S ((Ω).X n) := by
  have : Module.Projective L (⋀[L]^n (KaehlerDifferential S L)) :=
    exteriorPower.instProjective n
  have : Module.Flat L (⋀[L]^n (KaehlerDifferential S L)) := Module.Flat.of_projective
  exact Module.Flat.trans S L (⋀[L]^n (KaehlerDifferential S L))

omit [Algebra.Smooth S L] in
private theorem forms_bounded {σ : Type u} [Finite σ] (x : σ → L)
    (hx : Algebra.adjoin S (Set.range x) = ⊤) :
    CochainComplex.IsStrictlyLE ((Ω).extend ι) (Nat.card σ : ℤ) := by
  have hspan : Submodule.span L (Set.range (KaehlerDifferential.D S L ∘ x)) = ⊤ := by
    rw [Set.range_comp]
    exact TauCeti.KaehlerDifferential.span_image_D_eq_top_of_adjoin_eq_top hx
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (ι).f n = i := ⟨i.toNat, by change (i.toNat : ℤ) = i; omega⟩
  apply (ModuleCat.isZero_iff_subsingleton).mpr
  change (n : ℤ) = i at hn
  have : Subsingleton ((Ω).X n) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt _ hspan n (by omega)
  exact ((Ω).extendXIso ι hn).toLinearEquiv.toEquiv.subsingleton

private theorem reduced_forms (q : S →+* T) {σ : Type u} [Finite σ] (x : σ → L)
    (hx : Algebra.adjoin S (Set.range x) = ⊤) :
    let K := (bc(q)).obj ((Ω).extend ι)
    K.IsStrictlyGE 0 ∧ K.IsStrictlyLE (Nat.card σ : ℤ) ∧ ∀ i, Module.Flat T (K.X i) := by
  have := forms_bounded x hx
  refine ⟨?_, ?_, fun i => flat_terms q _ (extend_flat _ (forms_flat (L := L)) i)⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => (ModuleCat.extendScalars q).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE ((Ω).extend ι) 0 i hi)
  · rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi => (ModuleCat.extendScalars q).map_isZero
      (CochainComplex.isZero_of_isStrictlyLE ((Ω).extend ι) (Nat.card σ : ℤ) i hi)

end Forms

section Chart

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} (F : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "J₀" => IB ⊔ Ideal.span {(p.val : B)}
local notation "k" => B ⧸ (J₀)
local notation "π" => Ideal.Quotient.mk IB
local notation "q" => Ideal.Quotient.factor (le_sup_left : IB ≤ (J₀))
local notation "red" => CochainComplex.extendScalars (Ideal.Quotient.mk (J₀))
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "L" => TensorProduct A₀ S R
local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "H" => Functor.mapHomologicalComplex
  (principalModuleCompletion (p.val : S)) (ComplexShape.up ℕ)
local notation "C(" D ")" => HomologicalComplex.extend (Functor.obj (affineCochains B)
  (MarkedDiagram.algebras D)) ι

private theorem source_flat (hF : F.IsCechAlexander) (i : ℤ) :
    Module.Flat B ((C(F)).X i) :=
  extend_flat ((affineCochains B).obj F.algebras)
    (fun n => cechAlexander_flat_completedBase F hF ⦋n⦌) i

/-- Evaluation stays a quasi-isomorphism on the ordinary IB-fibre.
The zero ideal case uses a flat coefficient map. -/
private theorem evaluation_mod_IB (D : MarkedDiagram N V p) (hF : F.IsCechAlexander)
    (hD : D.IsAdamsDiagonal) (α : F.algebras ⟶ D.algebras)
    (hα : IsEvaluation (F := F) (D := D) α) :
    QuasiIso ((bc(π)).map (extendMap ((affineCochains B).map α) ι)) := by
  let f := extendMap ((affineCochains B).map α) ι
  have hf : QuasiIso f := (quasiIso_extendMap_iff _ _).mpr (p_comparison F D hF hD α hα)
  rcases N.principal with h | ⟨d, hd, he⟩
  · have hI : IB = ⊥ := by rw [h, Ideal.map_bot]
    exact flat_change π (RingHom.Flat.of_bijective
      ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr hI)) f
  · let : IsNoetherianRing A := N.noetherian
    let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
    have hb : IsRegular (toCompletedBase G p d) :=
      isLeftRegular_iff_isRegular.mp (hd.isSMulRegular.of_flat («S» := B))
    have hI : IB = Ideal.span {toCompletedBase G p d} := by
      rw [he, Ideal.map_span, Set.image_singleton]
    refine quasiIso_extendScalars_of_regular IB _ hI f (fun i => ?_)
      (extend_regular ((affineCochains B).obj D.algebras) _ (fun n => ?_))
    · have := source_flat F hF i
      exact Module.Flat.isSMulRegular_of_isRegular hb
    · show IsSMulRegular (D.algebras.obj ⦋n⦌) (toCompletedBase G p d)
      exact (isSMulRegular_algebraMap_iff (D.algebras.obj ⦋n⦌)).mp
        (HodgeTateZero.diagonal_parameter D hD ⦋n⦌ d hd he).isSMulRegular

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The ordinary IB-fibre of every
marked Čech–Alexander resolution maps quasi-isomorphically to the
termwise completed forms of the smooth lift. -/
public theorem cechAlexander_completedForms_quasiIso (hF : F.IsCechAlexander) :
    letI := (ρ).toAlgebra
    ∃ f : (bc(π)).obj (C(F)) ⟶ ((H).obj ΩL).extend ι, QuasiIso f := by
  let := (ρ).toAlgebra
  obtain ⟨_, D, _, hD⟩ := resolutions_exist N V p
  obtain ⟨α, hα⟩ := (evaluation_existsUnique F D hF).exists
  obtain ⟨W⟩ := crystallineFibre_exists (R := R) N p
  let g := (bc(π)).map (extendMap ((affineCochains B).map α) ι)
  have hg : QuasiIso g := evaluation_mod_IB F D hF hD α hα
  let a := cochainsQuotient IB D.algebras
  let t := extendMap (crystallineFibreForms W D hD) ι
  have ht : QuasiIso t :=
    (quasiIso_extendMap_iff _ _).mpr (crystallineFibreForms_quasiIso W D hD)
  exact ⟨g ≫ a.hom ≫ t, by infer_instance⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. For the affine base-change step, the
ordinary reduction modulo (IB,p) maps directly to the ordinary mod p
forms of the smooth lift. Both complexes are over B/(IB,p). -/
public theorem cechAlexander_reducedForms_quasiIso (hF : F.IsCechAlexander) :
    letI := (ρ).toAlgebra
    ∃ f : (red).obj (C(F)) ⟶ (bc(q)).obj ((ΩL).extend ι), QuasiIso f := by
  let := (ρ).toAlgebra
  obtain ⟨f, hf⟩ := cechAlexander_completedForms_quasiIso F hF
  have hk : RingHom.ker q = Ideal.span {(p.val : S)} := by
    rw [Ideal.Quotient.factor_ker, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
      Ideal.map_span, Set.image_singleton, map_natCast]
  have hr (i : ℤ) : IsSMulRegular (((bc(π)).obj (C(F))).X i) (p.val : S) := by
    have : Module.Flat S (((bc(π)).obj (C(F))).X i) := flat_terms π _ (source_flat F hF i)
    exact Module.Flat.isSMulRegular_of_isRegular
      (isLeftRegular_iff_isRegular.mp (crystallineBase_regular p N))
  obtain ⟨g, hg⟩ := reduce_completed (p.val : S) q (Ideal.Quotient.factor_surjective _) hk
    ΩL f hr (fun n => crystallineCompletedForms_regular N V n p.val p.property.ne_zero)
  let a := (scalarTower π q (Ideal.Quotient.mk (J₀))
    (Ideal.Quotient.factor_comp_mk _)).app (C(F))
  exact ⟨a.hom ≫ g, (quasiIso_iff_comp_left _ _).mpr hg⟩

/-- The reduced source is strictly bounded below and termwise flat, as
needed to apply the acyclicity criterion to the cone of the comparison. -/
public theorem cechAlexander_reduced_flat (hF : F.IsCechAlexander) :
    let X := (red).obj (C(F))
    X.IsStrictlyGE 0 ∧ ∀ i, Module.Flat k (X.X i) := by
  refine ⟨?_, fun i => flat_terms _ _ (source_flat F hF i)⟩
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi => (ModuleCat.extendScalars (Ideal.Quotient.mk (J₀))).map_isZero
    (CochainComplex.isZero_of_isStrictlyGE (C(F)) 0 i hi)

variable (p V) in
/-- The ordinary reduced forms are flat over the closed fibre and vanish
outside [0, number of chart generators]. The bound uses the spanning family
of differentials of the chosen algebra generators. -/
public theorem crystallineLift_reduced_boundedFlat :
    letI := (ρ).toAlgebra
    let K := (bc(q)).obj ((ΩL).extend ι)
    K.IsStrictlyGE 0 ∧ K.IsStrictlyLE (V.generators.card : ℤ) ∧
      ∀ i, Module.Flat k (K.X i) := by
  let := (ρ).toAlgebra
  have hs : Algebra.Smooth S L := crystallineLift_smooth p V
  let x : V.generators → L := fun t => 1 ⊗ₜ[A₀] t.val
  have hx : Algebra.adjoin S (Set.range x) = ⊤ := by
    have he : Set.range x = ((1 : S) ⊗ₜ[A₀] ·) '' (V.generators : Set R) := by
      ext z
      exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, hz⟩ => ⟨⟨t, ht⟩, hz⟩⟩
    rw [he]
    exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ V.generate
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using reduced_forms q x hx

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The closed-fibre input to affine
Laurent base change. Each marked Čech–Alexander complex admits a direct
quasi-isomorphism after ordinary reduction modulo (IB,p) to a strictly
bounded complex of flat modules, with no regularity hypothesis on k. -/
public theorem cechAlexander_reduced_boundedFlat (hF : F.IsCechAlexander) :
    ∃ (K : CochainComplex (ModuleCat.{u} k) ℤ) (f : (red).obj (C(F)) ⟶ K),
      QuasiIso f ∧ K.IsStrictlyGE 0 ∧ K.IsStrictlyLE (V.generators.card : ℤ) ∧
        ∀ i, Module.Flat k (K.X i) := by
  let := (ρ).toAlgebra
  obtain ⟨f, hf⟩ := cechAlexander_reducedForms_quasiIso F hF
  exact ⟨_, f, hf, crystallineLift_reduced_boundedFlat p V⟩

end Chart

end Masullo.ADIV.PrimeComparison.LaurentChart
