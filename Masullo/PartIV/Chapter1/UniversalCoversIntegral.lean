module

public import Mathlib.Topology.LocallyConstant.Algebra

public import Masullo.PartIV.Chapter1.PerfectedDisc
public import Masullo.PartIV.Chapter1.GluingHorizontal
import Masullo.PartIV.Chapter1.UniversalCoversIntegral_Imports

/-! Complete (2026-12-13), §IV.1.10.1, pp. 404–405 (iv:univ, iv:bigbase, iv:limit). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.UniversalCovers

open Masullo.ADIII NumberField CategoryTheory TauCeti
open scoped TensorProduct

section Fibre

variable {C : Type*} [Category C] (Φ : C ⥤ FintypeCat.{0})

/-- Paper: Complete IV.1.10, p. 404. A finite étale level with its distinguished sheet. -/
structure Pointed where
  cover : C
  sheet : Φ.obj cover

variable {Φ}

/-- Paper: Complete IV.1.10, p. 404. The pointed levels pro-represent the fibre functor.
Pointed arrows supply the transition maps. The first two clauses make this a cofiltered
thin diagram. The last identifies the colimit of Hom sets by evaluation on the sheets. -/
structure Represents {I : Type*} (T : I → Pointed Φ) : Prop where
  inhabited : Nonempty I
  common : ∀ i j, ∃ k, ∃ (f : (T k).cover ⟶ (T i).cover) (h : (T k).cover ⟶ (T j).cover),
    Φ.map f (T k).sheet = (T i).sheet ∧ Φ.map h (T k).sheet = (T j).sheet
  injective : ∀ i Y, Function.Injective
    (fun f : (T i).cover ⟶ Y ↦ Φ.map f (T i).sheet)
  exhaustive : ∀ Y (y : Φ.obj Y), ∃ i, ∃ (f : (T i).cover ⟶ Y), Φ.map f (T i).sheet = y

/-- Paper: Complete IV.1.10.1.1, p. 405. A regular fibre, with the opposite convention
for deck transformations. The monodromy quotient acts by left multiplication. -/
structure Regular (X : Pointed Φ) {G : Type} [Group G] (q : Aut Φ →* G) where
  onto : Function.Surjective q
  label : Φ.obj X.cover ≃ G
  marked : label X.sheet = 1
  action : ∀ γ x, label (γ.asIso.hom.app X.cover x) = q γ * label x
  deck : Aut X.cover ≃* Gᵐᵒᵖ
  right : ∀ δ x, label (Φ.map δ.asIso.hom x) = label x * (deck δ).unop

/-- Paper: Complete IV.1.10.1.1, p. 405. Transitivity on the geometric fibre
is the connectedness criterion in the Galois category. -/
theorem Regular.transitive {X : Pointed Φ} {G : Type} [Group G] {q : Aut Φ →* G}
    (r : Regular X q) (x : Φ.obj X.cover) : ∃ γ : Aut Φ, γ.asIso.hom.app X.cover X.sheet = x := by
  obtain ⟨γ,h⟩ := r.onto (r.label x)
  exact ⟨γ, r.label.injective (by rw [r.action, r.marked, mul_one, h])⟩

end Fibre

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "Hur" => (maximalUnramifiedExtension H)
local notation "SubD" => FiniteIndexNormalSubgroup (GrpCat.of Fˣ)

/-- Paper: Complete IV.1.10, p. 404. Both finite indices, with the embedding fixed by
the choice of intermediate field. The integral subsystem imposes unramifiedness separately. -/
structure Index (F H : Type) [Field F] [Field H] where
  L : FiniteGaloisIntermediateField H (AlgebraicClosure H)
  U : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)

/-- Paper: Complete IV.1.10.1, p. 405. Integral indices in the chosen algebraic closure. -/
structure IntegralIndex (F H : Type) [Field F] [Field H] [NumberField H] extends Index F H where
  unramified : IsFiniteUnramifiedSubextension H L.toIntermediateField
  inside : L.toIntermediateField ≤ maximalUnramifiedExtension H

/-- Paper: Complete IV.1.10.1.1, p. 405. The finite coset coordinate of a completed scalar. -/
@[expose] def project (U : SubD) : Dhat →* Fˣ ⧸ U.toSubgroup where
  toFun d := d.val U
  map_one' := rfl
  map_mul' _ _ := rfl

section

private theorem project_continuous (U : SubD) :
    letI : TopologicalSpace (Fˣ ⧸ U.toSubgroup) := ⊥
    Continuous (project U) :=
  ((ProfiniteGrp.limitCone (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of Fˣ))).π.app U).hom.continuous_toFun

end

/-- Paper: Complete IV.1.10.1.1, p. 405. The kernel is the closure of the given subgroup. -/
theorem project_ker (U : SubD) :
    ((project U).ker : Set Dhat) =
      closure (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) '' (U.toSubgroup : Set Fˣ)) := by
  let : TopologicalSpace (Fˣ ⧸ U.toSubgroup) := ⊥
  let : DiscreteTopology (Fˣ ⧸ U.toSubgroup) := ⟨rfl⟩
  have hopen : IsOpen ((project U).ker : Set Dhat) :=
    (isOpen_discrete {1}).preimage (project_continuous U)
  have hclosed : IsClosed ((project U).ker : Set Dhat) :=
    (isClosed_discrete {1}).preimage (project_continuous U)
  apply Set.Subset.antisymm
  · intro α hα
    apply mem_closure_iff.2
    intro W hW hαW
    obtain ⟨_, ⟨hw, hker⟩, d, rfl⟩ :=
      (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Fˣ)).inter_open_nonempty
        _ (hW.inter hopen) ⟨α, hαW, hα⟩
    exact ⟨_, hw, d, (QuotientGroup.eq_one_iff d).1 hker, rfl⟩
  · apply hclosed.closure_subset_iff.2
    rintro _ ⟨d, hd, rfl⟩
    exact (QuotientGroup.eq_one_iff d).2 hd

/-- Paper: Complete IV.1.10.1.1, p. 405. Restrict the first factor to the embedded field. -/
structure Restriction (i : IntegralIndex F H) where
  gal : Gal(Hur/H) →* Gal(i.L/H)
  restrict : ∀ (σ : Gal(Hur/H)) x, IntermediateField.inclusion i.inside (gal σ x) =
    σ (IntermediateField.inclusion i.inside x)

/-- Paper: Complete IV.1.10.1.1, p. 405. Normality ensures restriction is defined. -/
theorem restriction_nonempty (i : IntegralIndex F H) : Nonempty (Restriction i) := by
  let f := IntermediateField.inclusion i.inside
  let : Algebra i.L Hur := f.toAlgebra
  let : IsScalarTower H i.L Hur := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  exact ⟨⟨AlgEquiv.restrictNormalHom i.L, fun σ x ↦ σ.restrictNormal_commutes i.L x⟩⟩

/-- Paper: Complete IV.1.10.1.1, p. 405. The product projection at a finite level. -/
@[expose] def projection (i : IntegralIndex F H) :
    Gal(Hur/H) × Dhat →* Gal(i.L/H) × (Fˣ ⧸ i.U.toSubgroup) :=
  (Classical.choice (restriction_nonempty i)).gal.prodMap (project i.U)

section

private theorem restriction_ker (i : IntegralIndex F H) (r : Restriction i) (σ : Gal(Hur/H)) :
    r.gal σ = 1 ↔ σ ∈ (IntermediateField.restrict i.inside).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := hx
    exact (r.restrict σ y).symm.trans
      (congrArg (fun τ : Gal(i.L/H) ↦ IntermediateField.inclusion i.inside (τ y)) h)
  · intro h
    apply AlgEquiv.ext
    intro y
    apply (IntermediateField.inclusion i.inside).injective
    exact (r.restrict σ y).trans (h _ ⟨y, rfl⟩)

private theorem projection_ker_eq (i : IntegralIndex F H) :
    ((projection i).ker : Set (Gal(Hur/H) × Dhat)) =
      ((IntermediateField.restrict i.inside).fixingSubgroup : Set Gal(Hur/H)) ×ˢ
        ((project i.U).ker : Set Dhat) := by
  ext p
  exact Prod.ext_iff.trans ((restriction_ker i _ p.1).and Iff.rfl)

end

/-- Paper: Complete IV.1.10.1.1, p. 405. Each product kernel is open and normal. -/
theorem integral_open (i : IntegralIndex F H) :
    IsOpen ((projection i).ker : Set (Gal(Hur/H) × Dhat)) ∧ (projection i).ker.Normal := by
  refine ⟨?_, inferInstance⟩
  rw [projection_ker_eq]
  let : FiniteDimensional H (IntermediateField.restrict i.inside) :=
    Module.Finite.of_surjective (IntermediateField.restrictAlgEquiv i.inside).toLinearMap
      (IntermediateField.restrictAlgEquiv i.inside).surjective
  let : TopologicalSpace (Fˣ ⧸ i.U.toSubgroup) := ⊥
  let : DiscreteTopology (Fˣ ⧸ i.U.toSubgroup) := ⟨rfl⟩
  exact (IntermediateField.restrict i.inside).fixingSubgroup_isOpen.prod
    ((isOpen_discrete {1}).preimage (project_continuous i.U))

section

open IntermediateField

private theorem finite_unramified_iff (L : IntermediateField H (AlgebraicClosure H)) :
    IsFiniteUnramifiedSubextension H L ↔ FiniteDimensional H L ∧
      ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 H), Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  constructor
  · rintro ⟨hfin, h⟩
    have : NumberField L := NumberField.of_module_finite H L
    refine ⟨hfin, fun v ↦ (Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain' v.ne_bot).mpr ?_⟩
    intro P hP hPover
    exact h ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  · rintro ⟨hfin, h⟩
    have : NumberField L := NumberField.of_module_finite H L
    refine ⟨hfin, fun w ↦ ?_⟩
    let P := w.asIdeal
    have hP : P.IsPrime := w.isPrime
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 H) :=
      ⟨P.under (𝓞 H), Ideal.IsPrime.under (𝓞 H) P, Ideal.under_ne_bot _ w.ne_bot⟩
    exact h v P hP ⟨rfl⟩

private theorem unramified_bot :
    IsFiniteUnramifiedSubextension H (⊥ : IntermediateField H (AlgebraicClosure H)) := by
  refine (finite_unramified_iff _).2 ⟨inferInstance, fun _ P _ _ ↦ ?_⟩
  have : Algebra.FormallyUnramified (𝓞 H) (𝓞 (⊥ : IntermediateField H (AlgebraicClosure H))) :=
    .of_surjective (Algebra.ofId _ _) (RingOfIntegers.mapAlgEquiv (botEquiv H _)).symm.surjective
  infer_instance

private theorem unramifiedIn_sup (L K : IntermediateField H (AlgebraicClosure H))
    [FiniteDimensional H L] [FiniteDimensional H K] (p : Ideal (𝓞 H)) :
    Algebra.IsUnramifiedIn (𝓞 ↥(L ⊔ K)) p ↔
      Algebra.IsUnramifiedIn (𝓞 L) p ∧ Algebra.IsUnramifiedIn (𝓞 K) p := by
  let E := normalClosure H ↥(L ⊔ K) (AlgebraicClosure H)
  have : NumberField E := NumberField.of_module_finite H E
  have hE : L ⊔ K ≤ E := le_normalClosure _
  have hl : L ≤ E := le_sup_left.trans hE
  have hk : K ≤ E := le_sup_right.trans hE
  have hres {X : IntermediateField H (AlgebraicClosure H)} (h : X ≤ E) :
      Algebra.IsUnramifiedIn (𝓞 (restrict h)) p ↔ Algebra.IsUnramifiedIn (𝓞 X) p :=
    ((RingOfIntegers.mapAlgEquiv (restrictAlgEquiv h)).isUnramifiedIn_iff _).symm
  rw [← hres hE, restrict_sup hl hk, Ideal.isUnramifiedIn_sup_iff, hres hl, hres hk]

private theorem unramified_sup {L K : IntermediateField H (AlgebraicClosure H)}
    (hl : IsFiniteUnramifiedSubextension H L) (hk : IsFiniteUnramifiedSubextension H K) :
    IsFiniteUnramifiedSubextension H (L ⊔ K) := by
  obtain ⟨_, hl⟩ := (finite_unramified_iff L).1 hl
  obtain ⟨_, hk⟩ := (finite_unramified_iff K).1 hk
  exact (finite_unramified_iff _).2 ⟨inferInstance, fun p ↦
    (unramifiedIn_sup L K p.asIdeal).2 ⟨hl p, hk p⟩⟩

private theorem unramified_of_le {L K : IntermediateField H (AlgebraicClosure H)}
    (h : L ≤ K) (hk : IsFiniteUnramifiedSubextension H K) : IsFiniteUnramifiedSubextension H L := by
  obtain ⟨_, hk⟩ := (finite_unramified_iff K).1 hk
  have : FiniteDimensional H L := .of_injective (inclusion h).toLinearMap (inclusion h).injective
  refine (finite_unramified_iff L).2 ⟨inferInstance, fun p ↦ ?_⟩
  have hp := hk p
  rw [← sup_eq_right.2 h, unramifiedIn_sup] at hp
  exact hp.1

private theorem unramified_of_compact {L : IntermediateField H (AlgebraicClosure H)}
    (hc : IsCompactElement L) (hL : L ≤ Hur) : IsFiniteUnramifiedSubextension H L := by
  classical
  let A := {K : IntermediateField H (AlgebraicClosure H) // IsFiniteUnramifiedSubextension H K}
  let f : A → IntermediateField H (AlgebraicClosure H) := Subtype.val
  have hsup : Hur ≤ ⨆ i, f i := by
    rw [maximalUnramifiedExtension_def]
    exact iSup₂_le fun K hK ↦ le_iSup f ⟨K, hK⟩
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup f (hL.trans hsup)
  apply unramified_of_le hs
  clear hs
  induction s using Finset.induction_on with
  | empty =>
      rw [← Finset.sup_eq_iSup, Finset.sup_empty]
      exact unramified_bot
  | insert i s _ ih =>
      rw [Finset.iSup_insert]
      exact unramified_sup i.property ih

private theorem lift_unramified (E : IntermediateField H Hur) [FiniteDimensional H E] :
    IsFiniteUnramifiedSubextension H (IntermediateField.lift E) := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element H E
  have hgen : H⟮(x : Hur)⟯ = E := by
    rw [← IntermediateField.lift_adjoin_simple, hx, IntermediateField.lift_top]
  have h : H⟮(x : AlgebraicClosure H)⟯ = IntermediateField.lift E := by
    rw [← IntermediateField.lift_adjoin_simple, hgen]
  exact unramified_of_compact (h ▸ IntermediateField.adjoin_simple_isCompactElement _)
    (IntermediateField.lift_le E)

private theorem project_factor {U V : SubD} (h : V ≤ U) (α : Dhat) :
    QuotientGroup.map V.toSubgroup U.toSubgroup (MonoidHom.id Fˣ) h (project V α) =
      project U α := α.property h.hom

private theorem project_basis (α : Dhat) {W : Set Dhat} (hW : IsOpen W) (hα : α ∈ W) :
    ∃ U : SubD, ∀ β : Dhat, project U β = project U α → β ∈ W := by
  obtain ⟨O, hO, rfl⟩ := hW
  obtain ⟨J, p, hp, hpO⟩ := (isOpen_pi_iff.mp hO) _ hα
  let K : Subgroup Fˣ := ⨅ j : J, j.val.toSubgroup
  have : K.Normal := Subgroup.normal_iInf_normal fun _ ↦ inferInstance
  have : K.FiniteIndex := Subgroup.finiteIndex_iInf fun _ ↦ inferInstance
  let U : SubD := { toSubgroup := K }
  refine ⟨U, fun β hβ ↦ hpO fun j hj ↦ ?_⟩
  have hjU : U ≤ j := iInf_le (fun k : J ↦ k.val.toSubgroup) ⟨j, hj⟩
  have eq : project j β = project j α := by
    rw [← project_factor hjU β, hβ, project_factor hjU α]
  exact Set.mem_of_eq_of_mem eq (hp j hj).2

end

open scoped Topology IntermediateField in
/-- Paper: Complete IV.1.10.1.1, p. 405. Open normal product kernels are cofinal. -/
theorem integral_cofinal (V : OpenSubgroup (Gal(Hur/H) × Dhat)) :
    ∃ i : IntegralIndex F H, IsOpen ((projection i).ker : Set (Gal(Hur/H) × Dhat)) ∧
      (projection i).ker ≤ V.toSubgroup := by
  have hn : (V : Set (Gal(Hur/H) × Dhat)) ∈ 𝓝 ((1 : Gal(Hur/H)), (1 : Dhat)) :=
    V.isOpen.mem_nhds V.one_mem
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hn
  have : Normal H Hur := by
    exact Masullo.PartIV.Chapter1.maximalUnramifiedExtension_normal
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal H Hur A).1 hA
  obtain ⟨W, hWB, hW, h1⟩ := mem_nhds_iff.1 hB
  obtain ⟨U, hU⟩ := project_basis (1 : Dhat) hW h1
  let L := IntermediateField.lift E
  let e := IntermediateField.liftAlgEquiv E
  have : FiniteDimensional H L := e.toLinearEquiv.finiteDimensional
  have : IsGalois H E := ⟨⟩
  have : IsGalois H L := IsGalois.of_algEquiv e
  have hL : L ≤ Hur := IntermediateField.lift_le E
  let i : IntegralIndex F H := ⟨⟨⟨L⟩, U⟩, lift_unramified E, hL⟩
  refine ⟨i, (integral_open i).1, fun p hp ↦ hAB ?_⟩
  have hp : p ∈ ((projection i).ker : Set (Gal(Hur/H) × Dhat)) := hp
  rw [projection_ker_eq] at hp
  have hrestrict : IntermediateField.restrict i.inside = E := IntermediateField.restrict_lift E
  exact ⟨hE (hrestrict ▸ hp.1), hWB (hU p.2 (hp.2.trans (map_one _).symm))⟩

/-- Paper: Complete IV.1.10, p. 404. The diagonal descent rule on the atlas.
The coefficient embedding is unchanged. -/
@[expose] def diagonal (U : SubD) (S : UniformTateTest (𝓞 H)) (d : Fˣ)
    (x : PuncturedTowerPoint M.action S × (Fˣ ⧸ U.toSubgroup)) :=
  (d • x.1, QuotientGroup.mk d * x.2)

/-- Paper: Complete IV.1.10.1.1, p. 405. The identity-coset slice meets every orbit and
its arrows are exactly the U-arrows, giving the presentation by [X_L/U] locally on tests. -/
theorem identity_slice (U : SubD) (S : UniformTateTest (𝓞 H))
    (x : PuncturedTowerPoint M.action S) :
    (∀ q : Fˣ ⧸ U.toSubgroup, ∃ d : Fˣ, (diagonal M U S d (x,q)).2 = 1) ∧
    (∀ d : Fˣ, (diagonal M U S d (x,1)).2 = 1 ↔ d ∈ U.toSubgroup) := by
  constructor
  · intro q
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup q
    exact ⟨d⁻¹, by change QuotientGroup.mk' _ d⁻¹ * QuotientGroup.mk' _ d = 1
                   rw [map_inv, inv_mul_cancel]⟩
  · intro d
    change QuotientGroup.mk' U.toSubgroup d * 1 = 1 ↔ _
    rw [mul_one]
    exact QuotientGroup.eq_one_iff d

/-- Paper: Complete IV.1.10.1.1, p. 405. The genuine finite étale coefficient algebra
with scalar permutation. Pullback along X gives the disjoint union of copies of X_L. -/
structure IntegralAlgebra (i : IntegralIndex F H) where
  obj : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ
  split : obj.V.unop.obj ≃ₐ[𝓞 H] (Fˣ ⧸ i.U.toSubgroup → 𝓞 i.L)
  descent : ∀ d t q, split ((obj.ρ d).asHom.unop.hom.hom t) q =
    split t (QuotientGroup.mk d * q)

/-- Paper: Complete IV.1.10.1.1, p. 405. Existence at every unramified level. -/
theorem algebra_nonempty (i : IntegralIndex F H) : Nonempty (IntegralAlgebra i) := by
  have : NumberField i.L := NumberField.of_module_finite H i.L
  have : Algebra.FormallyUnramified (𝓞 H) (𝓞 i.L) :=
    Algebra.formallyUnramified_iff_forall.mpr fun q ↦ by
      by_cases hq : q.asIdeal = ⊥
      · rw [show q = ⟨⊥, hq ▸ q.2⟩ from PrimeSpectrum.ext hq]
        exact Algebra.isUnramifiedAt_bot
      · exact i.unramified.2 ⟨q.asIdeal, q.2, hq⟩
  have : Algebra.FinitePresentation (𝓞 H) (𝓞 i.L) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale (𝓞 H) (𝓞 i.L) := Algebra.Etale.of_formallyUnramified_of_flat
  let R := Fˣ ⧸ i.U.toSubgroup → 𝓞 i.L
  let E := CommAlgCat.FiniteEtale.of (𝓞 H) R
  let shift (d : Fˣ) : R →ₐ[𝓞 H] R :=
    AlgHom.pi fun q ↦ Pi.evalAlgHom (𝓞 H) (fun _ ↦ 𝓞 i.L) (QuotientGroup.mk d * q)
  let asEnd (f : R →ₐ[𝓞 H] R) : End (Opposite.op E) :=
    End.of (CommAlgCat.FiniteEtale.ofHom f).op
  let ρ : Fˣ →* End (Opposite.op E) :=
    { toFun := fun d ↦ asEnd (shift d)
      map_one' := congrArg asEnd (show shift 1 = AlgHom.id (𝓞 H) R from
        AlgHom.ext fun t ↦ funext fun q ↦ congrArg t (one_mul q))
      map_mul' d e := congrArg asEnd (show shift (d * e) = (shift e).comp (shift d) from
        AlgHom.ext fun t ↦ funext fun q ↦ congrArg t (by
          rw [← QuotientGroup.mk'_apply, map_mul, mul_assoc]
          rfl)) }
  exact ⟨⟨⟨Opposite.op E, ρ⟩, AlgEquiv.refl, fun _ _ _ ↦ rfl⟩⟩

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField H) Ω]
variable (ι : AlgebraicClosure H →+* Ω)

/-- Paper: Complete IV.1.10.1.1, p. 405. Each sheet evaluates the product at its coset,
then uses the specified embedding on constants. -/
structure IntegralSystem where
  alg : ∀ i : IntegralIndex F H, IntegralAlgebra i
  point : ∀ i, (horizontalFiberFunctor M Ω).obj ((pullbackToQuotient M).obj (alg i).obj)
  evaluation : ∀ i t,
    letI := (horizontalTest H).algebraMapB.toAlgebra
    let x : HorizontalField H ⊗[𝓞 H] (alg i).obj.V.unop.obj →ₐ[HorizontalField H] Ω := point i
    x (1 ⊗ₜ[𝓞 H] t) = ι (i.L.val (((alg i).split t 1 : 𝓞 i.L) : i.L))

/-- Paper: Complete IV.1.10.1.1, p. 405. The embedding must extend the horizontal constants. -/
theorem integral_exists (hι : ∀ x : H, ι (algebraMap H _ x) =
    algebraMap (HorizontalField H) Ω (algebraMap H _ x)) :
    Nonempty (IntegralSystem M Ω ι) := by
  let A (i : IntegralIndex F H) := Classical.choice (algebra_nonempty i)
  let : Algebra (𝓞 H) (HorizontalField H) := (horizontalTest H).algebraMapB.toAlgebra
  let : Algebra (𝓞 H) Ω :=
    ((algebraMap (HorizontalField H) Ω).comp (algebraMap (𝓞 H) (HorizontalField H))).toAlgebra
  have : IsScalarTower (𝓞 H) (HorizontalField H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eval (i : IntegralIndex F H) : (A i).obj.V.unop.obj →ₐ[𝓞 H] Ω :=
    { toRingHom := ι.comp (i.L.val.toRingHom.comp
        ((algebraMap (𝓞 i.L) i.L).comp
          ((Pi.evalRingHom (fun _ ↦ 𝓞 i.L) 1).comp (A i).split.toRingHom)))
      commutes' := fun b ↦ by
        change ι (i.L.val (((A i).split (algebraMap (𝓞 H) _ b) 1 : 𝓞 i.L) : i.L)) = _
        rw [AlgEquiv.commutes]
        exact hι (b : H) }
  refine ⟨⟨A, fun i ↦ AlgHom.liftEquiv (𝓞 H) (HorizontalField H) _ Ω (eval i), ?_⟩⟩
  intro i t
  exact (AlgHom.liftEquiv_tmul (eval i) 1 t).trans (one_smul _ _)

variable {M Ω ι}

/-- Paper: Complete IV.1.10.1.1, p. 405. The pointed quotient of the diagonal action. -/
@[expose] def IntegralSystem.level (T : IntegralSystem M Ω ι) (i : IntegralIndex F H) :
    Pointed (horizontalFiberFunctor M Ω) :=
  ⟨(pullbackToQuotient M).obj (T.alg i).obj, T.point i⟩

section

private theorem pi_evaluation_bijective {B R K J : Type} [CommRing B] [CommRing R]
    [Field K] [Algebra B R] [Algebra B K] [Finite J] :
    Function.Bijective (fun p : (R →ₐ[B] K) × J ↦
      p.1.comp (Pi.evalAlgHom B (fun _ ↦ R) p.2)) := by
  classical
  let c : R →ₐ[B] (J → R) := AlgHom.pi fun _ ↦ AlgHom.id B R
  let ε (j : J) : J → R := Pi.single j 1
  constructor
  · rintro ⟨f, j⟩ ⟨g, k⟩ h
    have hjk : j = k := by
      by_contra hn
      have eq := AlgHom.congr_fun h (ε j)
      change f (ε j j) = g (ε j k) at eq
      have hn' : k ≠ j := fun hkj ↦ hn hkj.symm
      simp only [ε, Pi.single_eq_same, Pi.single_eq_of_ne hn', map_one, map_zero] at eq
      exact one_ne_zero eq
    exact Prod.ext (AlgHom.ext fun x ↦ AlgHom.congr_fun h (c x)) hjk
  · intro f
    let : Fintype J := Fintype.ofFinite J
    have hsum : ∑ j : J, f (ε j) = 1 := by
      rw [← map_sum, show ∑ j : J, ε j = 1 from Finset.univ_sum_single (1 : J → R), map_one]
    have hex : ∃ j : J, f (ε j) ≠ 0 := by
      by_contra! hn
      simp only [hn, Finset.sum_const_zero] at hsum
      exact zero_ne_one hsum
    obtain ⟨j, hj⟩ := hex
    have he : IsIdempotentElem (ε j) := by
      change IsIdempotentElem (Pi.single j 1 : J → R)
      rw [IsIdempotentElem, ← Pi.single_mul, one_mul]
    have h : f (ε j) = 1 := ((he.map f).eq_zero_or_one).resolve_left hj
    refine ⟨⟨f.comp c, j⟩, AlgHom.ext fun t ↦ ?_⟩
    change f (c (t j)) = f t
    have eq : c (t j) * ε j = t * ε j := by
      change c (t j) * Pi.single j 1 = t * Pi.single j 1
      rw [← Pi.single_mul_right, ← Pi.single_mul_right]
      rfl
    simpa only [map_mul, h, mul_one] using congrArg f eq

private theorem integer_embeddings_bijective (L : FiniteGaloisIntermediateField H (AlgebraicClosure H)) :
    Function.Bijective (fun ψ : L →ₐ[H] AlgebraicClosure H ↦
      (ψ.restrictScalars (𝓞 H)).comp (IsScalarTower.toAlgHom (𝓞 H) (𝓞 L) L)) := by
  let : NumberField L := NumberField.of_module_finite H L
  constructor
  · intro f g h
    apply AlgHom.toRingHom_injective
    exact IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 L)) (RingHom.ext (AlgHom.congr_fun h))
  · intro ψ
    have hinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hk : RingHom.ker ψ.toRingHom = ⊥ := by
        refine Ideal.eq_bot_of_under_eq_bot (R := 𝓞 H) ((Submodule.eq_bot_iff _).mpr fun b hb ↦ ?_)
        have hb' : ψ (algebraMap (𝓞 H) (𝓞 L) b) = 0 := hb
        rw [ψ.commutes, IsScalarTower.algebraMap_apply (𝓞 H) H (AlgebraicClosure H)] at hb'
        exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mp
          ((map_eq_zero _).mp hb')
      have : x ∈ RingHom.ker ψ.toRingHom := hx
      rwa [hk] at this
    let φ : L →+* AlgebraicClosure H := IsFractionRing.lift (A := 𝓞 L) (g := ψ.toRingHom) hinj
    have hφ (b : 𝓞 L) : φ (algebraMap (𝓞 L) L b) = ψ b :=
      IsFractionRing.lift_algebraMap hinj b
    have hc : φ.comp (algebraMap H L) = algebraMap H (AlgebraicClosure H) := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 H)) (RingHom.ext fun b ↦ ?_)
      exact (hφ (algebraMap (𝓞 H) (𝓞 L) b)).trans (ψ.commutes b)
    exact ⟨{ φ with commutes' := RingHom.congr_fun hc }, AlgHom.ext hφ⟩

private theorem embedding_lift_bijective {A Ω : Type} [CommRing A] [Algebra (𝓞 H) A]
    [Algebra.IsIntegral (𝓞 H) A] [Field Ω] [Algebra H Ω] [Algebra (𝓞 H) Ω]
    [IsScalarTower (𝓞 H) H Ω] (j : AlgebraicClosure H →ₐ[H] Ω) :
    Function.Bijective (fun ψ : A →ₐ[𝓞 H] AlgebraicClosure H ↦ (j.restrictScalars (𝓞 H)).comp ψ) := by
  constructor
  · intro ψ χ h
    exact AlgHom.ext fun a ↦ j.injective (AlgHom.congr_fun h a)
  · intro φ
    have hmem (a : A) : φ a ∈ (j.restrictScalars (𝓞 H)).range := by
      have hi : IsIntegral H (φ a) :=
        ((Algebra.IsIntegral.isIntegral (R := 𝓞 H) a).map φ).tower_top
      have h := Polynomial.Splits.image_rootSet
        (IsAlgClosed.splits ((minpoly H (φ a)).map (algebraMap H (AlgebraicClosure H)))) j
      have hr : φ a ∈ (minpoly H (φ a)).rootSet Ω :=
        (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hi)).mpr (minpoly.aeval _ _)
      rw [← h] at hr
      obtain ⟨y, _, hy⟩ := hr
      exact ⟨y, hy⟩
    let e := AlgEquiv.ofInjective (j.restrictScalars (𝓞 H)) j.injective
    exact ⟨e.symm.toAlgHom.comp (φ.codRestrict _ hmem), AlgHom.ext fun a ↦
      congrArg Subtype.val (e.apply_symm_apply ⟨φ a, hmem a⟩)⟩

private theorem integral_constants (T : IntegralSystem M Ω ι) (i : IntegralIndex F H) :
    ι.comp (algebraMap H _) = (algebraMap (HorizontalField H) Ω).comp (algebraMap H _) := by
  let : Algebra (𝓞 H) (HorizontalField H) := (horizontalTest H).algebraMapB.toAlgebra
  let : Algebra (𝓞 H) Ω :=
    ((algebraMap (HorizontalField H) Ω).comp (algebraMap (𝓞 H) (HorizontalField H))).toAlgebra
  have : IsScalarTower (𝓞 H) (HorizontalField H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let A := (T.alg i).obj.V.unop.obj
  let x : HorizontalField H ⊗[𝓞 H] A →ₐ[HorizontalField H] Ω := T.point i
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 H)) (RingHom.ext fun b ↦ ?_)
  have he := T.evaluation i (algebraMap (𝓞 H) A b)
  rw [AlgEquiv.commutes] at he
  exact he.symm.trans (((AlgHom.liftEquiv (𝓞 H) (HorizontalField H) A Ω).symm x).commutes b)

end

/-- Paper: Complete IV.1.10.1.1, p. 405. The fibre is the set of embeddings times
the finite coset set. The given inclusion paired with the identity coset is distinguished. -/
theorem integral_sheets (T : IntegralSystem M Ω ι) (i : IntegralIndex F H) :
    ∃ e : (horizontalFiberFunctor M Ω).obj (T.level i).cover ≃
        (i.L →ₐ[H] AlgebraicClosure H) × (Fˣ ⧸ i.U.toSubgroup),
      e (T.level i).sheet = (i.L.val, 1) ∧
      ∀ y t,
        letI := (horizontalTest H).algebraMapB.toAlgebra
        let x : HorizontalField H ⊗[𝓞 H] (T.alg i).obj.V.unop.obj →ₐ[HorizontalField H] Ω := y
        x (1 ⊗ₜ[𝓞 H] t) = ι ((e y).1 (((T.alg i).split t (e y).2 : 𝓞 i.L) : i.L)) := by
  let : Algebra (𝓞 H) (HorizontalField H) := (horizontalTest H).algebraMapB.toAlgebra
  let : Algebra H Ω := ((algebraMap (HorizontalField H) Ω).comp (algebraMap H _)).toAlgebra
  let : Algebra (𝓞 H) Ω :=
    ((algebraMap (HorizontalField H) Ω).comp (algebraMap (𝓞 H) (HorizontalField H))).toAlgebra
  have : IsScalarTower (𝓞 H) (HorizontalField H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (𝓞 H) H Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let A := (T.alg i).obj.V.unop.obj
  let s : A ≃ₐ[𝓞 H] (Fˣ ⧸ i.U.toSubgroup → 𝓞 i.L) := (T.alg i).split
  let b := AlgHom.liftEquiv (𝓞 H) (HorizontalField H) A Ω
  let x : HorizontalField H ⊗[𝓞 H] A →ₐ[HorizontalField H] Ω := T.point i
  have hc : ι.comp (algebraMap H _) = algebraMap H Ω := integral_constants T i
  let j : AlgebraicClosure H →ₐ[H] Ω := { ι with commutes' := RingHom.congr_fun hc }
  let e₁ := Equiv.ofBijective _ (integer_embeddings_bijective i.L)
  let e₂ := Equiv.ofBijective _ (embedding_lift_bijective (A := 𝓞 i.L) j)
  let e₃ := Equiv.ofBijective _ (pi_evaluation_bijective
    (B := 𝓞 H) (R := 𝓞 i.L) (K := Ω) (J := Fˣ ⧸ i.U.toSubgroup))
  let e := (((e₁.trans e₂).prodCongr (Equiv.refl _)).trans e₃).trans
    ((AlgEquiv.arrowCongr s.symm (AlgEquiv.refl : Ω ≃ₐ[𝓞 H] Ω)).trans b)
  have he (p : (i.L →ₐ[H] AlgebraicClosure H) × (Fˣ ⧸ i.U.toSubgroup)) (t : A) :
      e p (1 ⊗ₜ[𝓞 H] t) = ι (p.1 (((s t p.2 : 𝓞 i.L) : i.L))) :=
    (AlgHom.liftEquiv_tmul _ 1 t).trans (one_smul _ _)
  refine ⟨e.symm, e.symm_apply_eq.mpr ?_, fun y t ↦ ?_⟩
  · apply b.symm.injective
    exact AlgHom.ext fun t ↦ (T.evaluation i t).trans (he (i.L.val, 1) t).symm
  · exact (congrArg (fun f : HorizontalField H ⊗[𝓞 H] A →ₐ[HorizontalField H] Ω ↦
      f (1 ⊗ₜ[𝓞 H] t)) (e.apply_symm_apply y)).symm.trans (he (e.symm y) t)

section

open IsDedekindDomain IntermediateField

local notation "Hb" => AlgebraicClosure H

private theorem clear_coefficient_denominator (C : Subalgebra (𝓞 H) Hb) (x : Hb)
    (hx : x ∈ Algebra.adjoin H (C : Set Hb)) :
    ∃ b : 𝓞 H, b ≠ 0 ∧ algebraMap (𝓞 H) Hb b * x ∈ C := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rwa [map_one, one_mul]⟩
  | algebraMap r =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) r
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb1 : algebraMap (𝓞 H) H b ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr hb0
    refine ⟨b, hb0, ?_⟩
    rw [IsScalarTower.algebraMap_apply (𝓞 H) H Hb b, ← map_mul, mul_div_cancel₀ _ hb1,
      ← IsScalarTower.algebraMap_apply]
    exact C.algebraMap_mem a
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hx⟩ := hx
    obtain ⟨c, hc, hy⟩ := hy
    refine ⟨b * c, mul_ne_zero hb hc, ?_⟩
    have h : algebraMap (𝓞 H) Hb (b * c) * (x + y) =
        algebraMap (𝓞 H) Hb c * (algebraMap (𝓞 H) Hb b * x) +
          algebraMap (𝓞 H) Hb b * (algebraMap (𝓞 H) Hb c * y) := by rw [map_mul]; ring
    rw [h]
    exact C.add_mem (C.mul_mem (C.algebraMap_mem c) hx) (C.mul_mem (C.algebraMap_mem b) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, hx⟩ := hx
    obtain ⟨c, hc, hy⟩ := hy
    refine ⟨b * c, mul_ne_zero hb hc, ?_⟩
    rw [map_mul, mul_mul_mul_comm]
    exact C.mul_mem hx hy

private theorem étale_image_unramified {E : Type*} [CommRing E] [Algebra (𝓞 H) E]
    [Module.Finite (𝓞 H) E] [Algebra.FormallyUnramified (𝓞 H) E] (φ : E →ₐ[𝓞 H] Hb) :
    IsFiniteUnramifiedSubextension H (IntermediateField.adjoin H (Set.range φ)) := by
  set L := IntermediateField.adjoin H (Set.range φ) with hLdef
  let C : Subalgebra (𝓞 H) Hb := φ.range
  have hCf : Module.Finite (𝓞 H) C :=
    Module.Finite.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  have hCu : Algebra.FormallyUnramified (𝓞 H) C :=
    Algebra.FormallyUnramified.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hCd : IsDedekindDomain C := IsDedekindDomain.of_formallyUnramified (𝓞 H) C
  have hintB : ∀ e, IsIntegral (𝓞 H) (φ e) := fun e ↦
    (Algebra.IsIntegral.isIntegral (R := 𝓞 H) e).map φ
  have hint : ∀ x ∈ Set.range φ, IsIntegral H x := by
    rintro _ ⟨e, rfl⟩
    exact (hintB e).tower_top
  have hLf : FiniteDimensional H L := by
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := 𝓞 H) (M := E))
    have hL2 : L = IntermediateField.adjoin H (φ '' (s : Set E)) := by
      refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
        (IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _))
      rintro _ ⟨e, rfl⟩
      have he : e ∈ Submodule.span (𝓞 H) (s : Set E) := hs ▸ Submodule.mem_top
      induction he using Submodule.span_induction with
      | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [Algebra.smul_def, map_mul, φ.commutes, IsScalarTower.algebraMap_apply (𝓞 H) H Hb]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) hx
    rw [hL2]
    have : Finite (φ '' (s : Set E)) := (s.finite_toSet.image φ).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x hx ↦
      hint x (Set.image_subset_range _ _ hx)
  have hadj : ∀ x ∈ L, x ∈ Algebra.adjoin H (C : Set Hb) := fun x hx ↦ by
    have h := IntermediateField.adjoin_toSubalgebra (F := H) (Set.range φ)
    have hx' : x ∈ L.toSubalgebra := hx
    rw [hLdef, h] at hx'
    exact hx'
  let _ : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  refine ⟨hLf, ?_⟩
  have hCint : ∀ c : C, IsIntegral ℤ c.1 := by
    rintro ⟨_, ⟨e, rfl⟩⟩
    exact isIntegral_trans (R := ℤ) (A := 𝓞 H) _ (hintB e)
  let j : C →ₐ[𝓞 H] 𝓞 L :=
    { toFun := fun c ↦ ⟨⟨c.1, IntermediateField.subset_adjoin _ _ c.2⟩,
        (isIntegral_algHom_iff (L.val.restrictScalars ℤ) L.val.injective).mp (hCint c)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hj : Function.Surjective j := by
    intro x
    obtain ⟨b, hb, hbx⟩ := clear_coefficient_denominator C (x.1.1) (hadj _ x.1.2)
    have hinj : Function.Injective (algebraMap C Hb) := Subtype.val_injective
    let m : FractionRing C →+* Hb := IsFractionRing.lift (A := C) (g := algebraMap C Hb) hinj
    have hm : ∀ c : C, m (algebraMap C (FractionRing C) c) = c.1 := fun c ↦
      IsFractionRing.lift_algebraMap hinj c
    let y : FractionRing C := algebraMap C _ ⟨_, hbx⟩ / algebraMap C _ (algebraMap (𝓞 H) C b)
    have hbH : algebraMap (𝓞 H) Hb b ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 H) H Hb]
      exact (map_ne_zero _).mpr
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr hb)
    have hy : m y = x.1.1 := by
      rw [map_div₀, hm, hm]
      exact mul_div_cancel_left₀ _ hbH
    have hyi : IsIntegral C y := by
      obtain ⟨p, hp, hpx⟩ := (x.2 : IsIntegral ℤ x.1)
      refine ⟨p.map (Int.castRingHom C), hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      refine m.injective ?_
      rw [map_zero, Polynomial.hom_eval₂, hy]
      have h := congrArg (algebraMap L Hb) hpx
      rw [map_zero, Polynomial.hom_eval₂] at h
      rw [← h]
      congr 1
      exact RingHom.ext_int _ _
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hyi
    refine ⟨c, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change c.1 = x.1.1
    rw [← hm, hc, hy]
  have hfu : Algebra.FormallyUnramified (𝓞 H) (𝓞 L) :=
    Algebra.FormallyUnramified.of_surjective j hj
  exact fun w ↦ Algebra.formallyUnramified_iff_forall.mp hfu ⟨w.asIdeal, w.isPrime⟩

/-- inclusion of the integers of a subextension -/
private def integers_to_closure (L : IntermediateField H Hb) : 𝓞 L →ₐ[𝓞 H] Hb :=
  { (algebraMap L Hb).comp (algebraMap (𝓞 L) L) with commutes' := fun _ ↦ rfl }

private theorem embedding_into_integers (L : IntermediateField H Hb) {A : Type*} [CommRing A]
    [Algebra (𝓞 H) A] [Algebra.IsIntegral (𝓞 H) A] (χ : A →ₐ[𝓞 H] Hb) (h : ∀ a, χ a ∈ L) :
    ∃ χ' : A →ₐ[𝓞 H] 𝓞 L, (integers_to_closure L).comp χ' = χ := by
  have hint : ∀ a, IsIntegral ℤ (χ a) := fun a ↦
    isIntegral_trans (R := ℤ) (A := 𝓞 H) _ ((Algebra.IsIntegral.isIntegral (R := 𝓞 H) a).map χ)
  refine ⟨{ toFun := fun a ↦ ⟨⟨χ a, h a⟩,
              (isIntegral_algHom_iff (L.val.restrictScalars ℤ) L.val.injective).mp (hint a)⟩
            map_one' := Subtype.ext (Subtype.ext (map_one χ))
            map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (map_mul χ a b))
            map_zero' := Subtype.ext (Subtype.ext (map_zero χ))
            map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add χ a b))
            commutes' := fun b ↦ Subtype.ext (Subtype.ext (χ.commutes b)) }, ?_⟩
  exact AlgHom.ext fun a ↦ rfl

private theorem unramified_sheet_level (A : CommAlgCat.FiniteEtale.{0} (𝓞 H))
    (ψ : A.obj →ₐ[𝓞 H] Hb) :
    ∃ (L : FiniteGaloisIntermediateField H Hb), IsFiniteUnramifiedSubextension H L.toIntermediateField ∧
      ∃ f : A.obj →ₐ[𝓞 H] 𝓞 L, (integers_to_closure L.toIntermediateField).comp f = ψ := by
  let E := IntermediateField.adjoin H (Set.range ψ)
  obtain ⟨_, hE⟩ := (finite_unramified_iff E).1 (étale_image_unramified ψ)
  let L := normalClosure H E Hb
  have : Nonempty (E →ₐ[H] Hb) := ⟨E.val⟩
  have hL : IsFiniteUnramifiedSubextension H L := (finite_unramified_iff _).2
    ⟨inferInstance, fun p ↦ (Ideal.isUnramifiedIn_normalClosure_iff_of_normal
      (X := E) (Ω := Hb) p.asIdeal).2 (hE p)⟩
  refine ⟨⟨L⟩, hL, embedding_into_integers L ψ fun a ↦ ?_⟩
  exact le_normalClosure E (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)

private theorem action_map_injective (i : IntegralIndex F H) (a : IntegralAlgebra i)
    {P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ} {f g : a.obj ⟶ P}
    (h : ∀ t, a.split (f.hom.unop.hom.hom t) 1 = a.split (g.hom.unop.hom.hom t) 1) : f = g := by
  have commute (m : a.obj ⟶ P) (d : Fˣ) (t : P.V.unop.obj) :
      (a.obj.ρ d).asHom.unop.hom.hom (m.hom.unop.hom.hom t) =
        m.hom.unop.hom.hom ((P.ρ d).asHom.unop.hom.hom t) :=
    congrArg (fun k : a.obj.V ⟶ P.V ↦ k.unop.hom.hom t) (m.comm d)
  have eval (m : a.obj ⟶ P) (d : Fˣ) (t : P.V.unop.obj) :
      a.split (m.hom.unop.hom.hom t) (QuotientGroup.mk d) =
        a.split (m.hom.unop.hom.hom ((P.ρ d).asHom.unop.hom.hom t)) 1 := by
    rw [← commute]
    simpa only [mul_one] using (a.descent d (m.hom.unop.hom.hom t) 1).symm
  apply Action.Hom.ext
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro t
  apply a.split.injective
  funext q
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective i.U.toSubgroup q
  exact (eval f d t).trans ((h _).trans (eval g d t).symm)

private theorem sheet_scalar_factor {K : Type} [Field K] [Algebra (𝓞 H) K]
    (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ) :
    ∃ (U : SubD) (r : (Fˣ ⧸ U.toSubgroup) →* Aut ((CommAlgCat.FiniteEtale.fiber (𝓞 H) K).obj P.V)),
      ∀ (x : P.V.unop.obj →ₐ[𝓞 H] K) d q,
        (r (QuotientGroup.mk d * q)).asIso.hom x =
          ((r q).asIso.hom x).comp (P.ρ d).asHom.unop.hom.hom := by
  let E := CommAlgCat.FiniteEtale.fiber (𝓞 H) K
  let ρ := (E.mapAut P.V).comp P.ρAut
  let U : SubD := FiniteIndexNormalSubgroup.ofSubgroup ρ.ker
  let r := QuotientGroup.lift U.toSubgroup ρ le_rfl
  refine ⟨U, r, fun x d q ↦ ?_⟩
  have hr : r (QuotientGroup.mk d) = ρ d := rfl
  rw [map_mul, hr]
  rfl

private theorem coefficient_action_map {i : IntegralIndex F H} (a : IntegralAlgebra i)
    {P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ}
    (v : ∀ _ : Fˣ ⧸ i.U.toSubgroup, P.V.unop.obj →ₐ[𝓞 H] 𝓞 i.L)
    (hv : ∀ (d : Fˣ) q t, v (QuotientGroup.mk d * q) t = v q ((P.ρ d).asHom.unop.hom.hom t)) :
    ∃ f : a.obj ⟶ P, ∀ q t, a.split (f.hom.unop.hom.hom t) q = v q t := by
  let u := a.split.symm.toAlgHom.comp (AlgHom.pi v)
  have hu (q : Fˣ ⧸ i.U.toSubgroup) (t : P.V.unop.obj) : a.split (u t) q = v q t :=
    congrFun (a.split.apply_symm_apply _) q
  let f : a.obj ⟶ P :=
    { hom := (ObjectProperty.homMk (CommAlgCat.ofHom u)).op
      comm := fun d ↦ by
        apply Quiver.Hom.unop_inj
        apply congrArg (fun φ : P.V.unop.obj →ₐ[𝓞 H] a.obj.V.unop.obj ↦
          (ObjectProperty.homMk (CommAlgCat.ofHom φ) : P.V.unop ⟶ a.obj.V.unop))
        apply AlgHom.ext
        intro t
        apply a.split.injective
        funext q
        change a.split ((a.obj.ρ d).asHom.unop.hom.hom (u t)) q =
          a.split (u ((P.ρ d).asHom.unop.hom.hom t)) q
        rw [a.descent, hu, hu, hv] }
  exact ⟨f, hu⟩

private theorem pointed_transition (T : IntegralSystem M Ω ι) {i j : IntegralIndex F H}
    (h : i.L ≤ j.L) (u : j.U ≤ i.U) :
    ∃ f : (T.alg j).obj ⟶ (T.alg i).obj,
      (∀ t q, (T.alg j).split (f.hom.unop.hom.hom t) q =
        RingOfIntegers.mapAlgHom (IntermediateField.inclusion h)
          ((T.alg i).split t (QuotientGroup.map j.U.toSubgroup i.U.toSubgroup (MonoidHom.id Fˣ) u q))) ∧
      (horizontalFiberFunctor M Ω).map ((pullbackToQuotient M).map f) (T.point j) =
        T.point i := by
  let k := IntermediateField.inclusion (show i.L.toIntermediateField ≤ j.L.toIntermediateField from h)
  let q := QuotientGroup.map j.U.toSubgroup i.U.toSubgroup (MonoidHom.id Fˣ) u
  let a := T.alg i
  let b := T.alg j
  let R := a.obj.V.unop.obj
  let R' := b.obj.V.unop.obj
  let v (z : Fˣ ⧸ j.U.toSubgroup) : R →ₐ[𝓞 H] 𝓞 j.L :=
    (RingOfIntegers.mapAlgHom k).comp
      ((Pi.evalAlgHom (𝓞 H) (fun _ ↦ 𝓞 i.L) (q z)).comp a.split.toAlgHom)
  obtain ⟨f, hf⟩ := coefficient_action_map b v (fun d z t ↦ by
    change RingOfIntegers.mapAlgHom k (a.split t (q (QuotientGroup.mk d * z))) =
      RingOfIntegers.mapAlgHom k (a.split ((a.obj.ρ d).asHom.unop.hom.hom t) (q z))
    rw [a.descent, map_mul]
    rfl)
  refine ⟨f, fun t z ↦ hf z t, ?_⟩
  let : Algebra (𝓞 H) (HorizontalField H) := (horizontalTest H).algebraMapB.toAlgebra
  let : Algebra (𝓞 H) Ω :=
    ((algebraMap (HorizontalField H) Ω).comp (algebraMap (𝓞 H) (HorizontalField H))).toAlgebra
  have : IsScalarTower (𝓞 H) (HorizontalField H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let x : HorizontalField H ⊗[𝓞 H] R →ₐ[HorizontalField H] Ω := T.point i
  let y : HorizontalField H ⊗[𝓞 H] R' →ₐ[HorizontalField H] Ω := T.point j
  let w := f.hom.unop.hom.hom
  change y.comp (Algebra.TensorProduct.map (AlgHom.id _ _) w) = x
  apply (AlgHom.liftEquiv (𝓞 H) (HorizontalField H) R Ω).symm.injective
  apply AlgHom.ext
  intro t
  simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]
  refine (T.evaluation j (w t)).trans (Eq.trans ?_ (T.evaluation i t).symm)
  rw [show b.split (w t) 1 = v 1 t from hf 1 t]
  change ι (j.L.val (↑(RingOfIntegers.mapAlgHom k (a.split t (q 1))))) = _
  rw [map_one]
  rfl

private theorem quotient_sheet_factor
    (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ) (ψ : P.V.unop.obj →ₐ[𝓞 H] Hb) :
    ∃ i : IntegralIndex F H, ∀ a : IntegralAlgebra i,
      ∃ f : a.obj ⟶ P, ∀ t, i.L.val (↑(a.split (f.hom.unop.hom.hom t) 1)) = ψ t := by
  obtain ⟨L, hun, u, hu⟩ := unramified_sheet_level P.V.unop ψ
  obtain ⟨U, r, hr⟩ := sheet_scalar_factor (K := Hb) P
  have hinside : L.toIntermediateField ≤ Hur := by
    rw [maximalUnramifiedExtension_def]
    exact le_iSup₂_of_le _ hun le_rfl
  let i : IntegralIndex F H := ⟨⟨L, U⟩, hun, hinside⟩
  choose d hd using QuotientGroup.mk'_surjective U.toSubgroup
  let v (q : Fˣ ⧸ U.toSubgroup) := u.comp (P.ρ (d q)).asHom.unop.hom.hom
  let k := integers_to_closure L.toIntermediateField
  let rψ (q : Fˣ ⧸ U.toSubgroup) : P.V.unop.obj →ₐ[𝓞 H] Hb := (r q).asIso.hom ψ
  have h₁ : rψ 1 = ψ := by
    change (r 1).asIso.hom ψ = _
    rw [map_one]
    rfl
  have hmul (b : Fˣ) (q : Fˣ ⧸ U.toSubgroup) :
      rψ (QuotientGroup.mk b * q) = (rψ q).comp (P.ρ b).asHom.unop.hom.hom := hr ψ b q
  have hkv (q : Fˣ ⧸ U.toSubgroup) (t : P.V.unop.obj) :
      k (v q t) = rψ q t := by
    have eq := hmul (d q) 1
    rw [mul_one, h₁, ← QuotientGroup.mk'_apply, hd q] at eq
    exact (AlgHom.congr_fun hu _).trans (AlgHom.congr_fun eq t).symm
  have hk : Function.Injective k := L.val.injective.comp RingOfIntegers.coe_injective
  refine ⟨i, fun a ↦ ?_⟩
  obtain ⟨f, hf⟩ := coefficient_action_map a v (fun b q t ↦ hk (by
    rw [hkv, hkv, hmul]
    rfl))
  refine ⟨f, fun t ↦ ?_⟩
  change k (a.split (f.hom.unop.hom.hom t) 1) = ψ t
  rw [hf, hkv, h₁]

end

section

private theorem integral_represents_pullbacks (T : IntegralSystem M Ω ι)
    (i₀ : IntegralIndex F H) :
    ∀ (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ),
      (∀ i, Function.Injective (fun f : (T.level i).cover ⟶ (pullbackToQuotient M).obj P ↦
        (horizontalFiberFunctor M Ω).map f (T.point i))) ∧
      (∀ y : (horizontalFiberFunctor M Ω).obj ((pullbackToQuotient M).obj P),
        ∃ i, ∃ f : (T.level i).cover ⟶ (pullbackToQuotient M).obj P,
          (horizontalFiberFunctor M Ω).map f (T.point i) = y) := by
  let L := pullbackToQuotient M
  let Φ := horizontalFiberFunctor M Ω
  have : L.IsEquivalence := gluing_integralQuotient_pullback_isEquivalence M
  let : Algebra H Ω := ((algebraMap (HorizontalField H) Ω).comp (algebraMap H _)).toAlgebra
  let : Algebra (𝓞 H) Ω :=
    ((algebraMap H Ω).comp (algebraMap (𝓞 H) H)).toAlgebra
  have : IsScalarTower (𝓞 H) H Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j : AlgebraicClosure H →ₐ[H] Ω :=
    { ι with commutes' := RingHom.congr_fun (integral_constants T i₀) }
  obtain ⟨e, he⟩ := gluing_fibre_comparison M Ω
  let label (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ) (z : Φ.obj (L.obj P)) :
      P.V.unop.obj →ₐ[𝓞 H] Ω := e.hom.app P z
  have heval (i : IntegralIndex F H) (t : (T.alg i).obj.V.unop.obj) :
      label (T.alg i).obj (T.point i) t =
        ι (i.L.val (↑((T.alg i).split t 1))) :=
    (he _ _ t).trans (T.evaluation i t)
  have hinj (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ) :
      Function.Injective (label P) :=
    (FintypeCat.equivEquivIso.symm (e.app P)).injective
  have natural (P Q : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ)
      (f : P ⟶ Q) (z : Φ.obj (L.obj P)) :
      label Q (Φ.map (L.map f) z) = (label P z).comp f.hom.unop.hom.hom :=
    ConcreteCategory.congr_hom (e.hom.naturality f) z
  intro P
  constructor
  · intro i f g eq
    obtain ⟨f, rfl⟩ := L.map_surjective f
    obtain ⟨g, rfl⟩ := L.map_surjective g
    apply congrArg (L.map (Y := P))
    apply action_map_injective i (T.alg i)
    intro t
    have h : label P (Φ.map (L.map f) (T.point i)) = label P (Φ.map (L.map g) (T.point i)) :=
      congrArg (label P) eq
    rw [natural, natural] at h
    have ht := AlgHom.congr_fun h t
    change label (T.alg i).obj (T.point i) (f.hom.unop.hom.hom t) =
      label (T.alg i).obj (T.point i) (g.hom.unop.hom.hom t) at ht
    rw [heval, heval] at ht
    exact RingOfIntegers.coe_injective (i.L.val.injective (ι.injective ht))
  · intro y
    let y' := label P y
    obtain ⟨ψ, hψ⟩ := (embedding_lift_bijective j).2 y'
    obtain ⟨i, hi⟩ := quotient_sheet_factor P ψ
    obtain ⟨f, hf⟩ := hi (T.alg i)
    refine ⟨i, L.map f, ?_⟩
    change Φ.map (L.map f) (T.point i) = y
    apply hinj P
    rw [natural]
    apply AlgHom.ext
    intro t
    exact (heval i _).trans ((congrArg ι (hf t)).trans (AlgHom.congr_fun hψ t))

end

/-- Paper: Complete IV.1.10.1.1, p. 405. The pointed integral tower represents the fibre. -/
theorem integral_universal (T : IntegralSystem M Ω ι) : Represents T.level := by
  let U : SubD := FiniteIndexNormalSubgroup.ofSubgroup ⊤
  let i₀ : IntegralIndex F H := ⟨⟨⊥, U⟩, unramified_bot, bot_le⟩
  let L := pullbackToQuotient M
  let Φ := horizontalFiberFunctor M Ω
  have : L.IsEquivalence := gluing_integralQuotient_pullback_isEquivalence M
  refine ⟨⟨i₀⟩, ?_, ?_, ?_⟩
  · intro i j
    let k : IntegralIndex F H := ⟨⟨i.L ⊔ j.L, i.U ⊓ j.U⟩,
      unramified_sup i.unramified j.unramified, sup_le i.inside j.inside⟩
    obtain ⟨f, _, hf⟩ := pointed_transition T (i := i) (j := k) le_sup_left inf_le_left
    obtain ⟨g, _, hg⟩ := pointed_transition T (i := j) (j := k) le_sup_right inf_le_right
    exact ⟨k, L.map f, L.map g, hf, hg⟩
  · intro i Y f g h
    let e := L.objObjPreimageIso Y
    apply (cancel_mono e.inv).1
    apply (integral_represents_pullbacks T i₀ (L.objPreimage Y)).1 i
    change Φ.map f (T.point i) = Φ.map g (T.point i) at h
    change Φ.map (f ≫ e.inv) (T.point i) = Φ.map (g ≫ e.inv) (T.point i)
    rw [Φ.map_comp, Φ.map_comp]
    exact (FintypeCat.comp_apply _ _ _).trans
      ((congrArg (Φ.map e.inv) h).trans (FintypeCat.comp_apply _ _ _).symm)
  · intro Y y
    let e := L.objObjPreimageIso Y
    obtain ⟨i, f, hf⟩ := (integral_represents_pullbacks T i₀ (L.objPreimage Y)).2 (Φ.map e.inv y)
    refine ⟨i, f ≫ e.hom, ?_⟩
    change Φ.map (f ≫ e.hom) (T.point i) = y
    rw [Φ.map_comp]
    exact (FintypeCat.comp_apply _ _ _).trans
      ((congrArg (Φ.map e.hom) hf).trans (FintypeCat.inv_hom_id_apply (Φ.mapIso e) y))

section

open scoped PreGaloisCategory

variable {C : Type*} [Category C] {Φ : C ⥤ FintypeCat.{0}} {I : Type*}
  {X : I → Pointed Φ} {G : Type*} [Group G]

private theorem sheet_ext (r : Represents X) (a b : Φ ⟶ Φ)
    (h : ∀ i, a.app (X i).cover (X i).sheet = b.app (X i).cover (X i).sheet) : a = b := by
  apply NatTrans.ext
  funext Y
  apply FintypeCat.hom_ext
  intro y
  obtain ⟨i, f, rfl⟩ := r.exhaustive Y y
  exact (ConcreteCategory.congr_hom (a.naturality f) (X i).sheet).trans
    ((congrArg (Φ.map f) (h i)).trans (ConcreteCategory.congr_hom (b.naturality f) (X i).sheet).symm)

-- Extend a compatible choice of sheets to an endomorphism by evaluating any
-- pointed presentation of the input. A common refinement proves independence.
private theorem sheet_end (r : Represents X) (z : ∀ i, Φ.obj (X i).cover)
    (hz : ∀ i j, ∃ k, ∃ (f : (X k).cover ⟶ (X i).cover) (g : (X k).cover ⟶ (X j).cover),
      Φ.map f (X k).sheet = (X i).sheet ∧ Φ.map g (X k).sheet = (X j).sheet ∧
      Φ.map f (z k) = z i ∧ Φ.map g (z k) = z j) :
    ∃ a : Φ ⟶ Φ, ∀ i, a.app (X i).cover (X i).sheet = z i := by
  choose j f hf using r.exhaustive
  let a (Y : C) (y : Φ.obj Y) := Φ.map (f Y y) (z (j Y y))
  have ha (Y : C) (i : I) (p : (X i).cover ⟶ Y) :
      a Y (Φ.map p (X i).sheet) = Φ.map p (z i) := by
    let y := Φ.map p (X i).sheet
    obtain ⟨k, u, v, hu, hv, hu', hv'⟩ := hz (j Y y) i
    have eq : u ≫ f Y y = v ≫ p := by
      apply r.injective k Y
      dsimp only
      rw [Φ.map_comp, Φ.map_comp, FintypeCat.comp_apply, FintypeCat.comp_apply, hu, hv, hf]
    have h := ConcreteCategory.congr_hom (congrArg Φ.map eq) (z k)
    rw [Φ.map_comp, Φ.map_comp, FintypeCat.comp_apply, FintypeCat.comp_apply, hu', hv'] at h
    exact h
  refine ⟨⟨fun Y ↦ FintypeCat.homMk (a Y), ?_⟩, fun i ↦ ?_⟩
  · intro Y Z p
    apply FintypeCat.hom_ext
    intro y
    obtain ⟨i, u, rfl⟩ := r.exhaustive Y y
    change a Z (Φ.map p (Φ.map u (X i).sheet)) = Φ.map p (a Y (Φ.map u (X i).sheet))
    rw [ha, ← FintypeCat.comp_apply, ← Φ.map_comp, ha, Φ.map_comp, FintypeCat.comp_apply]
  · change a _ (X i).sheet = z i
    simpa only [Φ.map_id, FintypeCat.id_apply] using ha _ i (𝟙 _)

private theorem sheet_action (r : Represents X) (z : ∀ i, G → Φ.obj (X i).cover)
    (one : ∀ i, z i 1 = (X i).sheet)
    (right : ∀ i h, ∃ d : Aut (X i).cover, ∀ g, Φ.map d.asIso.hom (z i g) = z i (g * h))
    (common : ∀ i j, ∃ k, ∃ (f : (X k).cover ⟶ (X i).cover) (p : (X k).cover ⟶ (X j).cover),
      ∀ g, Φ.map f (z k g) = z i g ∧ Φ.map p (z k g) = z j g) :
    ∃ a : G →* Aut Φ, ∀ g i, (a g).asIso.hom.app (X i).cover (X i).sheet = z i g := by
  have hex (g : G) := sheet_end r (fun i ↦ z i g) (fun i j ↦ by
    obtain ⟨k, f, p, h⟩ := common i j
    have ho := h 1
    rw [one, one, one] at ho
    exact ⟨k, f, p, ho.1, ho.2, h g⟩)
  choose a ha using hex
  have hi : a 1 = 𝟙 Φ := sheet_ext r _ _ fun i ↦ (ha 1 i).trans (one i)
  have hm (g h : G) : a (g * h) = a h ≫ a g := by
    apply sheet_ext r
    intro i
    obtain ⟨d, hd⟩ := right i h
    have h1 := hd 1
    rw [one, one_mul] at h1
    simp only [NatTrans.comp_app, FintypeCat.comp_apply, ha]
    rw [← h1, ← hd, ← ha g i]
    exact (ConcreteCategory.congr_hom ((a g).naturality d.asIso.hom) (X i).sheet).symm
  let b (g : G) : Aut Φ := Aut.of ⟨a g, a g⁻¹,
    by rw [← hm, inv_mul_cancel, hi], by rw [← hm, mul_inv_cancel, hi]⟩
  exact ⟨⟨⟨b, Aut.ext (Iso.ext hi)⟩, fun g h ↦ Aut.ext (Iso.ext (hm g h))⟩, ha⟩

variable [TopologicalSpace G] [CompactSpace G]

-- For each fibre automorphism, the sets of group elements realizing its
-- marked value form a directed family of nonempty closed sets. Their
-- intersection gives a single element realizing all its components.
private theorem sheet_product (r : Represents X) (z : ∀ i, G → Φ.obj (X i).cover)
    (one : ∀ i, z i 1 = (X i).sheet)
    (right : ∀ i h, ∃ d : Aut (X i).cover, ∀ g, Φ.map d.asIso.hom (z i g) = z i (g * h))
    (common : ∀ i j, ∃ k, ∃ (f : (X k).cover ⟶ (X i).cover) (p : (X k).cover ⟶ (X j).cover),
      ∀ g, Φ.map f (z k g) = z i g ∧ Φ.map p (z k g) = z j g)
    (onto : ∀ i, Function.Surjective (z i)) (sep : ∀ g h, (∀ i, z i g = z i h) → g = h)
    (cont : ∀ i, Continuous (z i)) :
    ∃ e : Aut Φ ≃ₜ* G, ∀ γ i, γ.asIso.hom.app (X i).cover (X i).sheet = z i (e γ) := by
  obtain ⟨a, ha⟩ := sheet_action r z one right common
  have inj : Function.Injective a := fun g h he ↦ sep g h fun i ↦ by rw [← ha, ← ha, he]
  have surj : Function.Surjective a := by
    intro γ
    let s (i : I) : Set G := {g | z i g = γ.asIso.hom.app (X i).cover (X i).sheet}
    have hc (i) : IsClosed (s i) := isClosed_eq (cont i) continuous_const
    have hd : Directed (· ⊇ ·) s := by
      intro i j
      obtain ⟨k, f, p, h⟩ := common i j
      have sub (l) (u : (X k).cover ⟶ (X l).cover)
          (hu : ∀ g, Φ.map u (z k g) = z l g) : s k ⊆ s l := by
        intro g hg
        have ho := hu 1
        rw [one, one] at ho
        exact (hu g).symm.trans ((congrArg (Φ.map u) hg).trans
          ((ConcreteCategory.congr_hom (γ.asIso.hom.naturality u) (X k).sheet).symm.trans
            (congrArg (γ.asIso.hom.app _) ho)))
      exact ⟨k, sub i f (fun g ↦ (h g).1), sub j p (fun g ↦ (h g).2)⟩
    have := r.inhabited
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s hd
      (fun i ↦ onto i _) (fun i ↦ (hc i).isCompact) hc
    exact ⟨g, Aut.ext (Iso.ext (sheet_ext r _ _ fun i ↦ (ha g i).trans (Set.mem_iInter.mp hg i)))⟩
  let e := MulEquiv.ofBijective a ⟨inj, surj⟩
  have hcont : Continuous e := by
    apply continuous_of_isClosed_graph
    have eq : Function.graph e = ⋂ i, {p : G × Aut Φ | z i p.1 = p.2 • (X i).sheet} := by
      ext ⟨g, γ⟩
      rw [Function.mem_graph, Set.mem_iInter]
      exact ⟨fun h i ↦ h ▸ (ha g i).symm,
        fun h ↦ Aut.ext (Iso.ext (sheet_ext r _ _ fun i ↦ (ha g i).trans (h i)))⟩
    rw [eq]
    exact isClosed_iInter fun i ↦ isClosed_eq ((cont i).comp continuous_fst)
      (continuous_snd.smul continuous_const)
  have hc := hcont.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)
  refine ⟨⟨e.symm, hc, hcont⟩, fun γ i ↦ ?_⟩
  exact (congrArg (fun b : Aut Φ ↦ b.asIso.hom.app (X i).cover (X i).sheet)
    (e.apply_symm_apply γ)).symm.trans (ha _ _)

end

section

private theorem regular_of_sheets {C : Type*} [Category C] {Φ : C ⥤ FintypeCat.{0}}
    {G : Type} [Group G] (X : Pointed Φ) (q : Aut Φ →* G) (hq : Function.Surjective q)
    (s : G ≃ Φ.obj X.cover) (marked : s 1 = X.sheet)
    (act : ∀ γ : Aut Φ, γ.asIso.hom.app X.cover X.sheet = s (q γ))
    (right : ∀ h, ∃ d : Aut X.cover, ∀ g, Φ.map d.asIso.hom (s g) = s (g * h))
    (inj : Function.Injective (fun f : X.cover ⟶ X.cover ↦ Φ.map f X.sheet)) :
    Nonempty (Regular X q) := by
  choose d hd using right
  have ev (h) : Φ.map (d h).asIso.hom X.sheet = s h := by
    rw [← marked, hd, one_mul]
  let deck : Gᵐᵒᵖ →* Aut X.cover :=
    { toFun := fun h ↦ d h.unop
      map_one' := Aut.ext (Iso.ext (inj (by
        change Φ.map (d 1).asIso.hom X.sheet = Φ.map (𝟙 _) X.sheet
        rw [ev, marked, Φ.map_id, FintypeCat.id_apply])))
      map_mul' g h := Aut.ext (Iso.ext (inj (by
        change Φ.map (d (h.unop * g.unop)).asIso.hom X.sheet =
          Φ.map ((d h.unop).asIso.hom ≫ (d g.unop).asIso.hom) X.sheet
        rw [Φ.map_comp, FintypeCat.comp_apply, ev, ev, hd]))) }
  have bij : Function.Bijective deck := by
    constructor
    · intro g h he
      apply MulOpposite.unop_injective
      apply s.injective
      rw [← ev, ← ev, show d g.unop = d h.unop from he]
    · intro δ
      obtain ⟨h, hh⟩ := s.surjective (Φ.map δ.asIso.hom X.sheet)
      exact ⟨MulOpposite.op h, Aut.ext (Iso.ext (inj ((ev h).trans hh)))⟩
  let b := MulEquiv.ofBijective deck bij
  refine ⟨⟨hq, s.symm, s.symm_apply_eq.mpr marked.symm, ?_, b.symm, ?_⟩⟩
  · intro γ x
    obtain ⟨h, rfl⟩ := s.surjective x
    rw [s.symm_apply_apply, ← ev]
    have hn := ConcreteCategory.congr_hom (γ.asIso.hom.naturality (d h).asIso.hom) X.sheet
    rw [FintypeCat.comp_apply, FintypeCat.comp_apply, act, hd] at hn
    exact s.symm_apply_eq.mpr hn
  · intro δ x
    obtain ⟨h, rfl⟩ := b.surjective δ
    obtain ⟨g, rfl⟩ := s.surjective x
    rw [b.symm_apply_apply, s.symm_apply_apply]
    exact s.symm_apply_eq.mpr (hd h.unop g)

end

section

private theorem integral_projection_surjective (i : IntegralIndex F H) :
    Function.Surjective (projection i) := by
  let K := maximalUnramifiedExtension H
  let f := IntermediateField.inclusion i.inside
  let : Algebra i.L K := f.toAlgebra
  let : IsScalarTower H i.L K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : Normal H K := maximalUnramifiedExtension_normal
  let r := Classical.choice (restriction_nonempty i)
  have hr : r.gal = AlgEquiv.restrictNormalHom i.L := by
    apply MonoidHom.ext
    intro σ
    apply AlgEquiv.ext
    intro x
    apply f.injective
    exact (r.restrict σ x).trans (σ.restrictNormal_commutes i.L x).symm
  rintro ⟨τ, q⟩
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective K τ
  obtain ⟨d, hd⟩ := QuotientGroup.mk'_surjective i.U.toSubgroup q
  exact ⟨⟨σ, ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) d⟩,
    Prod.ext ((DFunLike.congr_fun hr σ).trans hσ) hd⟩

private theorem projection_separates (a b : Gal(Hur/H) × Dhat)
    (h : ∀ i : IntegralIndex F H, projection i a = projection i b) : a = b := by
  apply Prod.ext
  · apply AlgEquiv.ext
    intro x
    let V : OpenSubgroup Gal(Hur/H) :=
      ⟨MulAction.stabilizer _ x, stabilizer_isOpen_of_isIntegral x⟩
    obtain ⟨i, _, hi⟩ := integral_cofinal (V.comap (MonoidHom.fst _ Dhat) continuous_fst)
    have he : a.1.symm (b.1 x) = x := hi (show a⁻¹ * b ∈ (projection i).ker by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h i, inv_mul_cancel])
    exact ((a.1.symm_apply_eq).mp he).symm
  · apply Subtype.ext
    funext U
    let i : IntegralIndex F H := ⟨⟨⊥, U⟩, unramified_bot, bot_le⟩
    exact congrArg Prod.snd (h i)

private theorem projection_lc (i : IntegralIndex F H) : IsLocallyConstant (projection i) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro a
  refine ⟨(fun b ↦ a⁻¹ * b) ⁻¹' ((projection i).ker : Set _),
    (integral_open i).1.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · change a⁻¹ * a ∈ (projection i).ker
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  · intro b hb
    have h : projection i (a⁻¹ * b) = 1 := hb
    rw [map_mul, map_inv, inv_mul_eq_one] at h
    exact h.symm

private theorem labelled_sheets (T : IntegralSystem M Ω ι) (i : IntegralIndex F H) :
    ∃ s : (Gal(i.L/H) × (Fˣ ⧸ i.U.toSubgroup)) ≃ (horizontalFiberFunctor M Ω).obj (T.level i).cover,
      s 1 = (T.level i).sheet ∧ ∀ p t,
        letI := (horizontalTest H).algebraMapB.toAlgebra
        let x : HorizontalField H ⊗[𝓞 H] (T.alg i).obj.V.unop.obj →ₐ[HorizontalField H] Ω := s p
        x (1 ⊗ₜ[𝓞 H] t) = ι (i.L.val (p.1 (((T.alg i).split t p.2 : 𝓞 i.L) : i.L))) := by
  obtain ⟨e, ho, he⟩ := integral_sheets T i
  let b := (Normal.algHomEquivAut H (AlgebraicClosure H) i.L).symm.prodCongr
    (Equiv.refl (Fˣ ⧸ i.U.toSubgroup))
  refine ⟨b.trans e.symm, e.symm_apply_eq.mpr ho.symm, fun p t ↦ ?_⟩
  have h := he (e.symm (b p)) t
  dsimp only at h
  rw [e.apply_symm_apply] at h
  exact h

-- Pull back a coefficient function by right translation on the cosets,
-- then act on its value by the field automorphism. This commutes with descent.
private theorem labelled_deck (T : IntegralSystem M Ω ι) (i : IntegralIndex F H)
    (s : (Gal(i.L/H) × (Fˣ ⧸ i.U.toSubgroup)) ≃ (horizontalFiberFunctor M Ω).obj (T.level i).cover)
    (he : ∀ p t,
      letI := (horizontalTest H).algebraMapB.toAlgebra
      let x : HorizontalField H ⊗[𝓞 H] (T.alg i).obj.V.unop.obj →ₐ[HorizontalField H] Ω := s p
      x (1 ⊗ₜ[𝓞 H] t) = ι (i.L.val (p.1 (((T.alg i).split t p.2 : 𝓞 i.L) : i.L))))
    (h : Gal(i.L/H) × (Fˣ ⧸ i.U.toSubgroup)) :
    ∃ d : Aut (T.level i).cover, ∀ p,
      (horizontalFiberFunctor M Ω).map d.asIso.hom (s p) = s (p * h) := by
  let τ := h.1
  let q := h.2
  let a := T.alg i
  let τ' := RingOfIntegers.mapAlgEquiv τ
  let R := a.obj.V.unop.obj
  let r := (AlgEquiv.piCongrLeft (𝓞 H) (fun _ : Fˣ ⧸ i.U.toSubgroup ↦ 𝓞 i.L)
    (Equiv.mulRight q)).symm.trans (AlgEquiv.piCongrRight fun _ ↦ τ')
  let rA : R ≃ₐ[𝓞 H] R := a.split.trans (r.trans a.split.symm)
  have hr (t : R) (z : Fˣ ⧸ i.U.toSubgroup) : a.split (rA t) z = τ' (a.split t (z * q)) :=
    congrFun (a.split.apply_symm_apply _) z
  let f := (CommAlgCat.FiniteEtale.isoMk (S := a.obj.V.unop) (T := a.obj.V.unop) rA).op
  let n : a.obj ≅ a.obj := Action.mkIso f (fun d ↦ by
    apply Quiver.Hom.unop_inj
    apply congrArg (fun φ : R →ₐ[𝓞 H] R ↦
      (ObjectProperty.homMk (CommAlgCat.ofHom φ) : a.obj.V.unop ⟶ a.obj.V.unop))
    apply AlgHom.ext
    intro t
    apply a.split.injective
    funext z
    let v := (a.obj.ρ d).asHom.unop.hom.hom
    change a.split (v (rA t)) z = a.split (rA (v t)) z
    rw [a.descent, hr, hr, a.descent, mul_assoc])
  refine ⟨Aut.of ((pullbackToQuotient M).mapIso n), fun p ↦ ?_⟩
  let : Algebra (𝓞 H) (HorizontalField H) := (horizontalTest H).algebraMapB.toAlgebra
  let : Algebra (𝓞 H) Ω :=
    ((algebraMap (HorizontalField H) Ω).comp (algebraMap (𝓞 H) (HorizontalField H))).toAlgebra
  have : IsScalarTower (𝓞 H) (HorizontalField H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let x : HorizontalField H ⊗[𝓞 H] R →ₐ[HorizontalField H] Ω := s p
  let y' : HorizontalField H ⊗[𝓞 H] R →ₐ[HorizontalField H] Ω := s (p * h)
  change x.comp (Algebra.TensorProduct.map (AlgHom.id _ _) rA.toAlgHom) = y'
  apply (AlgHom.liftEquiv (𝓞 H) (HorizontalField H) R Ω).symm.injective
  apply AlgHom.ext
  intro t
  simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]
  refine (he p (rA t)).trans (Eq.trans ?_ (he (p * h) t).symm)
  rw [hr]
  rfl

private theorem labelled_transition (T : IntegralSystem M Ω ι)
    (s : ∀ i : IntegralIndex F H, (Gal(i.L/H) × (Fˣ ⧸ i.U.toSubgroup)) ≃ (horizontalFiberFunctor M Ω).obj (T.level i).cover)
    (he : ∀ i p t,
      letI := (horizontalTest H).algebraMapB.toAlgebra
      let x : HorizontalField H ⊗[𝓞 H] (T.alg i).obj.V.unop.obj →ₐ[HorizontalField H] Ω := s i p
      x (1 ⊗ₜ[𝓞 H] t) = ι (i.L.val (p.1 (((T.alg i).split t p.2 : 𝓞 i.L) : i.L))))
    {i j : IntegralIndex F H} (h : i.L ≤ j.L) (u : j.U ≤ i.U) :
    ∃ f : (T.level j).cover ⟶ (T.level i).cover, ∀ g,
      (horizontalFiberFunctor M Ω).map f (s j (projection j g)) = s i (projection i g) := by
  obtain ⟨f, hf, _⟩ := pointed_transition T h u
  refine ⟨(pullbackToQuotient M).map f, fun g ↦ ?_⟩
  let : Algebra (𝓞 H) (HorizontalField H) := (horizontalTest H).algebraMapB.toAlgebra
  let : Algebra (𝓞 H) Ω :=
    ((algebraMap (HorizontalField H) Ω).comp (algebraMap (𝓞 H) (HorizontalField H))).toAlgebra
  have : IsScalarTower (𝓞 H) (HorizontalField H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let x : HorizontalField H ⊗[𝓞 H] (T.alg i).obj.V.unop.obj →ₐ[HorizontalField H] Ω :=
    s i (projection i g)
  let y : HorizontalField H ⊗[𝓞 H] (T.alg j).obj.V.unop.obj →ₐ[HorizontalField H] Ω :=
    s j (projection j g)
  let w := f.hom.unop.hom.hom
  change y.comp (Algebra.TensorProduct.map (AlgHom.id _ _) w) = x
  apply (AlgHom.liftEquiv (𝓞 H) (HorizontalField H) (T.alg i).obj.V.unop.obj Ω).symm.injective
  apply AlgHom.ext
  intro t
  simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]
  refine (he j (projection j g) (w t)).trans (Eq.trans ?_ (he i (projection i g) t).symm)
  have hj : (projection j g).2 = project j.U g.2 := rfl
  rw [hj, hf, project_factor u]
  let a : i.L := ((T.alg i).split t (project i.U g.2) : 𝓞 i.L)
  apply congrArg ι
  exact congrArg (maximalUnramifiedExtension H).val (((Classical.choice (restriction_nonempty j)).restrict g.1
    (IntermediateField.inclusion h a)).trans
      ((Classical.choice (restriction_nonempty i)).restrict g.1 a).symm)

end

open scoped PreGaloisCategory in
/-- Paper: Complete IV.1.10.1.1, p. 405. Regular monodromy, connectedness and deck groups,
simultaneously for all levels under the product identification (IV.1.1.1.4). -/
theorem integral_regular (T : IntegralSystem M Ω ι) :
    ∃ e : Aut (horizontalFiberFunctor M Ω) ≃ₜ* Gal(Hur/H) × Dhat, ∀ i,
      Nonempty (Regular (T.level i) ((projection i).comp e.toMulEquiv.toMonoidHom)) := by
  have : Normal H Hur := maximalUnramifiedExtension_normal
  have : IsGalois H Hur := ⟨⟩
  choose s ho he using labelled_sheets T
  let z (i : IntegralIndex F H) := fun g ↦ s i (projection i g)
  have right := fun i ↦ labelled_deck T i (s i) (he i)
  have r := integral_universal T
  obtain ⟨e, ha⟩ := sheet_product r z
    (fun i ↦ (congrArg (s i) (map_one (projection i))).trans (ho i))
    (fun i h ↦ by
      obtain ⟨d, hd⟩ := right i (projection i h)
      exact ⟨d, fun g ↦ (hd (projection i g)).trans (congrArg (s i) (map_mul (projection i) g h).symm)⟩)
    (fun i j ↦ by
      let k : IntegralIndex F H := ⟨⟨i.L ⊔ j.L, i.U ⊓ j.U⟩,
        unramified_sup i.unramified j.unramified, sup_le i.inside j.inside⟩
      obtain ⟨f, hf⟩ := labelled_transition T s he (i := i) (j := k) le_sup_left inf_le_left
      obtain ⟨p, hp⟩ := labelled_transition T s he (i := j) (j := k) le_sup_right inf_le_right
      exact ⟨k, f, p, fun g ↦ ⟨hf g, hp g⟩⟩)
    (fun i ↦ (s i).surjective.comp (integral_projection_surjective i))
    (fun g h eq ↦ projection_separates g h fun i ↦ (s i).injective (eq i))
    (fun i ↦ IsLocallyConstant.continuous (f := z i) fun U ↦ projection_lc i (s i ⁻¹' U))
  exact ⟨e, fun i ↦ regular_of_sheets (T.level i)
    ((projection i).comp e.toMulEquiv.toMonoidHom)
    ((integral_projection_surjective i).comp e.surjective)
    (s i) (ho i) (fun γ ↦ ha γ i) (right i) (r.injective i _)⟩

/-- Paper: Complete IV.1.10.1.1, p. 405. Coefficient inclusion and coset projection. -/
@[expose] def includeLevel {i j : IntegralIndex F H} (h : i.L ≤ j.L)
    (u : j.U ≤ i.U) : (Fˣ ⧸ i.U.toSubgroup → 𝓞 i.L) →+* (Fˣ ⧸ j.U.toSubgroup → 𝓞 j.L) :=
  let f := RingOfIntegers.mapAlgHom (IntermediateField.inclusion
    (show i.L.toIntermediateField ≤ j.L.toIntermediateField from h))
  let q := QuotientGroup.map j.U.toSubgroup i.U.toSubgroup (MonoidHom.id Fˣ) u
  RingHom.pi fun a ↦ f.toRingHom.comp (Pi.evalRingHom _ (q a))

/-- Paper: Complete IV.1.10.1.1, p. 405. The coefficient maps induce pointed transitions. -/
theorem integral_transition (T : IntegralSystem M Ω ι) {i j : IntegralIndex F H}
    (h : i.L ≤ j.L) (u : j.U ≤ i.U) :
    ∃ f : (T.alg j).obj ⟶ (T.alg i).obj,
      (∀ t, (T.alg j).split (f.hom.unop.hom.hom t) =
        includeLevel (i := i) (j := j) h u ((T.alg i).split t)) ∧
      (horizontalFiberFunctor M Ω).map ((pullbackToQuotient M).map f) (T.point j) =
        T.point i := by
  obtain ⟨f, hf, hp⟩ := pointed_transition T h u
  exact ⟨f, fun t ↦ funext (hf t), hp⟩

local notation "BigBase" => LocallyConstant Dhat (𝓞 Hur)

/-- Paper: Complete IV.1.10.1, p. 405. B∞ is the integral closure of B in Hᵘʳ. -/
theorem integers_infty (x : Hur) : IsIntegral (𝓞 H) x ↔ IsIntegral ℤ x := by
  let : IsScalarTower ℤ (𝓞 H) Hur := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨isIntegral_trans x, fun h ↦ h.tower_top⟩

/-- Paper: Complete IV.1.10.1, p. 405. The discrete colimit B_* (IV.1.10.1.2).
Embedding a filtered family with jointly exhaustive images specifies its colimit.
No topology on the coefficient rings is used. -/
structure BigBaseDiagram (F H : Type) [Field F] [Field H] [NumberField H] where
  inc : ∀ i : IntegralIndex F H, (Fˣ ⧸ i.U.toSubgroup → 𝓞 i.L) →+*
    LocallyConstant (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ))
      (𝓞 (maximalUnramifiedExtension H))
  formula : ∀ i t α, inc i t α =
    RingOfIntegers.mapAlgHom (IntermediateField.inclusion i.inside) (t (project i.U α))
  injective : ∀ i, Function.Injective (inc i)
  compatible : ∀ {i j : IntegralIndex F H} (h : i.L ≤ j.L) (u : j.U ≤ i.U),
    (inc j).comp (includeLevel (i := i) (j := j) h u) = inc i
  directed : ∀ i j : IntegralIndex F H, ∃ k : IntegralIndex F H,
    i.L ≤ k.L ∧ j.L ≤ k.L ∧ k.U ≤ i.U ∧ k.U ≤ j.U
  exhaustive : ∀ t, ∃ i s, inc i s = t

section

private theorem project_surjective (U : SubD) : Function.Surjective (project U) := by
  intro q
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup q
  exact ⟨ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) d, rfl⟩

private theorem locally_constant_factors {A : Type} (t : LocallyConstant Dhat A) :
    ∃ U : SubD, ∀ α β : Dhat, project U α = project U β → t α = t β := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let W : Set (Dhat × Dhat) := {p | t (p.1 * p.2) = t p.1}
  have hW : IsOpen W := (isOpen_discrete (Set.diagonal A)).preimage
    ((t.continuous.comp (continuous_fst.mul continuous_snd)).prodMk
      (t.continuous.comp continuous_fst))
  have h : (Set.univ : Set Dhat) ×ˢ ({1} : Set Dhat) ⊆ W := by
    rintro ⟨α, β⟩ ⟨_, hβ⟩
    change β = 1 at hβ
    exact congrArg t (by rw [hβ, mul_one])
  obtain ⟨A₁, A₂, _, h₂, h₁, h₀, hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW h
  obtain ⟨U, hU⟩ := project_basis (1 : Dhat) h₂ (h₀ rfl)
  refine ⟨U, fun α β hab ↦ ?_⟩
  have hk : project U (α⁻¹ * β) = project U (1 : Dhat) := by
    rw [map_mul, map_inv, hab, inv_mul_cancel, map_one]
  have eq : (α, α⁻¹ * β) ∈ W := hprod ⟨h₁ (Set.mem_univ _), hU _ hk⟩
  change t (α * (α⁻¹ * β)) = t α at eq
  simpa only [mul_inv_cancel_left] using eq.symm

private def bigBaseInclusion (i : IntegralIndex F H) :
    (Fˣ ⧸ i.U.toSubgroup → 𝓞 i.L) →+* BigBase := by
  let : TopologicalSpace (Fˣ ⧸ i.U.toSubgroup) := ⊥
  let : DiscreteTopology (Fˣ ⧸ i.U.toSubgroup) := ⟨rfl⟩
  let f := RingOfIntegers.mapAlgHom (IntermediateField.inclusion i.inside)
  exact
    { toFun := fun t ↦ ⟨fun α ↦ f (t (project i.U α)),
        (IsLocallyConstant.of_discrete (fun z ↦ f (t z))).comp_continuous (project_continuous i.U)⟩
      map_one' := LocallyConstant.ext fun _ ↦ map_one f
      map_mul' := fun a b ↦ LocallyConstant.ext fun α ↦ map_mul f (a (project i.U α)) (b (project i.U α))
      map_zero' := LocallyConstant.ext fun _ ↦ map_zero f
      map_add' := fun a b ↦ LocallyConstant.ext fun α ↦ map_add f (a (project i.U α)) (b (project i.U α)) }

private theorem bigBase_exhaustive (t : BigBase) : ∃ i s, bigBaseInclusion i s = t := by
  obtain ⟨U, hU⟩ := locally_constant_factors t
  have : Normal H Hur := maximalUnramifiedExtension_normal
  have : IsGalois H Hur := ⟨⟩
  let C : Set Hur := RingOfIntegers.val '' Set.range t
  have : Finite C := t.range_finite.image RingOfIntegers.val
  let E := (FiniteGaloisIntermediateField.adjoin H C).toIntermediateField
  let L := IntermediateField.lift E
  let e := IntermediateField.liftAlgEquiv E
  have : FiniteDimensional H L := e.toLinearEquiv.finiteDimensional
  have : IsGalois H L := IsGalois.of_algEquiv e
  have hL : L ≤ Hur := IntermediateField.lift_le E
  let i : IntegralIndex F H := ⟨⟨⟨L⟩, U⟩, lift_unramified E, hL⟩
  choose a ha using project_surjective U
  let f := IntermediateField.inclusion hL
  have lift_value (α : Dhat) : ∃ x : 𝓞 L, RingOfIntegers.mapAlgHom f x = t α := by
    have hm : (t α : Hur) ∈ E := FiniteGaloisIntermediateField.subset_adjoin H C ⟨t α, ⟨α, rfl⟩, rfl⟩
    let x := e ⟨(t α : Hur), hm⟩
    have hx : f x = ↑(t α) := rfl
    refine ⟨⟨x, (isIntegral_algHom_iff (f.restrictScalars ℤ) f.injective).1
      (hx.symm ▸ (t α).property)⟩, RingOfIntegers.ext hx⟩
  choose s hs using lift_value
  refine ⟨i, fun q ↦ s (a q), LocallyConstant.ext fun α ↦ ?_⟩
  exact (hs (a (project U α))).trans (hU _ α (ha (project U α)))

end

/-- Paper: Complete IV.1.10.1, p. 405. Compactness gives a simultaneous finite level. -/
theorem bigBase_colimit : Nonempty (BigBaseDiagram F H) := by
  refine ⟨⟨bigBaseInclusion, fun _ _ _ ↦ rfl, ?_, ?_, ?_, bigBase_exhaustive⟩⟩
  · intro i s t h
    funext q
    obtain ⟨α, rfl⟩ := project_surjective i.U q
    apply RingOfIntegers.coe_injective
    apply (IntermediateField.inclusion i.inside).injective
    exact congrArg (fun r : BigBase ↦ (r α : Hur)) h
  · intro i j h u
    apply RingHom.ext
    intro t
    apply LocallyConstant.ext
    intro α
    change (RingOfIntegers.mapAlgHom (IntermediateField.inclusion j.inside))
      (includeLevel h u t (project j.U α)) = _
    rw [show includeLevel h u t (project j.U α) =
      RingOfIntegers.mapAlgHom (IntermediateField.inclusion h)
        (t (QuotientGroup.map j.U.toSubgroup i.U.toSubgroup (MonoidHom.id Fˣ) u (project j.U α))) from rfl,
      project_factor u α]
    rfl
  · intro i j
    exact ⟨⟨⟨i.L ⊔ j.L, i.U ⊓ j.U⟩, unramified_sup i.unramified j.unramified,
        sup_le i.inside j.inside⟩, le_sup_left, le_sup_right, inf_le_left, inf_le_right⟩

/-- Paper: Complete IV.1.10.1, p. 405. Change of base of the punctured tower to a
discrete B-algebra R. In particular R = 𝓞_L gives X_L and R = B_* gives X_*. -/
structure Atlas (M : IntegralModel c) (S : UniformTateTest (𝓞 H))
    (R : Type) [CommRing R] [Algebra (𝓞 H) R] where
  x : PuncturedTowerPoint M.action S
  base : R →+* S.plus
  over : base.comp (algebraMap (𝓞 H) R) = S.plusRingHom

variable (S : UniformTateTest (𝓞 H))

/-- Paper: Complete IV.1.10.1, p. 405. Translation by the image of a discrete scalar. -/
@[expose] def translate (d : Fˣ) : C(Dhat, Dhat) :=
  ⟨fun α ↦ ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) d * α,
    continuous_const.mul continuous_id⟩

/-- Paper: Complete IV.1.10.1, p. 405. Descent datum of [X_*/D] over [X/D].
Sections on the atlas use the actual base ring of locally constant functions. -/
@[expose] def descend (d : Fˣ) (y : Atlas M S BigBase) : Atlas M S BigBase where
  x := d • y.x
  base := y.base.comp (LocallyConstant.comapₐ (𝓞 H) (translate d)).toRingHom
  over := by
    apply RingHom.ext
    intro b
    exact DFunLike.congr_fun y.over b

/-- Paper: Complete IV.1.10.1, p. 405. The base has the discrete topology even though its
elements are functions on a profinite set. Every coefficient map into a test is continuous. -/
theorem discrete_base (y : Atlas M S BigBase) :
    letI : TopologicalSpace BigBase := ⊥
    DiscreteTopology BigBase ∧ Continuous y.base := by
  let _ : TopologicalSpace BigBase := ⊥
  let h : DiscreteTopology BigBase := ⟨rfl⟩
  exact ⟨h, continuous_of_discreteTopology⟩

section

-- Normalization of adic points, specialized from the private constructions
-- in PerfectedDisc. We need the comparison on S.plus itself.
open ValuationSpectrum Filter Topology
variable {B : Type} [CommRing B] {S : UniformTateTest B} {ϖ : S.carrier} {ρ : ℝ}

private theorem atlas_seminorm_continuous (hϖ : Huber.IsPseudoUniformizer ϖ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (q : MulRingSeminorm S.carrier) (hq : ∀ a ∈ S.plus, q a ≤ 1) (hqϖ : q ϖ = ρ) :
    Continuous q := by
  obtain ⟨w, hw⟩ := hϖ.isUnit
  refine continuous_iff_continuousAt.mpr fun a ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ₁
  have hc : Continuous fun b : S.carrier ↦ ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hmem : ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (a - a) ∈ (S.plus : Set S.carrier) := by
    rw [sub_self, mul_zero]; exact S.plus.zero_mem
  filter_upwards [hc.continuousAt.preimage_mem_nhds (S.isOpen_plus.mem_nhds hmem)] with b hb
  have hb' : ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a) ∈ S.plus := hb
  have h1 : b - a = ϖ ^ n * (((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a)) := by
    rw [← mul_assoc, ← hw, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow,
      mul_inv_cancel, one_pow, Units.val_one, one_mul]
  have h2 : q (b - a) ≤ ρ ^ n := by
    rw [h1, map_mul, map_pow, hqϖ]
    exact mul_le_of_le_one_right (pow_nonneg hρ₀.le n) (hq _ hb')
  rw [Real.dist_eq]
  exact ((abs_sub_map_le_sub q b a).trans h2).trans_lt hn

section

open RingSeminorm in
/-- BGR Theorem 1.3.2/3 -/
private theorem atlas_zorn {R : Type*} [CommRing R] {σ : RingSeminorm R}
    (hpm : IsPowMul σ) {c : R} (hc : σ c ≠ 0) :
    ∃ α : MulRingSeminorm R, (∀ x, α x ≤ σ x) ∧ α c = σ c := by
  let P : (R → ℝ) → Prop := fun f ↦ ∃ τ : RingSeminorm R, ⇑τ = f ∧ IsPowMul τ ∧ τ 1 = 1 ∧
    τ c = σ c
  have hσ1 : σ 1 = 1 := (σ.seminorm_one_eq_one_iff_ne_zero hpm.map_one_le_one).2
    (RingSeminorm.ne_zero_iff.2 ⟨c, hc⟩)
  obtain ⟨m, hm_le, hm⟩ := zorn_ge_nonempty₀ {f | P f} (by
    intro C hCs hC y₀ hy₀
    have : Nonempty C := ⟨⟨y₀, hy₀⟩⟩
    choose p hp hppm hp1 hpc using fun z : C ↦ hCs z.property
    have hdir : Directed (· ≥ ·) (fun z : C ↦ (p z : R → ℝ)) := by
      simp only [hp]; exact hC.directedOn.directed_val
    refine ⟨iInfOfDirected p hdir, ⟨iInfOfDirected p hdir, rfl,
      isPowMul_iInfOfDirected p hdir hppm, ?_, ?_⟩, fun z hz a ↦ ?_⟩
    · rw [iInfOfDirected_apply]; simp only [hp1, ciInf_const]
    · rw [iInfOfDirected_apply]; simp only [hpc, ciInf_const]
    · exact (iInfOfDirected_le p hdir ⟨z, hz⟩ a).trans_eq (congrFun (hp ⟨z, hz⟩) a))
    (⇑σ) ⟨σ, rfl, hpm, hσ1, rfl⟩
  obtain ⟨τ, rfl, hτpm, hτ1, hτc⟩ := hm.prop
  -- minimality forces multiplicativity
  have hcmul (y : R) : τ (c * y) = τ c * τ y := by
    have hc0 : τ c ≠ 0 := hτc ▸ hc
    have hmem : P (seminormFromConst c τ) := ⟨_, rfl, seminormFromConst_isPowMul hτpm,
      seminormFromConst_one hc0 hτpm, (seminormFromConst_apply_c hc0 hτpm).trans hτc⟩
    have h := hm.eq_of_le hmem (fun a ↦ seminormFromConst_le_seminorm c τ a)
    rw [← h]
    exact seminormFromConst_const_mul hc0 hτpm y
  have hmul (d y : R) : τ (d * y) = τ d * τ y := by
    by_cases hd : τ d = 0
    · exact le_antisymm ((map_mul_le_mul τ d y).trans (by rw [hd])) (by
        rw [hd, zero_mul]; exact apply_nonneg τ _)
    · have hmem : P (seminormFromConst d τ) := ⟨_, rfl, seminormFromConst_isPowMul hτpm,
        seminormFromConst_one hd hτpm, (seminormFromConst_apply_of_isMul hd hτpm hcmul).trans hτc⟩
      have h := hm.eq_of_le hmem (fun a ↦ seminormFromConst_le_seminorm d τ a)
      rw [← h]
      exact seminormFromConst_const_mul hd hτpm y
  exact ⟨{ toAddGroupSeminorm := τ.toAddGroupSeminorm, map_one' := hτ1, map_mul' := hmul },
    hm_le, hτc⟩

/-- gauge exponents -/
private def atlas_exps {R : Type*} [CommRing R] (A₀ : Subring R) (w : Rˣ) (x : R) : Set ℤ :=
  {n | ((w⁻¹ ^ n : Rˣ) : R) * x ∈ A₀}

private theorem atlas_mem_exps {R : Type*} [CommRing R] (A₀ : Subring R) (w : Rˣ) (x : R) (n : ℤ) :
    n ∈ atlas_exps A₀ w x ↔ ((w⁻¹ ^ n : Rˣ) : R) * x ∈ A₀ := Iff.rfl

private theorem atlas_exps_anti {R : Type*} [CommRing R] {A₀ : Subring R} {w : Rˣ}
    (hw : (w : R) ∈ A₀) {x : R} {m n : ℤ} (hmn : m ≤ n) (hn : n ∈ atlas_exps A₀ w x) :
    m ∈ atlas_exps A₀ w x := by
  obtain ⟨k, rfl⟩ := Int.le.dest hmn
  have h : ((w⁻¹ ^ m : Rˣ) : R) * x = (w : R) ^ k * (((w⁻¹ ^ (m + k) : Rˣ) : R) * x) := by
    rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_add, zpow_natCast, inv_pow,
      mul_comm (w⁻¹ ^ m), mul_inv_cancel_left]
  rw [atlas_mem_exps, h]
  exact A₀.mul_mem (A₀.pow_mem hw k) hn

private noncomputable def atlas_gauge {R : Type*} [CommRing R] (A₀ : Subring R) (w : Rˣ) (ρ : ℝ)
    (x : R) : ℝ :=
  ⨅ n : atlas_exps A₀ w x, ρ ^ (n : ℤ)

variable {R : Type*} [CommRing R] {A₀ : Subring R} {w : Rˣ} {ρ : ℝ}

private theorem atlas_gauge_le (hρ₀ : 0 < ρ) {x : R} {n : ℤ} (hn : n ∈ atlas_exps A₀ w x) :
    atlas_gauge A₀ w ρ x ≤ ρ ^ n :=
  ciInf_le (f := fun n : atlas_exps A₀ w x ↦ ρ ^ (n : ℤ))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (zpow_pos hρ₀ _).le⟩ ⟨n, hn⟩

private theorem atlas_gauge_exists_lt {x : R} (hx : (atlas_exps A₀ w x).Nonempty) {r : ℝ}
    (hr : atlas_gauge A₀ w ρ x < r) : ∃ n ∈ atlas_exps A₀ w x, ρ ^ n < r := by
  have : Nonempty (atlas_exps A₀ w x) := hx.to_subtype
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt hr
  exact ⟨n, n.2, hn⟩

private theorem atlas_gauge_mul_le (hρ₀ : 0 < ρ) (hne : ∀ x, (atlas_exps A₀ w x).Nonempty) (x y : R) :
    atlas_gauge A₀ w ρ (x * y) ≤ atlas_gauge A₀ w ρ x * atlas_gauge A₀ w ρ y := by
  have hx : Nonempty (atlas_exps A₀ w x) := (hne x).to_subtype
  have hy : Nonempty (atlas_exps A₀ w y) := (hne y).to_subtype
  have h0 : 0 ≤ atlas_gauge A₀ w ρ y := Real.iInf_nonneg fun n ↦ (zpow_pos hρ₀ _).le
  rw [atlas_gauge.eq_def A₀ w ρ x, Real.iInf_mul_of_nonneg h0]
  refine le_ciInf fun n ↦ ?_
  rw [atlas_gauge.eq_def A₀ w ρ y, Real.mul_iInf_of_nonneg (zpow_pos hρ₀ _).le]
  refine le_ciInf fun m ↦ ?_
  rw [← zpow_add₀ hρ₀.ne']
  refine atlas_gauge_le hρ₀ ?_
  rw [atlas_mem_exps, zpow_add, Units.val_mul, mul_mul_mul_comm]
  exact A₀.mul_mem n.2 m.2

private theorem atlas_gauge_add_le (hρ₀ : 0 < ρ) (hw : (w : R) ∈ A₀)
    (hne : ∀ x, (atlas_exps A₀ w x).Nonempty) (x y : R) :
    atlas_gauge A₀ w ρ (x + y) ≤ max (atlas_gauge A₀ w ρ x) (atlas_gauge A₀ w ρ y) := by
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨n, hn, hnr⟩ := atlas_gauge_exists_lt (hne x) ((le_max_left _ _).trans_lt hr)
  obtain ⟨m, hm, hmr⟩ := atlas_gauge_exists_lt (hne y) ((le_max_right _ _).trans_lt hr)
  have hmem : min n m ∈ atlas_exps A₀ w (x + y) := by
    rw [atlas_mem_exps, mul_add]
    exact A₀.add_mem (atlas_exps_anti hw (min_le_left n m) hn)
      (atlas_exps_anti hw (min_le_right n m) hm)
  refine (atlas_gauge_le hρ₀ hmem).trans_lt ?_
  rcases min_choice n m with h | h <;> rw [h] <;> assumption

/-- The gauge of the subring is nonarchimedean and controls both the unit and its inverse. -/
private theorem atlas_gaugeData (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hw : (w : R) ∈ A₀)
    (habs : ∀ x : R, ∃ n : ℕ, (w : R) ^ n * x ∈ A₀) :
    ∃ p : RingSeminorm R, IsNonarchimedean p ∧ (∀ a ∈ A₀, p a ≤ 1) ∧
      p w ≤ ρ ∧ p ((w⁻¹ : Rˣ) : R) ≤ ρ⁻¹ ∧
      ∀ a, p a < 1 → ∃ b ∈ A₀, a = w.val * b := by
  have hne (x : R) : (atlas_exps A₀ w x).Nonempty := by
    obtain ⟨n, hn⟩ := habs x
    refine ⟨-(n : ℤ), ?_⟩
    rw [atlas_mem_exps, zpow_neg, zpow_natCast, inv_pow, inv_inv, Units.val_pow_eq_pow_val]
    exact hn
  have hnn (x : R) : 0 ≤ atlas_gauge A₀ w ρ x := Real.iInf_nonneg fun n ↦ (zpow_pos hρ₀ _).le
  have hna := atlas_gauge_add_le hρ₀ hw hne
  have hzero : atlas_gauge A₀ w ρ 0 = 0 := by
    refine le_antisymm (le_of_forall_gt fun r hr ↦ ?_) (hnn 0)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hρ₁
    refine (atlas_gauge_le hρ₀ (n := n) ?_).trans_lt (by rwa [zpow_natCast])
    rw [atlas_mem_exps, mul_zero]; exact A₀.zero_mem
  have hneg (x : R) : atlas_gauge A₀ w ρ (-x) = atlas_gauge A₀ w ρ x := by
    have h : atlas_exps A₀ w (-x) = atlas_exps A₀ w x := by
      ext n; rw [atlas_mem_exps, atlas_mem_exps, mul_neg, neg_mem_iff]
    rw [atlas_gauge, atlas_gauge, h]
  let p : RingSeminorm R :=
    { toFun := atlas_gauge A₀ w ρ
      map_zero' := hzero
      add_le' := fun x y ↦ (hna x y).trans (max_le_add_of_nonneg (hnn x) (hnn y))
      neg' := hneg
      mul_le' := atlas_gauge_mul_le hρ₀ hne }
  have hp_le (a : R) (ha : a ∈ A₀) : p a ≤ 1 := by
    refine (atlas_gauge_le hρ₀ (n := 0) ?_).trans_eq (zpow_zero ρ)
    rw [atlas_mem_exps, zpow_zero, Units.val_one, one_mul]; exact ha
  have hpw : p w ≤ ρ := by
    refine (atlas_gauge_le hρ₀ (n := 1) ?_).trans_eq (zpow_one ρ)
    rw [atlas_mem_exps, zpow_one, w.inv_mul]; exact A₀.one_mem
  have hpw' : p ((w⁻¹ : Rˣ) : R) ≤ ρ⁻¹ := by
    refine (atlas_gauge_le hρ₀ (n := -1) ?_).trans_eq (zpow_neg_one ρ)
    rw [atlas_mem_exps, zpow_neg_one, inv_inv, w.mul_inv]; exact A₀.one_mem
  refine ⟨p, hna, hp_le, hpw, hpw', fun a ha ↦ ?_⟩
  obtain ⟨m, hm, hlt⟩ := atlas_gauge_exists_lt (hne a) ha
  have hm' : 0 < m := lt_of_not_ge fun h ↦
    hlt.not_ge (one_le_zpow_of_nonpos₀ hρ₀ hρ₁.le h)
  have h := atlas_exps_anti hw (m := 1) (by omega) hm
  rw [atlas_mem_exps, zpow_one] at h
  exact ⟨_, h, by rw [← mul_assoc, w.mul_inv, one_mul]⟩

/-- Smoothing the gauge and minimizing preserves the prescribed value of the unit. -/
private theorem atlas_exists_mulRingSeminorm (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hw : (w : R) ∈ A₀)
    (hnot : ∀ a ∈ A₀, a * (w : R) ≠ 1) (habs : ∀ x : R, ∃ n : ℕ, (w : R) ^ n * x ∈ A₀) :
    ∃ α : MulRingSeminorm R, α (w : R) = ρ ∧ ∀ a ∈ A₀, α a ≤ 1 := by
  obtain ⟨p, hna, hp_le, hpw, hpw', hdiv⟩ := atlas_gaugeData hρ₀ hρ₁ hw habs
  have hp1 : p 1 = 1 := by
    refine le_antisymm (hp_le 1 A₀.one_mem) (le_of_not_gt fun h ↦ ?_)
    obtain ⟨b, hb, h⟩ := hdiv _ h
    exact hnot b hb ((mul_comm _ _).trans h.symm)
  have hpw_ge (y : R) : ρ * p y ≤ p (w * y) := by
    have h : p y ≤ ρ⁻¹ * p (w * y) := by
      have h' := (map_mul_le_mul p ((w⁻¹ : Rˣ) : R) (w * y)).trans
        (mul_le_mul_of_nonneg_right hpw' (apply_nonneg p _))
      rwa [← mul_assoc, w.inv_mul, one_mul] at h'
    calc ρ * p y ≤ ρ * (ρ⁻¹ * p (w * y)) := mul_le_mul_of_nonneg_left h hρ₀.le
      _ = p (w * y) := mul_inv_cancel_left₀ hρ₀.ne' _
  have hpwρ : p w = ρ := le_antisymm hpw (by simpa only [hp1, mul_one] using hpw_ge 1)
  have hpw_mul (y : R) : p (w * y) = p w * p y :=
    le_antisymm (map_mul_le_mul p _ y) (by rw [hpwρ]; exact hpw_ge y)
  let σ : RingSeminorm R := smoothingSeminorm p hp1.le hna
  have hσ (x : R) : σ x = smoothingFun p x := rfl
  have hσw : σ w = ρ := by
    rw [hσ, smoothingFun_apply_of_map_mul_eq_mul p hp1.le hpw_mul, hpwρ]
  obtain ⟨α, hα, hαw⟩ := atlas_zorn (σ := σ) (isPowMul_smoothingFun p hp1.le) (c := (w : R))
    (by rw [hσw]; exact hρ₀.ne')
  exact ⟨α, hαw.trans hσw, fun a ha ↦
    ((hα a).trans (smoothingFun_le_self p a)).trans (hp_le a ha)⟩

end

section Adic
open ValuationSpectrum Filter Topology
variable {E : Type} [CommRing E]

private theorem atlas_field {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (w : Kˣ) (hw : v w < 1)
    (hc : ∀ γ : Γ, 0 < γ → ∃ n : ℕ, v w ^ n < γ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ q : MulRingSeminorm K, q w = ρ ∧ ∀ a b, v a ≤ v b → q a ≤ q b := by
  have hb (x : K) : x ∈ v.valuationSubring.toSubring ↔ v x ≤ 1 :=
    v.mem_valuationSubring_iff x
  obtain ⟨q, hq, hle⟩ := atlas_exists_mulRingSeminorm (A₀ := v.valuationSubring.toSubring)
    (w := w) hρ₀ hρ₁ ((hb _).mpr hw.le)
    (fun a ha he ↦ by
      have h := (mul_le_of_le_one_left' ((hb _).mp ha)).trans_lt hw
      rw [← map_mul, he, map_one] at h
      exact (lt_irrefl _ h))
    (fun a ↦ by
      by_cases ha : a = 0
      · exact ⟨0, by rw [ha, mul_zero]; exact Subring.zero_mem _⟩
      have hpos : 0 < v a := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr ha)
      obtain ⟨n, hn⟩ := hc _ (inv_pos.mpr hpos)
      refine ⟨n, (hb _).mpr ?_⟩
      rw [map_mul, map_pow, ← le_div_iff₀ hpos, one_div]
      exact hn.le)
  refine ⟨q, hq, fun a b hab ↦ ?_⟩
  by_cases hb0 : b = 0
  · rw [hb0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hab
    rw [hab, hb0]
  have hd : v (a / b) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hb0))).mpr hab
  have h := mul_le_of_le_one_left (apply_nonneg q b) (hle _ ((hb _).mpr hd))
  rwa [← map_mul, div_mul_cancel₀ _ hb0] at h

variable [TopologicalSpace E] [IsTopologicalRing E]

private theorem atlas_cofinal (v : Spv E) (hv : v.IsContinuous) {π : E}
    (hp : IsTopologicallyNilpotent π) :
    ∀ γ, 0 < γ → ∃ n : ℕ, v.valuation π ^ n < γ := by
  let := v.toValuativeRel
  rw [isContinuous_def, valuation_def] at hv
  rw [valuation_def]
  intro γ hγ
  obtain ⟨a, b, rfl⟩ := ValuativeRel.exists_valuation_div_valuation_eq γ
  exact Valuation.exists_pow_lt_of_isTopologicallyNilpotent
    ((hv.isOpen_lt_div a (ValuativeRel.valuation_posSubmonoid_ne_zero b)).mem_nhds
      (by rw [Set.mem_ofPred_eq, map_zero]; exact hγ)) hp

private theorem atlas_real (v : Spv E) (hv : v.IsContinuous)
    {π : E} (hp : Huber.IsPseudoUniformizer π) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ q : MulRingSeminorm E, q π = ρ ∧
      ∀ a b, v.valuation a ≤ v.valuation b → q a ≤ q b := by
  let k := v.valuation.supp.ResidueField
  let i := algebraMap E k
  let V := v.valuation.residueFieldValuation (𝔭 := v.valuation.supp) rfl
  have hi (a) : V (i a) = v.valuation a := v.valuation.residueFieldValuation_algebraMap rfl a
  obtain ⟨w, hw⟩ := hp.isUnit.map i
  have hw' : V w = v.valuation π := (congrArg V hw).trans (hi _)
  obtain ⟨q, hq, hm⟩ := atlas_field V w
    (by rw [hw']; exact ((isContinuous_def v).mp hv).lt_one_of_isTopologicallyNilpotent hp.isTopologicallyNilpotent)
    (by rw [hw']; exact atlas_cofinal v hv hp.isTopologicallyNilpotent) hρ₀ hρ₁
  rw [hw] at hq
  exact ⟨{ toFun := fun a ↦ q (i a)
           map_zero' := by rw [map_zero, map_zero]
           map_one' := by rw [map_one, map_one]
           neg' := fun a ↦ by rw [map_neg, map_neg_eq_map]
           map_mul' := fun a b ↦ by rw [map_mul, map_mul]
           add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add q _ _ },
    hq, fun a b hab ↦ hm (i a) (i b) (by rwa [hi, hi])⟩

private theorem atlas_between (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ (n : ℕ) (m : ℤ), a ^ n < ρ ^ m ∧ ρ ^ m < b ^ n := by
  have hb := ha.trans_lt hab
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ₀ ((div_lt_one₀ hb).mpr hab)
  rw [div_pow, div_lt_iff₀ (pow_pos hb n), mul_comm] at hn
  exact ⟨n, exists_zpow_btwn_of_lt_mul hn (pow_pos hb n) hρ₀ hρ₁⟩

omit [TopologicalSpace E] [IsTopologicalRing E] in
private theorem atlas_zpow (q : MulRingSeminorm E) (w : Eˣ) (m : ℤ) :
    q ((w ^ m : Eˣ) : E) = q w ^ m := by
  let f := Units.map q.toMonoidWithZeroHom.toMonoidHom
  exact (congrArg Units.val (map_zpow f w m)).trans (Units.val_zpow_eq_zpow_val (f w) m)

private theorem atlas_continuous {P : Subring E} (q : spa P → MulRingSeminorm E)
    (hm : ∀ v : spa P, ∀ a b, v.val.valuation a ≤ v.val.valuation b → q v a ≤ q v b)
    (w : Eˣ) (hw : ∀ v, q v w = ρ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (x : E) :
    Continuous (fun v ↦ q v x) := by
  refine continuous_iff_continuousAt.mpr fun v ↦ tendsto_order.mpr ?_
  have step (a b : E) (h : q v a < q v b) : ∀ᶠ u in 𝓝 v, q u a ≤ q u b := by
    have hlt : v.val.valuation a < v.val.valuation b := lt_of_not_ge fun h' ↦
      h.not_ge (hm v b a h')
    have hv : v.val ∈ basicOpen a b := (mem_basicOpen_iff_valuation a b _).mpr
      ⟨hlt.le, (zero_le.trans_lt hlt).ne'⟩
    filter_upwards [((isOpen_basicOpen a b).preimage
      (continuous_subtypeVal (p := fun z ↦ z ∈ spa P))).mem_nhds hv] with u hu
    exact hm u a b ((mem_basicOpen_iff_valuation a b _).mp hu).1
  constructor
  · intro t ht
    by_cases ht' : t < 0
    · exact Eventually.of_forall fun u ↦ ht'.trans_le (apply_nonneg (q u) x)
    obtain ⟨n,m,h₁,h₂⟩ := atlas_between hρ₀ hρ₁ (le_of_not_gt ht') ht
    have hv : q v ((w ^ m : Eˣ) : E) < q v (x ^ n) := by
      rwa [atlas_zpow, hw, map_pow]
    filter_upwards [step _ _ hv] with u hu
    rw [atlas_zpow, hw, map_pow] at hu
    exact lt_of_not_ge fun h ↦ (h₁.trans_le hu).not_ge
      (pow_le_pow_left₀ (apply_nonneg (q u) x) h n)
  · intro t ht
    obtain ⟨n,m,h₁,h₂⟩ := atlas_between hρ₀ hρ₁ (apply_nonneg (q v) x) ht
    have hv : q v (x ^ n) < q v ((w ^ m : Eˣ) : E) := by
      rwa [atlas_zpow, hw, map_pow]
    filter_upwards [step _ _ hv] with u hu
    rw [atlas_zpow, hw, map_pow] at hu
    exact lt_of_not_ge fun h ↦ (hu.trans_lt h₂).not_ge
      (pow_le_pow_left₀ ((apply_nonneg (q v) x).trans ht.le) h n)


end Adic

section AdicCompactness
open ValuationSpectrum Filter Topology
variable {E : Type} [CommRing E]

/-- Taking each comparison along an ultrafilter gives a limit in the valuation spectrum. -/
private theorem atlas_ultrafilter (F : Ultrafilter (Spv E)) :
    ∃ v : Spv E, ↑F ≤ 𝓝 v ∧ ∀ a b, v.toValuativeRel.vle a b ↔
      ∀ᶠ w : Spv E in F, w.toValuativeRel.vle a b := by
  let v : Spv E := ⟨{
    vle := fun a b ↦ ∀ᶠ w : Spv E in F, w.toValuativeRel.vle a b
    vle_total := fun a b ↦ Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.vle_total a b)
    vle_trans := fun h k ↦ (h.and k).mono fun w hw ↦ w.toValuativeRel.vle_trans hw.1 hw.2
    vle_add := fun h k ↦ (h.and k).mono fun w hw ↦ w.toValuativeRel.vle_add hw.1 hw.2
    mul_vle_mul_left := fun h c ↦ h.mono fun w hw ↦ w.toValuativeRel.mul_vle_mul_left hw c
    vle_mul_cancel := fun h k ↦ ((Ultrafilter.eventually_not.mpr h).and k).mono
      fun w hw ↦ w.toValuativeRel.vle_mul_cancel hw.1 hw.2
    not_vle_one_zero := Ultrafilter.eventually_not.mp
      (Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.not_vle_one_zero)
    vle_mul_comm := Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.vle_mul_comm }⟩
  refine ⟨v, ?_, fun _ _ ↦ Iff.rfl⟩
  rw [instTopologicalSpace_eq_generateFrom, TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ ?_
  rintro _ ⟨hv, a, b, rfl⟩
  obtain ⟨hle, hne⟩ := (mem_basicOpen_iff a b v).mp hv
  apply le_principal_iff.mpr
  exact (Eventually.and hle (Ultrafilter.eventually_not.mpr hne)).mono
    fun w hw ↦ (mem_basicOpen_iff a b w).mpr hw

/-- Restricting to an ideal only discards values below every retained nonzero value. -/
private theorem atlas_specializes_restrict (v : Spv E) (I : Ideal E)
    (hfg : ∃ J : Ideal E, J.FG ∧ I.radical = J.radical) :
    v ⤳ restrictToIdeal v I hfg := by
  refine specializes_of_forall_mem_basicOpen fun a b h ↦ ?_
  obtain ⟨hle, hne⟩ := (mem_basicOpen_iff a b _).mp h
  have hb : v.valuation.restrictToIdeal I hfg b ≠ 0 :=
    fun hz ↦ hne ((vle_restrictToIdeal v I hfg b 0).mpr (.inl hz))
  refine (mem_basicOpen_iff_valuation a b v).mpr ⟨?_, fun hz ↦
    hb (v.valuation.restrictToIdeal_apply_of_eq_zero I hfg hz)⟩
  rcases (vle_restrictToIdeal v I hfg a b).mp hle with ha | ⟨_, hab⟩
  · exact le_of_not_gt fun hba ↦ v.valuation.restrictToIdeal_ne_zero_of_le I hfg hb hba.le ha
  · exact (valuation_le_iff v a b).mpr hab

/-- The ultrafilter limit need not be continuous. Restrict it to the extended ideal of
definition to get a continuous specialization, still bounded by one on the plus ring. -/
private theorem atlas_compact_spa [TopologicalSpace E] [IsTopologicalRing E]
    (P : Huber.PairOfDefinition E) (Aplus : Subring E) : CompactSpace (spa Aplus) := by
  apply isCompact_iff_compactSpace.mp
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun F hF ↦ ?_
  have he : ∀ᶠ w : Spv E in F, w ∈ spa Aplus := hF
  obtain ⟨v, hv, hcmp⟩ := atlas_ultrafilter F
  let I := P.extendedIdealOfDefinition
  have hfg : ∃ J : Ideal E, J.FG ∧ I.radical = J.radical :=
    ⟨I, P.fg_extendedIdealOfDefinition, rfl⟩
  have hs := atlas_specializes_restrict v I hfg
  refine ⟨restrictToIdeal v I hfg, (mem_spa_iff _ _).mpr ⟨?_, ?_⟩, hv.trans hs⟩
  · refine isContinuous_of_mem_spvOfIdeal_of_forall_vlt_one P
      (restrictToIdeal_mem_spvOfIdeal v I hfg) fun a ha ↦ ?_
    refine vlt_of_specializes hs ?_
      (Or.inr (restrictToIdeal v I hfg).toValuativeRel.not_vle_one_zero)
    intro h
    obtain ⟨w, hw, hw'⟩ := (he.and ((hcmp _ _).mp h)).exists
    exact not_vle_one_of_isContinuous_of_mem_idealOfDefinition P ((mem_spa_iff _ _).mp hw).1 ha hw'
  · intro a ha
    refine (vle_restrictToIdeal v I hfg a 1).mpr (Or.inr ⟨by rw [map_one]; exact one_ne_zero, ?_⟩)
    exact (hcmp _ _).mpr (he.mono fun w hw ↦ ((mem_spa_iff _ _).mp hw).2 a ha)

end AdicCompactness

private theorem atlas_unicity (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (x y : RankOneSpectrum S ϖ ρ)
    (hm : ∀ a b, y.seminorm a ≤ y.seminorm b → x.seminorm a ≤ x.seminorm b) : x = y := by
  obtain ⟨w, hw⟩ := hϖ.isUnit
  have hw' (z : RankOneSpectrum S ϖ ρ) (m : ℤ) :
      z.seminorm ((w ^ m : S.carrierˣ) : S.carrier) = ρ ^ m := by rw [atlas_zpow, hw, z.normalized]
  refine RankOneSpectrum.ext (MulRingSeminorm.ext fun a ↦ le_antisymm ?_ ?_)
  · by_contra! h
    obtain ⟨n,m,h₁,h₂⟩ := atlas_between hρ₀ hρ₁ (apply_nonneg y.seminorm a) h
    have hv : y.seminorm (a ^ n) ≤ y.seminorm ((w ^ m : S.carrierˣ) : S.carrier) := by
      rw [map_pow, hw']; exact h₁.le
    have ht := hm _ _ hv
    rw [map_pow, hw'] at ht
    exact h₂.not_ge ht
  · by_contra! h
    obtain ⟨n,m,h₁,h₂⟩ := atlas_between hρ₀ hρ₁ (apply_nonneg x.seminorm a) h
    have hv : y.seminorm ((w ^ m : S.carrierˣ) : S.carrier) ≤ y.seminorm (a ^ n) := by
      rw [map_pow, hw']; exact h₂.le
    have ht := hm _ _ hv
    rw [map_pow, hw'] at ht
    exact h₁.not_ge ht

-- The locus where the idempotent of a summand has value one is
-- precisely the graph of the projection onto that summand.
private theorem projection_graph {E : Type} [CommRing E] [Algebra S.carrier E]
    (V : Set (RankOneSpectrum S ϖ ρ)) (hV : IsClopen V) (π : E →ₐ[S.carrier] S.carrier)
    (e : E) (he : IsIdempotentElem e) (hπ : π e = 1)
    (hm : ∀ a : E, e * a = e * algebraMap S.carrier E (π a)) :
    IsClopen {y : RankOneSpectrumOver S ϖ ρ E | y.basePoint ∈ V ∧ y.seminorm e = 1} ∧
    ∀ y : RankOneSpectrumOver S ϖ ρ E, (y.basePoint ∈ V ∧ y.seminorm e = 1) ↔
      ∃ x ∈ V, x.liftPoint (letI := x.residueMap.toAlgebra
        (Algebra.ofId S.carrier x.CompletedResidueField).comp π) = y := by
  let Y := RankOneSpectrumOver S ϖ ρ E
  have hc : Continuous (fun y : Y ↦ y.basePoint) := continuous_induced_rng.mpr
    (continuous_pi fun a ↦ (continuous_apply (algebraMap S.carrier E a)).comp continuous_induced_dom)
  have hv : Continuous fun y : Y ↦ y.seminorm e := (continuous_apply e).comp continuous_induced_dom
  have hcl : IsClopen {y : Y | y.seminorm e = 1} := by
    refine ⟨isClosed_eq hv continuous_const, ?_⟩
    have hcompl : {y : Y | y.seminorm e = 1} = {y : Y | y.seminorm e = 0}ᶜ := by
      ext y
      exact ⟨fun h₁ h₀ ↦ zero_ne_one (h₀.symm.trans h₁),
        fun h₀ ↦ (he.map y.seminorm).eq_zero_or_one.resolve_left h₀⟩
    rw [hcompl]
    exact (isClosed_eq hv continuous_const).isOpen_compl
  refine ⟨(hV.preimage hc).inter hcl, fun y ↦ ?_⟩
  let point (x : RankOneSpectrum S ϖ ρ) :=
    letI := x.residueMap.toAlgebra
    (Algebra.ofId S.carrier x.CompletedResidueField).comp π
  have hp (x : RankOneSpectrum S ϖ ρ) (a : E) :
      (x.liftPoint (point x)).seminorm a = x.seminorm (π a) :=
    (x.liftPoint_seminorm (point x) a).trans (x.norm_residueMap (π a))
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨y.basePoint, hy, RankOneSpectrumOver.ext (DFunLike.ext _ _ fun a ↦ (hp _ a).trans ?_)⟩
    have h' := congrArg y.seminorm (hm a)
    rw [map_mul, map_mul, h, one_mul, one_mul] at h'
    exact h'.symm
  · rintro ⟨x, hx, rfl⟩
    have hbase : (x.liftPoint (point x)).basePoint = x :=
      RankOneSpectrum.ext (DFunLike.ext _ _ fun a ↦
        (hp x (algebraMap S.carrier E a)).trans (congrArg x.seminorm (π.commutes a)))
    exact ⟨hbase.symm ▸ hx, (hp x e).trans ((congrArg x.seminorm hπ).trans (map_one _))⟩

open Classical in
-- The two projections of the split quadratic algebra encode a clopen.
private theorem rank_idem (hu : Huber.IsPseudoUniformizer ϖ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (V : Set (RankOneSpectrum S ϖ ρ)) (hV : IsClopen V) :
    ∃ e : S.carrier, IsIdempotentElem e ∧ ∀ x : RankOneSpectrum S ϖ ρ,
      x.residueMap e = if x ∈ V then 1 else 0 := by
  classical
  let A := S.carrier
  let E := A × A
  have : Algebra.Etale A E := Algebra.Etale.of_equiv (A := Fin 2 → A)
    (AlgEquiv.ofCommutes (RingEquiv.piFinTwo fun _ ↦ A) fun _ ↦ rfl)
  let π₀ : E →ₐ[A] A := AlgHom.fst A A A
  let π₁ : E →ₐ[A] A := AlgHom.snd A A A
  let e₀ : E := (1, 0)
  let e₁ : E := (0, 1)
  have he₀ : IsIdempotentElem e₀ := Prod.ext (one_mul _) (zero_mul _)
  have he₁ : IsIdempotentElem e₁ := Prod.ext (zero_mul _) (one_mul _)
  let X := RankOneSpectrum S ϖ ρ
  let point (x : X) (π : E →ₐ[A] A) :
      letI := x.residueMap.toAlgebra
      E →ₐ[A] x.CompletedResidueField :=
    letI := x.residueMap.toAlgebra
    (Algebra.ofId A x.CompletedResidueField).comp π
  have hm₀ (a : E) : e₀ * a = e₀ * algebraMap A E (π₀ a) :=
    Prod.ext rfl ((zero_mul a.2).trans (zero_mul a.1).symm)
  have hm₁ (a : E) : e₁ * a = e₁ * algebraMap A E (π₁ a) :=
    Prod.ext ((zero_mul a.1).trans (zero_mul a.2).symm) rfl
  let σ (x : X) := point x (if x ∈ V then π₀ else π₁)
  obtain ⟨hc₀, hg₀⟩ := projection_graph V hV π₀ e₀ he₀ rfl hm₀
  obtain ⟨hc₁, hg₁⟩ := projection_graph Vᶜ hV.compl π₁ e₁ he₁ rfl hm₁
  have hg : IsClopen (RankOneSpectrum.sectionGraph σ) := by
    convert hc₀.union hc₁ using 1
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq, hg₀, hg₁]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ V
      · exact Or.inl ⟨x, hx, by simp only [σ, ite_eq_left hx]; rfl⟩
      · exact Or.inr ⟨x, hx, by simp only [σ, ite_eq_right hx]; rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, by simp only [σ, ite_eq_left hx]; rfl⟩
      · exact ⟨x, by simp only [σ, ite_eq_right (show x ∉ V from hx)]; rfl⟩
  obtain ⟨s, hsec, _⟩ := RankOneSpectrum.existsUnique_section_of_isClopen_graph hu hρ hρ' σ hg
  refine ⟨s e₀, he₀.map s, fun x ↦ (hsec x e₀).trans ?_⟩
  by_cases hx : x ∈ V
  · simp only [σ, ite_eq_left hx, point, AlgHom.comp_apply, show π₀ e₀ = 1 from rfl, map_one]
  · simp only [σ, ite_eq_right hx, point, AlgHom.comp_apply, show π₁ e₀ = 0 from rfl, map_zero]

open scoped NNReal in
private theorem atlas_lift (y : RankOneSpectrum S ϖ ρ) :
    ∃ v : spa S.plus, ∀ a b,
      v.val.valuation a ≤ v.val.valuation b ↔ y.seminorm a ≤ y.seminorm b := by
  let V : Valuation S.carrier ℝ≥0 :=
    { toFun := fun a ↦ ⟨y.seminorm a, apply_nonneg _ _⟩
      map_zero' := NNReal.eq (map_zero y.seminorm)
      map_one' := NNReal.eq (map_one y.seminorm)
      map_mul' := fun a b ↦ NNReal.eq (map_mul y.seminorm a b)
      map_add_le_max' := fun a b ↦ y.isNonarchimedean a b }
  have hc : V.IsContinuous := Valuation.isContinuous_def.mpr fun b ↦ by
    have h : IsOpen {a | y.seminorm a < y.seminorm b} :=
      isOpen_lt y.continuous_seminorm continuous_const
    exact h
  have hp : ofValuation V ∈ spa S.plus := by
    refine (mem_spa_iff _ _).mpr ⟨(isContinuous_ofValuation_iff V).mpr hc, fun a ha ↦ ?_⟩
    rw [vle_ofValuation, map_one]
    exact y.le_one_on_plus a ha
  exact ⟨⟨_, hp⟩, fun a b ↦ (valuation_le_iff _ a b).trans (vle_ofValuation V a b)⟩

-- Each fibre has a common generalization given by its normalized point.
-- Thus clopens descend through the compact quotient without a stalk comparison.
private theorem atlas_quotient (hu : Huber.IsPseudoUniformizer ϖ)
    (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    ∃ f : spa S.plus → RankOneSpectrum S ϖ ρ, IsQuotientMap f ∧
      (∀ v a, (f v).residueMap a ≠ 0 ↔ v.val.valuation a ≠ 0) ∧
      ∀ V : Set (spa S.plus), IsClopen V → f ⁻¹' (f '' V) = V := by
  choose q hn hm using fun v : spa S.plus ↦
    atlas_real v.val ((mem_spa_iff _ _).mp v.property).1 hu h₀ h₁
  have hb (v) (a) (ha : a ∈ S.plus) : q v a ≤ 1 := by
    have hv := valuation_le_one_of_mem_spa v.property ha
    rw [← map_one v.val.valuation] at hv
    exact (hm v _ _ hv).trans_eq (map_one _)
  let f (v : spa S.plus) : RankOneSpectrum S ϖ ρ :=
    ⟨q v, atlas_seminorm_continuous hu h₀ h₁ (q v) (hb v) (hn v), hb v, hn v⟩
  have hz (v : spa S.plus) (a) : q v a ≠ 0 ↔ v.val.valuation a ≠ 0 := by
    constructor
    · intro h ha
      have h' := hm v a 0 (by rw [ha, map_zero])
      rw [map_zero] at h'
      exact h (le_antisymm h' (apply_nonneg _ _))
    · intro ha
      obtain ⟨n, h⟩ := atlas_cofinal _ ((mem_spa_iff _ _).mp v.property).1
        hu.isTopologicallyNilpotent _ (pos_iff_ne_zero.mpr ha)
      rw [← map_pow] at h
      have hh := hm v _ _ h.le
      rw [map_pow, hn] at hh
      exact ((pow_pos h₀ n).trans_le hh).ne'
  have hc : Continuous f := by
    obtain ⟨w, hw⟩ := hu.isUnit
    exact continuous_induced_rng.mpr (continuous_pi fun a ↦
      atlas_continuous q hm w (fun v ↦ by rw [hw]; exact hn v) h₀ h₁ a)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨v, hv⟩ := atlas_lift x
    exact ⟨v, atlas_unicity hu h₀ h₁ _ _ (fun a b h ↦ hm v a b ((hv a b).mpr h))⟩
  have : CompactSpace (spa S.plus) := atlas_compact_spa
    (Classical.choice Huber.IsHuberRing.nonempty_pairOfDefinition) _
  have : T2Space (RankOneSpectrum S ϖ ρ) := RankOneSpectrum.t2Space_rankOneSpectrum
  refine ⟨f, hc.isClosedMap.isQuotientMap hc hs, fun v a ↦ ?_, fun V hV ↦ ?_⟩
  · rw [← norm_ne_zero_iff, RankOneSpectrum.norm_residueMap]
    exact hz v a
  · refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro z ⟨v, hv, he⟩
    obtain ⟨u, hu'⟩ := atlas_lift (f v)
    have hsp (t) (ht : f v = f t) : u ⤳ t := by
      apply IsInducing.subtypeVal.specializes_iff.mp
      refine specializes_of_forall_mem_basicOpen fun a b h ↦ ?_
      obtain ⟨hle, hne⟩ := (mem_basicOpen_iff_valuation a b _).mp h
      apply (mem_basicOpen_iff_valuation a b _).mpr
      refine ⟨(hu' a b).mpr (by rw [ht]; exact hm t _ _ hle), fun hzero ↦ ?_⟩
      have h' := (hu' b 0).mp (by rw [hzero, map_zero])
      rw [ht, map_zero] at h'
      exact (hz t b).mpr hne (le_antisymm h' (apply_nonneg _ _))
    exact (hsp z he).mem_closed hV.isClosed ((hsp v rfl).mem_open hV.isOpen hv)

open Classical Polynomial in
private theorem atlas_residue (hu : Huber.IsPseudoUniformizer ϖ)
    (hiPlus : IsIntegrallyClosedIn S.plus S.carrier)
    (h₀ : 0 < ρ) (h₁ : ρ < 1) (f : spa S.plus → RankOneSpectrum S ϖ ρ)
    (hf : IsQuotientMap f) (hs : ∀ V, IsClopen V → f ⁻¹' (f '' V) = V) :
    let k := fun v ↦ (f v).residueMap.comp S.plus.subtype
    (∀ a b, (∀ v, k v a = k v b) → a = b) ∧
    ∀ V : Set (spa S.plus), IsClopen V → ∃ e : S.plus, ∀ v, k v e = if v ∈ V then 1 else 0 := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hn := normalizedSpectralNorm_spec S ϖ hu.isUnit hu.isTopologicallyNilpotent ρ h₀ h₁
    apply (hn.2.2.2.2.2.2.1 _).mp
    have he (x : RankOneSpectrum S ϖ ρ) : x.seminorm (a.val - b.val) = 0 := by
      obtain ⟨v, rfl⟩ := hf.surjective x
      rw [← RankOneSpectrum.norm_residueMap, map_sub, norm_eq_zero, sub_eq_zero]
      exact h v
    exact le_antisymm (by
      rw [normalizedSpectralNorm]
      by_cases hX : Nonempty (RankOneSpectrum S ϖ ρ)
      · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (he x).le)
      · have := not_nonempty_iff.mp hX
        rw [Set.range_eq_empty, Real.sSup_empty]) (hn.2.1 _)
  · intro V hV
    obtain ⟨e, he, h⟩ := rank_idem hu h₀ h₁ (f '' V)
      (hf.isClopen_preimage.mp (by rw [hs V hV]; exact hV))
    have hi : IsIntegral S.plus e := by
      refine ⟨X * (X - C 1), monic_X.mul (monic_X_sub_C _), ?_⟩
      rw [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, map_one, mul_sub, mul_one, he.eq, sub_self]
    have := hiPlus
    obtain ⟨u, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi
    refine ⟨u, fun v ↦ (h (f v)).trans ?_⟩
    have hv : f v ∈ f '' V ↔ v ∈ V := Set.ext_iff.mp (hs V hV) v
    simp only [hv]

end

section

open ValuationSpectrum TopologicalSpace

variable {P R A : Type} [TopologicalSpace P] [CompactSpace P] [CommRing R] [CommRing A]

-- The supports of all functions surviving in the residue field have the
-- finite intersection property. Subtraction of constants gives evaluation.
private theorem coefficient_point {K : Type} [Field K] (b : LocallyConstant P R →+* K) :
    ∃ p : P, ∀ t : LocallyConstant P R, b t = b (LocallyConstant.constRingHom (t p)) := by
  classical
  let I := {t : LocallyConstant P R // b t ≠ 0}
  let U (i : I) := {x | i.val x ≠ 0}
  have hc (i : I) : IsClosed (U i) := (i.val.isLocallyConstant.isOpen_fiber 0).isClosed_compl
  have hf (s : Finset I) : (⋂ i ∈ s, U i).Nonempty := by
    have hp : b (∏ i ∈ s, i.val) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ i.property
    obtain ⟨x, hx⟩ : ∃ x, (∏ i ∈ s, i.val) x ≠ 0 := by
      by_contra! h
      exact hp ((congrArg b (LocallyConstant.ext h : (∏ i ∈ s, i.val) = 0)).trans (map_zero b))
    refine ⟨x, Set.mem_iInter₂.mpr fun i hi h ↦ hx ?_⟩
    change LocallyConstant.evalRingHom x (∏ j ∈ s, j.val) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero hi h
  obtain ⟨p, hp⟩ := CompactSpace.iInter_nonempty hc hf
  refine ⟨p, fun t ↦ sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  by_contra h
  exact (Set.mem_iInter.mp hp ⟨_, h⟩) (sub_self (t p))

private theorem coefficient_point_unique [TotallySeparatedSpace P] {K : Type} [Field K]
    (b : R →+* K) {p q : P} (h : ∀ t : LocallyConstant P R, b (t p) = b (t q)) :
    p = q := by
  have : Nontrivial R := ⟨⟨0, 1, fun he ↦ zero_ne_one
    ((map_zero b).symm.trans ((congrArg b he).trans (map_one b)))⟩⟩
  by_contra hn
  obtain ⟨U, hU, hp, hq⟩ := exists_isClopen_of_totally_separated hn
  have he := h (LocallyConstant.charFn R hU)
  rw [(LocallyConstant.charFn_eq_one R p hU).mpr hp,
    (LocallyConstant.charFn_eq_zero R q hU).mpr hq, map_one, map_zero] at he
  exact one_ne_zero he

-- A locally constant function has finite image. Cut its pullback into
-- clopen fibres, then verify the ring laws in the separating residue fields.
open Classical in
private theorem assemble_coefficients {V : Type} [TopologicalSpace V]
    {K : V → Type} [∀ v, Field (K v)] (k : ∀ v, A →+* K v)
    (ext : ∀ a b, (∀ v, k v a = k v b) → a = b)
    (idem : ∀ U : Set V, IsClopen U → ∃ e : A, ∀ v, k v e = if v ∈ U then 1 else 0)
    (b : R →+* A) (p : C(V, P)) :
    ∃ g : LocallyConstant P R →+* A, g.comp LocallyConstant.constRingHom = b ∧
      ∀ v t, k v (g t) = k v (b (t (p v))) := by
  have hex (t : LocallyConstant P R) : ∃ a : A, ∀ v, k v a = k v (b (t (p v))) := by
    choose e he using fun r : R ↦ idem _ ((t.isLocallyConstant.isClopen_fiber r).preimage p.continuous)
    refine ⟨∑ r ∈ t.range_finite.toFinset, e r * b r, fun v ↦ ?_⟩
    rw [map_sum, Finset.sum_eq_single_of_mem (t (p v))
      (t.range_finite.mem_toFinset.mpr (Set.mem_range_self _))]
    · rw [map_mul, he, ite_eq_left (show v ∈ p ⁻¹' {x | t.toFun x = t (p v)} from rfl), one_mul]
    · intro r _ hr
      rw [map_mul, he, ite_eq_right (show v ∉ p ⁻¹' {x | t.toFun x = r} from Ne.symm hr), zero_mul]
  choose g hg using hex
  let w : LocallyConstant P R →+* A :=
    { toFun := g
      map_one' := ext _ _ fun v ↦ by rw [hg, LocallyConstant.one_apply, map_one]
      map_zero' := ext _ _ fun v ↦ by rw [hg, LocallyConstant.zero_apply, map_zero]
      map_add' := fun x y ↦ ext _ _ fun v ↦ by
        rw [hg, LocallyConstant.add_apply, map_add, map_add, map_add, hg, hg]
      map_mul' := fun x y ↦ ext _ _ fun v ↦ by
        rw [hg, LocallyConstant.mul_apply, map_mul, map_mul, map_mul, hg, hg] }
  exact ⟨w, RingHom.ext fun a ↦ ext _ _ fun v ↦ hg _ v, fun v t ↦ hg t v⟩

private theorem atlas_coordinate {K : ↥(spa S.plus) → Type} [∀ v, Field (K v)]
    (k : ∀ v, S.plus →+* K v) (hz : ∀ v a, k v a ≠ 0 ↔ v.val.valuation (a : S.carrier) ≠ 0)
    (b : BigBase →+* S.plus) :
    ∃ p : C(↥(spa S.plus), Dhat), ∀ v t, k v (b t) =
      k v (b (LocallyConstant.constRingHom (t (p v)))) := by
  choose p hp using fun v ↦ coefficient_point ((k v).comp b)
  have hc : Continuous p := by
    apply isTopologicalBasis_isClopen.continuous_iff.mpr
    intro U hU
    let t := LocallyConstant.charFn (𝓞 Hur) (show IsClopen U from hU)
    have he : p ⁻¹' U = (fun v : spa S.plus ↦ suppFun v.val) ⁻¹'
        (PrimeSpectrum.basicOpen (b t : S.carrier) : Set _) := by
      ext v
      change p v ∈ U ↔ suppFun v.val ∈ PrimeSpectrum.basicOpen (b t : S.carrier)
      rw [PrimeSpectrum.mem_basicOpen, suppFun_asIdeal, mem_supp_iff_valuation_eq_zero, ← ne_eq, ← hz]
      rw [show k v (b t) = k v (b (LocallyConstant.constRingHom (t (p v)))) from hp v t]
      by_cases h : p v ∈ U
      · rw [show t (p v) = 1 from (LocallyConstant.charFn_eq_one _ _ _).mpr h,
          map_one, map_one, map_one]
        exact iff_of_true h one_ne_zero
      · rw [show t (p v) = 0 from (LocallyConstant.charFn_eq_zero _ _ _).mpr h,
          map_zero, map_zero, map_zero]
        exact iff_of_false h (not_not.mpr rfl)
    rw [he]
    exact (PrimeSpectrum.basicOpen (b t : S.carrier)).isOpen.preimage
      (continuous_suppFun.comp continuous_subtypeVal)
  exact ⟨⟨p, hc⟩, hp⟩

private theorem atlas_ext {M : IntegralModel c} {A : Type} [CommRing A] [Algebra (𝓞 H) A]
    {y z : Atlas M S A} (hx : y.x = z.x) (hb : y.base = z.base) : y = z := by
  cases y
  cases z
  dsimp only at hx hb
  cases hx
  cases hb
  rfl

open Classical in
private theorem atlas_bijective (M : IntegralModel c)
    {K : ↥(spa S.plus) → Type} [∀ v, Field (K v)] (k : ∀ v, S.plus →+* K v)
    (ext : ∀ a b, (∀ v, k v a = k v b) → a = b)
    (idem : ∀ U : Set (spa S.plus), IsClopen U → ∃ e : S.plus,
      ∀ v, k v e = if v ∈ U then 1 else 0)
    (p : Atlas M S BigBase → C(↥(spa S.plus), Dhat))
    (hp : ∀ (y : Atlas M S BigBase) v (t : BigBase),
      k v (y.base t) = k v (y.base (LocallyConstant.constRingHom (t (p y v))))) :
    Function.Bijective (fun y : Atlas M S BigBase ↦
      ((⟨y.x, y.base.comp LocallyConstant.constRingHom, y.over⟩ : Atlas M S (𝓞 Hur)), p y)) := by
  constructor
  · intro y z h
    have hb : y.base.comp LocallyConstant.constRingHom = z.base.comp LocallyConstant.constRingHom :=
      congrArg (fun w ↦ w.1.base) h
    have he : p y = p z := congrArg Prod.snd h
    apply atlas_ext S (y := y) (z := z) (congrArg (fun w ↦ w.1.x) h)
    refine RingHom.ext fun t ↦ ext _ _ fun v ↦ (hp y v t).trans ?_
    rw [he]
    exact (congrArg (k v) (DFunLike.congr_fun hb _)).trans (hp z v t).symm
  · rintro ⟨x, q⟩
    obtain ⟨b, hb, hv⟩ := assemble_coefficients k ext idem x.base q
    have ho : b.comp (algebraMap (𝓞 H) BigBase) = S.plusRingHom := by
      rw [← x.over, ← hb]
      rfl
    let y : Atlas M S BigBase := ⟨x.x, b, ho⟩
    refine ⟨y, Prod.ext (atlas_ext S rfl hb) (ContinuousMap.ext fun v ↦ ?_)⟩
    apply coefficient_point_unique ((k v).comp x.base)
    intro t
    exact (congrArg (k v) (DFunLike.congr_fun hb (t (p y v)))).symm.trans
      ((hp y v t).symm.trans (hv v t))

end

/-- Paper: Complete IV.1.10.1, p. 405. A map into the profinite coset set and a point
over B∞ are equivalent to a point over B_*. Idempotents detect the coset at each valuation. -/
theorem atlas_equiv (M : IntegralModel c) (hs : IsSheafyWithIntegralElements S.plus) :
    ∃ e : Atlas M S BigBase ≃ Atlas M S (𝓞 Hur) × C(↥(ValuationSpectrum.spa S.plus), Dhat),
      (∀ y, (e y).1.x = y.x ∧
        (e y).1.base = y.base.comp LocallyConstant.constRingHom) ∧
      (∀ y (v : ValuationSpectrum.spa S.plus) (t : BigBase), IsIdempotentElem t →
        (v.val.valuation (y.base t : S.carrier) ≠ 0 ↔ t ((e y).2 v) = 1)) ∧
      (∀ d y v, (e (descend S d y)).2 v = translate d ((e y).2 v)) := by
  classical
  obtain ⟨ϖ, hu⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := S.carrier)
  have h₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨f, hf, hz, hs'⟩ := atlas_quotient (S := S) hu h₀ h₁
  let k := fun v ↦ (f v).residueMap.comp S.plus.subtype
  obtain ⟨hext, hcl⟩ := atlas_residue hu hs.1.isIntegrallyClosedIn h₀ h₁ f hf hs'
  choose p hp using fun y : Atlas M S BigBase ↦ atlas_coordinate S k
    (fun v a ↦ hz v a) y.base
  let e := Equiv.ofBijective _ (atlas_bijective S M k hext hcl p hp)
  refine ⟨e, fun _ ↦ ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro y v t ht
    change v.val.valuation (y.base t : S.carrier) ≠ 0 ↔ t (p y v) = 1
    rw [← hz]
    change k v (y.base t) ≠ 0 ↔ _
    rw [hp]
    have hid : IsIdempotentElem (t (p y v)) := ht.map (LocallyConstant.evalRingHom (p y v))
    rcases hid.eq_zero_or_one with h | h
    · rw [h, map_zero, map_zero, map_zero]
      exact iff_of_false (not_not.mpr rfl) zero_ne_one
    · rw [h, map_one, map_one, map_one]
      exact iff_of_true one_ne_zero rfl
  · intro d y v
    apply coefficient_point_unique ((k v).comp (y.base.comp LocallyConstant.constRingHom))
    intro t
    exact (hp (descend S d y) v t).symm.trans (hp y v (LocallyConstant.comap (translate d) t))

/-- Paper: Complete IV.1.10.1, p. 405. The sheaf limit (IV.1.10.1.3), tested after
pullback to X. Existence and uniqueness are on each test, so naturality follows by
restriction. The action on every finite coordinate is the diagonal action. -/
theorem sheaf_limit (D : BigBaseDiagram F H) (x : PuncturedTowerPoint M.action S)
    (b : ∀ i : IntegralIndex F H, (Fˣ ⧸ i.U.toSubgroup → 𝓞 i.L) →+* S.plus)
    (hb : ∀ i, (b i).comp (algebraMap (𝓞 H) _) = S.plusRingHom)
    (h : ∀ {i j : IntegralIndex F H} (l : i.L ≤ j.L) (u : j.U ≤ i.U),
      (b j).comp (includeLevel (i := i) (j := j) l u) = b i) :
    ∃! y : Atlas M S BigBase, y.x = x ∧ ∀ i, y.base.comp (D.inc i) = b i := by
  choose i t ht using D.exhaustive
  let f : BigBase → S.plus := fun r ↦ b (i r) (t r)
  have fac (j : IntegralIndex F H) (s) : f (D.inc j s) = b j s := by
    let r := D.inc j s
    obtain ⟨k, hik, hjk, uki, ukj⟩ := D.directed (i r) j
    have eq : includeLevel (i := i r) (j := k) hik uki (t r) =
        includeLevel (i := j) (j := k) hjk ukj s := by
      apply D.injective
      exact (DFunLike.congr_fun (D.compatible hik uki) (t r)).trans
        ((ht r).trans (DFunLike.congr_fun (D.compatible hjk ukj) s).symm)
    exact (DFunLike.congr_fun (h hik uki) (t r)).symm.trans
      ((congrArg (b k) eq).trans (DFunLike.congr_fun (h hjk ukj) s))
  have pair (r s : BigBase) : ∃ j, ∃ a c, D.inc j a = r ∧ D.inc j c = s := by
    obtain ⟨k, hr, hs, ur, us⟩ := D.directed (i r) (i s)
    exact ⟨k, _, _, (DFunLike.congr_fun (D.compatible hr ur) (t r)).trans (ht r),
      (DFunLike.congr_fun (D.compatible hs us) (t s)).trans (ht s)⟩
  let j := i 0
  let φ : BigBase →+* S.plus :=
    { toFun := f
      map_one' := by simpa only [map_one] using fac j 1
      map_zero' := by simpa only [map_zero] using fac j 0
      map_add' r s := by
        obtain ⟨k, a, d, rfl, rfl⟩ := pair r s
        rw [← map_add, fac, fac, fac, map_add]
      map_mul' r s := by
        obtain ⟨k, a, d, rfl, rfl⟩ := pair r s
        rw [← map_mul, fac, fac, fac, map_mul] }
  have hbase : φ.comp (algebraMap (𝓞 H) BigBase) = S.plusRingHom := by
    apply RingHom.ext
    intro u
    have eq : D.inc j (algebraMap (𝓞 H) _ u) = algebraMap (𝓞 H) BigBase u := by
      apply LocallyConstant.ext
      intro α
      rw [D.formula]
      rfl
    change f (algebraMap (𝓞 H) BigBase u) = _
    rw [← eq, fac]
    exact DFunLike.congr_fun (hb j) u
  refine ⟨⟨x, φ, hbase⟩, ⟨rfl, fun k ↦ RingHom.ext (fac k)⟩, ?_⟩
  rintro ⟨y, ψ, hψ⟩ ⟨rfl, hp⟩
  have heq : ψ = φ := by
    apply RingHom.ext
    intro r
    obtain ⟨k, s, rfl⟩ := D.exhaustive r
    exact (DFunLike.congr_fun (hp k) s).trans (fac k s).symm
  subst ψ
  rfl

/-- Paper: Complete IV.1.10.1, p. 405. Scalar descent commutes with all finite projections. -/
theorem descend_project (D : BigBaseDiagram F H) (y : Atlas M S BigBase) (d : Fˣ)
    (i : IntegralIndex F H) (t : Fˣ ⧸ i.U.toSubgroup → 𝓞 i.L) :
    (descend S d y).base (D.inc i t) =
      y.base (D.inc i fun q ↦ t (QuotientGroup.mk d * q)) := by
  change y.base (LocallyConstant.comap (translate d) (D.inc i t)) = _
  apply congrArg y.base
  apply LocallyConstant.ext
  intro α
  change D.inc i t (translate d α) = _
  rw [D.formula, D.formula]
  rfl

/-- Paper: Complete IV.1.10.1, p. 405. Sanity check at the sign quotient of ℚˣ.
The coefficient level ℚ and two distinct cosets occur together. -/
theorem integral_witness :
    ∃ (i : IntegralIndex ℚ ℚ) (D : BigBaseDiagram ℚ ℚ) (t : ℚˣ ⧸ i.U.toSubgroup → 𝓞 i.L),
      i.L = ⊥ ∧ (D.inc i t) 1 ≠ (D.inc i t)
        (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of ℚˣ) (-1)) := by
  classical
  let χ : ℚˣ →* ℤˣ := Units.map ((SignType.castHom (α := ℤ)).comp (signHom (α := ℚ))).toMonoidHom
  have hχ : χ (-1) ≠ 1 := by
    have h : χ (-1) = -1 := by
      apply Units.ext
      change ((SignType.sign (-1 : ℚ) : SignType) : ℤ) = -1
      rw [sign_neg (by norm_num)]
      rfl
    rw [h]
    decide
  let U : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ) := FiniteIndexNormalSubgroup.ofSubgroup χ.ker
  let i : IntegralIndex ℚ ℚ := ⟨⟨⊥, U⟩, unramified_bot, bot_le⟩
  have hq : (QuotientGroup.mk (-1) : ℚˣ ⧸ U.toSubgroup) ≠ 1 :=
    fun h ↦ hχ ((QuotientGroup.eq_one_iff (-1 : ℚˣ)).1 h)
  let t (q : ℚˣ ⧸ U.toSubgroup) : 𝓞 i.L := if q = 1 then 1 else 0
  obtain ⟨D⟩ := bigBase_colimit (F := ℚ) (H := ℚ)
  refine ⟨i, D, t, rfl, ?_⟩
  rw [D.formula, D.formula, map_one]
  change RingOfIntegers.mapAlgHom (IntermediateField.inclusion i.inside) (t 1) ≠
    RingOfIntegers.mapAlgHom (IntermediateField.inclusion i.inside) (t (QuotientGroup.mk (-1)))
  simpa only [t, ite_eq_left rfl, ite_eq_right hq, map_one, map_zero] using
    (one_ne_zero : (1 : 𝓞 (maximalUnramifiedExtension ℚ)) ≠ 0)

end Masullo.PartIV.Chapter1.UniversalCovers
