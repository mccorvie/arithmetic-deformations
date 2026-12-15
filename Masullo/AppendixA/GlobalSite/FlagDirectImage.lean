module

public import Masullo.AppendixA.GlobalSite.FlagProduct
import Masullo.AppendixA.GlobalSite.FlagDirectImage_Imports

/-! Complete, Appendix A.

ADI v1, §5.7.1, p. 69 (TeX lines 4669–4753): Proposition 5.7.10 (`prop:markedflagdirectimage`),
the quasi-isomorphism `R lim_{m,N} Rp_{U,I,*}(𝒪_{q;m,N}|_{𝓕_{U,I}}) ≃ ℒ_g` of complexes of
`Ŝ`-module sheaves and its compatibility with restriction to subfamilies containing `∗`.

The flag product site and the affine computations are in `Sec5m`; the restriction morphism (5.7.11)
and Proposition 5.7.11 are in `Sec5o`.

Conventions. The coefficient sheaves `𝒪_{q;m,N}` are formed `S`-linearly (`Sec5l`); their
cofinal diagonal tower is given an `Ŝ`-linear structure `H` lifting it (`towerHat`; on these
finite coefficients `Ŝ/(hᵐ) ≅ S/(hᵐ)`). The comparison is then made in sheaves of `ShU`-modules,
`ShU = ULift.{1} Ŝ`, where the target `ℒ_g` lives (`hatCx`), so that the `Ŝ`-action is retained
(forgetting to `S` first would lose it: multiplication by `1 − h` is invertible on `Ŝ` but not
surjective on `S`). The subfamily map is the map of derived direct images induced by restriction
along `𝓕_{U,I'} → 𝓕_{U,I}` and the adjunctions (`subMap`). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt d)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### `Ŝ`-module coefficients on large sites -/

section HatCoefficients

/-- Paper: Complete Proposition A.5.7.10, p. 547 ("complexes of `Ŝ = ℤ[[h]]`-module sheaves"). The completed
base `Ŝ` lifted to the universe of the large sites. -/
@[expose] def ShU : Type 1 := ULift.{1} Sh

/-- Paper: Complete Proposition A.5.7.10, p. 547. `ShU` is a commutative ring. -/
instance instCommRingShUSec5n : CommRing ShU := inferInstanceAs (CommRing (ULift.{1} Sh))

/-- Paper: Complete Proposition A.5.7.10, p. 547. The completion map `S → Ŝ`, lifted: `SU → ShU`. -/
@[expose] def hatIn : SU →+* ShU :=
  (ULift.ringEquiv (R := Sh)).symm.toRingHom.comp ((algebraMap S Sh).comp downSU)

/-- Paper: Complete Proposition A.5.7.10, p. 547. A small `Ŝ`-module as a `ShU`-module in the universe of the
large sites (no restriction of scalars to `S`). -/
@[expose] def liftHat : ModuleCat.{0} Sh ⥤ ModuleCat.{1} ShU :=
  ModuleCat.uliftFunctor.{1, 0} Sh ⋙
    ModuleCat.restrictScalars (show ShU →+* Sh from (ULift.ringEquiv (R := Sh)).toRingHom)

end HatCoefficients

/-! Helpers for `hatCompose` and `hatForget`: the lifting functors preserve the limits (of the size
of the large sites) that compute the sheaf condition. -/

section Sec5nLimits

universe u

private theorem sec5n_reflects (R : Type 1) [Ring R] :
    ReflectsLimitsOfSize.{0, 1} (forget (ModuleCat.{1} R)) := by
  have := ModuleCat.hasLimitsOfSize.{0, 1, 1, 1} (R := R)
  exact reflectsLimits_of_reflectsIsomorphisms

private theorem sec5n_ulift_preserves :
    PreservesLimitsOfSize.{0, 1} (ModuleCat.uliftFunctor.{1, 0} Sh) := by
  have h2 : PreservesLimitsOfSize.{0, 1} (ModuleCat.uliftFunctor.{1, 0} Sh ⋙ forget _) := by
    change PreservesLimitsOfSize.{0, 1} (forget (ModuleCat Sh) ⋙ CategoryTheory.uliftFunctor.{1})
    infer_instance
  have := ModuleCat.hasLimitsOfSize.{0, 1, 1, 0} (R := Sh)
  have : ReflectsLimitsOfSize.{0, 1} (forget (ModuleCat.{1} Sh)) :=
    reflectsLimits_of_reflectsIsomorphisms
  exact preservesLimits_of_reflects_of_preserves (ModuleCat.uliftFunctor.{1, 0} Sh) (forget _)

private theorem sec5n_restrict_preserves {A : Type 1} {B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    PreservesLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{1} φ) := by
  have h2 : PreservesLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{1} φ ⋙ forget _) := by
    change PreservesLimitsOfSize.{0, 1} (forget (ModuleCat.{1} B))
    infer_instance
  have := sec5n_reflects A
  exact preservesLimits_of_reflects_of_preserves (ModuleCat.restrictScalars.{1} φ) (forget _)

private theorem sec5n_liftHat_preserves : PreservesLimitsOfSize.{0, 1} liftHat := by
  have h1 := sec5n_ulift_preserves
  have h2 := sec5n_restrict_preserves
    (show ShU →+* Sh from (ULift.ringEquiv (R := Sh)).toRingHom)
  exact comp_preservesLimits _ _

private theorem sec5n_hatIn_preserves.{v} :
    PreservesLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{v} hatIn) := by
  obtain ⟨up, hup⟩ : ∃ up : Sh ≃+* ShU,
      hatIn = up.toRingHom.comp ((algebraMap S Sh).comp downSU) :=
    ⟨(ULift.ringEquiv (R := Sh)).symm, rfl⟩
  have h1 : (ModuleCat.restrictScalars.{v} downSU).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (ULift.ringEquiv (R := S))
  have h2 : (ModuleCat.restrictScalars.{v} up.toRingHom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv up
  have p1 : PreservesLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{v} downSU) :=
    (ModuleCat.restrictScalars.{v} downSU
      ).asEquivalence.symm.toAdjunction.rightAdjoint_preservesLimits
  have p2 : PreservesLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{v} up.toRingHom) :=
    (ModuleCat.restrictScalars.{v} up.toRingHom
      ).asEquivalence.symm.toAdjunction.rightAdjoint_preservesLimits
  have p3 : PreservesLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{v} (algebraMap S Sh)) :=
    (ModuleCat.extendRestrictScalarsAdj.{v} (algebraMap S Sh)).rightAdjoint_preservesLimits
  have e := ModuleCat.restrictScalarsComp'.{v} ((algebraMap S Sh).comp downSU)
    up.toRingHom hatIn hup
  have e2 := ModuleCat.restrictScalarsComp'.{v} downSU (algebraMap S Sh)
    ((algebraMap S Sh).comp downSU) rfl
  have p4 : PreservesLimitsOfSize.{0, 1}
      (ModuleCat.restrictScalars.{v} ((algebraMap S Sh).comp downSU)) :=
    have := comp_preservesLimits (ModuleCat.restrictScalars.{v} (algebraMap S Sh))
      (ModuleCat.restrictScalars.{v} downSU)
    preservesLimits_of_natIso e2.symm
  have := comp_preservesLimits (ModuleCat.restrictScalars.{v} up.toRingHom)
    (ModuleCat.restrictScalars.{v} ((algebraMap S Sh).comp downSU))
  exact preservesLimits_of_natIso e.symm

end Sec5nLimits

section HatSheaves

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)

/-- Paper: Complete Proposition A.5.7.10, p. 547. Lifting sheaves of small `Ŝ`-modules to `ShU`-modules
preserves the sheaf condition. -/
theorem hatCompose : J.HasSheafCompose liftHat :=
  have := sec5n_liftHat_preserves
  hasSheafCompose_of_preservesLimitsOfSize J (F := liftHat)

/-- Paper: Complete Proposition A.5.7.10, p. 547. Restriction of scalars along `SU → ShU` preserves sheaves. -/
theorem hatForget : J.HasSheafCompose (ModuleCat.restrictScalars hatIn) :=
  have := sec5n_hatIn_preserves
  hasSheafCompose_of_preservesLimitsOfSize J (F := ModuleCat.restrictScalars hatIn)

/-- Paper: Complete Proposition A.5.7.10, p. 547. Lifting sheaves of `Ŝ`-modules to `ShU`-modules is
additive. -/
theorem hatAdditive :
    letI := hatCompose J
    (sheafCompose J liftHat).Additive :=
  { map_add := by intros; rfl }

/-- Paper: Complete Proposition A.5.7.10, p. 547. Complexes of sheaves of small `Ŝ`-modules as complexes of
sheaves of `ShU`-modules (the `Ŝ`-action retained). -/
@[expose] def hatCx : CochainComplex (Sheaf J (ModuleCat.{0} Sh)) ℤ ⥤
    CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ :=
  letI := hatCompose J
  letI := hatAdditive J
  (sheafCompose J liftHat).mapHomologicalComplex (.up ℤ)

end HatSheaves

/-! Helpers for `towerHat`: `h`-adic completion gives the `Ŝ`-module structure on modules killed by
a power of `h`, and restriction of scalars along `SU → ShU` reflects the sheaf condition. -/

section Sec5nTowerHat

/-- A module killed by `I ^ m` is `I`-adically complete. -/
private theorem sec5n_th_complete {A : Type} [CommRing A] (I : Ideal A) (M : Type) [AddCommGroup M]
    [Module A M] (m : ℕ) (hm : (I ^ m • ⊤ : Submodule A M) = ⊥) : IsAdicComplete I M := by
  have hbot : ∀ n, m ≤ n → (I ^ n • ⊤ : Submodule A M) = ⊥ := fun n hn ↦
    le_bot_iff.1 (hm ▸ Submodule.smul_mono_left (Ideal.pow_le_pow_right hn))
  refine { haus' := fun x hx ↦ ?_, prec' := fun g hg ↦ ⟨g m, fun n ↦ ?_⟩ }
  · have := hx m
    rw [hm] at this
    exact SModEq.bot.1 this
  · rcases le_total n m with hn | hn
    · exact hg hn
    · have := hg hn
      rw [hm] at this
      rw [SModEq.bot.1 this]

/-- If `h ^ m` kills `M`, then `(h) ^ m • ⊤ = ⊥`. -/
private theorem sec5n_th_bot (M : Type) [AddCommGroup M] [Module S M] (m : ℕ)
    (hm : ∀ x : M, (h ^ m : S) • x = 0) :
    ((Ideal.span (Set.singleton h) : Ideal S) ^ m • ⊤ : Submodule S M) = ⊥ := by
  have e : (Ideal.span (Set.singleton h) : Ideal S) ^ m = Ideal.span {h ^ m} :=
    Ideal.span_singleton_pow h m
  rw [e, Submodule.ideal_span_singleton_smul]
  refine le_bot_iff.1 ?_
  rintro x ⟨y, -, rfl⟩
  exact (Submodule.mem_bot _).2 (hm y)

/-- For `X` smooth over `S`, `h ^ m` kills the values of `𝒪_{q;m,N}`. -/
private theorem sec5n_th_torsion {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (hf : Smooth f)
    (p : Precision) (T : SiteTriple f) (x : ((structureSystem f).obj (op p)).obj (op T)) :
    (h ^ p.m : S) • x = 0 := by
  obtain ⟨-, hkill, e, he, -, -⟩ := structureSystem_spec f hf
  obtain ⟨s, hs, hM⟩ := hkill p T
  obtain ⟨Cs, _, π, hl⟩ := exists_etaleLift T.T hs T.V
  have key : ∀ t : Cs ⊗[T.A] structureModule T.T p.m p.N,
      algebraMap S T.A (h ^ p.m) • t = 0 := by
    intro t
    refine TensorProduct.inductionOn t (fun c y ↦ ?_) (fun a b ha hb ↦ ?_)
    · have hy : (h ^ p.m : S) • y = 0 :=
        structureModule_torsion (R := T.R) ⟨T.A, T.T⟩ p.m p.N y
      rw [← TensorProduct.tmul_smul, algebraMap_smul, hy, TensorProduct.tmul_zero]
    · rw [smul_add, ha, hb, add_zero]
  apply (e (op p) T s Cs π hs hl hM).injective
  rw [he, key, map_zero]

/-- `h`-adic completion as a functor from `S`-modules to `Ŝ`-modules. -/
private def sec5n_th_compl : ModuleCat.{0} S ⥤ ModuleCat.{0} Sh where
  obj M := ModuleCat.of Sh (AdicCompletion (Ideal.span (Set.singleton h)) M)
  map g := ModuleCat.ofHom (AdicCompletion.map (Ideal.span (Set.singleton h)) g.hom)
  map_id M := by
    rw [ModuleCat.hom_id, AdicCompletion.map_id]
    rfl
  map_comp g g' := by
    rw [ModuleCat.hom_comp, ← AdicCompletion.map_comp]
    rfl

/-- The completion map `M → M^`, lifted to the large universe, as an `SU`-linear map. -/
private def sec5n_th_lin (M : ModuleCat.{0} S) :
    liftSU.obj M →ₗ[SU]
      ((sec5n_th_compl ⋙ liftHat) ⋙ ModuleCat.restrictScalars hatIn).obj M where
  toFun x := (ULift.up (AdicCompletion.of (Ideal.span (Set.singleton h)) M (ULift.down x)) :
    ULift.{1} (AdicCompletion (Ideal.span (Set.singleton h)) M))
  map_add' x y := by
    apply ULift.ext
    exact map_add (AdicCompletion.of (Ideal.span (Set.singleton h)) M) _ _
  map_smul' s x := by
    apply ULift.ext
    show AdicCompletion.of (Ideal.span (Set.singleton h)) M (downSU s • ULift.down x) =
      algebraMap S Sh (downSU s) • AdicCompletion.of (Ideal.span (Set.singleton h)) M (ULift.down x)
    exact ((AdicCompletion.of (Ideal.span (Set.singleton h)) M).map_smul (downSU s)
      (ULift.down x)).trans
      (algebraMap_smul Sh (downSU s) _).symm

private theorem sec5n_th_lin_apply (M : ModuleCat.{0} S) (x : liftSU.obj M) :
    (sec5n_th_lin M x : ULift.{1} (AdicCompletion (Ideal.span (Set.singleton h)) M)) =
      ULift.up (AdicCompletion.of (Ideal.span (Set.singleton h)) M (ULift.down x)) :=
  rfl

/-- The completion map as a natural transformation of `SU`-module valued functors. -/
private def sec5n_th_theta :
    liftSU ⟶ (sec5n_th_compl ⋙ liftHat) ⋙ ModuleCat.restrictScalars hatIn where
  app M := ConcreteCategory.ofHom (C := ModuleCat.{1} SU) (sec5n_th_lin M)
  naturality M N g := by
    ext x
    apply ULift.ext
    exact (AdicCompletion.map_of (Ideal.span (Set.singleton h)) g.hom (ULift.down x)).symm

private theorem sec5n_th_theta_isIso (M : ModuleCat.{0} S) (m : ℕ)
    (hm : ∀ x : M, (h ^ m : S) • x = 0) :
    IsIso (sec5n_th_theta.app M) := by
  have hc : IsAdicComplete (Ideal.span (Set.singleton h)) M :=
    sec5n_th_complete _ M m (sec5n_th_bot M m hm)
  have hb := AdicCompletion.of_bijective (Ideal.span (Set.singleton h)) M
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · apply ULift.ext
    have hxy' : sec5n_th_lin M x = sec5n_th_lin M y := hxy
    rw [sec5n_th_lin_apply, sec5n_th_lin_apply] at hxy'
    exact hb.1 (congrArg ULift.down hxy')
  · obtain ⟨z, hz⟩ := hb.2 (ULift.down y)
    exact ⟨ULift.up z, ULift.ext hz⟩

private theorem sec5n_th_reflects :
    ReflectsLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{1} hatIn) := by
  have : HasLimitsOfSize.{0, 1} (ModuleCat.{1} ShU) := hasLimitsOfSizeShrink.{0, 1, 1, 1} _
  have : PreservesLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{1} hatIn) :=
    (ModuleCat.extendRestrictScalarsAdj.{0, 1, 1} hatIn).rightAdjoint_preservesLimits
  exact reflectsLimits_of_reflectsIsomorphisms

end Sec5nTowerHat

/-! Helpers for `hat_joint`: a zero sheaf has zero sections, and the first term of the diagonal
tower is nonzero as soon as `𝒪_{q;1,1}` has a nonzero value. -/

section Sec5nJoint

private theorem sec5n_isZero_app {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    {A : Type 1} [Ring A] (G : Sheaf J (ModuleCat.{1} A)) (hz : IsZero G) (Y : Cᵒᵖ) :
    Subsingleton (G.obj.obj Y) := by
  have h0 : 𝟙 G = 0 := hz.eq_of_src _ _
  have hx : ∀ x : G.obj.obj Y, x = 0 := fun x ↦ by
    have := congrArg (fun φ : G ⟶ G ↦ (φ.hom.app Y).hom x) h0
    simpa using this
  exact ⟨fun x y ↦ (hx x).trans (hx y).symm⟩

private theorem sec5n_tower_ne {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (H : ℕᵒᵖ ⥤ Sheaf (siteTopology f) (ModuleCat.{1} ShU))
    (e : letI := hatForget (siteTopology f)
      H ⋙ sheafCompose _ (ModuleCat.restrictScalars hatIn) ≅ diagTowerSheaf f)
    (Pt : SiteTriple f)
    (hnt : Nontrivial (((structureSystem f).obj (op (Precision.mk 1 1))).obj (op Pt))) :
    ¬ IsZero (H.obj (op 0)) := by
  intro hz
  have := hatForget.{1} (siteTopology f)
  have hs := sec5n_isZero_app _ (H.obj (op 0)) hz (op Pt)
  have i := ((sheafToPresheaf _ _).mapIso (e.app (op 0))).app (op Pt)
  have hs2 : Subsingleton
      ((liftSU.obj (((diagTower f).obj (op 0)).obj (op Pt)) : ModuleCat.{1} SU)) :=
    @Equiv.subsingleton _ _ i.symm.toLinearEquiv.toEquiv hs
  have hs3 : Subsingleton (((structureSystem f).obj (op (Precision.mk 1 1))).obj (op Pt)) :=
    ⟨fun x y ↦ congrArg ULift.down (hs2.elim (ULift.up x) (ULift.up y))⟩
  exact not_subsingleton _ hs3

end Sec5nJoint

/-! Helpers for `inclContinuous`: sieves generated by a slice `a ↦ (a, b)` of a product category,
and the sheaf condition for them along `𝟭 × ρ`. -/

section Sec5nSlice

universe uA vA uB vB uB' vB' w

variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
  {B' : Type uB'} [Category.{vB'} B']

private theorem sec5n_slice_mem {V : A} (b : B) (Sv : Sieve V) {Y : A × B} (g : Y ⟶ (V, b)) :
    (Sv.functorPushforward ((𝟭 A).prod' ((Functor.const A).obj b))).arrows g ↔
      Sv.arrows g.1 := by
  constructor
  · rintro ⟨Z, t, k, ht, rfl⟩
    exact Sv.downward_closed ht k.1
  · intro hg
    exact ⟨Y.1, g.1, (𝟙 Y.1, g.2), hg,
      Prod.hom_ext (Category.id_comp _).symm (Category.comp_id _).symm⟩

private theorem sec5n_slice_pullback {V : A} (b : B) (Sv : Sieve V) {Y : A × B}
    (g : Y ⟶ (V, b)) :
    (Sv.functorPushforward ((𝟭 A).prod' ((Functor.const A).obj b))).pullback g =
      (Sv.pullback g.1).functorPushforward ((𝟭 A).prod' ((Functor.const A).obj Y.2)) := by
  ext Z k
  exact (sec5n_slice_mem b Sv (k ≫ g)).trans (sec5n_slice_mem Y.2 (Sv.pullback g.1) k).symm

/-- The arrow `Y ⟶ (Y.1, b)` with identity first component. -/
private abbrev sec5n_vert {Y : A × B} {b : B} (k : Y.2 ⟶ b) : Y ⟶ (Y.1, b) := (𝟙 Y.1, k)

/-- The arrow `(Y, b) ⟶ (V, b)` with identity second component. -/
private abbrev sec5n_horiz {Y V : A} (a : Y ⟶ V) (b : B) : (Y, b) ⟶ (V, b) := (a, 𝟙 b)

private theorem sec5n_slice_isSheafFor (ρ : B' ⥤ B) (G : (A × B)ᵒᵖ ⥤ Type w) {V : A} (b' : B')
    (Sv : Sieve V)
    (hG : Presieve.IsSheafFor G
      (Sv.functorPushforward ((𝟭 A).prod' ((Functor.const A).obj (ρ.obj b')))).arrows) :
    Presieve.IsSheafFor (((𝟭 A).prod ρ).op ⋙ G)
      (Sv.functorPushforward ((𝟭 A).prod' ((Functor.const A).obj b'))).arrows := by
  have mc : ∀ {X Y Z : A × B} (k₁ : X ⟶ Y) (k₂ : Y ⟶ Z) (t : G.obj (op Z)),
      G.map (k₁ ≫ k₂).op t = G.map k₁.op (G.map k₂.op t) :=
    fun k₁ k₂ t ↦ by rw [op_comp, CategoryTheory.Functor.map_comp_apply]
  have m' : ∀ {Y : A} (a : Y ⟶ V), Sv.arrows a →
      (Sv.functorPushforward ((𝟭 A).prod' ((Functor.const A).obj b'))).arrows
        (sec5n_horiz a b') :=
    fun a ha ↦ (sec5n_slice_mem b' Sv _).2 ha
  refine Presieve.IsSeparatedFor.isSheafFor ?_ ?_
  · intro x t₁ t₂ h₁ h₂
    refine hG.isSeparatedFor.ext fun Y f hf ↦ ?_
    have hf1 : Sv.arrows f.1 := (sec5n_slice_mem _ Sv f).1 hf
    have e : f = sec5n_vert f.2 ≫ ((𝟭 A).prod ρ).map (sec5n_horiz f.1 b') := by
      refine Prod.hom_ext ?_ ?_
      · exact (Category.id_comp _).symm
      · exact ((congrArg (f.2 ≫ ·) (ρ.map_id b')).trans (Category.comp_id _)).symm
    have key : ∀ t : G.obj (op (V, ρ.obj b')), G.map f.op t =
        G.map (sec5n_vert f.2).op
          ((((𝟭 A).prod ρ).op ⋙ G).map (sec5n_horiz f.1 b').op t) :=
      fun t ↦ (congrArg (fun k ↦ G.map k.op t) e).trans (mc _ _ t)
    exact (key t₁).trans ((congrArg _ ((h₁ _ (m' _ hf1)).trans (h₂ _ (m' _ hf1)).symm)).trans
      (key t₂).symm)
  · intro x hx
    have hxs := (Presieve.compatible_iff_sieveCompatible x).1 hx
    have xcongr : ∀ {Y : A × B'} {f f' : Y ⟶ (V, b')} (_ : f = f') (hf) (hf'),
        x f hf = x f' hf' := by
      rintro Y f _ rfl _ _
      rfl
    let y : Presieve.FamilyOfElements G
        (Sv.functorPushforward ((𝟭 A).prod' ((Functor.const A).obj (ρ.obj b')))).arrows :=
      fun Y f hf ↦ G.map (sec5n_vert f.2).op
        (x (sec5n_horiz f.1 b') (m' _ ((sec5n_slice_mem _ Sv f).1 hf)))
    have hy : y.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro Y Z f g hf
      have hf1 : Sv.arrows f.1 := (sec5n_slice_mem _ Sv f).1 hf
      have h1 := hxs (sec5n_horiz f.1 b') (sec5n_horiz g.1 b') (m' _ hf1)
      have e1 : sec5n_horiz (g ≫ f).1 b' = sec5n_horiz g.1 b' ≫ sec5n_horiz f.1 b' := by
        refine Prod.hom_ext ?_ ?_
        · rfl
        · exact (Category.comp_id _).symm
      have e2 : sec5n_vert (g ≫ f).2 ≫ ((𝟭 A).prod ρ).map (sec5n_horiz g.1 b') =
          g ≫ sec5n_vert f.2 := by
        refine Prod.hom_ext ?_ ?_
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
        · exact (congrArg ((g ≫ f).2 ≫ ·) (ρ.map_id b')).trans (Category.comp_id _)
      exact (congrArg (G.map (sec5n_vert (g ≫ f).2).op) ((xcongr e1 _ _).trans h1)).trans
        ((mc _ _ _).symm.trans ((congrArg (fun k ↦ G.map k.op _) e2).trans (mc _ _ _)))
    refine ⟨hG.amalgamate y hy, fun Y f hf ↦ ?_⟩
    have hf1 : Sv.arrows f.1 := (sec5n_slice_mem _ Sv f).1 hf
    have h2 := hG.valid_glue hy (((𝟭 A).prod ρ).map f) ((sec5n_slice_mem _ Sv _).2 hf1)
    have h3 := hxs (sec5n_horiz f.1 b') (sec5n_vert f.2) (m' _ hf1)
    have e3 : sec5n_vert f.2 ≫ sec5n_horiz f.1 b' = f := by
      refine Prod.hom_ext ?_ ?_
      · exact Category.id_comp _
      · exact Category.comp_id _
    exact h2.trans (h3.symm.trans (xcongr e3 _ _))

end Sec5nSlice

/-! ### Restriction to a subfamily -/

section Subfamily

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
variable {I I' : Type 1}

/-- Paper: Complete Proposition A.5.7.10, p. 547, ADI TeX lines 4672–4679 and proof ("the precision `h^m`"; the
coefficients at precision `(m, N)` are `S/(hᵐ)`-modules). For `X` smooth over `S`, the diagonal
tower `n ↦ 𝒪_{q;n+1,n+1}` of sheaves on `𝒯_X` carries a compatible `Ŝ`-module structure: a tower
`H` of sheaves of `ShU`-modules whose restriction of scalars along `SU → ShU` is the diagonal
tower. -/
theorem towerHat (_hf : Smooth f) :
    letI := hatForget (siteTopology f)
    ∃ H : ℕᵒᵖ ⥤ Sheaf (siteTopology f) (ModuleCat.{1} ShU),
      Nonempty (H ⋙ sheafCompose _ (ModuleCat.restrictScalars hatIn) ≅ diagTowerSheaf f) := by
  have := hatForget (siteTopology f)
  have hiso : ∀ (n : ℕᵒᵖ) (Y : (SiteTriple f)ᵒᵖ),
      IsIso (sec5n_th_theta.app (((diagTower f).obj n).obj Y)) := fun n Y ↦
    sec5n_th_theta_isIso _ (diagPrecision.obj n.unop).m
      (sec5n_th_torsion _hf (diagPrecision.obj n.unop) Y.unop)
  have hw : ∀ n : ℕᵒᵖ, IsIso (Functor.whiskerLeft ((diagTower f).obj n) sec5n_th_theta) :=
    fun n ↦ by
      have : ∀ Y, IsIso ((Functor.whiskerLeft ((diagTower f).obj n) sec5n_th_theta).app Y) :=
        fun Y ↦ hiso n Y
      exact NatIso.isIso_of_isIso_app _
  have hsheaf : ∀ n : ℕᵒᵖ, Presheaf.IsSheaf (siteTopology f)
      ((diagTower f).obj n ⋙ sec5n_th_compl ⋙ liftHat) := fun n ↦ by
    have := sec5n_th_reflects
    have := hw n
    apply Presheaf.isSheaf_of_isSheaf_comp (siteTopology f) _ (ModuleCat.restrictScalars hatIn)
    exact (Presheaf.isSheaf_of_iso_iff
      (asIso (Functor.whiskerLeft ((diagTower f).obj n) sec5n_th_theta))).1 (diagTower_isSheaf f n)
  let H : ℕᵒᵖ ⥤ Sheaf (siteTopology f) (ModuleCat.{1} ShU) :=
    { obj := fun n ↦ ⟨(diagTower f).obj n ⋙ sec5n_th_compl ⋙ liftHat, hsheaf n⟩
      map := fun u ↦ ObjectProperty.homMk
        (Functor.whiskerRight ((diagTower f).map u) (sec5n_th_compl ⋙ liftHat))
      map_id := fun n ↦ by
        apply Sheaf.hom_ext
        ext Y : 2
        show (sec5n_th_compl ⋙ liftHat).map (((diagTower f).map (𝟙 n)).app Y) = 𝟙 _
        rw [CategoryTheory.Functor.map_id]
        exact (sec5n_th_compl ⋙ liftHat).map_id _
      map_comp := fun u v ↦ by
        apply Sheaf.hom_ext
        ext Y : 2
        show (sec5n_th_compl ⋙ liftHat).map (((diagTower f).map (u ≫ v)).app Y) =
          (sec5n_th_compl ⋙ liftHat).map (((diagTower f).map u).app Y) ≫
            (sec5n_th_compl ⋙ liftHat).map (((diagTower f).map v).app Y)
        rw [CategoryTheory.Functor.map_comp]
        exact (sec5n_th_compl ⋙ liftHat).map_comp _ _ }
  let α : diagTowerSheaf f ⟶ H ⋙ sheafCompose _ (ModuleCat.restrictScalars hatIn) :=
    { app := fun n ↦ ObjectProperty.homMk
        (Functor.whiskerLeft ((diagTower f).obj n) sec5n_th_theta)
      naturality := fun n n' u ↦ by
        apply Sheaf.hom_ext
        ext Y : 2
        exact sec5n_th_theta.naturality (((diagTower f).map u).app Y) }
  have hα : ∀ n, IsIso (α.app n) := fun n ↦ by
    have := hw n
    have : IsIso ((sheafToPresheaf _ _).map (α.app n)) := hw n
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  have : IsIso α := NatIso.isIso_of_isIso_app _
  exact ⟨H, ⟨(asIso α).symm⟩⟩

/-- Paper: Complete Proposition A.5.7.10, p. 547 ("restriction to its sequences"). The functor
`𝓕_{U,I'} → 𝓕_{U,I}` relabelling sequences along `σ : I' → I`. -/
@[expose] def inclWords (R : CommAlgCat.{0} S) (σ : I' → I) :
    (fibreSpec R).AffineEtale × (Word I')ᵒᵖ ⥤ (fibreSpec R).AffineEtale × (Word I)ᵒᵖ :=
  (𝟭 (fibreSpec R).AffineEtale).prod (relabel σ).op

/-- Paper: Complete Proposition A.5.7.10, p. 547. Relabelling sequences is continuous for the flag product
topologies (coverings are étale coverings at a fixed sequence). -/
theorem inclContinuous (R : CommAlgCat.{0} S) (σ : I' → I) :
    (inclWords R σ).IsContinuous (flagProdTopology R I') (flagProdTopology R I) := by
  constructor
  intro G
  refine Presieve.isSheaf_of_le _ (?_ : flagProdTopology R I' ≤
    Sheaf.finestTopology {(inclWords R σ).op ⋙ G.obj})
    (Sheaf.sheaf_for_finestTopology _ (Set.mem_singleton _))
  refine sInf_le ?_
  intro V w Sv hSv
  refine Sheaf.mem_finestTopology_of_forall_isSheafFor ?_
  rintro P hP Y g
  obtain rfl : P = (inclWords R σ).op ⋙ G.obj := hP
  have e := sec5n_slice_pullback (op w) Sv g
  refine Eq.mpr (congrArg (fun T : Sieve Y ↦ Presieve.IsSheafFor _ T.arrows) e) ?_
  refine sec5n_slice_isSheafFor (relabel σ).op G.obj Y.2 (Sv.pullback g.1) ?_
  refine ((isSheaf_iff_isSheaf_of_type _ _).1 G.property) _ ?_
  exact (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦
    hJ Y.1 ((relabel σ).obj Y.2.unop) (Sv.pullback g.1)
      ((Scheme.AffineEtale.topology (fibreSpec R)).pullback_stable g.1 hSv)

/-- Paper: Complete Proposition A.5.7.10, p. 547. Restriction of `ShU`-module sheaves from `𝓕_{U,I}` to the
sequences of the subfamily, `𝓕_{U,I'}`. -/
@[expose] def subRes (R : CommAlgCat.{0} S) (σ : I' → I) :
    Sheaf (flagProdTopology R I) (ModuleCat.{1} ShU) ⥤
      Sheaf (flagProdTopology R I') (ModuleCat.{1} ShU) :=
  letI := inclContinuous R σ
  (inclWords R σ).sheafPushforwardContinuous (ModuleCat.{1} ShU) (flagProdTopology R I')
    (flagProdTopology R I)

/-- Paper: Complete Proposition A.5.7.10, p. 547. The right Kan extensions defining `p_{U,I,*}` on
`ShU`-module sheaves exist. -/
theorem ranHat (R : CommAlgCat.{0} S) (I : Type 1)
    (F : ((fibreSpec R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ (ModuleCat.{1} ShU)) :
    (flagProj R I).op.HasPointwiseRightKanExtension F := by
  have : HasLimitsOfSize.{0, 1} (ModuleCat.{1} ShU) := hasLimitsOfSizeShrink.{0, 1, 1, 1} _
  infer_instance

/-- Paper: Complete Proposition A.5.7.10, p. 547. The adjunction `p_{U,I}⁻¹ ⊣ p_{U,I,*}` on sheaves of
`ShU`-modules. -/
@[expose] def adjHat (R : CommAlgCat.{0} S) (I : Type 1) :=
  letI := flagProj_isContinuous R I
  letI := flagProj_isCocontinuous R I
  letI := ranHat R I
  (flagProj R I).sheafAdjunctionCocontinuous (ModuleCat.{1} ShU) (flagProdTopology R I)
    (fibreSpec R).smallEtaleTopology

/-- Paper: Complete Proposition A.5.7.10, p. 547. The direct image `p_{U,I,*}` on sheaves of `ShU`-modules. -/
@[expose] def flagPush (R : CommAlgCat.{0} S) (I : Type 1) :
    Sheaf (flagProdTopology R I) (ModuleCat.{1} ShU) ⥤
      Sheaf (fibreSpec R).smallEtaleTopology (ModuleCat.{1} ShU) :=
  letI := flagProj_isCocontinuous R I
  letI := ranHat R I
  (flagProj R I).sheafPushforwardCocontinuous (ModuleCat.{1} ShU) (flagProdTopology R I)
    (fibreSpec R).smallEtaleTopology

/-- Paper: Complete Proposition A.5.7.10, p. 547. `p_{U,I,*}` is additive (a right adjoint). -/
theorem flagPush_add (R : CommAlgCat.{0} S) (I : Type 1) : (flagPush R I).Additive := by
  have := flagProj_isContinuous R I
  have := flagProj_isCocontinuous R I
  have := ranHat R I
  have hL : ((flagProj R I).sheafPushforwardContinuous (ModuleCat.{1} ShU) (flagProdTopology R I)
    (fibreSpec R).smallEtaleTopology).Additive := { map_add := by intros; rfl }
  exact (adjHat R I).right_adjoint_additive

/-- Paper: Complete Proposition A.5.7.10, p. 547. Restriction to a subfamily is additive. -/
theorem subRes_add (R : CommAlgCat.{0} S) (σ : I' → I) : (subRes R σ).Additive :=
  { map_add := by intros; rfl }

/-- Paper: Complete Proposition A.5.7.10, p. 547, ADI TeX lines 4681 ("restriction to its sequences induces a
quasi-isomorphism on the displayed derived limits"). The map
`p_{U,I,*} G → p_{U,I',*}(G|_{𝓕_{U,I'}})`
induced by restriction: the unit of `p_{U,I'}⁻¹ ⊣ p_{U,I',*}` followed by the restriction of the
counit of `p_{U,I}⁻¹ ⊣ p_{U,I,*}` (the projections commute with the relabelling). -/
@[expose] def subMap (R : CommAlgCat.{0} S) (σ : I' → I) :
    flagPush R I ⟶ subRes R σ ⋙ flagPush R I' :=
  Functor.whiskerLeft (flagPush R I) (adjHat R I').unit ≫
    Functor.whiskerRight (Functor.whiskerRight (adjHat R I).counit (subRes R σ)) (flagPush R I')

/-- Paper: Complete Proposition A.5.7.10, p. 547, `prop:markedflagdirectimage`, ADI TeX lines 4669–4682. Let `X` be
smooth over `S`, `c` a flag chart with labels `I`, and `σ : I' → I` a subfamily containing `∗`
(injective, with `∗` in its image). For every `Ŝ`-linear structure `H` on the diagonal tower
(`towerHat`) there are a representative `Ig` of `ℒ_g` (`jacksonSheaf`), K-injective resolutions
`B` of `H|_{𝓕_{U,I}}` and `B'` of `H|_{𝓕_{U,I'}}` (a map `ρ : B|_{𝓕_{U,I'}} → B'` under the
restricted resolution), and homotopy limit cones in complexes of `ShU`-module sheaves on `(U₀)_ét`
* `cn : ℒ_g → p_{U,I,*} B_n` (the quasi-isomorphism `R lim Rp_{U,I,*}(𝒪_{q;m,N}|) ≃ ℒ_g`, along the
  cofinal diagonal of precisions), and
* `cn' : ℒ_g → p_{U,I',*} B'_n`,
with `cn'` equal to `cn` followed by the restriction map `subMap` and `ρ` (so that restriction to
the
subfamily induces a quasi-isomorphism of derived limits). For `σ = id` this is the first assertion.
Being an identification of complexes of sheaves on `(U₀)_ét`, it commutes with étale restriction on
`U₀`. -/
theorem flagComparison (_hf : Smooth f) (c : FlagChart f I) (σ : I' → I)
    (_hσ : Function.Injective σ) (_hstar : c.D.star ∈ Set.range σ) :
    letI := hatForget (siteTopology f)
    letI := c.toSite_isContinuous
    letI := flagPush_add c.R I
    letI := flagPush_add c.R I'
    letI := subRes_add c.R σ
    let res := c.toSite.sheafPushforwardContinuous (ModuleCat.{1} ShU) (flagProdTopology c.R I)
      (siteTopology f)
    let Z := HomologicalComplex.single (Sheaf (flagProdTopology c.R I) (ModuleCat.{1} ShU)) (.up ℤ) 0
    let R := (subRes c.R σ).mapHomologicalComplex (.up ℤ)
    let P := (flagPush c.R I).mapHomologicalComplex (.up ℤ)
    let P' := (flagPush c.R I').mapHomologicalComplex (.up ℤ)
    ∀ H : ℕᵒᵖ ⥤ Sheaf (siteTopology f) (ModuleCat.{1} ShU),
      Nonempty (H ⋙ sheafCompose _ (ModuleCat.restrictScalars hatIn) ≅ diagTowerSheaf f) →
      ∃ Ig, jacksonSheaf c Ig ∧
        ∃ (B : ℕᵒᵖ ⥤ CochainComplex (Sheaf (flagProdTopology c.R I) (ModuleCat.{1} ShU)) ℤ)
          (r : H ⋙ res ⋙ Z ⟶ B)
          (B' : ℕᵒᵖ ⥤ CochainComplex (Sheaf (flagProdTopology c.R I') (ModuleCat.{1} ShU)) ℤ)
          (ρ : B ⋙ R ⟶ B')
          (cn : (Functor.const ℕᵒᵖ).obj ((hatCx _).obj Ig) ⟶ B ⋙ P)
          (cn' : (Functor.const ℕᵒᵖ).obj ((hatCx _).obj Ig) ⟶ B' ⋙ P'),
          (∀ n, QuasiIso (r.app n) ∧ (B.obj n).IsKInjective ∧
            QuasiIso (R.map (r.app n) ≫ ρ.app n) ∧ (B'.obj n).IsKInjective) ∧
          IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (.up ℤ)) cn ∧
          IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (.up ℤ)) cn' ∧
          ∀ n, cn'.app n = cn.app n ≫
            (NatTrans.mapHomologicalComplex (subMap c.R σ) (.up ℤ)).app (B.obj n) ≫
              P'.map (ρ.app n) := by
  sorry

/-- Paper: Complete Proposition A.5.7.10, p. 547 (joint non-vacuity for `flagComparison`). Over the affine line
`X = Spec S[x]` (smooth over `S`) there are a two-label flag chart, the subfamily `{∗}` (injective,
containing `∗`), and an `Ŝ`-linear structure `H` on the diagonal tower whose first term is
nonzero. -/
theorem hat_joint :
    let f := Spec.map (CommRingCat.ofHom (algebraMap S P[1]))
    letI := hatForget (siteTopology f)
    ∃ (c : FlagChart f (ULift.{1} Bool)) (σ : PUnit.{2} → ULift.{1} Bool)
      (H : ℕᵒᵖ ⥤ Sheaf (siteTopology f) (ModuleCat.{1} ShU)),
      Smooth f ∧ Function.Injective σ ∧ c.D.star ∈ Set.range σ ∧
      Nonempty (H ⋙ sheafCompose _ (ModuleCat.restrictScalars hatIn) ≅ diagTowerSheaf f) ∧
      ¬ IsZero (H.obj (op 0)) := by
  intro f
  obtain ⟨c, σ, V, Ig, J, r, hsm, hinj, hstar, -⟩ := flag_joint
  obtain ⟨H, ⟨e⟩⟩ := towerHat hsm
  obtain ⟨T, M, -, -, -, -, -, h₁, π, -, -, -, -, hnt, -⟩ := line_joint
  exact ⟨c, σ, H, hsm, hinj, hstar, ⟨e⟩, sec5n_tower_ne H e _ hnt⟩

end Subfamily

end Masullo.ADI.Globalization
