module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Sections
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! GB 5.2.1, p. 28, with the same resolution on both sides.
A change of presentation over the identity acts by a quasi-isomorphism.
In particular this applies to evaluation at the identity presentation. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Presentation
open CategoryTheory Limits Crystalline Opposite RelativeTotal AffineCris
open AlgebraicTopology HomologicalComplex AlgebraicGeometry
open scoped Simplicial
attribute [local instance] ModuleCat.hasLimitsOfShape cochainSigns
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ

section
variable {A : DividedPowerRing.{0}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {P Q : Type} [CommRing P] [CommRing Q] [Algebra A P] [Algebra A Q]
  [Algebra.Smooth A P] [Algebra.Smooth A Q]
  (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
  (ρ : Q →ₐ[A] S.R) (hρ : Function.Surjective ρ)

private theorem same_resolution (t : AffineCris.nerve S π hπ ⟶ AffineCris.nerve S ρ hρ)
    (I : InjectiveResolution (structureModule S).sheaf) :
    QuasiIso ((cechAlexander _).map (Functor.whiskerRight t (structureModule S).sheaf.obj)) := by
  let F := structureModule S
  let N := AffineCris.nerve S π hπ
  let M := AffineCris.nerve S ρ hρ
  let H := (sheafToPresheaf (zariski S) (ModuleCat.{1} A)).mapHomologicalComplex upN
  let i := 𝟙 (H.obj I.cocomplex)
  have hc : (evaluate (𝟭 (AffineCris S)).op).map (I.ι.f 0) ≫ i.f 0 =
      𝟙 F.sheaf.obj ≫ (I.ι.f 0).hom := by
    ext j : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨a, b, ha, -, hr, ho⟩ :=
    comparison_naturality (𝟭 (AffineCris S)) N M t F F I I (𝟙 _) i hc
  have hId : a = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro p
    rw [ha]
    apply limit.hom_ext
    intro j
    erw [Category.assoc, limit.map_π, limit.pre_π_assoc]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  rw [hId, Category.id_comp] at hr
  have hf := structure_isCrystal S
  have hq : qcohaffine F := fun {_ _} f _ => hf f
  have h₁ := restriction_quasiIso π hπ F hq I
  have h₂ := restriction_quasiIso ρ hρ F hq I
  have hb := (quasiIso_iff_comp_left _ ((totalAlexander _).map b) (hφ := h₁)).mp
    (hr.symm ▸ h₂)
  have hp := ordinary_quasiIso π hπ F hq (crystal_vanishingLimOne π hπ F hf) I
  have hq' := ordinary_quasiIso ρ hρ F hq (crystal_vanishingLimOne ρ hρ F hf) I
  have hv := (quasiIso_iff_comp_right _ (ordinaryEdge M I) (hφ' := hq')).mp
    (ho ▸ quasiIso_comp (ordinaryEdge N I) ((totalAlexander _).map b) (hφ := hp) (hφ' := hb))
  have he : Functor.whiskerRight t F.sheaf.obj ≫ Functor.whiskerLeft M (𝟙 F.sheaf.obj) =
      Functor.whiskerRight t F.sheaf.obj :=
    NatTrans.ext (funext fun j => Category.comp_id _)
  erw [he] at hv
  exact hv

end

section

variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C]
  (G : B ⥤ C) [G.Additive]
local notation "Alt" => alternatingCofaceMapComplex

private def altIso (X : CosimplicialObject B) :
    (G.mapHomologicalComplex upN).obj ((Alt B).obj X) ≅ (Alt C).obj (X ⋙ G) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change ((Alt C).obj (X ⋙ G)).d i (i+1) = G.map (((Alt B).obj X).d i (i+1))
    simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
      CochainComplex.of_d, AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl)

/-- Test alternating cochain quasi-isomorphisms after an exact, conservative
additive functor. The alternating signs are preserved term by term. -/
theorem reflect_alt [G.PreservesHomology] [G.ReflectsIsomorphisms]
    {X Y : CosimplicialObject B} (f : X ⟶ Y)
    (h : QuasiIso ((Alt C).map (Functor.whiskerRight f G))) : QuasiIso ((Alt B).map f) := by
  apply (quasiIso_map_iff_of_preservesHomology _ G).mp
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (altIso G X) (altIso G Y) ?_)).mpr h
  apply HomologicalComplex.hom_ext
  intro n
  exact (Category.id_comp (G.map (f.app ⦋n⦌))).trans (Category.comp_id _).symm

end

variable {K : Type} [CommRing K] (U : Presentation K)
local notation "Z₀" => botDPRing K
local notation "Mod" => (ModuleCat K : Type 2)
local notation "upF" => (ModuleCat.uliftFunctor K : ModuleCat K ⥤ Mod)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat K)

/-- The smooth identity presentation used in ADII 7.2.2. -/
@[expose] def diagonal (S : CrisBase Z₀) [Algebra.FiniteType Z₀ S.R]
    [Algebra.Smooth Z₀ S.R] : Presentation K where
  base := S
  P := S.R
  π := AlgHom.id _ _
  onto := Function.surjective_id

variable [Algebra.Smooth (botDPRing K) U.base.R]

/-- Evaluation in each factor fixes the base and induces the identity on E. -/
@[expose] def eval : U.Change (diagonal U.base) :=
  ⟨U.π, AlgHom.id _ _, rfl⟩

private theorem exists_siteMap :
    ∃ t : U.site ⟶ (diagonal U.base).site,
      ∀ i j x, (t.app i).unop.ring (nerveFactor U.base U.π U.onto i j x) =
        nerveFactor U.base (AlgHom.id _ _) Function.surjective_id i j (U.π x) := by
  have ho : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (AlgHom.id Z₀ U.base.R).toRingHom)) := by
    change IsOpenImmersion (Spec.map (𝟙 _))
    infer_instance
  obtain ⟨t,ht,-⟩ := nerve_change U.base U.π U.onto (T := U.base)
    (AlgHom.id _ _) ho (AlgHom.id _ _) Function.surjective_id U.π rfl
  exact ⟨t, fun i j x => RingHom.congr_fun (ht i j) x⟩

/-- Paper: ADII Proposition 7.2.2, p. 15, and Complete Proposition I.3.5.4.1,
p. 106. Evaluation is a quasi-isomorphism on alternating cochains of
the completed tensor nerve over an arbitrary zero PD base. -/
theorem eval_quasiIso :
    QuasiIso ((Alt).map (Functor.whiskerRight (map U.eval) (algebraModules K))) := by
  obtain ⟨t, ht⟩ := U.exists_siteMap
  let V := diagonal U.base
  let w : U.sections ⟶ V.sections := Functor.whiskerRight t (structureModule U.base).sheaf.obj
  obtain ⟨I⟩ := (resolutions_exist (structureModule U.base) U.site).1
  have hq : QuasiIso ((cechAlexander Mod).map w) :=
    same_resolution U.π U.onto (AlgHom.id _ _) Function.surjective_id t I
  let φ : U.modules ⟶ V.modules := Functor.whiskerRight (map U.eval) (algebraModules K)
  have he : Functor.whiskerRight φ (upF) ≫ V.sectionsIso.hom =
      U.sectionsIso.hom ≫ Functor.whiskerRight (Functor.curry.map w) lim := by
    refine NatTrans.ext (funext fun a => ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, sectionsIso_app, sectionsIso_app]
    exact limitIso_naturality (a := a) (b := a) U.eval id ((Functor.curry.map w).app a)
      (fun n => DividedPowers.DPMorphism.mk' (t.app (a, op n)).unop.pd)
      (fun _ _ => rfl) (fun n j x => ht (a, op n) j x)
  apply reflect_alt (upF)
  let H := alternatingCofaceMapComplex Mod
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (H.mapIso U.sectionsIso)
    (H.mapIso V.sectionsIso) ((H.map_comp _ _).symm.trans
      ((congrArg H.map he.symm).trans (H.map_comp _ _))))).mpr hq

end Masullo.ADII.Scholze.SpecialComparison.Presentation
