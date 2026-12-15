module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineFibres
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.OpenRestriction
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.UnderlyingLimit.Bar
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.UnderlyingLimit.Roos
import Masullo.PartI.Chapter3.EtaleDescent.Global.Fubini
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Completeness
import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Compare
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Underlying complexes of the labelled-site algebra limits

ADII v1, Theorem 8.2.1, p. 18, equations (8.2.1)–(8.2.2).
Present both limits by a single cosimplicial replacement. The algebra
calculation uses the representing property for coherent cones. After
reversing the simplex category its underlying alternating cochains are
the Roos complex of the module diagram. This computes the limit of any
injective resolution and hence the derived sections of the labelled site.
-/

noncomputable section
namespace Masullo.ADII.Site

open CategoryTheory Limits Opposite AlgebraicTopology Descent Masullo.ADII.Affine
open Higher Higher.IAlgebra Higher.IAlgebra.ChainLimit
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Alg" => (CommAlgCat Sh : Type 1)
local notation "Mod" => (ModuleCat Sh : Type 1)
local notation "Δ" => SimplexCategory
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor Mod ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard

section Localization

private theorem unique_limit {C J : Type*} [Category* C] [Category* J]
    {W : MorphismProperty C} {F : J ⥤ C} {A B : C}
    (hA : IsHomotopyLimit W F A) (hB : IsHomotopyLimit W F B) :
    Nonempty (W.Q.obj A ≅ W.Q.obj B) := by
  obtain ⟨c, hc⟩ := hA
  obtain ⟨d, hd⟩ := hB
  obtain ⟨f, hf⟩ := (hd A).surjective c
  obtain ⟨g, hg⟩ := (hc B).surjective d
  dsimp only at hf hg
  refine ⟨⟨f, g, (hc A).injective ?_, (hd B).injective ?_⟩⟩
  · rw [Functor.map_comp, Category.assoc, hg, hf, CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [Functor.map_comp, Category.assoc, hf, hg, CategoryTheory.Functor.map_id, Category.id_comp]

private def forgetIso {A B : IAlgebra} (e : weakEquivalences.Q.obj A ≅ weakEquivalences.Q.obj B) :
    DerivedCategory.Q.obj (underlying.obj A) ≅ DerivedCategory.Q.obj (underlying.obj B) :=
  let h : weakEquivalences.IsInvertedBy (underlying ⋙ DerivedCategory.Q) := fun _ _ f hf =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso Mod (underlying.map f)).mpr hf
  let L := Localization.Construction.lift _ h
  let i : weakEquivalences.Q ⋙ L ≅ underlying ⋙ DerivedCategory.Q :=
    eqToIso (Localization.Construction.fac _ h)
  (i.app A).symm ≪≫ L.mapIso e ≪≫ i.app B

end Localization

section Replacement

local notation "L" => forget₂ Alg (AlgCat Sh : Type 1) ⋙ forget₂ (AlgCat Sh : Type 1) Mod

private lemma preserves (I : Type) : PreservesLimitsOfShape (Discrete I) L := by
  let : PreservesLimits (forget Alg) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Sh)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  let : PreservesLimitsOfShape (Discrete I) (L ⋙ forget Mod) :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete I) (forget Alg))
  exact preservesLimitsOfShape_of_reflects_of_preserves L (forget Mod)

section Products

open Precision.Bar
local notation "Single" => HomologicalComplex.single Mod (ComplexShape.up ℤ) 0

-- The projections on the discrete algebra products remain limiting
-- after taking singleton complexes, by the degree-zero description.
private lemma preservesDiscrete (I : Type) (M : DiscreteModel) :
    PreservesLimitsOfShape (Discrete I) (M.embed ⋙ underlying) := by
  have := preserves I
  let : PreservesLimitsOfShape (Discrete I) discreteModules :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete I) (L ⋙ Single))
  exact preservesLimitsOfShape_of_natIso M.underlyingIso.symm

variable {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D]
  (U : J ⥤ D) (Y : D) (F : Jᵒᵖ ⥤ Alg)

private def productMap (M : DiscreteModel) :
    (AffineBar.bar U F).obj (op Y) ⋙ M.embed ⟶ (bar U (F ⋙ M.embed)).obj (op Y) where
  app a := piComparison M.embed (AffineBar.coeff F : AffineBar.Index U Y a → Alg)
  naturality a b θ := by
    apply hom_ext
    intro s
    erw [Category.assoc, piComparison_comp_π, ← M.embed.map_comp, AffineBar.map_π,
      M.embed.map_comp, Category.assoc, map_π, ← Category.assoc, piComparison_comp_π]
    rfl

private lemma products_weak (M : DiscreteModel) :
    diagramEquivalences weakEquivalences Δ (productMap U Y F M) := by
  intro a
  have := preservesDiscrete (AffineBar.Index U Y a) M
  let P := (AffineBar.coeff F : AffineBar.Index U Y a → Alg)
  apply (weakEquivalences_piLift_iff (fun i => M.embed.map (Pi.π P i))).mpr
  exact inferInstanceAs (QuasiIso (piComparison (M.embed ⋙ underlying) P))

private theorem discrete_limit [U.Full] [U.Faithful] (t : IsTerminal Y)
    (M : DiscreteModel) (Z : IAlgebra) (hZ : IsHomotopyLimit weakEquivalences (F ⋙ M.embed) Z) :
    IsHomotopyLimit weakEquivalences ((AffineBar.bar U F).obj (op Y) ⋙ M.embed) Z := by
  obtain ⟨c, hc⟩ := (limit_iff_replacement U Y t (F ⋙ M.embed) Z).mp hZ
  let V := diagramEquivalences weakEquivalences Δ
  let e := V.Q.map (productMap U Y F M)
  have : IsIso e := V.Q_inverts _ (products_weak U Y F M)
  refine ⟨c ≫ inv e, fun X => ?_⟩
  simpa only [Function.comp_def, Iso.homToEquiv_apply, Iso.symm_hom, asIso_inv, Category.assoc]
    using! (asIso e).symm.homToEquiv.bijective.comp (hc X)

end Products

private def of_quasiIso {K K' : CochainComplex Mod ℕ} (f : K ⟶ K') (hf : QuasiIso f) :
    (Qh).obj K ≅ (Qh).obj K' :=
  have : IsIso ((Qh).map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff f _).mpr hf)
  asIso ((Qh).map f)

private theorem total_alternating {M : DiscreteModel} (T : Totalization M) (X : Δ ⥤ Alg) :
    Nonempty (DerivedCategory.Q.obj (underlying.obj (T.total.obj X)) ≅
      (Qh).obj ((alternatingCofaceMapComplex Mod).obj (X ⋙ L))) := by
  obtain ⟨W, l, r, hl, hr⟩ := T.comparison
  have : QuasiIso (l.app X) := hl X
  have : QuasiIso (r.app X) := hr X
  exact ⟨asIso (DerivedCategory.Q.map (l.app X)) ≪≫
    (asIso (DerivedCategory.Q.map (r.app X))).symm ≪≫
    of_quasiIso (normalizationInclusion.app X) (quasiIso_normalizationInclusion X)⟩

variable {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D]
  (U : J ⥤ D) [U.Full] [U.Faithful] {Y : D} (t : IsTerminal Y)
  (F : Jᵒᵖ ⥤ Alg)

include U t in
private theorem replacement {M : DiscreteModel} (T : Totalization M) (Z : IAlgebra)
    (hZ : IsHomotopyLimit weakEquivalences (F ⋙ M.embed) Z) :
    Nonempty (DerivedCategory.Q.obj (underlying.obj Z) ≅
      (Qh).obj (Roos.complexFunctor.obj (F ⋙ modules))) := by
  let X := (AffineBar.bar U F).obj (op Y)
  -- Reindex before totalizing so the cofaces use the last-vertex
  -- convention in the Roos differential, including its signs.
  let X' := SimplexCategory.rev ⋙ X
  have hX := discrete_limit U Y F t M Z hZ
  have hX' : IsHomotopyLimit weakEquivalences (X' ⋙ M.embed) Z :=
    (OpenRestriction.homotopyLimit_iff weakEquivalences SimplexCategory.revEquivalence
      (X ⋙ M.embed) (X' ⋙ M.embed) (Iso.refl _) Z).mp hX
  obtain ⟨e⟩ := unique_limit hX' (totalization_limit_single T X')
  obtain ⟨i⟩ := total_alternating T X'
  obtain ⟨j⟩ := reversed_bar_iso_roos U t F L preserves
  exact ⟨forgetIso e ≪≫ i ≪≫ (Qh).mapIso ((alternatingCofaceMapComplex Mod).mapIso j)⟩

end Replacement

section Resolution

variable {J : Type} [SmallCategory J]

-- The Roos comparison first takes the limit of the extended resolution.
-- Commute extension with the limit and then change the chosen resolution.
private theorem roos_resolution (V : J ⥤ Mod) (I : InjectiveResolution V) :
    Nonempty ((Qh).obj (Roos.complexFunctor.obj V) ≅
      (Qh).obj ((lim.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)) := by
  obtain ⟨K, ⟨e⟩⟩ := Roos.exists_injectiveResolution_roos_iso V
  let k := (lim : (J ⥤ Mod) ⥤ Mod).mapHomotopyEquiv (K.homotopyEquiv I)
  exact ⟨e ≪≫ DerivedCategory.Q.mapIso
    (HomologicalComplex.mapExtendIso lim K.cocomplex ComplexShape.embeddingUpNat) ≪≫
    of_quasiIso k.hom k.quasiIso_hom⟩

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. For a small diagram of discrete algebras
over the completed base, the underlying complex of its algebra homotopy
limit computes the derived limit of the module diagram, using any injective
resolution. The Yoneda embedding supplies a fully faithful chart functor
with a terminal presheaf as the base for strings. -/
public theorem underlying_limit_of_discrete {M : DiscreteModel} (F : Jᵒᵖ ⥤ Alg)
    (Z : IAlgebra) (hZ : IsHomotopyLimit weakEquivalences (F ⋙ M.embed) Z)
    (I : InjectiveResolution (F ⋙ modules)) :
    Nonempty (DerivedCategory.Q.obj (underlying.obj Z) ≅
      DerivedCategory.Q.obj (((lim.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat)) := by
  obtain ⟨T⟩ := exists_totalization M
  obtain ⟨e⟩ := replacement (yoneda : J ⥤ Jᵒᵖ ⥤ Type) terminalIsTerminal F T Z hZ
  obtain ⟨i⟩ := roos_resolution (F ⋙ modules) I
  exact ⟨e ≪≫ i⟩

end Resolution

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The underlying global algebra is the
derived limit of the finite chart modules, with all simplex, precision and
restriction maps in the same diagram. -/
public theorem underlying_finiteDiagram {M : DiscreteModel} {T : Totalization M}
    (G : GlobalModel T) (Y : SmSch) (I : InjectiveResolution (finiteDiagram Y ⋙ modules)) :
    Nonempty (DerivedCategory.Q.obj (underlying.obj (G.value.obj (op Y))) ≅
      DerivedCategory.Q.obj (((lim.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat)) :=
  underlying_limit_of_discrete (finiteDiagram Y) _ (algebra_sections G Y) I

/-- Paper: Complete Equation (I.3.2.1.5), p. 85. The underlying additive comparison of
derived sections on the labelled site and on the small étale site. -/
public theorem site_etale_underlying (Y : SmSch) :
    Nonempty (derivedSections Y ≅ etaleSections Y cochains) := by
  obtain ⟨I⟩ := finiteDiagram_hasResolution Y
  obtain ⟨s⟩ := derivedSections_finiteDiagram Y I
  obtain ⟨M⟩ := exists_discreteModel
  obtain ⟨T⟩ := exists_totalization M
  obtain ⟨G⟩ := globalization T
  obtain ⟨a⟩ := underlying_finiteDiagram G Y I
  obtain ⟨e⟩ := G.sections_iso Y
  exact ⟨s ≪≫ a.symm ≪≫ e⟩

end Masullo.ADII.Site
