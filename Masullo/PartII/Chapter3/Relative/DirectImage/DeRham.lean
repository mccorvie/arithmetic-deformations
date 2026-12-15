module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorStalkUngraded
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.AcyclicQuasiIso
import StacksFrontier.AlgebraicGeometry.DeRham.ProperSmoothFormsPerfectBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FiniteType
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatGlobalSections
import StacksFrontier.AlgebraicGeometry.RestrictScalarsColimits.Basic
import StacksFrontier.Homology.Perfect.StupidFiltration
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.RestrictScalarsCohomology
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.4. Adapt the filtration argument of §3.2.5 to
an affine base Spec R. Here R is the ring of an arbitrary affine open of
the target and the injective model is the one chosen by affineDeRham. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.Fibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry Classical
attribute [local instance] HasDerivedCategory.standard
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

section

open StacksDraft.StupidFiltration

/-- A bounded-below termwise injective resolution computes the derived image
used by the filtration by form degree. -/
private theorem derivedObjNat_resolution {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {R : Type*} [CommRing R] (F : C ⥤ ModuleCat R) [F.Additive]
    {K L : CochainComplex C ℕ} (t : K ⟶ L) (_ : QuasiIso t) (hL : ∀ n, Injective (L.X n)) :
    Nonempty (derivedObjNat F K ≅ DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (.up ℤ)).obj (L.extend ComplexShape.embeddingUpNat))) := by
  let e := ComplexShape.embeddingUpNat
  let Y := L.extend e
  have inj (i : ℤ) : Injective (Y.X i) := by
    by_cases h : 0 ≤ i
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact Injective.of_iso (L.extendXIso e (i := j) rfl).symm (hL j)
    · exact (CochainComplex.isZero_of_isStrictlyGE Y 0 i (lt_of_not_ge h)).injective
  let Z : CochainComplex (InjectiveObject C) ℤ := HomologicalComplex.liftObjectProperty _ Y inj
  have hZ : Z.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact inferInstanceAs (CochainComplex.IsStrictlyGE (L.extend ComplexShape.embeddingUpNat) 0)
  let J : CochainComplex.Plus (InjectiveObject C) := ⟨Z, 0, hZ⟩
  let J' := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  let K' : CochainComplex.Plus C := ⟨K.extend e, 0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend e) 0)⟩
  let k : DerivedCategory.Plus.Q.obj K' ≅ DerivedCategory.Plus.Q.obj J' :=
    DerivedCategory.Plus.ι.preimageIso (asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap t e)))
  exact ⟨DerivedCategory.Plus.ι.mapIso
    (F.rightDerivedFunctorPlus.mapIso ((DerivedCategory.Plus.quotientCompQhIso C).app K' ≪≫ k) ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app J')).symm) ≪≫
    (DerivedCategory.Plus.QCompιIso _).app (F.mapCochainComplexPlus.obj J')⟩

private def baseRing : TopCat.Sheaf RingCat.{u} X.carrier :=
  AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
    ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj (Spec R).sheaf)

private def formSections : _root_.SheafOfModules.{u} (baseRing f) ⥤ ModuleCat.{u} R :=
  affineBaseSections f

private instance formSectionsAdditive : (formSections f).Additive where
  map_add := by intros; rfl

private instance formSheafEnoughInjectives : EnoughInjectives (_root_.SheafOfModules.{u} (baseRing f)) :=
  IsGrothendieckAbelian.enoughInjectives

/-- A family of local generators bounds the nonzero exterior powers on every stalk in its open. -/
private theorem local_exterior_bound (F : X.Modules) [F.IsFiniteType]
    (B : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology ↥X) F) (x : X) :
    ∃ (V : X.Opens) (_ : x ∈ V) (r : ℕ), ∀ (y : X) (_ : y ∈ V) (p : ℕ), r < p →
      Subsingleton ↑(TopCat.Presheaf.stalk (B.exteriorPower p).val.presheaf y) := by
  obtain ⟨V, hx, J, hJ, t, ht⟩ :=
    Stacks.SheafOfModules.LocallySurjective.exists_local_generators (X := X.toRingedSpace) (F := F)
      (inferInstanceAs (_root_.SheafOfModules.IsFiniteType.{u, u, u} F)) x
  let := hJ
  refine ⟨V, hx, Nat.card J, fun y hy p hp => ?_⟩
  let : Module (X.presheaf.stalk y) (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val y
  let g (j : J) := TopCat.Presheaf.germ (C := Ab.{u}) F.val.presheaf V y hy (t j)
  have hs : Submodule.span (X.presheaf.stalk y) (Set.range g) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨U, hUV, hyU, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq F.val.presheaf z hy
    obtain ⟨W, hWU, hyW, a, ha⟩ := ht U hUV s y hyU
    rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hWU) y hyW, ha, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    erw [PresheafOfModules.germ_smul (R := X.presheaf) F.val y W hyW (a j)
      (F.val.presheaf.map (homOfLE (hWU.trans hUV)).op (t j)), TopCat.Presheaf.germ_res_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hs p hp
  exact (B.exteriorPowerStalkEquiv (Osharp := X.sheaf) p y).toEquiv.subsingleton

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. In the Hodge filtration proof of Tag 0FM0
the sheaves of relative forms vanish in sufficiently high degree. -/
private theorem forms_bounded [Smooth f] [IsProper f] :
    ∃ n : ℕ, ∀ p : ℕ, n ≤ p → IsZero ((relativeDeRhamComplex f).X p) := by
  classical
  let F := Scheme.Hom.relativeDifferentials f
  let B := deRhamAlgebras f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  choose V hV r hr using local_exterior_bound F B
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hV x⟩)
  refine ⟨s.sup r + 1, fun p hp => ?_⟩
  have hsub (x : X) : Subsingleton ↑(TopCat.Presheaf.stalk (B.exteriorPower p).val.presheaf x) := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact hr y x hxy p (lt_of_le_of_lt (Finset.le_sup (f := r) hy) hp)
  have hzero : IsZero (B.exteriorPower p) := by
    rw [IsZero.iff_id_eq_zero]
    apply (SheafOfModules.forget _).map_injective
    ext U z
    apply TopCat.Presheaf.section_ext ⟨(B.exteriorPower p).val.presheaf, (B.exteriorPower p).isSheaf⟩
    intro x hx
    exact (hsub x).elim _ _
  exact (_root_.SheafOfModules.restrictScalars
    (AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap f))).map_isZero hzero

section
open Stacks.Cohomology.ModuleComparison Stacks.AlgebraicGeometry.ProperFlatGlobalSections
attribute [local instance] Functor.commShiftRightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Placing the input in degree k shifts the finite projective representative by −k. -/
private theorem perfectSingleShift {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {R : Type u} [CommRing R] (T : C ⥤ ModuleCat.{u} R) [T.Additive] (M : C) (k : ℤ)
    (h : StacksDraft.Perfect.IsPerfect (derivedSingle T 0 M)) :
    StacksDraft.Perfect.IsPerfect (derivedSingle T k M) := by
  let e : derivedSingle T k M ≅ (derivedSingle T 0 M)⟦-k⟧ :=
    (derivedUnbounded T).mapIso
      (((HomotopyCategory.Plus.singleFunctors C).shiftIso (-k) k 0 (by omega)).symm.app M) ≪≫
    ((derivedUnbounded T).commShiftIso (-k)).app _
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨i⟩⟩ := h
  refine ⟨P⟦-k⟧, a + k, b + k, P.isStrictlyGE_shift a (-k) _ (by omega),
    P.isStrictlyLE_shift b (-k) _ (by omega), fun n => hf (n + -k), fun n => hp (n + -k),
    ⟨e ≪≫ (shiftFunctor _ (-k)).mapIso i ≪≫ (DerivedCategory.Q.commShiftIso (-k)).symm.app P⟩⟩

/-- An exact functor taking injectives to acyclic objects lets us compute the
derived image of a single object using the resolution before applying that functor. -/
private theorem restrictedResolution {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives D] {R : Type u} [CommRing R]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (T : D ⥤ ModuleCat.{u} R) [T.Additive]
    (hac : ∀ I : C, Injective I → T.rightAcyclic (U.obj I)) {M : C} (J : InjectiveResolution M) :
    Nonempty (derivedSingle T 0 (U.obj M) ≅
      DerivedCategory.Q.obj (((U ⋙ T).mapHomologicalComplex _).obj J.cochainComplex)) := by
  let K := (U.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex
  have hb : CochainComplex.plus D K := ⟨0, by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => U.map_isZero (J.cochainComplex.isZero_of_isStrictlyGE 0 i hi)⟩
  let Kp := (HomotopyCategory.Plus.quotient D).obj ⟨K, hb⟩
  have := T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic Kp
    (fun n => hac (J.cochainComplex.X n) inferInstance)
  let e : DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor D 0).obj (U.obj M)) ≅
      DerivedCategory.Plus.Qh.obj Kp :=
    DerivedCategory.Plus.ι.preimageIso ((DerivedCategory.quotientCompQhIso D).app _ ≪≫
      DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app M).symm ≪≫
      asIso (DerivedCategory.Q.map ((U.mapHomologicalComplex _).map J.ι')) ≪≫
      (DerivedCategory.quotientCompQhIso D).symm.app K)
  exact ⟨DerivedCategory.Plus.ι.mapIso
    (T.rightDerivedFunctorPlus.mapIso e ≪≫ (asIso (T.rightDerivedFunctorPlusUnith.app Kp)).symm) ≪≫
    T.mapHomologicalComplexQhIso hb⟩

/-- The two restrictions at the top open in affineBaseSections come from the
inverse-image unit and the presheaf of modules over an initial object. -/
private def formScalars : R →+* (baseRing f).obj.obj (op ⊤) :=
  let S := Spec R
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).unit.app S.sheaf
  let t := (⊤ : X.Opens)
  let v := B.presheaf.map (𝟙 (op t))
  v.hom.comp ((v.hom.comp (η.hom.app (op ⊤)).hom).comp (Scheme.ΓSpecIso R).inv.hom)

/-- Composing with the structural map recovers the scalar action used for Γ(X, M). -/
private theorem formScalars_eq :
    ((inverseImageStructureMap f).hom.app (op ⊤)).hom.comp (formScalars f) =
      (Stacks.Cech.globalRingHom f).hom := by
  let S := Spec R
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  have h : (adj.unit.app S.sheaf).hom.app (op ⊤) ≫ (inverseImageStructureMap f).hom.app (op ⊤) = f.appTop :=
    congrArg (fun g => g.hom.app (op ⊤))
      ((adj.homEquiv_unit S.sheaf X.sheaf (inverseImageStructureMap f)).symm.trans
        ((adj.homEquiv S.sheaf X.sheaf).apply_symm_apply ⟨f.c⟩))
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf
  dsimp only [formScalars]
  erw [B.presheaf.map_id]
  exact congrArg (fun g => g.hom.comp (Scheme.ΓSpecIso R).inv.hom) h

/-- A restricted injective still has zero higher cohomology, since restriction
of the sheaf of rings leaves the underlying abelian sheaf unchanged. -/
private theorem form_acyclic (I : _root_.SheafOfModules.{u} X.ringCatSheaf) (hi : Injective I) :
    (formSections f).rightAcyclic ((_root_.SheafOfModules.restrictScalars
      (AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap f))).obj I) := by
  let O := baseRing f
  let T := _root_.SheafOfModules.evaluation.{u} O (op ⊤)
  let V := ModuleCat.restrictScalars.{u} (formScalars f)
  let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap f)
  let L := (_root_.SheafOfModules.restrictScalars ψ).obj I
  have : EnoughInjectives (_root_.SheafOfModules.{u} X.ringCatSheaf) := IsGrothendieckAbelian.enoughInjectives
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived (T ⋙ V) L).mpr
  rintro (_ | n) hn
  · exact False.elim (lt_irrefl _ hn)
  obtain ⟨e⟩ := Stacks.Cohomology.rightDerived_comp_iso_of_preservesHomology T V (n + 1) L
  apply IsZero.of_iso _ e.symm
  apply V.map_isZero
  apply (isZero_rightDerived_evaluation_iff_isZero_hgroup O ⊤ (n + 1) L).mpr
  apply (isZero_hgroup_restrictScalars_iff ψ ⊤ (n + 1) I).mpr
  let : (_root_.SheafOfModules.evaluation.{u} X.ringCatSheaf (op ⊤)).Additive := ⟨by intros; rfl⟩
  exact (isZero_rightDerived_evaluation_iff_isZero_hgroup X.ringCatSheaf ⊤ (n + 1) I).mp
    (Functor.isZero_rightDerived_obj_injective_succ (_root_.SheafOfModules.evaluation X.ringCatSheaf (op ⊤)) n I)

/-- Compute the same derived sections using an injective resolution over 𝒪_X,
then restrict the scalars on global sections along the structure morphism. -/
private theorem form_resolution (M : _root_.SheafOfModules.{u} X.ringCatSheaf) :
    let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap f)
    Nonempty (derivedSingle (formSections f) 0 ((_root_.SheafOfModules.restrictScalars ψ).obj M) ≅
      derivedGlobalSectionsOverBase f M) := by
  intro ψ
  let U : _root_.SheafOfModules.{u} X.ringCatSheaf ⥤ _root_.SheafOfModules.{u} (baseRing f) :=
    _root_.SheafOfModules.restrictScalars ψ
  let hU : U.Additive := ⟨by intros; rfl⟩
  have h₁ : PreservesFiniteLimits U :=
    Stacks.AlgebraicGeometry.RestrictScalarsColimits.preservesFiniteLimits_restrictScalars ψ
  have h₂ : PreservesFiniteColimits U :=
    Stacks.AlgebraicGeometry.RestrictScalarsColimits.preservesFiniteColimits_restrictScalars ψ
  let V := ModuleCat.restrictScalars.{u} (Stacks.Cech.globalRingHom f).hom
  let T := _root_.SheafOfModules.evaluation.{u} X.ringCatSheaf (op ⊤)
  let : T.Additive := ⟨by intros; rfl⟩
  have : EnoughInjectives (_root_.SheafOfModules.{u} X.ringCatSheaf) := IsGrothendieckAbelian.enoughInjectives
  let J := injectiveResolution M
  obtain ⟨e⟩ := restrictedResolution U (formSections f) (form_acyclic f) J
  let e' : T ⋙ V ≅ U ⋙ formSections f :=
    Functor.isoWhiskerLeft T (eqToIso (congrArg (ModuleCat.restrictScalars.{u}) (formScalars_eq f).symm))
  let d := asIso (Stacks.Cohomology.CechDerived.injectiveResolutionToDerivedGlobalSections
    X.ringCatSheaf ⊤ M J)
  exact ⟨e ≪≫ DerivedCategory.Q.mapIso ((Functor.mapHomologicalComplexCompIso e' (.up ℤ)).symm.app _) ≪≫
    (V.mapDerivedCategoryFactors.symm.app _) ≪≫ V.mapDerivedCategory.mapIso d⟩

end

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The graded piece in form degree p is
the derived global sections of a single locally free sheaf placed in degree p.
Its perfectness is the proper smooth pushforward theorem for relative forms. -/
private theorem forms_perfect [Smooth f] [IsProper f] (_ : IsNoetherianRing R) (p : ℕ) :
    StacksDraft.Perfect.IsPerfect (derivedSingle (formSections f) (p : ℤ) ((relativeDeRhamComplex f).X p)) := by
  rename_i h
  let M := Scheme.Hom.relativeDifferentialForms f (p : ℤ)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : M.IsCoherent := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFinitePresentation M
    (ProperSmoothDeRham.isFinitePresentation_relativeDifferentialForms f p)
  obtain ⟨e⟩ := form_resolution f M
  apply perfectSingleShift
  exact StacksDraft.Perfect.isPerfect_of_iso e
    (Stacks.AlgebraicGeometry.ProperFlatGlobalSections.isPerfect_derivedGlobalSections f M
      (ProperSmoothDeRham.isFlatOver_relativeDifferentialForms f p))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Smooth proper de Rham hypercohomology
over the Noetherian affine base is perfect (Stacks, Tag 0FM0). -/
public theorem affineDeRham_perfect [Smooth f] [IsProper f] (_ : IsNoetherianRing R) :
    StacksDraft.Perfect.IsPerfect (affineDeRham f) := by
  rename_i h
  obtain ⟨t, ht⟩ := (affineResolution_exists f).choose_spec.2
  obtain ⟨e⟩ := derivedObjNat_resolution (F := formSections f) t ht (affineResolution_exists f).choose_spec.1
  obtain ⟨n, hn⟩ := forms_bounded f
  exact StacksDraft.Perfect.isPerfect_of_iso e.symm
    (isPerfect_derivedObjNat (formSections f) (relativeDeRhamComplex f) n hn (fun p _ => forms_perfect f h p))

end

end Masullo.ADIV.RelativeDiagonal.Fibre
