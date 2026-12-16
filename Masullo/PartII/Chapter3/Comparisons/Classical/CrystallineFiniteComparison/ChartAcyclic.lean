module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Derived
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Algebra.Homology.RightDerivedEdgeIso
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections

/-! Higher limits of scalar restrictions of injective diagrams vanish,
including for module coefficients in the enlarged universe. We adapt
the split coinduction proof in CoefficientComparison.DerivedLimits.Sections. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard openLimits
universe u
variable {A : Type u} [CommRing A]

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem discreteProjective {S : Type u} (D : Discrete S ⥤ ModuleCat.{u+1} A)
    (h : ∀ i, Projective (D.obj i)) : Projective D where
  factors {X Y} f p hp := by
    let g : D ⟶ X :=
      { app := fun i => Projective.factorThru (f.app i) (p.app i)
        naturality := by
          intro i j m
          obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom m)
          rw [Subsingleton.elim m (𝟙 _), D.map_id, X.map_id, Category.comp_id, Category.id_comp] }
    exact ⟨g, NatTrans.ext (funext fun i => Projective.factorThru_comp _ _)⟩

private theorem coproduct_projective {J : Type u} (P : ModuleCat.{u+1} A) [Projective P] :
    Projective (∐ fun _ : J => P) where
  factors f e _ := by
    let g := fun _ : J => P
    refine ⟨Sigma.desc fun j => Projective.factorThru (Sigma.ι g j ≫ f) e, ?_⟩
    apply Sigma.hom_ext
    intro j
    rw [Sigma.ι_comp_desc_assoc, Projective.factorThru_comp]

/-- Right Kan extension along a functor from a discrete category is exact.
After evaluation its left adjoint takes a projective to a family of
coproducts of that projective. -/
private theorem exactCoinduced {S : Type u} {C : Type u} [SmallCategory C]
    (d : Discrete S ⥤ C) (A : Type u) [CommRing A]
    {R : (Discrete S ⥤ ModuleCat.{u+1} A) ⥤ (C ⥤ ModuleCat.{u+1} A)}
    (a : (Functor.whiskeringLeft _ _ _).obj d ⊣ R) : PreservesFiniteColimits R := by
  let := a.isRightAdjoint
  let := a.right_adjoint_additive
  have : R.PreservesEpimorphisms := by
    constructor
    intro X Y p hp
    rw [NatTrans.epi_iff_epi_app']
    intro W
    let L := evaluationLeftAdjoint (ModuleCat.{u+1} A) W ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} A)).obj d
    have : L.PreservesProjectiveObjects := by
      constructor
      intro P hP
      apply discreteProjective
      intro i
      exact coproduct_projective (J := W ⟶ d.obj i) P
    let h := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
      ((evaluationAdjunctionRight (ModuleCat.{u+1} A) W).comp a)
    exact h.preserves p
  have := R.preservesHomology_of_preservesEpis_and_kernels
  exact R.preservesFiniteColimits_of_preservesHomology

private theorem chartCoinduced_acyclic {S C : Type u} [SmallCategory C]
    (d : Discrete S ⥤ C) (M : Discrete S ⥤ ModuleCat.{u+1} A) :
    letI : EnoughInjectives (C ⥤ ModuleCat.{u+1} A) := CoefficientReduction.enoughDiagrams
    let T := lim (J := C) (C := ModuleCat.{u+1} A)
    letI : (Functor.const C (C := ModuleCat.{u+1} A)).Additive := ⟨by intros; rfl⟩
    letI : T.Additive := constLimAdj.right_adjoint_additive
    T.rightAcyclic (d.ran.obj M) := by
  intro T
  let : EnoughInjectives (C ⥤ ModuleCat.{u+1} A) := CoefficientReduction.enoughDiagrams
  let : (Functor.const C (C := ModuleCat.{u+1} A)).Additive := ⟨by intros; rfl⟩
  let : T.Additive := constLimAdj.right_adjoint_additive
  let : EnoughInjectives (Discrete S ⥤ ModuleCat.{u+1} A) := CoefficientReduction.enoughDiagrams
  let a := d.ranAdjunction (ModuleCat.{u+1} A)
  let R : (Discrete S ⥤ ModuleCat.{u+1} A) ⥤ _ := d.ran
  have : R.Additive := a.right_adjoint_additive
  have : PreservesFiniteColimits R := exactCoinduced d A a
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms a
  let L := Functor.const C (C := ModuleCat.{u+1} A) ⋙
    (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} A)).obj d
  have : L.PreservesProjectiveObjects := by
    constructor
    intro P hP
    exact discreteProjective _ (fun _ => hP)
  have : (R ⋙ T).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
      (constLimAdj.comp a)
  have := (R ⋙ T).preservesHomology_of_preservesEpis_and_kernels
  have : PreservesFiniteColimits (R ⋙ T) := (R ⋙ T).preservesFiniteColimits_of_preservesHomology
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T (R.obj M)).mpr
  intro n hn
  have := Stacks.Cohomology.RightDerivedEdgeIso.isIso_edge_app R T M n
    (fun q hq _ => R.isZero_rightDerived_of_exact M q hq)
  exact IsZero.of_iso ((R ⋙ T).isZero_rightDerived_of_exact M n hn)
    (asIso ((Stacks.Cohomology.RightDerivedEdge.edge R T n).app M))

/-- Restrictions of injective diagrams along arbitrary ring maps are
acyclic for the limit over the chart category. -/
public theorem chartRestriction_acyclic {C : Type u} [SmallCategory C]
    {S : Type u} [CommRing S] (q : A →+* S)
    (M : C ⥤ ModuleCat.{u+1} S) [Injective M] :
    letI : EnoughInjectives (C ⥤ ModuleCat.{u+1} A) := CoefficientReduction.enoughDiagrams
    let T := lim (J := C) (C := ModuleCat.{u+1} A)
    letI : (Functor.const C (C := ModuleCat.{u+1} A)).Additive := ⟨by intros; rfl⟩
    letI : T.Additive := constLimAdj.right_adjoint_additive
    T.rightAcyclic (M ⋙ ModuleCat.restrictScalars q) := by
  intro T
  let : EnoughInjectives (C ⥤ ModuleCat.{u+1} A) := CoefficientReduction.enoughDiagrams
  let : (Functor.const C (C := ModuleCat.{u+1} A)).Additive := ⟨by intros; rfl⟩
  let : T.Additive := constLimAdj.right_adjoint_additive
  let U := ModuleCat.restrictScalars.{u+1} q
  have : U.IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} q).isRightAdjoint
  let d : Discrete C ⥤ C := Discrete.functor id
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} S)).obj d
  have : F.Faithful := ⟨fun eq => NatTrans.ext (funext fun i =>
    NatTrans.congr_app eq (Discrete.mk i))⟩
  let a := d.ranAdjunction (ModuleCat.{u+1} S)
  have : Mono (a.unit.app M) := a.unit_mono_of_L_faithful M
  let V := (Functor.whiskeringRight C _ _).obj U
  let e := (Functor.ranCompIsoOfPreserves U d).app (d ⋙ M)
  have ha : T.rightAcyclic (V.obj (d.ran.obj (d ⋙ M))) :=
    T.rightAcyclic.prop_of_iso e.symm (chartCoinduced_acyclic d ((d ⋙ M) ⋙ U))
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mpr
  intro n hn
  let L := V ⋙ T.rightDerived n
  have hm : Mono (L.map (a.unit.app M)) := mono_of_mono_fac
    (show L.map (a.unit.app M) ≫ L.map (Injective.factorThru (𝟙 M) (a.unit.app M)) = 𝟙 _ by
      rw [← L.map_comp, Injective.comp_factorThru]
      exact L.map_id M)
  exact IsZero.of_mono (L.map (a.unit.app M))
    ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mp ha n hn)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
