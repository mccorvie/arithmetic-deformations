module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorUnique
public import Masullo.GeneralBases.Sec6
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.LiftCriterion.Charts

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.5. The crystalline comparison for the Taylor
identification of the chosen special fibre, including the direct image. -/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GlobalCris
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth specialFibre_smooth HasDerivedCategory.standard
attribute [local instance] GlobalCris.hasModuleSheafify GlobalCris.hasZariskiModuleSheafify
  GlobalCris.enoughModuleInjectives GlobalCris.enoughZariskiModuleInjectives
  GlobalCris.inverseImage_leftAdjoint
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
universe u

/-- Paper: GB Corollary 6.2.4, p. 32. In the formulation with the linear crystalline
direct image. The terms are sheaves of modules over global base sections
in the universe used for GB crystalline cohomology. -/
@[expose] def CrystallineComparison {H : Situation.{u}} [Smooth H.f]
    {M : H.X.Modules} {conn : ZariskiConnection M} (E : GlobalCris.Crystal H) (T : TwistedDeRham conn) : Prop :=
  Nonempty ((crystallineSections H).obj E ≅ (zariskiSections H.X).obj T.complex) ∧
    ∃ (D : TensorTower (selfEmbedding H)) (L : LinearRealization D E)
      (C : CochainComplex (Sheaf (Opens.grothendieckTopology H.X.carrier)
        (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ),
      IsLinearDeRham T C ∧
      Nonempty ((inverseImage H).rightAdjoint.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L.sheaf) ≅ (toDerivedPlus _).obj C)

/-- Paper: GB Corollary 6.2.4, p. 32. Apply the global comparison and
its linear direct image version to one and the same associated crystal. -/
theorem crystallineComparison {H : Situation.{u}} [Smooth H.f] [IsAffine H.S.scheme]
    {M : H.X.Modules} {conn : ZariskiConnection M} {E : GlobalCris.Crystal H}
    (hM : M.IsQuasicoherent) (hi : Integrable conn) (hq : QuasiNilpotent M conn)
    (e : Association E M conn) (T : TwistedDeRham conn) : CrystallineComparison E T := by
  obtain ⟨D⟩ := tensorTower_exists (selfEmbedding H)
  obtain ⟨L⟩ := linearRealization_exists D E
  obtain ⟨C, hC⟩ := linearDeRham_exists T
  exact ⟨globalaffbase M hM conn hq hi E e T, D, L, C, hC,
    globalaffbase_directImage M hM conn hq hi E e D L T C hC⟩

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The crystal in the GB comparison
is identified with the actual first adic level on every factorial chart,
compatibly with all substitutions, restrictions and truncations. -/
theorem coefficient_crystalline_comparison (B : CrystalSpace.{u}) (hc : B.prism.IsICrystalline)
    (F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory) :
    let M := (specialFibre_connection B hc F).choose
    let conn := (specialFibre_connection B hc F).choose_spec.choose
    ∃ (D : AdicCharts B) (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌
        (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory),
      IsAdicRealization D e.functor ∧
      ∃ Y : TaylorIdentification D M conn ((e.inverse ⋙ firstLevel D).obj F),
        Y.charts.chart.op.Initial ∧ ∀ T : TwistedDeRham conn, CrystallineComparison Y.crystal T := by
  intro M conn
  have h := (specialFibre_connection B hc F).choose_spec.choose_spec
  obtain ⟨D, e, he⟩ := adicRealization_exists B hc
  obtain ⟨Y⟩ := (isTaylorFibre_iff_nonempty_identification D M conn _).mp (h.2.2.2.1 D e he)
  have : IsAffine (specialFibreSituation B).S.scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (B.ring ⧸ B.prism.I))))
  exact ⟨D, e, he, Y, Y.charts.initial Y.compatible, crystallineComparison h.1 h.2.1 h.2.2.1 Y.assoc⟩

end Masullo.ADIV.CoefficientReduction
