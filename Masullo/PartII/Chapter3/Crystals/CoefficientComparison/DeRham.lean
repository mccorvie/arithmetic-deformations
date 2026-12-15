module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison

/-! # Reduction of cohomology with coefficients

Complete II.3.4.1.4, p. 184. The two comparisons use a single factorial diagram
and its fixed resolution, so the resulting isomorphism respects restriction to opens.
-/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite CoefficientReduction
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth HasDerivedCategory.standard specialFibre_smooth
  GlobalCris.hasModuleSheafify GlobalCris.hasZariskiModuleSheafify
  GlobalCris.enoughModuleInjectives GlobalCris.enoughZariskiModuleInjectives
  GlobalCris.inverseImage_leftAdjoint ModuleCat.hasLimitsOfSize
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts openLimits_additive lift_additive
attribute [local instance] toGB_zero baseModulePresheaf_preservesZero baseSheafify
universe u

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The special-fibre connection of Theorem
4.1.4 computes reduced derived sections on every open. Its twisted de Rham
complex specifies the restriction of each exterior monomial and the
differential induced by this same connection. The base acts on its
coefficient factor. -/
theorem coefficient_deRham (B : CrystalSpace.{u}) (hc : B.prism.IsICrystalline)
    (F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory) :
    let M := (specialFibre_connection B hc F).choose
    let conn := (specialFibre_connection B hc F).choose_spec.choose
    Nonempty (CoefficientSheaf F) ∧ ∀ H : CoefficientSheaf F,
    Nonempty (GlobalCris.TwistedDeRham conn) ∧ ∀ T : GlobalCris.TwistedDeRham conn,
    let f := B.toBase
    let N := B.normalization
    let Gs := PrismaticOpen.sectionsOnOpens f N
    letI := PrismaticOpen.sectionsOnOpens_preservesZero f N
    letI : Limits.HasZeroObject (Sheaf (PrismaticOpen.topology f N) (ModuleCat.{u} B.ring)) :=
      Limits.hasZeroObject_of_hasTerminal_object
    let U := baseModulePresheaf f
    letI := baseModulePresheaf_preservesZero f
    let V := SheafOfModules.toSheaf.{u} (deRhamBaseRing f)
    letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    ∃ (I : InjectiveResolution H.sheaf)
      (Ω : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ)
      (ψ : (V.mapHomologicalComplex _).obj Ω ≅ T.complex),
      (∀ (C : DiagonalChart f) (k : ℕ) (m : (specialFibreChart B C).sections M)
        (t : Fin k → Γ(B.scheme, C.U)) (z : B.ring ⧸ B.prism.I),
        let c := specialFibreChart B C
        let readForm := fun m' => ((ψ.inv.f k).hom.app (op C.U)) ((T.sections c k).symm (c.monomial M m' t))
        readForm ((show c.base.R from openScalars f C.U z) • m) =
          z • (show (U.obj (Ω.X k)).obj (op C.U) from readForm m)) ∧
      ∃ (L : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ) (q : Ω ⟶ L),
        QuasiIso q ∧ (∀ n, Injective (L.X n)) ∧
        let K := ((Gs.mapHomologicalComplex _).obj (I.cocomplex.extend ComplexShape.embeddingUpNat)).asFunctor
        let D := ((U.mapHomologicalComplex _).obj (L.extend ComplexShape.embeddingUpNat)).asFunctor
        Nonempty (K ⋙ DerivedCategory.Q ⋙ derivedReduction B.prism ≅ D ⋙ DerivedCategory.Q) := by
  apply coefficient_deRham_of_criterion B hc F
  obtain ⟨V, E, hv, _, ⟨ha⟩, ht, ⟨I⟩, hi⟩ := derived_crystalline_limits hc F
  apply (hi I).1.mpr
  have h := (specialFibre_connection B hc F).choose_spec.choose_spec
  obtain ⟨T⟩ := GlobalCris.twistedDeRham_exists _ h.1 _ h.2.1
  obtain ⟨Ω, ψ, hψ, ho⟩ := target_of_enriched V hv T ha (ht T)
  have : EnoughInjectives (_root_.SheafOfModules.{u} (deRhamBaseRing B.toBase)) :=
    IsGrothendieckAbelian.enoughInjectives
  obtain ⟨L, hl, q, hq⟩ := resolveNonnegative Ω
  exact ⟨T, Ω, ψ, hψ, L, q, hq, hl, ho L q hq hl I⟩

end Masullo.ADIV
