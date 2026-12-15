module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Sheaf
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Roofs
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Forms

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.5. Reduction to a comparison of cochains on opens. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth HasDerivedCategory.standard
universe u

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The chosen connection has a twisted
complex. All choices admit the required coefficient sheaf, inverse-image
module structure, scalar formula, and both injective resolutions. For
these models the comparison is exactly the indicated chain-level test. -/
theorem coefficient_deRham_support (B : CrystalSpace.{u}) (hc : B.prism.IsICrystalline)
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
        CoefficientReduction.ChainComparison B.prism K D ↔
          Nonempty (K ⋙ DerivedCategory.Q ⋙ derivedReduction B.prism ≅ D ⋙ DerivedCategory.Q) := by
  intro M conn
  have h := (specialFibre_connection B hc F).choose_spec.choose_spec
  have : Smooth (specialFibreSituation B).f := specialFibre_smooth B
  refine ⟨⟨CoefficientSheaf.ofBundle F⟩, fun H =>
    ⟨GlobalCris.twistedDeRham_exists M h.1 conn h.2.1, ?_⟩⟩
  intro T f N Gs U V
  obtain ⟨I⟩ := H.resolution_exists
  obtain ⟨Ω, ψ, hψ⟩ := CoefficientReduction.enrichedDeRham T
  obtain ⟨L, q, hq, hL⟩ := CoefficientReduction.formResolution f Ω
  refine ⟨I, Ω, ψ, hψ, L, q, hq, hL, ?_⟩
  intro K D
  exact CoefficientReduction.chainComparison_iff B.prism K D

namespace CoefficientReduction

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. It suffices to construct compatible
chain maps for a single twisted complex and the canonical coefficient sheaf.
The only comparison required here involves ordinary complexes, ordinary
scalar extension, quasi-isomorphisms and homotopies. -/
@[expose] def Criterion (B : CrystalSpace.{u}) (hc : B.prism.IsICrystalline)
    (F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory) : Prop :=
    let M := (specialFibre_connection B hc F).choose
    let conn := (specialFibre_connection B hc F).choose_spec.choose
    let H := CoefficientSheaf.ofBundle F
    ∃ T : GlobalCris.TwistedDeRham conn,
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
        ChainComparison B.prism K D

end CoefficientReduction

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The whole assertion, including independence
of both realizations, is equivalent to the cochain criterion for a single
realization. The reverse implication keeps both resolving complexes fixed. -/
theorem coefficient_deRham_iff (B : CrystalSpace.{u}) (hc : B.prism.IsICrystalline)
    (F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory) :
    (let M := (specialFibre_connection B hc F).choose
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
         Nonempty (K ⋙ DerivedCategory.Q ⋙ derivedReduction B.prism ≅ D ⋙ DerivedCategory.Q)) ↔
      CoefficientReduction.Criterion B hc F := by
  constructor
  · intro h
    let H := CoefficientSheaf.ofBundle F
    obtain ⟨⟨T⟩, hT⟩ := h.2 H
    obtain ⟨I, Ω, ψ, hψ, L, q, hq, hL, he⟩ := hT T
    refine ⟨T, I, Ω, ψ, hψ, L, q, hq, hL, ?_⟩
    intro K D
    exact (CoefficientReduction.chainComparison_iff B.prism K D).mpr he
  · rintro ⟨T₀, I₀, Ω, ψ₀, hψ₀, L, q, hq, hL, h⟩
    intro M conn
    let H₀ := CoefficientSheaf.ofBundle F
    refine ⟨⟨H₀⟩, fun H => ⟨⟨T₀⟩, ?_⟩⟩
    intro T f N Gs U V
    let : Limits.HasZeroObject (Sheaf (PrismaticOpen.topology f N) (ModuleCat.{u} B.ring)) :=
      Limits.hasZeroObject_of_hasTerminal_object
    obtain ⟨I, hI⟩ := CoefficientReduction.transportResolution (H.changeIso H₀) I₀
    obtain ⟨e, he⟩ := CoefficientReduction.twistedIso T T₀
    refine ⟨I, Ω, ψ₀ ≪≫ e.symm, ?_, L, q, hq, hL, ?_⟩
    · intro C k m t z c readForm
      have hr (x : c.sections M) : readForm x =
          (ψ₀.inv.f k).hom.app (op C.U) ((T₀.sections c k).symm (c.monomial M x t)) :=
        congrArg ((ψ₀.inv.f k).hom.app (op C.U)) (he k C (c.monomial M x t))
      rw [hr, hr]
      exact hψ₀ C k m t z
    · intro K D
      apply (CoefficientReduction.chainComparison_iff B.prism K D).mp
      dsimp only [K]
      rw [hI]
      exact h

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. A single cochain comparison with
the canonical coefficient sheaf gives the assertion for all realizations. -/
theorem coefficient_deRham_of_criterion (B : CrystalSpace.{u}) (hc : B.prism.IsICrystalline)
    (F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory)
    (h : CoefficientReduction.Criterion B hc F) :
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
        Nonempty (K ⋙ DerivedCategory.Q ⋙ derivedReduction B.prism ≅ D ⋙ DerivedCategory.Q) :=
  (coefficient_deRham_iff B hc F).mpr h

end Masullo.ADIV
