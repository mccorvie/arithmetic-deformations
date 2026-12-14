module

public import Masullo.ArithmeticDeformations.IV.Sec4Lifts
import Masullo.ArithmeticDeformations.IV.Sec4Coefficients_Fibre
import Masullo.ArithmeticDeformations.IV.Sec4Lifts_LiftCriterion

/-! ADIV v1, Theorem 4.1.4 and Corollary 4.1.5. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth HasDerivedCategory.standard
universe u

/-- Paper: Theorem 4.1.4, p. 20. The reduced connection glues on X.
On each chart the finite projective module and its connection identify with
evaluation of the reduced crystal on the trivial thickening. The identification
of one-forms takes m ⊗ db to the corresponding m ⊗ d(b mod J). -/
theorem specialFibre_connection (B : CrystalSpace.{u}) (_hc : B.prism.IsICrystalline)
    (F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory) :
    let H := specialFibreSituation B
    ∃ (M : H.X.Modules) (conn : GlobalCris.ZariskiConnection (H := H) M),
      M.IsQuasicoherent ∧ GlobalCris.Integrable conn ∧ GlobalCris.QuasiNilpotent M conn ∧
      (∀ (D : AdicCharts B) (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌
          (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory),
        IsAdicRealization D e.functor → IsTaylorFibre D M conn ((e.inverse ⋙ firstLevel D).obj F)) ∧
      ∀ C : DiagonalChart B.toBase, let c := specialFibreChart B C
        Module.Finite c.base.R (c.sections M) ∧ Module.Projective c.base.R (c.sections M) ∧
        ∀ (S : CrisBase (botDPRing (B.ring ⧸ B.prism.I)))
          (hS : Algebra.FiniteType (botDPRing (B.ring ⧸ B.prism.I)) S.R), letI := hS
        ∀ (ρ : S.R ≃+* Γ(B.scheme, C.U)),
          ρ.toRingHom.comp (algebraMap (botDPRing (B.ring ⧸ B.prism.I)) S.R) = openScalars B.toBase C.U →
          ∀ (E : Crystal S) (_e : AffineReduction F ρ E) (O : Cris S), Function.Bijective O.augmentation →
          let q := ρ.toRingHom.comp O.augmentation.toRingHom
          ∃ (e : E.value O ≃+ c.sections M)
            (forms : E.value O ⊗[O.B] O.Omega ≃+
              c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R),
            (∀ (b : O.B) m, e (b • m) = (show c.base.R from q b) • e m) ∧
            (∀ m b, forms (m ⊗ₜ[O.B] O.d b) = e m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (q b)) ∧
            ∀ m, forms (E.connection O m) = conn.nabla c (e m) := by
  intro H
  have : Smooth (specialFibreSituation B).f := specialFibre_smooth B
  obtain ⟨P, G, hG, ⟨v⟩⟩ := FibreConnection.crystal_exists _hc F
  obtain ⟨M, s, u, hM, hi, hn, hf, ht⟩ := v.connection hG
  refine ⟨M, u.conn, hM, hi, hn, ht, ?_⟩
  intro C c
  refine ⟨(hf c).1, (hf c).2, ?_⟩
  intro S hS ρ hρ E d O hO
  exact v.affine u hρ d O hO

section Lifting
variable {B : CrystalSpace.{u}} (D : AdicCharts B)
local notation "Bundle" => ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "Sys" => ObjectProperty.FullSubcategory (FiniteCartesian D.rings)
local notation "Sp" => specialFibreSituation B
local notation "firstRings" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings ⋙ forget₂ _ RingCat)

/-- Paper: Corollary 4.1.6, p. 21. A lift of the specified connection
exists exactly when its Taylor stratification extends compatibly to every
positive power. The two categories with identified special fibre are
equivalent over the adic evaluation equivalence. -/
theorem lift_criterion (hc : B.prism.IsICrystalline)
    (e : Sys ≌ Bundle) (_eval : IsAdicRealization D e.functor)
    (M : (Sp).X.Modules) (conn : GlobalCris.ZariskiConnection (H := Sp) M)
    (_qc : M.IsQuasicoherent) (_int : GlobalCris.Integrable conn) (_qn : GlobalCris.QuasiNilpotent M conn)
    (_lf : ∀ C, let c := specialFibreChart B C
      Module.Finite c.base.R (c.sections M) ∧ Module.Projective c.base.R (c.sections M))
    (T : PresheafOfModules.{u} firstRings) (_taylor : IsTaylorFibre D M conn T) :
    let r := firstLevel D
    let fibre := e.inverse ⋙ r
    let horizontal := fun F : Bundle =>
      let MF := (specialFibre_connection B hc F).choose
      let connF := (specialFibre_connection B hc F).choose_spec.choose
      { b : MF ≅ M // ∀ (c : GlobalCris.Chart Sp) (z : c.sections MF),
        let bU : c.sections MF ⟶ c.sections M := b.hom.val.app (op c.U.1)
        TensorProduct.map bU.hom (LinearMap.id (R := c.base.R) (M := KaehlerDifferential c.A c.base.R))
          (connF.nabla c z) = conn.nabla c (bU z) }
    (∀ F, Nonempty (horizontal F ≃ (fibre.obj F ≅ T))) ∧
    ((∃ F : Bundle, Nonempty (horizontal F)) ↔ (∃ S : Sys, Nonempty (r.obj S ≅ T))) ∧
    ∃ a : (Identified r T).FullSubcategory ≌ (Identified fibre T).FullSubcategory,
      ∃ u : a.functor ⋙ (Identified fibre T).ι ⋙ CostructuredArrow.proj fibre T ≅
          (Identified r T).ι ⋙ CostructuredArrow.proj r T ⋙ e.functor,
        ∀ S, (a.functor.obj S).obj.hom =
          fibre.map (u.hom.app S) ≫ r.map (e.unitIso.inv.app S.obj.left) ≫ S.obj.hom :=
  lift_criterion_of_taylor D e
    (fun F => (specialFibre_connection B hc F).choose)
    (fun F => (specialFibre_connection B hc F).choose_spec.choose)
    (fun F => (specialFibre_connection B hc F).choose_spec.choose_spec.2.2.2.1 D e _eval)
    M conn T _taylor

end Lifting

/-- Paper: Corollary 4.1.5, p. 21. The special-fibre connection of Theorem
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
        Nonempty (K ⋙ DerivedCategory.Q ⋙ derivedReduction B.prism ≅ D ⋙ DerivedCategory.Q) := by sorry

/-- Paper: Example 4.1.1, p. 21. The unit crystal provides both an
identified lift and an identified adic extension for the same special-fibre
connection, with its twisted de Rham complex. -/
theorem unit_lift_witness (B : CrystalSpace.{u}) (hc : B.prism.IsICrystalline) :
    let F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory :=
      ⟨PresheafOfModules.unit _, (PrismaticOpen.unit_isBundleCrystal B.toBase B.normalization).1⟩
    let M := (specialFibre_connection B hc F).choose
    let conn := (specialFibre_connection B hc F).choose_spec.choose
    Nonempty (GlobalCris.TwistedDeRham conn) ∧ Nonempty (CoefficientSheaf F) ∧
    ∃ (D : AdicCharts B) (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌
      (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory),
      IsAdicRealization D e.functor ∧
      let T := (e.inverse ⋙ firstLevel D).obj F
      IsTaylorFibre D M conn T ∧
        Nonempty (Identified (e.inverse ⋙ firstLevel D) T).FullSubcategory ∧
        Nonempty (Identified (firstLevel D) T).FullSubcategory := by
  dsimp only
  let F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory :=
    ⟨PresheafOfModules.unit _, (PrismaticOpen.unit_isBundleCrystal B.toBase B.normalization).1⟩
  have h := (specialFibre_connection B hc F).choose_spec.choose_spec
  have : Smooth (specialFibreSituation B).f := specialFibre_smooth B
  refine ⟨GlobalCris.twistedDeRham_exists _ h.1 _ h.2.1, ?_, ?_⟩
  · exact ⟨⟨PrismaticOpen.structureModules B.toBase B.normalization, Iso.refl _, fun _ _ _ => rfl⟩⟩
  · obtain ⟨D, e, he⟩ := adicRealization_exists B hc
    refine ⟨D, e, he, h.2.2.2.1 D e he, ?_, ?_⟩
    · exact ⟨⟨CostructuredArrow.mk (𝟙 ((e.inverse ⋙ firstLevel D).obj F)),
        identified_iff_isIso.mpr (show IsIso (𝟙 _) from inferInstance)⟩⟩
    · exact ⟨⟨CostructuredArrow.mk (𝟙 ((firstLevel D).obj (e.inverse.obj F))),
        identified_iff_isIso.mpr (show IsIso (𝟙 _) from inferInstance)⟩⟩

end Masullo.ADIV
