module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Forms
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorUnique
public import Masullo.GeneralBases.Sec6
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.LiftCriterion.Charts
import Mathlib.Algebra.Category.ModuleCat.AB

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.5. The crystalline comparison for the Taylor
identification of the chosen special fibre, including the direct image. -/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GlobalCris Crystalline
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth specialFibre_smooth HasDerivedCategory.standard
attribute [local instance] GlobalCris.hasModuleSheafify GlobalCris.hasZariskiModuleSheafify
  GlobalCris.enoughModuleInjectives GlobalCris.enoughZariskiModuleInjectives
  GlobalCris.inverseImage_leftAdjoint
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
universe u

/-- Detect the sheaf condition on the underlying abelian presheaf. -/
theorem moduleSheaf {R : Type u} [CommRing R] {X : TopCat.{u}}
    (P : (TopologicalSpace.Opens X)ᵒᵖ ⥤ ModuleCat.{u} R)
    (h : Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (P ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) P :=
  Presheaf.isSheaf_of_isSheaf_comp _ P (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) h

section
variable (B : CrystalSpace.{u})
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I

/-- Translate the ADIV base-module presheaf to GB conventions by restriction
along Γ(Spec A₀) ≅ A₀, followed by universe lift. The underlying abelian
sheaf is the lift of the original one. -/
@[expose] def toGB :
    _root_.SheafOfModules.{u} (deRhamBaseRing B.toBase) ⥤
      Sheaf (Opens.grothendieckTopology B.scheme.carrier) (ModuleCat.{u+1} Γ((Sp).S.scheme, ⊤)) := by
  let u := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso (CommRingCat.of (A₀))).hom.hom
  let J := Opens.grothendieckTopology B.scheme.carrier
  let W := baseModulePresheaf B.toBase ⋙ (Functor.whiskeringRight B.scheme.Opensᵒᵖ _ _).obj u
  have h (P : _root_.SheafOfModules.{u} (deRhamBaseRing B.toBase)) : Presheaf.IsSheaf J (W.obj P) :=
    moduleSheaf (X := B.scheme.carrier) (R := Γ((Sp).S.scheme, ⊤)) (W.obj P) P.isSheaf
  let S : _root_.SheafOfModules.{u} (deRhamBaseRing B.toBase) ⥤
      Sheaf J (ModuleCat.{u} Γ((Sp).S.scheme, ⊤)) :=
    { obj := fun P => ⟨W.obj P, h P⟩
      map := fun g => ⟨W.map g⟩
      map_id := fun P => Sheaf.hom_ext (W.map_id P)
      map_comp := fun f g => Sheaf.hom_ext (W.map_comp f g) }
  exact S ⋙ sheafCompose J (ModuleCat.uliftFunctor.{u+1,u} Γ((Sp).S.scheme, ⊤))

/-- The comparison of coefficient categories respects the zero differential. -/
theorem toGB_zero : (toGB B).PreservesZeroMorphisms := by
  constructor
  intro X Y
  ext i x
  rfl

variable {B}

/-- The two descriptions of the scalar on a GB chart agree over the zero
PD base, including charts whose base open is smaller than Spec A₀. -/
theorem base_chart (c : Chart Sp) (a : Γ((Sp).S.scheme, ⊤)) :
    algebraMap c.A c.base.R ((Sp).S.scheme.presheaf.map (homOfLE le_top).op a) =
      openScalars B.toBase c.U.1 ((Scheme.ΓSpecIso (CommRingCat.of (A₀))).hom a) := by
  have h := DividedPowerScheme.appLE_comp_specSectionHom B.scheme (botDPRing (A₀))
    (Sp).f c.V.1 c.U.1 c.over
  have hf : (Sp).f = B.toBase := by
    change B.toBase ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id, Category.comp_id]
  have h' : (algebraMap c.A c.base.R).comp (DividedPowerScheme.specSectionHom
      (botDPRing (A₀)) c.V.1) = openScalars B.toBase c.U.1 := by
    refine h.trans ?_
    rw [hf]
    rfl
  rw [← h']
  exact congrArg (fun x : Γ((Sp).S.scheme, ⊤) => algebraMap c.A c.base.R
    ((Sp).S.scheme.presheaf.map (homOfLE (le_top : c.V.1 ≤ ⊤)).op x))
    ((Scheme.ΓSpecIso (CommRingCat.of (A₀))).hom_inv_id_apply a).symm

variable {M : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  (T : GlobalCris.TwistedDeRham conn)

/-- Changing the base open of a chart without changing the open of X
does not change the action of sections of the structure sheaf of X. -/
theorem scale_on_base (C : DiagonalChart B.toBase) (V : (Sp).S.scheme.affineOpens)
    (hv : C.U ≤ (Sp).f ⁻¹ᵁ V.1) (k : ℕ) (r : Γ(B.scheme, C.U)) :
    scale T (specialFibreChart B C) k r = scale T (⟨V, ⟨C.U, C.affine⟩, hv⟩ : Chart Sp) k r := by
  let c : Chart Sp := ⟨V, ⟨C.U, C.affine⟩, hv⟩
  have h := scale_restrict T (specialFibreChart B C) (d := c) le_rfl le_top k r
  change scale T (specialFibreChart B C) k r ≫ (T.complex.X k).obj.map (𝟙 (op C.U)) =
    (T.complex.X k).obj.map (𝟙 (op C.U)) ≫
      scale T c k (B.scheme.presheaf.map (𝟙 (op C.U)) r) at h
  erw [B.scheme.presheaf.map_id, (T.complex.X k).obj.map_id (op C.U),
    Category.comp_id, Category.id_comp] at h
  exact h

/-- The lifted enrichment has GB's scalar action at every affine chart. -/
theorem enriched_on_charts :
    let f := B.toBase
    let U := baseModulePresheaf f
    let V := SheafOfModules.toSheaf.{u} (deRhamBaseRing f)
    letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    letI := toGB_zero B
    ∃ (Ω : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ)
      (ψ : (V.mapHomologicalComplex _).obj Ω ≅ T.complex),
      (∀ (C : DiagonalChart f) (k : ℕ) (m : (specialFibreChart B C).sections M)
        (t : Fin k → Γ(B.scheme, C.U)) (z : A₀),
        let c := specialFibreChart B C
        let readForm := fun m' => ((ψ.inv.f k).hom.app (op C.U)) ((T.sections c k).symm (c.monomial M m' t))
        readForm ((show c.base.R from openScalars f C.U z) • m) =
          z • (show (U.obj (Ω.X k)).obj (op C.U) from readForm m)) ∧
      IsLinearDeRham T (((toGB B).mapHomologicalComplex _).obj Ω) := by
  intro f U V
  obtain ⟨Ω, ψ, hψ⟩ := enrich T
  have hs (C : DiagonalChart f) (k : ℕ) (z : A₀) (x : (T.complex.X k).obj.obj (op C.U)) :
      (ψ.inv.f k).hom.app (op C.U) (scale T (specialFibreChart B C) k (openScalars f C.U z) x) =
        z • (show (U.obj (Ω.X k)).obj (op C.U) from (ψ.inv.f k).hom.app (op C.U) x) := by
    let r := baseSection f C.U z
    have he : scale T (specialFibreChart B C) k (openScalars f C.U z) x =
        (chartModule T k C).smul r x :=
      congrArg (fun b => scale T (specialFibreChart B C) k b x) (baseSection_image f C.U z).symm
    exact (congrArg ((ψ.inv.f k).hom.app (op C.U)) he).trans
      ((hψ k C r x).trans (baseSection_smul f C.U (Ω.X k) z _))
  refine ⟨Ω, ψ, ?_, (liftAbelianComplex (Sp)).mapIso ψ, ?_⟩
  · intro C k m t z c readForm
    exact (congrArg ((ψ.inv.f k).hom.app (op C.U))
      (scale_monomial T c k (openScalars f C.U z) m t).symm).trans
        (hs C k z ((T.sections c k).symm (c.monomial M m t)))
  · rintro ⟨W, ⟨U', hU'⟩, hw⟩ k a
    obtain ⟨C, rfl⟩ := diagonalChart_exists B.normalization (f := B.toBase) U' hU'
    intro m t readForm b
    let c : Chart Sp := ⟨W, ⟨C.U, C.affine⟩, hw⟩
    let x := (T.sections c k).symm (c.monomial M m t)
    let z := (Scheme.ΓSpecIso (CommRingCat.of (A₀))).hom a
    have hm : (T.sections c k).symm (c.monomial M (b • m) t) =
        scale T (specialFibreChart B C) k (openScalars f C.U z) x := by
      rw [scale_on_base T C W hw, ← base_chart c a]
      exact (scale_monomial T c k b m t).symm
    exact congrArg ULift.up ((congrArg ((ψ.inv.f k).hom.app (op C.U)) hm).trans (hs C k z x))

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. On the crystalline side, the direct
image uses exactly the ADIV complex Ω, viewed over the global sections
of the affine base and lifted to the universe of GB coefficients. -/
@[expose] def EnrichedCrystallineComparison (E : GlobalCris.Crystal Sp) : Prop :=
  Nonempty ((crystallineSections (Sp)).obj E ≅ (zariskiSections (Sp).X).obj T.complex) ∧
    ∃ (D : TensorTower (selfEmbedding (Sp))) (L : LinearRealization D E),
    let f := B.toBase
    let U := baseModulePresheaf f
    let V := SheafOfModules.toSheaf.{u} (deRhamBaseRing f)
    letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    letI := toGB_zero B
    ∃ (Ω : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ)
      (ψ : (V.mapHomologicalComplex _).obj Ω ≅ T.complex),
      (∀ (C : DiagonalChart f) (k : ℕ) (m : (specialFibreChart B C).sections M)
        (t : Fin k → Γ(B.scheme, C.U)) (z : A₀),
        let c := specialFibreChart B C
        let readForm := fun m' => ((ψ.inv.f k).hom.app (op C.U)) ((T.sections c k).symm (c.monomial M m' t))
        readForm ((show c.base.R from openScalars f C.U z) • m) =
          z • (show (U.obj (Ω.X k)).obj (op C.U) from readForm m)) ∧
      IsLinearDeRham T (((toGB B).mapHomologicalComplex _).obj Ω) ∧
      Nonempty ((inverseImage (Sp)).rightAdjoint.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L.sheaf) ≅
          (toDerivedPlus _).obj (((toGB B).mapHomologicalComplex _).obj Ω))

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Apply GB Corollary 6.2.4 and its
linear direct image version to the same crystal and the ADIV enrichment. -/
theorem enrichedCrystallineComparison {E : GlobalCris.Crystal Sp}
    (hM : M.IsQuasicoherent) (hi : Integrable conn) (hq : QuasiNilpotent M conn)
    (e : Association E M conn) : EnrichedCrystallineComparison T E := by
  have : IsAffine (Sp).S.scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (A₀))))
  obtain ⟨D⟩ := tensorTower_exists (selfEmbedding (Sp))
  obtain ⟨L⟩ := linearRealization_exists D E
  obtain ⟨Ω, ψ, hψ, hΩ⟩ := enriched_on_charts T
  exact ⟨globalaffbase M hM conn hq hi E e T, D, L, Ω, ψ, hψ, hΩ,
    globalaffbase_directImage M hM conn hq hi E e D L T _ hΩ⟩

end

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The crystal in the GB comparison
is identified with the actual first adic level on every factorial chart,
compatibly with all substitutions, restrictions and truncations. -/
theorem coefficient_enriched_crystalline_comparison (B : CrystalSpace.{u}) (hc : B.prism.IsICrystalline)
    (F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory) :
    let M := (specialFibre_connection B hc F).choose
    let conn := (specialFibre_connection B hc F).choose_spec.choose
    ∃ (D : AdicCharts B) (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌
        (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory),
      IsAdicRealization D e.functor ∧
      ∃ Y : TaylorIdentification D M conn ((e.inverse ⋙ firstLevel D).obj F),
        Y.charts.chart.op.Initial ∧ ∀ T : TwistedDeRham conn, EnrichedCrystallineComparison T Y.crystal := by
  intro M conn
  have h := (specialFibre_connection B hc F).choose_spec.choose_spec
  obtain ⟨D, e, he⟩ := adicRealization_exists B hc
  obtain ⟨Y⟩ := (isTaylorFibre_iff_nonempty_identification D M conn _).mp (h.2.2.2.1 D e he)
  exact ⟨D, e, he, Y, Y.charts.initial Y.compatible,
    fun T => enrichedCrystallineComparison T h.1 h.2.1 h.2.2.1 Y.assoc⟩

end Masullo.ADIV.CoefficientReduction
