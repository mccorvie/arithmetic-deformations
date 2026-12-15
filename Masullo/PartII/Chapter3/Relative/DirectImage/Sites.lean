module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2, p. 23. Module coefficients, resolutions and the rational test. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
universe u

section Modules
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

private theorem reflects_module_limits :
    ReflectsLimitsOfSize.{u,u+1} (forget (ModuleCat.{u} A)) := by
  constructor
  intro J _
  constructor
  intro F
  constructor
  intro c t
  let U := forget (ModuleCat.{u} A)
  have he (x y : c.pt) (h : ∀ j, c.π.app j x = c.π.app j y) : x = y := by
    apply (Types.isLimitEquivSections t).injective
    exact Subtype.ext (funext h)
  have hf (s : Cone F) (j : J) (x : s.pt) :
      c.π.app j (t.lift (U.mapCone s) x) = s.π.app j x :=
    ConcreteCategory.congr_hom (t.fac (U.mapCone s) j) x
  refine ⟨IsLimit.ofFaithful U t (fun s => ModuleCat.ofHom
    ⟨⟨t.lift (U.mapCone s), ?_⟩, ?_⟩) (fun _ => rfl)⟩
  · intro x y
    apply he
    intro j
    rw [hf, map_add, map_add, hf, hf]
  · intro r x
    apply he
    intro j
    rw [hf, map_smul, map_smul, hf]
    rfl

/-- The module presheaf of any presentation of the enlarged site is a sheaf.
Use the free commutative algebra on one generator to detect its underlying sections. -/
public theorem modules (T : SmoothSite g N) :
    let := T.category
    Presheaf.IsSheaf T.topology (T.sheaf.obj ⋙ forget₂ _ (AlgCat A) ⋙
      forget₂ _ (ModuleCat.{u} A)) := by
  let := T.category
  let E : CommAlgCat.{u} A := CommAlgCat.of A (Polynomial A)
  have hE : Presieve.IsSheaf T.topology (T.sheaf.obj ⋙ coyoneda.obj (op E)) :=
    T.sheaf.property E
  let e : coyoneda.obj (op E) ≅ forget (CommAlgCat.{u} A) :=
    NatIso.ofComponents
      (fun B => Equiv.toIso
        { toFun := fun φ => φ.hom Polynomial.X
          invFun := fun b => CommAlgCat.ofHom (Polynomial.aeval b)
          left_inv := fun φ => CommAlgCat.hom_ext (Polynomial.algHom_ext (Polynomial.aeval_X _))
          right_inv := fun b => Polynomial.aeval_X b })
      (fun {B₁ B₂} g => by
        ext φ
        rfl)
  have hT : Presieve.IsSheaf T.topology
      ((T.sheaf.obj ⋙ forget₂ (CommAlgCat A) (AlgCat A) ⋙
        forget₂ (AlgCat A) (ModuleCat.{u} A)) ⋙ forget (ModuleCat.{u} A)) :=
    Presieve.isSheaf_iso T.topology (Functor.isoWhiskerLeft T.sheaf.obj e) hE
  have := reflects_module_limits (A := A)
  exact Presheaf.isSheaf_of_isSheaf_comp T.topology _ (forget (ModuleCat.{u} A))
    ((isSheaf_iff_isSheaf_of_type _ _).2 hT)

/-- Sheaves of modules admit injective resolutions on an essentially small site. -/
public theorem resolution {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]
    (J : GrothendieckTopology C) (O : Sheaf J (ModuleCat.{u} A)) :
    ∃ z : HasZeroObject (Sheaf J (ModuleCat.{u} A)), letI := z
    Nonempty (InjectiveResolution O) := by
  let K := (equivSmallModel.{u} C).inverse.inducedTopology J
  have : HasSheafify K (ModuleCat.{u} A) := by infer_instance
  have : HasSheafify J (ModuleCat.{u} A) :=
    (equivSmallModel.{u} C).hasSheafify J K _
  have : IsGrothendieckAbelian.{u} (Sheaf J (ModuleCat.{u} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} J (ModuleCat.{u} A)
  have : EnoughInjectives (Sheaf J (ModuleCat.{u} A)) :=
    IsGrothendieckAbelian.enoughInjectives.{u}
  exact ⟨inferInstance, ⟨InjectiveResolution.of O⟩⟩

end Modules

section Point

/-- The full test over a point is presented by the empty set of generators. -/
public theorem empty_test {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [IsIso g] (N : Normalization G) :
    ∃ w : SmoothOpen g N, IsIso w.chart.point ∧ w.chart.chart.V = ∅ ∧
      w.a.len = 0 ∧ w.m = 1 ∧ w.r = 1 ∧ w.W = ⊤ := by
  let R := CommRingCat.of (A ⧸ G.I)
  let C : DiagonalChart (inv g ≫ g) :=
    { U := ⊤
      affine := isAffineOpen_top _
      V := ∅
      generates := by
        intro x
        let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
        refine ⟨MvPolynomial.C (e x), ?_⟩
        rw [MvPolynomial.eval₂Hom_C, IsIso.inv_hom_id]
        dsimp only [openScalars]
        have ht : (homOfLE (le_top : (⊤ : (Spec R).Opens) ≤ ⊤)).op = 𝟙 (op ⊤) := rfl
        rw [ht, CategoryTheory.Functor.map_id, Category.comp_id, Scheme.Hom.id_appTop, Category.comp_id]
        exact e.symm_apply_apply x }
  let D : SmoothChart g := ⟨Spec R, inv g, by rw [IsIso.inv_hom_id]; infer_instance, C, rfl⟩
  exact ⟨⟨D, SimplexCategory.mk 0, 1, 1, ⊤⟩, inferInstanceAs (IsIso (inv g)),
    rfl, rfl, rfl, rfl, rfl⟩

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projection used in Example 4.2.1 is smooth by base change from Spec ℤ. -/
public theorem line_smooth (Y : Scheme.{0}) :
    let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)
    Smooth (pullback.fst (terminal.from Y) (terminal.from P)) := by
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)
  let p : P ⟶ Spec (CommRingCat.of ℤ) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℤ 1
  have : Smooth p := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff ℤ 1
  have : IsIso (terminal.from (Spec (CommRingCat.of ℤ))) :=
    isIso_of_isTerminal specZIsTerminal terminalIsTerminal _
  have : Smooth (terminal.from P) := by
    rw [terminalIsTerminal.hom_ext (terminal.from P) (p ≫ terminal.from _)]
    infer_instance
  change Smooth (pullback.fst (terminal.from Y) (terminal.from P))
  infer_instance

end Point


section Global
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
  (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

/-- Degreewise sections of a resolution on an essentially small site, with
their evaluation cones and the induced differential. -/
public theorem sections {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]
    (J : GrothendieckTopology C) [HasZeroObject (Sheaf J (ModuleCat.{u} A))]
    {O : Sheaf J (ModuleCat.{u} A)} (I : InjectiveResolution O) :
    ∃ (K : CochainComplex (ModuleCat.{u} A) ℕ)
      (η : ∀ n, (CategoryTheory.Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj),
      (∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n)))) ∧
      ∀ n m, (CategoryTheory.Functor.const _).map (K.d n m) ≫ η m =
        η n ≫ (I.cocomplex.d n m).hom := by
  have : HasLimitsOfShape Cᵒᵖ (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  let F := sheafToPresheaf J (ModuleCat.{u} A) ⋙ lim
  have : F.PreservesZeroMorphisms := by
    dsimp only [F]
    infer_instance
  refine ⟨(F.mapHomologicalComplex _).obj I.cocomplex, fun n => (limit.cone _).π,
    fun n => ⟨limit.isLimit _⟩, fun n m => ?_⟩
  apply NatTrans.ext
  funext i
  exact limMap_π (I.cocomplex.d n m).hom i


private def mapHomologicalComplexExtendIso {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroMorphisms C] [HasZeroObject D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℕ) :
    ((F.mapHomologicalComplex _).obj K).extend ComplexShape.embeddingUpNat ≅
      (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) := by
  let e := ComplexShape.embeddingUpNat
  refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) (fun i j hij => ?_)
  · by_cases hi : ∃ n : ℕ, e.f n = i
    · let n := hi.choose
      have hn : e.f n = i := hi.choose_spec
      exact ((F.mapHomologicalComplex _).obj K).extendXIso e hn ≪≫
        F.mapIso (K.extendXIso e hn).symm
    · exact Limits.IsZero.iso
        (HomologicalComplex.isZero_extend_X _ e i (fun n h => hi ⟨n, h⟩))
        (F.map_isZero (HomologicalComplex.isZero_extend_X K e i (fun n h => hi ⟨n, h⟩)))
  · by_cases hi : ∃ n : ℕ, e.f n = i
    · by_cases hj : ∃ m : ℕ, e.f m = j
      · simp only [dite_eq_left hi, dite_eq_left hj]
        have hni : e.f hi.choose = i := hi.choose_spec
        have hmj : e.f hj.choose = j := hj.choose_spec
        rw [((F.mapHomologicalComplex _).obj K).extend_d_eq e hni hmj]
        dsimp
        rw [K.extend_d_eq e hni hmj, F.map_comp, F.map_comp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      · exact (F.map_isZero (HomologicalComplex.isZero_extend_X K e j (fun m h => hj ⟨m, h⟩))).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_extend_X _ e i (fun n h => hi ⟨n, h⟩)).eq_of_src _ _


/-- A quasi-isomorphism to sections of the chosen small-site resolution yields
the comparison with RΓ, which uses extension by zero before evaluation. -/
public theorem comparison_iso [Smooth g] (K : CochainComplex (ModuleCat.{u} A) ℕ) :
    letI : HasZeroObject (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A)) :=
      hasZeroObject_of_hasTerminal_object
    let J := (PrismaticOpen.resolution_exists g N).some
    let F := PrismaticOpen.sectionsOnOpens g N
    letI := PrismaticOpen.sectionsOnOpens_preservesZero g N
    let L := ((F.mapHomologicalComplex _).obj J.cocomplex).asFunctor.obj (op ⊤)
    ∀ q : K ⟶ L, QuasiIso q →
      Nonempty (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat) ≅
        PrismaticOpen.RGamma g N) := by
  intro J F L q hq
  have : F.PreservesZeroMorphisms := PrismaticOpen.sectionsOnOpens_preservesZero g N
  let V := F ⋙ (evaluation Y.Opensᵒᵖ (ModuleCat.{u} A)).obj (op ⊤)
  let e := mapHomologicalComplexExtendIso V J.cocomplex
  exact ⟨asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap q ComplexShape.embeddingUpNat)) ≪≫
    DerivedCategory.Q.mapIso e⟩

end Global
end Masullo.ADIV.RelativeDiagonal.SmoothTests
