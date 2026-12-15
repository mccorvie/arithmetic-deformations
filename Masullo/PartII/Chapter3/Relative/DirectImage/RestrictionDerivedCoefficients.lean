module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedCharts
public import Masullo.PartII.Chapter3.Relative.DirectImage.Sites
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedVanishing
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedFibre
import Masullo.PartII.Chapter3.Relative.DirectImage.Small
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. Evaluating the large-site resolution on the
entire affine schemes gives a resolution in the ordinary diagram category. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u


namespace ChartDiagram

section
-- Degree zero is a preserved kernel. In positive degrees exactness can
-- be tested after evaluation at each individual chart, as in §3.

private def mkInjectiveResolution {E : Type*} [Category* E] [Abelian E] {Z : E}
    (K : CochainComplex E ℕ) (hInj : ∀ n, Injective (K.X n))
    (ι₀ : Z ⟶ K.X 0) (hι₀ : ι₀ ≫ K.d 0 1 = 0)
    (hKer : IsLimit (KernelFork.ofι ι₀ hι₀))
    (hEx : ∀ n : ℕ, K.ExactAt (n + 1)) :
    InjectiveResolution Z where
  cocomplex := K
  injective := hInj
  ι := HomologicalComplex.mkHomFromSingle ι₀ (fun k hk => by
    obtain rfl : k = 1 := hk.symm.trans (zero_add 1)
    exact hι₀)
  quasiIso := by
    refine ⟨fun n => ?_⟩
    cases n with
    | zero =>
      rw [quasiIsoAt_iff_isIso_homologyMap]
      let ι : (CochainComplex.single₀ E).obj Z ⟶ K :=
        HomologicalComplex.mkHomFromSingle ι₀ (fun k hk => by
          obtain rfl : k = 1 := hk.symm.trans (zero_add 1)
          exact hι₀)
      have hcyc : HomologicalComplex.cyclesMap ι 0 =
          (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 Z).hom ≫
            (IsLimit.conePointUniqueUpToIso hKer (K.cyclesIsKernel 0 1 (by simp))).hom := by
        refine Fork.IsLimit.hom_ext (K.cyclesIsKernel 0 1 (by simp)) ?_
        change HomologicalComplex.cyclesMap ι 0 ≫ K.iCycles 0 = _
        rw [HomologicalComplex.cyclesMap_i, Category.assoc]
        have hfac := IsLimit.conePointUniqueUpToIso_hom_comp hKer
          (K.cyclesIsKernel 0 1 (by simp)) WalkingParallelPair.zero
        dsimp [KernelFork.ofι] at hfac
        change _ = _ ≫ _ ≫ K.iCycles 0
        rw [hfac]
        dsimp [ι]
        rw [HomologicalComplex.mkHomFromSingle_f]
        have hself : (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 Z).hom =
            ((CochainComplex.single₀ E).obj Z).iCycles 0 ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 Z).hom :=
          HomologicalComplex.singleObjCyclesSelfIso_hom (ComplexShape.up ℕ) 0 Z
        rw [hself, Category.assoc]
      have hIsoCyc : IsIso (HomologicalComplex.cyclesMap ι 0) := by
        rw [hcyc]
        infer_instance
      have hcomm := HomologicalComplex.homologyπ_naturality ι 0
      have h1 : IsIso (((CochainComplex.single₀ E).obj Z).homologyπ 0) := by
        have h := HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom (ComplexShape.up ℕ) 0 Z
        have : (((CochainComplex.single₀ E).obj Z).homologyπ 0) =
            (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 Z).hom ≫
              (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 Z).inv := by
          rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [this]
        infer_instance
      have h2 : IsIso (K.homologyπ 0) := (K.isoHomologyπ₀).isIso_hom
      have h3 : IsIso (((CochainComplex.single₀ E).obj Z).homologyπ 0 ≫
          HomologicalComplex.homologyMap ι 0) := by
        rw [hcomm]
        infer_instance
      exact IsIso.of_isIso_comp_left (((CochainComplex.single₀ E).obj Z).homologyπ 0)
        (HomologicalComplex.homologyMap ι 0)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt _ (n + 1) (CochainComplex.exactAt_succ_single_obj _ _)]
      exact hEx n

private theorem functor_shortComplex_exact_of_eval
    {J D : Type*} [Category* J] [Category* D] [Abelian D]
    (S : ShortComplex (J ⥤ D))
    (h : ∀ j : J, (S.map ((evaluation J D).obj j)).Exact) :
    S.Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  have happ : ∀ j : J, Epi ((kernel.lift S.g S.f S.zero).app j) := by
    intro j
    have hj := (ShortComplex.exact_iff_epi_kernel_lift _).1 (h j)
    let E := (evaluation J D).obj j
    have heq : kernel.lift (S.map E).g (S.map E).f (S.map E).zero =
        E.map (kernel.lift S.g S.f S.zero) ≫ kernelComparison S.g E := by
      refine equalizer.hom_ext ?_
      change kernel.lift (E.map S.g) (E.map S.f) (S.map E).zero ≫ kernel.ι (E.map S.g) =
        (E.map (kernel.lift S.g S.f S.zero) ≫ kernelComparison S.g E) ≫ kernel.ι (E.map S.g)
      rw [kernel.lift_ι, Category.assoc, kernelComparison_comp_ι, ← E.map_comp, kernel.lift_ι]
    rw [heq] at hj
    have hcomp : Epi ((E.map (kernel.lift S.g S.f S.zero) ≫ kernelComparison S.g E) ≫
        inv (kernelComparison S.g E)) := epi_comp _ _
    rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hcomp
  exact NatTrans.epi_of_epi_app _

end

section
variable {A : Type u} [CommRing A] {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]
    {P : GrothendieckTopology C} [HasSheafify P (ModuleCat.{u} A)]
    [HasZeroObject (Sheaf P (ModuleCat.{u} A))]
    {X : Sheaf P (ModuleCat.{u} A)} (I : InjectiveResolution X)
open HomologicalComplex

private theorem chart_vanishing (R : CommRingCat.{u}) (B : (Spec R).Opens ⥤ C)
    [B.IsContinuous (Opens.grothendieckTopology (Spec R)) P]
    [B.IsCocontinuous (Opens.grothendieckTopology (Spec R)) P]
    (hB : ∀ M : Cᵒᵖ ⥤ ModuleCat.{u} A, [Injective M] → Injective (B.op ⋙ M))
    (e : ∀ V, X.obj.obj (op (B.obj V)) ≃+ ((Spec R).presheaf.obj (op V)))
    (he : ∀ {U V} (l : U ⟶ V) (x : X.obj.obj (op (B.obj V))),
      e U (X.obj.map (B.map l).op x) = ((Spec R).presheaf.map l.op).hom (e V x))
    (n : ℕ) :
    let U := sheafToPresheaf P (ModuleCat.{u} A) ⋙ (evaluation _ _).obj (op (B.obj ⊤))
    IsZero (((U.mapHomologicalComplex _).obj I.cocomplex).homology (n + 1)) := by
  let D := Opens.grothendieckTopology (Spec R)
  let F := B.sheafPushforwardContinuous (ModuleCat.{u} A) D P
  have (w : Cᵒᵖ) : HasLimitsOfShape (StructuredArrow w B.op) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have : F.IsLeftAdjoint := (B.sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint
  have : F.Additive := ⟨by intros; rfl⟩
  have hi (m : ℕ) : Injective (F.obj (I.cocomplex.X m)) := by
    have : Injective (I.cocomplex.X m).obj :=
      (sheafificationAdjunction P (ModuleCat.{u} A)).map_injective _ (I.injective m)
    exact (sheafificationAdjunction D (ModuleCat.{u} A)).injective_of_map_injective _ (@hB _ this)
  let J : InjectiveResolution (F.obj X) :=
    { cocomplex := (F.mapHomologicalComplex _).obj I.cocomplex
      ι := (singleMapHomologicalComplex F (.up ℕ) 0).inv.app X ≫ (F.mapHomologicalComplex _).map I.ι
      injective := hi }
  refine affine_vanishing R (F.obj X) (NatIso.ofComponents
    (fun V => (e V.unop).toAddCommGrpIso) ?_) J n
  intro V U l
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => he l.unop x)

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}


/-- Paper: Complete Theorem II.3.5.1.2, p. 187. On the ordinary diagram of finite smooth
charts, evaluation at the entire affine scheme gives an injective resolution
of the coefficients, with the original degree-zero map. -/
public theorem whole_resolution (T : SmoothSite g N) :
    letI := T.category
    letI := charts g
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O),
    let U := sheafToPresheaf T.topology (ModuleCat.{u} A) ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (whole T)
    ∃ J : InjectiveResolution (U.obj O), J.cocomplex = (U.mapHomologicalComplex _).obj I.cocomplex := by
  let := T.category
  let := charts g
  intro z O I U
  have := small T
  let P := (equivSmallModel.{u} (SmoothOpen g N)).inverse.inducedTopology T.topology
  have : HasSheafify P (ModuleCat.{u} A) := by infer_instance
  have : HasSheafify T.topology (ModuleCat.{u} A) :=
    (equivSmallModel.{u} (SmoothOpen g N)).hasSheafify T.topology P _
  let adj := ((whole_adjunction T).some.whiskerLeft (ModuleCat.{u} A)).comp
    (sheafificationAdjunction T.topology (ModuleCat.{u} A))
  let K := (U.mapHomologicalComplex _).obj I.cocomplex
  have hInj (n : ℕ) : Injective (K.X n) := adj.map_injective _ (I.injective n)
  have hι : U.map (I.ι.f 0) ≫ K.d 0 1 = 0 := by
    change U.map (I.ι.f 0) ≫ U.map (I.cocomplex.d 0 1) = 0
    rw [← Functor.map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero]
  have : PreservesLimitsOfSize.{0, 0} U := adj.rightAdjoint_preservesLimits
  have hk : IsLimit (KernelFork.ofι (U.map (I.ι.f 0)) hι) :=
    isLimitForkMapOfIsLimit' U I.ι_f_zero_comp_complex_d I.isLimitKernelFork
  refine ⟨mkInjectiveResolution K hInj _ hι hk ?_, rfl⟩
  intro n
  rw [HomologicalComplex.exactAt_iff' K n (n + 1) (n + 2) (by simp) (by simp)]
  refine functor_shortComplex_exact_of_eval _ fun x => ?_
  let W := U ⋙ (evaluation _ _).obj x
  let D := (W.mapHomologicalComplex _).obj I.cocomplex
  change (D.sc' n (n + 1) (n + 2)).Exact
  rw [← HomologicalComplex.exactAt_iff' D n (n + 1) (n + 2) (by simp) (by simp),
    HomologicalComplex.exactAt_iff_isZero_homology]
  obtain ⟨B, he, hc, hk, hB, e, hres⟩ := ChartFibre.smooth_fibre T ((whole T).obj x).unop
  have h := chart_vanishing I _ B hB e hres n
  rw [he] at h
  exact h

end ChartDiagram
end Masullo.ADIV.RelativeDiagonal.SmoothTests
