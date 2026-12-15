module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
public import Mathlib.CategoryTheory.Sites.CoverLifting
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2, p. 23. The map of complexes induced by restriction. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

section Resolution
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesZeroMorphisms]
    {X : C} {Y : D} (I : InjectiveResolution X) (J : InjectiveResolution Y)

-- Only the target resolution needs to consist of injectives.
private theorem lift_resolution (e : F.obj X ⟶ Y) :
    let i := HomologicalComplex.singleObjXSelf (.up ℕ) 0 X
    let j := HomologicalComplex.singleObjXSelf (.up ℕ) 0 Y
    ∃ r : ∀ n, F.obj (I.cocomplex.X n) ⟶ J.cocomplex.X n,
      F.map (i.inv ≫ I.ι.f 0) ≫ r 0 = e ≫ j.inv ≫ J.ι.f 0 ∧
      ∀ n m, F.map (I.cocomplex.d n m) ≫ r m = r n ≫ J.cocomplex.d n m := by
  intro i j
  let L := (F.mapHomologicalComplex _).obj I.cocomplex
  let r₀ : L.X 0 ⟶ J.cocomplex.X 0 :=
    Injective.factorThru (F.map i.hom ≫ e ≫ j.inv ≫ J.ι.f 0) (F.map (I.ι.f 0))
  have h₀ : F.map (I.ι.f 0) ≫ r₀ = F.map i.hom ≫ e ≫ j.inv ≫ J.ι.f 0 :=
    Injective.comp_factorThru _ _
  have hz : F.map (I.ι.f 0) ≫ r₀ ≫ J.cocomplex.d 0 1 = 0 := by
    rw [← Category.assoc, h₀]
    simp only [Category.assoc, J.ι_f_zero_comp_complex_d, comp_zero]
  let r₁ : L.X 1 ⟶ J.cocomplex.X 1 :=
    (I.exact₀.map F).descToInjective (r₀ ≫ J.cocomplex.d 0 1) hz
  have h₁ : L.d 0 1 ≫ r₁ = r₀ ≫ J.cocomplex.d 0 1 :=
    (I.exact₀.map F).comp_descToInjective _ _
  have step (n : ℕ) (a : L.X n ⟶ J.cocomplex.X n) (b : L.X (n+1) ⟶ J.cocomplex.X (n+1))
      (w : L.d n (n+1) ≫ b = a ≫ J.cocomplex.d n (n+1)) :
      ∃ c : L.X (n+2) ⟶ J.cocomplex.X (n+2),
        L.d (n+1) (n+2) ≫ c = b ≫ J.cocomplex.d (n+1) (n+2) := by
    have hw : L.d n (n+1) ≫ b ≫ J.cocomplex.d (n+1) (n+2) = 0 := by
      rw [← Category.assoc, w, Category.assoc, HomologicalComplex.d_comp_d, comp_zero]
    exact ⟨_, ((I.exact_succ n).map F).comp_descToInjective _ hw⟩
  let r := CochainComplex.mkHom L J.cocomplex r₀ r₁ h₁ fun n ⟨a, b, w⟩ =>
    ⟨(step n a b w).choose, (step n a b w).choose_spec⟩
  refine ⟨r.f, ?_, fun n m => (r.comm n m).symm⟩
  change F.map _ ≫ r₀ = _
  rw [F.map_comp, Category.assoc, h₀, ← F.map_comp_assoc, i.inv_hom_id, F.map_id,
    Category.id_comp]

end Resolution

section Sheaves
variable {A : Type u} [CommRing A] {C : Type u} {D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [EssentiallySmall.{u} D]
    {P : GrothendieckTopology C} {Q : GrothendieckTopology D}
    (H : C ⥤ D) [H.IsContinuous P Q] [H.IsCocontinuous P Q]

private theorem sheafify (J : GrothendieckTopology D) : HasSheafify J (ModuleCat.{u} A) := by
  let K := (equivSmallModel.{u} D).inverse.inducedTopology J
  have : HasSheafify K (ModuleCat.{u} A) := by infer_instance
  exact (equivSmallModel.{u} D).hasSheafify J K _

/-- Restriction along a continuous and cocontinuous functor is exact. A map of
coefficients therefore extends after restriction to a map into a chosen injective
resolution, even if the restricted terms themselves are not injective. -/
public theorem restrict_resolution
    [HasZeroObject (Sheaf P (ModuleCat.{u} A))] [HasZeroObject (Sheaf Q (ModuleCat.{u} A))]
    {X : Sheaf Q (ModuleCat.{u} A)} {Y : Sheaf P (ModuleCat.{u} A)}
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (e : H.op ⋙ X.obj ⟶ Y.obj) :
    let ι := (HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ I.ι.f 0
    let ι' := (HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ J.ι.f 0
    ∃ r : ∀ n, H.op ⋙ (I.cocomplex.X n).obj ⟶ (J.cocomplex.X n).obj,
      Functor.whiskerLeft H.op ι.hom ≫ r 0 = e ≫ ι'.hom ∧
      ∀ n m, Functor.whiskerLeft H.op (I.cocomplex.d n m).hom ≫ r m =
        r n ≫ (J.cocomplex.d n m).hom := by
  have := sheafify (A := A) Q
  let F := H.sheafPushforwardContinuous (ModuleCat.{u} A) P Q
  have (w : Dᵒᵖ) : HasLimitsOfShape (StructuredArrow w H.op) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have : F.IsLeftAdjoint := (H.sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint
  have : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  obtain ⟨r, hr, hd⟩ := lift_resolution F I J ⟨e⟩
  exact ⟨fun n => (r n).hom, congrArg (fun f => f.hom) hr,
    fun n m => congrArg (fun f => f.hom) (hd n m)⟩

end Sheaves

section Sections
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth g] {N : Normalization G}
    {D : Type (u+1)} [Category.{u} D] {Q : GrothendieckTopology D}
    (H : PrismaticOpen N g ⥤ D)
    [HasZeroObject (Sheaf Q (ModuleCat.{u} A))]
    [HasZeroObject (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A))]
    {X : Sheaf Q (ModuleCat.{u} A)} (I : InjectiveResolution X)
    (J : InjectiveResolution (PrismaticOpen.structureModules g N))
    (K : CochainComplex (ModuleCat.{u} A) ℕ)
    (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)
    (r : ∀ n, H.op ⋙ (I.cocomplex.X n).obj ⟶ (J.cocomplex.X n).obj)

private def restrictedCone (n : ℕ) :
    (Functor.const _).obj (K.X n) ⟶ (J.cocomplex.X n).obj :=
  Functor.whiskerLeft H.op (η n) ≫ r n

private theorem restrictedCone_comm
    (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom)
    (hr : ∀ n m, Functor.whiskerLeft H.op (I.cocomplex.d n m).hom ≫ r m =
      r n ≫ (J.cocomplex.d n m).hom) (n m : ℕ) :
    (Functor.const _).map (K.d n m) ≫ restrictedCone H I J K η r m =
      restrictedCone H I J K η r n ≫ (J.cocomplex.d n m).hom := by
  apply NatTrans.ext
  funext s
  have e := NatTrans.congr_app (hd n m) (H.op.obj s)
  have e' := NatTrans.congr_app (hr n m) s
  simp only [restrictedCone, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.const_map_app] at e e' ⊢
  rw [← Category.assoc, e, Category.assoc, e', Category.assoc]

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. A cochain comparison on sheaves induces
the map from the large-site cones to sections over the top open by the
right Kan extension adjunction. Its evaluations recover the restricted cones. -/
public theorem restrict_sections
    (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom)
    (hr : ∀ n m, Functor.whiskerLeft H.op (I.cocomplex.d n m).hom ≫ r m =
      r n ≫ (J.cocomplex.d n m).hom) :
    let π := (PrismaticOpen.toOpens g N).op
    let F := PrismaticOpen.sectionsOnOpens g N
    letI := PrismaticOpen.sectionsOnOpens_preservesZero g N
    let L := ((F.mapHomologicalComplex _).obj J.cocomplex).asFunctor.obj (op ⊤)
    ∃ q : K ⟶ L, ∀ (n : ℕ) (s : PrismaticOpen N g), let M := (J.cocomplex.X n).obj
      q.f n ≫ (π.ran.obj M).map (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op ≫
        (π.ranCounit.app M).app (op s) = (η n).app (op (H.obj s)) ≫ (r n).app (op s) := by
  intro π F L
  let adj := π.ranAdjunction (ModuleCat.{u} A)
  let B n := (Functor.const Y.Opensᵒᵖ).obj (K.X n)
  let α n : B n ⟶ π.ran.obj (J.cocomplex.X n).obj :=
    adj.homEquiv _ _ (restrictedCone H I J K η r n)
  have comm (n m) : K.d n m ≫ (α m).app (op ⊤) = (α n).app (op ⊤) ≫ L.d n m :=
    NatTrans.congr_app (adj.homEquiv_naturality_left_square
      ((Functor.const Y.Opensᵒᵖ).map (K.d n m)) (restrictedCone H I J K η r m)
      (restrictedCone H I J K η r n) (J.cocomplex.d n m).hom
      (restrictedCone_comm H I J K η r hd hr n m)) (op ⊤)
  refine ⟨⟨fun n => (α n).app (op ⊤), fun n m _ => (comm n m).symm⟩, ?_⟩
  intro n s M
  have h := (α n).naturality (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op
  have h' : (α n).app (op ⊤) ≫ (π.ran.obj M).map
      (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op = (α n).app (op s.index.1.1.U) :=
    h.symm.trans (Category.id_comp _)
  have t := NatTrans.congr_app ((adj.homEquiv (B n) M).symm_apply_apply
    (restrictedCone H I J K η r n)) (op s)
  rw [Adjunction.homEquiv_symm_apply] at t
  let c := (π.ranCounit.app M).app (op s)
  exact (Category.assoc ((α n).app (op ⊤)) ((π.ran.obj M).map
    (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op) c).symm.trans
    ((congrArg (fun z => z ≫ c) h').trans t)

end Sections
end Masullo.ADIV.RelativeDiagonal.SmoothTests
