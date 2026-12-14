module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.Functor
import Masullo.GeneralBases.Sec5_Imports

/-! # Vanishing from two projections on a site -/

public section
noncomputable section
namespace Masullo.GlobalCris.FirstOrder
open CategoryTheory CategoryTheory.Limits Opposite
variable {C A : Type*} [Category* C] [Category* A] [Abelian A]
  {J : GrothendieckTopology C} [HasSheafify J A] (T : C ⥤ C)
  [∀ M : Cᵒᵖ ⥤ A, T.op.HasPointwiseRightKanExtension M]

local notation "upN" => ComplexShape.up ℕ

/-- Precompose with the endofunctor on thickenings, then sheafify. -/
private def pullOnSheaves : Sheaf J A ⥤ Sheaf J A :=
  sheafToPresheaf J _ ⋙ (Functor.whiskeringLeft _ _ _).obj T.op ⋙ presheafToSheaf J _

private local instance pullOnSheavesAdditive : (pullOnSheaves (J := J) (A := A) T).Additive := by
  unfold pullOnSheaves
  infer_instance

private theorem pull_preserves_homology [T.IsCocontinuous J J] : (pullOnSheaves (J := J) (A := A) T).PreservesHomology := by
  let adj := (T.op.ranAdjunction A).comp (sheafificationAdjunction J A)
  have e : pullOnSheaves (J := J) (A := A) T ⊣ T.sheafPushforwardCocontinuous A J J :=
    adj.restrictFullyFaithful (fullyFaithfulSheafToPresheaf J A) (Functor.FullyFaithful.id (Sheaf J A))
      (Iso.refl _) (T.sheafPushforwardCocontinuousCompSheafToPresheafIso A J J).symm
  have := e.isLeftAdjoint
  have : PreservesFiniteLimits (pullOnSheaves (J := J) (A := A) T) := by unfold pullOnSheaves; infer_instance
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels (pullOnSheaves (J := J) (A := A) T)

private def facePull (s : T ⟶ 𝟭 _) : 𝟭 (Sheaf J A) ⟶ (pullOnSheaves (J := J) (A := A) T) where
  app E := ⟨Functor.whiskerRight (NatTrans.op s) E.obj ≫ toSheafify J (T.op ⋙ E.obj)⟩
  naturality {E G} f := by
    apply Sheaf.hom_ext
    change f.hom ≫ Functor.whiskerRight (NatTrans.op s) G.obj ≫ _ =
      (Functor.whiskerRight (NatTrans.op s) E.obj ≫ _) ≫ sheafifyMap J (Functor.whiskerLeft T.op f.hom)
    rw [Category.assoc, ← toSheafify_naturality]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    ext X : 2
    exact (f.hom.naturality _).symm

private def pullRetract {E : Sheaf J A} (r : T.op ⋙ E.obj ⟶ E.obj) : (pullOnSheaves (J := J) (A := A) T).obj E ⟶ E :=
  ⟨sheafifyLift J r E.property⟩

private theorem facePull_comp {E : Sheaf J A} (s : T ⟶ 𝟭 _) (r : T.op ⋙ E.obj ⟶ E.obj) :
    ((facePull (J := J) (A := A) T s).app E ≫ pullRetract T r).hom = Functor.whiskerRight (NatTrans.op s) E.obj ≫ r := by
  change (_ ≫ toSheafify J _) ≫ sheafifyLift J r E.property = _
  rw [Category.assoc, toSheafify_sheafifyLift]

private theorem lift_pull {E : Sheaf J A} (I : InjectiveResolution E) [T.IsCocontinuous J J]
    (r : (pullOnSheaves (J := J) (A := A) T).obj E ⟶ E) :
    ∃ b : ((pullOnSheaves (J := J) (A := A) T).mapHomologicalComplex upN).obj I.cocomplex ⟶ I.cocomplex,
      (pullOnSheaves (J := J) (A := A) T).map (I.ι.f 0) ≫ b.f 0 = r ≫ I.ι.f 0 := by
  have := pull_preserves_homology (J := J) (A := A) T
  let K := ((pullOnSheaves (J := J) (A := A) T).mapHomologicalComplex upN).obj I.cocomplex
  let a := (pullOnSheaves (J := J) (A := A) T).map (I.ι.f 0)
  have ha : a ≫ K.d 0 1 = 0 :=
    ((pullOnSheaves (J := J) (A := A) T).map_comp _ _).symm.trans
      ((congrArg (pullOnSheaves (J := J) (A := A) T).map I.ι_f_zero_comp_complex_d).trans ((pullOnSheaves (J := J) (A := A) T).map_zero _ _))
  have e₀ : (ShortComplex.mk a (K.d 0 1) ha).Exact := I.exact₀.map (pullOnSheaves (J := J) (A := A) T)
  have em (n : ℕ) : (K.sc' n (n+1) (n+2)).Exact := (I.exact_succ n).map (pullOnSheaves (J := J) (A := A) T)
  let g₀ := Injective.factorThru (r ≫ I.ι.f 0) a
  have comm₀ : a ≫ g₀ = r ≫ I.ι.f 0 := Injective.comp_factorThru _ _
  have kill₀ : a ≫ (g₀ ≫ I.cocomplex.d 0 1) = 0 := by
    rw [← Category.assoc, comm₀, Category.assoc, I.ι_f_zero_comp_complex_d, comp_zero]
  let g₁ := e₀.descToInjective _ kill₀
  refine ⟨CochainComplex.mkHom K I.cocomplex g₀ g₁ (e₀.comp_descToInjective _ kill₀)
    (fun n ⟨f, f', w⟩ ↦ ?_), comm₀⟩
  have kill : K.d n (n+1) ≫ (f' ≫ I.cocomplex.d (n+1) (n+2)) = 0 := by
    rw [← Category.assoc, w, Category.assoc, HomologicalComplex.d_comp_d, comp_zero]
  exact ⟨(em n).descToInjective _ kill, (em n).comp_descToInjective _ kill⟩

/-- Two natural sections give the same map on global sections term by term.
If a morphism out of their pullback distinguishes them by the identity and zero,
lifting that morphism to a resolution makes the identity act as zero on cohomology. -/
theorem derived_vanishing_of_faces [T.IsCocontinuous J J] {E : Sheaf J A}
    (s t : T ⟶ 𝟭 _) (r : T.op ⋙ E.obj ⟶ E.obj)
    (hs : Functor.whiskerRight (NatTrans.op s) E.obj ≫ r = 𝟙 E.obj)
    (ht : Functor.whiskerRight (NatTrans.op t) E.obj ≫ r = 0)
    {V : Type*} [Category* V] [Abelian V] (P : Sheaf J A ⥤ V) [P.Additive]
    (hface : ∀ (M N : Sheaf J A) (q : T.op ⋙ M.obj ⟶ N.obj) (a b : M ⟶ N),
      a.hom = Functor.whiskerRight (NatTrans.op s) M.obj ≫ q →
      b.hom = Functor.whiskerRight (NatTrans.op t) M.obj ≫ q → P.map a = P.map b)
    (I : InjectiveResolution E) (i : ℕ) :
    IsZero (((P.mapHomologicalComplex upN).obj I.cocomplex).homology i) := by
  obtain ⟨b, hb⟩ := lift_pull T I (pullRetract T r)
  let K := ((pullOnSheaves (J := J) (A := A) T).mapHomologicalComplex upN).obj I.cocomplex
  let σ (v : T ⟶ 𝟭 _) : I.cocomplex ⟶ K :=
    { f := fun n ↦ (facePull (J := J) (A := A) T v).app (I.cocomplex.X n)
      comm' := fun n m _ ↦ ((facePull (J := J) (A := A) T v).naturality (I.cocomplex.d n m)).symm }
  have comm (v : T ⟶ 𝟭 _) : I.ι.f 0 ≫ ((σ v) ≫ b).f 0 =
      ((facePull (J := J) (A := A) T v).app E ≫ pullRetract T r) ≫ I.ι.f 0 := by
    change I.ι.f 0 ≫ (facePull (J := J) (A := A) T v).app _ ≫ b.f 0 = _
    have hn : I.ι.f 0 ≫ (facePull (J := J) (A := A) T v).app _ = (facePull (J := J) (A := A) T v).app E ≫ (pullOnSheaves (J := J) (A := A) T).map (I.ι.f 0) :=
      (facePull (J := J) (A := A) T v).naturality _
    rw [← Category.assoc, hn, Category.assoc, hb, Category.assoc]
  have h₁ : (facePull (J := J) (A := A) T s).app E ≫ pullRetract T r = 𝟙 E :=
    Sheaf.hom_ext ((facePull_comp T s r).trans hs)
  have h₀ : (facePull (J := J) (A := A) T t).app E ≫ pullRetract T r = 0 :=
    Sheaf.hom_ext ((facePull_comp T t r).trans ht)
  let k := σ s ≫ b - σ t ≫ b
  have h : Homotopy k (𝟙 I.cocomplex) := by
    apply InjectiveResolution.descHomotopy (𝟙 E)
    · rw [(CochainComplex.single₀ _).map_id, Category.id_comp]
      apply HomologicalComplex.from_single_hom_ext
      change I.ι.f 0 ≫ (((σ s) ≫ b).f 0 - ((σ t) ≫ b).f 0) = _
      rw [Preadditive.comp_sub, comm, comm, h₁, h₀]
      change 𝟙 E ≫ I.ι.f 0 - (0 : E ⟶ E) ≫ I.ι.f 0 = _
      erw [Category.id_comp, zero_comp, sub_zero]
    · rw [(CochainComplex.single₀ _).map_id, Category.id_comp, Category.comp_id]
  let γ := P.mapHomologicalComplex upN
  have he : γ.map (σ s) = γ.map (σ t) := by
    apply HomologicalComplex.hom_ext
    exact fun n ↦ hface (I.cocomplex.X n) _ (toSheafify J _) _ _ rfl rfl
  have hk : γ.map k = 0 := by
    dsimp only [k]
    rw [γ.map_sub, γ.map_comp, γ.map_comp, he, sub_self]
  have hh := (P.mapHomotopy h).homologyMap_eq i
  rw [show P.mapHomologicalComplex upN = γ from rfl, hk, γ.map_id,
    HomologicalComplex.homologyMap_zero, HomologicalComplex.homologyMap_id] at hh
  exact (IsZero.iff_id_eq_zero _).mpr hh.symm


end Masullo.GlobalCris.FirstOrder
