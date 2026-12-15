module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Support
public import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Derived
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import StacksFrontier.Homology.Injectives.DerivedCategory.DerivedLimit
import StacksFrontier.Homology.DerivedIndexing.Extend
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. The derived simplex limit on a
short exact sequence. As in the change of generators calculation, both
inclusions of simplex blocks induce the same map on derived limits. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard charts simplex_add
universe u
local notation "Δ" => SimplexCategory
open ComplexShape (embeddingUpNat)

variable {A : Type u} [CommRing A]
open DerivedCategory Stacks.Injectives

section
variable [IsGrothendieckAbelian.{u} (Δ ⥤ ModuleCat.{u} A)]
    [hl : (lim (J := Δ) (C := ModuleCat.{u} A)).Additive]
    (R : DerivedCategory (Δ ⥤ ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A))
    (η : (lim (J := Δ) (C := ModuleCat.{u} A)).mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ R)

private theorem same_legs
    (hi : ∀ K : CochainComplex (Δ ⥤ ModuleCat.{u} A) ℤ, K.IsKInjective → IsIso (η.app K))
    (D : Δ ⥤ Δ) (α β : 𝟭 Δ ⟶ D) (X : Δ ⥤ ModuleCat.{u} A) :
    R.map ((singleFunctor _ 0).map (Functor.whiskerRight α X)) =
      R.map ((singleFunctor _ 0).map (Functor.whiskerRight β X)) := by
  let L := lim (J := Δ) (C := ModuleCat.{u} A)
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj D
  let S := CochainComplex.singleFunctor (Δ ⥤ ModuleCat.{u} A) 0
  obtain ⟨K, p, hK, hp⟩ := exists_kInjective_resolution_of_grothendieck (S.obj X)
  let t (a : 𝟭 Δ ⟶ D) : K ⟶ (W.mapHomologicalComplex _).obj K :=
    { f n := Functor.whiskerRight a (K.X n)
      comm' n m _ := NatTrans.ext (funext fun i => (K.d n m).naturality (a.app i)) }
  let q := (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).inv.app X ≫
    (W.mapHomologicalComplex _).map p
  have : QuasiIso q := by dsimp only [q]; infer_instance
  have ht (a : 𝟭 Δ ⟶ D) : S.map (Functor.whiskerRight a X) ≫ q = p ≫ t a := by
    apply HomologicalComplex.from_single_hom_ext
    ext1 j
    change X.map (a.app j) ≫ 𝟙 _ ≫ (p.f 0).app (D.obj j) =
      (p.f 0).app j ≫ (K.X 0).map (a.app j)
    rw [Category.id_comp]
    exact (p.f 0).naturality (a.app j)
  have he : (L.mapHomologicalComplex _).map (t α) = (L.mapHomologicalComplex _).map (t β) := by
    ext1 n
    apply limit.hom_ext
    intro j
    change limMap (Functor.whiskerRight α (K.X n)) ≫ _ =
      limMap (Functor.whiskerRight β (K.X n)) ≫ _
    erw [limMap_π, limMap_π]
    exact (limit.w (K.X n) (α.app j)).trans (limit.w (K.X n) (β.app j)).symm
  have := hi K hK
  have he' : R.map (Q.map (t α)) = R.map (Q.map (t β)) := by
    apply (cancel_epi (η.app K)).mp
    rw [← dsimp% η.naturality (t α), ← dsimp% η.naturality (t β), he]
  apply (cancel_mono (R.map (Q.map q))).mp
  change R.map (Q.map (S.map _)) ≫ _ = R.map (Q.map (S.map _)) ≫ _
  rw [← R.map_comp, ← R.map_comp, ← Q.map_comp, ← Q.map_comp, ht, ht, Q.map_comp, Q.map_comp,
    R.map_comp, R.map_comp, he']


end

variable {P Q' : (Δ ⥤ ModuleCat.{u} A)}

/-- A two-sided inverse up to the simplex block homotopies used in
the generator invariance proof. -/
@[expose] public def HasBlockInverse (a : P ⟶ Q') : Prop :=
  ∃ b : Q' ⟶ P, BlockHomotopic (a ≫ b) (𝟙 P) ∧ BlockHomotopic (b ≫ a) (𝟙 Q')

private theorem block_iso {C : Type*} [Category* C] (L : (Δ ⥤ ModuleCat.{u} A) ⥤ C)
    (hL : ∀ (D : Δ ⥤ Δ) (α β : 𝟭 Δ ⟶ D) (M : Δ ⥤ ModuleCat.{u} A),
      L.map (Functor.whiskerRight α M) = L.map (Functor.whiskerRight β M))
    (a : P ⟶ Q') (b : Q' ⟶ P) (hab : BlockHomotopic (a ≫ b) (𝟙 P))
    (hba : BlockHomotopic (b ≫ a) (𝟙 Q')) : IsIso (L.map a) := by
  have h {M : Δ ⥤ ModuleCat.{u} A} {f : M ⟶ M} (hf : BlockHomotopic f (𝟙 M)) :
      L.map f = 𝟙 _ := by
    obtain ⟨D, α, β, t, rfl, e⟩ := hf
    rw [L.map_comp, hL D α β, ← L.map_comp, ← e]
    exact L.map_id M
  exact ⟨L.map b, (L.map_comp a b).symm.trans (h hab), (L.map_comp b a).symm.trans (h hba)⟩

private def singleIso (C : Type*) [Category* C] [Abelian C] :
    single C (.up ℕ) 0 ⋙ embeddingUpNat.extendFunctor C ≅ single C (.up ℤ) 0 := by
  refine NatIso.ofComponents (fun X => extendSingleIso embeddingUpNat X 0 0 rfl) ?_
  intro X Y f
  apply to_single_hom_ext
  change (extendMap _ embeddingUpNat ≫ _).f _ = _
  rw [comp_f, comp_f, extendMap_f _ embeddingUpNat (i := 0) (i' := 0) rfl]
  simp only [extendSingleIso_hom_f, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

/-- Realize cosimplicial modules by their derived limit. This detects
quasi-isomorphisms of the ordinary limits between termwise injective
complexes, inverts block homotopy equivalences, and compares short exact
sequences in the derived category. -/
public theorem realization (A : Type u) [CommRing A] :
    let L := lim (J := Δ) (C := ModuleCat.{u} A)
    letI : L.Additive := Functor.additive_of_preserves_binary_products L
    ∃ F : CochainComplex (Δ ⥤ ModuleCat.{u} A) ℕ ⥤ DerivedCategory (ModuleCat.{u} A), F.Additive ∧
      (∀ {X Y : (Δ ⥤ ModuleCat.{u} A)} (a : X ⟶ Y), HasBlockInverse a →
        IsIso (F.map ((single (Δ ⥤ ModuleCat.{u} A) (.up ℕ) 0).map a))) ∧
      (∀ {X Y : CochainComplex (Δ ⥤ ModuleCat.{u} A) ℕ} (f : X ⟶ Y), QuasiIso f → IsIso (F.map f)) ∧
      (∀ {X Y : CochainComplex (Δ ⥤ ModuleCat.{u} A) ℕ} (f : X ⟶ Y), (∀ n, Injective (X.X n)) →
        (∀ n, Injective (Y.X n)) → IsIso (F.map f) →
          QuasiIso ((L.mapHomologicalComplex _).map f)) ∧
      (∀ {S T : ShortComplex (CochainComplex (Δ ⥤ ModuleCat.{u} A) ℕ)} (φ : S ⟶ T),
        S.ShortExact → T.ShortExact → IsIso (F.map φ.τ₂) → IsIso (F.map φ.τ₃) →
          IsIso (F.map φ.τ₁)) := by
  intro L
  let : L.Additive := Functor.additive_of_preserves_binary_products L
  let : AB5OfSize.{u,u} (Δ ⥤ ModuleCat.{u} A) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (Δ ⥤ ModuleCat.{u} A) := HasSeparator.of_equivalence
    ((opOpEquivalence Δ).congrLeft (E := ModuleCat.{u} A))
  let : IsGrothendieckAbelian.{u} (Δ ⥤ ModuleCat.{u} A) := {}
  obtain ⟨R, hs, ht, η, hi⟩ := derived_exists.{u} L
  let F := embeddingUpNat.extendFunctor (Δ ⥤ ModuleCat.{u} A) ⋙ Q ⋙ R
  refine ⟨F, inferInstance, ?_, ?_, ?_, ?_⟩
  · rintro X Y a ⟨b, hab, hba⟩
    let e := Functor.isoWhiskerRight (singleIso (Δ ⥤ ModuleCat.{u} A)) (Q ⋙ R)
    exact (NatIso.isIso_map_iff e a).mpr
      (block_iso (singleFunctor (Δ ⥤ ModuleCat.{u} A) 0 ⋙ R) (same_legs R η hi) a b hab hba)
  · intro X Y f hf
    have := (quasiIso_extendMap_iff f embeddingUpNat).mpr hf
    exact R.map_isIso (Q.map (extendMap f embeddingUpNat))
  · intro X Y f hx hy hf
    have := hi (X.extend embeddingUpNat) inferInstance
    have := hi (Y.extend embeddingUpNat) inferInstance
    have h : IsIso (Q.map ((L.mapHomologicalComplex _).map (extendMap f embeddingUpNat))) := by
      rw [← isIso_comp_right_iff _ (η.app (Y.extend embeddingUpNat)),
        dsimp% η.naturality (extendMap f embeddingUpNat)]
      exact IsIso.comp_isIso' inferInstance hf
    exact (isIso_chartQ_map_iff _).mp ((NatIso.isIso_map_iff
      (Functor.isoWhiskerRight (Stacks.DerivedIndexing.mapExtendNatIsoSymm L embeddingUpNat) Q)
      f).mp h)
  · intro S T φ hS hT h₂ h₃
    let m := (embeddingUpNat.extendFunctor (Δ ⥤ ModuleCat.{u} A)).mapShortComplex.map φ
    exact Pretriangulated.isIso₁_of_isIso₂₃
      (R.mapTriangle.map (triangleOfSES.map (extend_exact hS) (extend_exact hT) m))
      (R.map_distinguished _ (triangleOfSES_distinguished (extend_exact hS)))
      (R.map_distinguished _ (triangleOfSES_distinguished (extend_exact hT))) h₂ h₃

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
