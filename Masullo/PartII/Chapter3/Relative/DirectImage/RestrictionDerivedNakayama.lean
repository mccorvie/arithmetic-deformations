module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion
public import Mathlib.Algebra.Category.ModuleCat.AB
import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion_Imports
public import StacksFrontier.Homology.DerivedComplete
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Derived Nakayama for the actual map. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
universe u v

open CategoryTheory.Pretriangulated CochainComplex
variable {A : Type u} [CommRing A]

-- The telescope of an invertible scalar has a section in the kernel,
-- whose zeroth component is the identity.
private theorem zero_of_complete (M : DerivedCategory (ModuleCat.{u} A)) (x : A)
    (hc : IsDerivedCompleteAt M x) (hi : IsIso (x • 𝟙 M)) : IsZero M := by
  let e := asIso (x • 𝟙 M)
  let f : ℕ → End M := fun n => (End.of e.inv) ^ n
  let p := Pi.lift (fun n => (f n).asHom)
  have hp : p ≫ oneSubSmulShift M x = 0 := by
    apply Pi.hom_ext
    intro n
    dsimp only [p]
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Pi.lift_comp_π, Pi.lift_comp_π, zero_comp, sub_eq_zero]
    have h : (f (n + 1)).asHom = (f n).asHom ≫ e.inv := by
      dsimp only [f]
      rw [pow_succ']
      rfl
    rw [h, ← Linear.comp_smul]
    have he : x • e.inv = 𝟙 M := by
      have j : e.inv ≫ (x • 𝟙 M) = 𝟙 M := e.inv_hom_id
      rwa [Linear.comp_smul, Category.comp_id] at j
    rw [he, Category.comp_id]
  have : IsIso (oneSubSmulShift M x) := hc
  have he : p = 0 := (cancel_mono (oneSubSmulShift M x)).mp (hp.trans zero_comp.symm)
  rw [IsZero.iff_id_eq_zero]
  have h₀ := Pi.lift_comp_π (fun n => (f n).asHom) 0
  change p ≫ _ = 𝟙 M at h₀
  rw [he, zero_comp] at h₀
  exact h₀.symm

open scoped Pointwise
open CochainComplex.DerivedExtensionScalars

-- The same quotient presentation as in §3.2.5, now used on the cone of
-- the comparison. A termwise flat representative makes the regular
-- generator sequence short exact before passing to the derived category.
private theorem scalar_iso (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hf : ∀ i, Module.Flat A (P.X i))
    (hz : let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
      IsZero (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj P))) :
    IsIso (s • 𝟙 (DerivedCategory.Q.obj P)) := by
  let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
  let V := F ⋙ U
  let η := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit
  let q (L : ModuleCat.{u} A) : V.obj L ≃ₗ[A] L ⧸ (I • (⊤ : Submodule A L)) :=
    TensorProduct.quotTensorEquivQuotSMul L I
  have hq (L : ModuleCat.{u} A) (x : L) :
      q L (η.app L x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  have hker (L : ModuleCat.{u} A) (x : L) : η.app L x = 0 ↔ x ∈ s • (⊤ : Submodule A L) := by
    rw [← (q L).map_eq_zero_iff, hq, Submodule.Quotient.mk_eq_zero, hs,
      Submodule.ideal_span_singleton_smul]
  have hepi (L : ModuleCat.{u} A) : Epi (η.app L) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q L z)
    exact ⟨x, (q L).injective ((hq L x).trans hx)⟩
  let ρ : P ⟶ (V.mapHomologicalComplex (.up ℤ)).obj P :=
    { f n := η.app (P.X n)
      comm' _ _ _ := (η.naturality _).symm }
  let T := (F.mapHomologicalComplex (.up ℤ)).obj P
  have hz' : IsZero (DerivedCategory.Q.obj ((V.mapHomologicalComplex _).obj P)) := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro i
    have h₁ : IsZero (T.homology i) :=
      ((DerivedCategory.homologyFunctor _ i).map_isZero hz).of_iso
        ((DerivedCategory.homologyFunctorFactors _ i).app T).symm
    let e : ((V.mapHomologicalComplex _).obj P).homology i ≅ U.obj (T.homology i) :=
      (T.sc i).mapHomologyIso U
    exact (U.map_isZero h₁).of_iso (((DerivedCategory.homologyFunctorFactors _ i).app _) ≪≫ e)
  rcases hr with rfl | hr
  · have (n : ℤ) : IsIso (ρ.f n) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (ModuleCat.epi_iff_surjective _).mp (hepi _)⟩
      intro x hx
      simpa only [zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] using (hker _ x).mp hx
    have : IsIso ρ := HomologicalComplex.Hom.isIso_of_components _
    have h₀ := hz'.of_iso (DerivedCategory.Q.mapIso (asIso ρ))
    rw [IsZero.iff_id_eq_zero] at h₀
    rw [zero_smul, ← h₀]
    infer_instance
  · let S := ShortComplex.mk (s • 𝟙 P) ρ (by
      ext n x
      exact (hker (P.X n) _).mpr ⟨x, trivial, rfl⟩)
    have hS : S.ShortExact := by
      apply HomologicalComplex.shortExact_of_degreewise_shortExact
      intro n
      have hreg : IsSMulRegular (P.X n) s :=
        Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all s)).mpr hr)
      refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hreg) (hepi _)
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, _, hy⟩ := (hker _ x).mp hx
      exact ⟨y, hy⟩
    have ht := DerivedCategory.triangleOfSES_distinguished hS
    have he : IsIso (DerivedCategory.Q.map (s • 𝟙 P)) :=
      (Triangle.isZero₃_iff_isIso₁ _ ht).mp hz'
    rwa [Functor.map_smul, DerivedCategory.Q.map_id] at he

private theorem zero_of_reduction {G : GlobalPrism A} (N : Normalization G)
    (M : DerivedCategory (ModuleCat.{u} A)) (hc : IsDerivedComplete G.I M)
    (hz : IsZero ((derivedReduction G).obj M)) : IsZero M := by
  obtain ⟨s, hs, hr⟩ : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with h | ⟨s, hr, hs⟩
    · exact ⟨0, h.trans Ideal.span_singleton_zero.symm, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr hr⟩
  have hsI : s ∈ G.I := hs ▸ Ideal.subset_span (Set.mem_singleton s)
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u}
    (DerivedCategory.Q.objPreimage M)
  let e : DerivedCategory.Q.obj P ≅ M :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso M
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)
  have hi := D.comparison_isIso_of_kFlat P hP
  have := scalar_iso G.I s hs hr P hf
    (hz.of_iso (D.functor.mapIso e.symm ≪≫ @asIso _ _ _ _ (D.comparison.app P) hi).symm)
  apply zero_of_complete M s (hc s hsI)
  rw [← isIso_comp_left_iff e.hom, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp e.hom, ← Linear.smul_comp]
  infer_instance

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Derived reduction detects the specified
comparison of derived complete complexes over the normalized base. -/
public theorem quasiIso_of_reduction {G : GlobalPrism A} (N : Normalization G)
    {K L : CochainComplex (ModuleCat.{u} A) ℕ} (q : K ⟶ L)
    (hK : IsDerivedComplete G.I (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)))
    (hL : IsDerivedComplete G.I (DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat)))
    (h : IsIso ((derivedReduction G).map
      (DerivedCategory.Q.map (HomologicalComplex.extendMap q ComplexShape.embeddingUpNat)))) :
    QuasiIso q := by
  let f := HomologicalComplex.extendMap q ComplexShape.embeddingUpNat
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have ht : T ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished f
  rw [← HomologicalComplex.quasiIso_extendMap_iff q ComplexShape.embeddingUpNat,
    ← DerivedCategory.isIso_Q_map_iff_quasiIso]
  apply (Triangle.isZero₃_iff_isIso₁ T ht).mp
  apply zero_of_reduction N
  · intro x hx
    exact isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang T ht))
      (isDerivedComplete_shift G.I hK 1 x hx) (isDerivedComplete_shift G.I hL 1 x hx)
  · let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)
    exact Triangle.isZero₃_of_isIso₁ _ (D.functor.map_distinguished T ht) h

end Masullo.ADIV.RelativeDiagonal.SmoothTests
