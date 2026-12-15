module

public import Masullo.PartII.Chapter3.PrimeBase.PrimePrism
public import Masullo.PartII.Chapter3.PrimewiseComparison.Lift
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.KFlat.Bifunctor
import StacksFrontier.Homology.DerivedComplete.PseudoCoherentComplete
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.QuotSMulTop

/-! Derived principal completion of a complex of regular modules, for
ADIV v1, Theorem 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208). -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory HomologicalComplex CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped Pointwise
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {T : Type u} [CommRing T] (r : T)
local notation "Ir" => Ideal.span (singleton r : Set T)
local notation "fg" => Submodule.fg_span_singleton r
local notation "emb" => ComplexShape.embeddingUpNat
local notation "red" => Functor.mapHomologicalComplex (scalarReduction r)

private theorem complete_extension (L : CochainComplex (ModuleCat.{u} T) ℕ) (hc : ∀ n, IsAdicComplete Ir (L.X n)) :
    IsDerivedComplete Ir (DerivedCategory.Q.obj (L.extend emb)) := by
  have hL (i : ℤ) : IsDerivedCompleteModule Ir ((L.extend emb).X i) := by
    by_cases hi : ∃ n, (emb).f n = i
    · obtain ⟨n, hn⟩ := hi
      have := hc n
      have h : IsDerivedCompleteModule Ir (L.X n) :=
        (bijective_recurrence_iff_isDerivedCompleteModule Ir (L.X n)).mpr fun a ha => by
          rw [show (fun x : ℕ → L.X n => fun k => x k - a • x (k+1)) = TauCeti.telescope (L.X n) a
            from funext fun x => funext fun k => (TauCeti.telescope_apply a x k).symm]
          exact (TauCeti.IsDerivedComplete.of_isAdicComplete (I := Ir) (M := L.X n)).bijective ha
      exact h.of_iso (L.extendXIso emb hn).symm
    · have : Subsingleton ((L.extend emb).X i) := ModuleCat.isZero_iff_subsingleton.mp
        (L.isZero_extend_X emb i (fun n e => hi ⟨n, e⟩))
      exact IsDerivedCompleteModule.of_subsingleton _
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology]
  intro i
  exact (IsDerivedCompleteModule.homology _ hL i).of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} T) i).symm.app _)

private theorem regular_extension (K : CochainComplex (ModuleCat.{u} T) ℕ) (hk : ∀ n, IsSMulRegular (K.X n) r) (i : ℤ) :
    IsSMulRegular ((K.extend emb).X i) r := by
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n, hn⟩ := hi
    exact ((K.extendXIso emb hn).toLinearEquiv.isSMulRegular_congr r).mpr (hk n)
  · have : Subsingleton ((K.extend emb).X i) := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X emb i (fun n e => hi ⟨n, e⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem invertible_scalar (K : CochainComplex (ModuleCat.{u} T) ℤ) (hk : ∀ i, IsSMulRegular (K.X i) r)
    (ha : ((red (.up ℤ)).obj K).Acyclic) :
    IsIso (r • 𝟙 (DerivedCategory.Q.obj K)) := by
  let v : K ⟶ (red (.up ℤ)).obj K :=
    { f i := ModuleCat.ofHom (r • (⊤ : Submodule T (K.X i))).mkQ
      comm' i j _ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl }
  have hv (i : ℤ) : Function.Exact (fun x : K.X i => r • x) (v.f i) := by
    intro x
    change Submodule.Quotient.mk (p := r • (⊤ : Submodule T (K.X i))) x = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  have w : (r • 𝟙 K) ≫ v = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (hv i _).mpr ⟨x, rfl⟩
  let s := ShortComplex.mk _ _ w
  have hs : s.ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    exact ModuleCat.shortComplex_shortExact _ (hv i) (hk i) (Submodule.mkQ_surjective _)
  have := CochainComplex.mappingCone.quasiIso_descShortComplex hs
  rw [← DerivedCategory.Q.map_id, ← Functor.map_smul]
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
  apply (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone s.f).mpr
  intro i
  exact (exactAt_iff_of_quasiIsoAt (CochainComplex.mappingCone.descShortComplex s) i).mpr (ha i)

private theorem cone_invertible {K L : CochainComplex (ModuleCat.{u} T) ℕ} (f : K ⟶ L)
    (hk : ∀ n, IsSMulRegular (K.X n) r) (hl : ∀ n, IsSMulRegular (L.X n) r)
    (hf : QuasiIso ((red (.up ℕ)).map f)) :
    IsIso (r • 𝟙 (DerivedCategory.Q.obj (CochainComplex.mappingCone (extendMap f emb)))) := by
  let g := extendMap f emb
  apply invertible_scalar
  · intro i
    apply ((homotopyCofiber.XIsoBiprod g i (i+1) rfl ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv.isSMulRegular_congr r).mpr
    exact fun _ _ e => Prod.ext (regular_extension r K hk _ (congrArg Prod.fst e))
      (regular_extension r L hl _ (congrArg Prod.snd e))
  · have hz : QuasiIso ((red (.up ℤ)).map g) := by
      apply (quasiIso_iff_of_arrow_mk_iso _ _
        (Arrow.isoMk (mapHomologicalComplexExtendIso (scalarReduction r) K emb).symm
          (mapHomologicalComplexExtendIso (scalarReduction r) L emb).symm
          (mapHomologicalComplexExtendIso_inv_naturality (scalarReduction r) K f emb).symm)).2
      exact (quasiIso_extendMap_iff _ _).2 hf
    have ha := (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mp hz
    exact fun i => (ha i).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso g
      (scalarReduction r)).symm

private theorem precomp_cone {K L : CochainComplex (ModuleCat.{u} T) ℤ} (g : K ⟶ L)
    (hr : IsIso (r • 𝟙 (DerivedCategory.Q.obj (CochainComplex.mappingCone g))))
    (Y : DerivedCategory (ModuleCat.{u} T)) (hy : IsDerivedComplete Ir Y) :
    Function.Bijective (fun f : DerivedCategory.Q.obj L ⟶ Y => DerivedCategory.Q.map g ≫ f) := by
  have hc := hy r (Ideal.mem_span_singleton_self r)
  have hv {X : DerivedCategory (ModuleCat.{u} T)} (hi : IsIso (r • 𝟙 X)) (f : X ⟶ Y) :
      f = 0 := DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc
    ⟨fun _ _ e => (cancel_epi _).mp e,
      fun k => ⟨inv (r • 𝟙 X) ≫ k, IsIso.hom_inv_id_assoc _ _⟩⟩ f
  have hd := DerivedCategory.mappingCone_triangle_distinguished g
  let Δ := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle g)
  constructor
  · intro f k e
    apply sub_eq_zero.mp
    obtain ⟨l, hl⟩ := Δ.yoneda_exact₂ hd (f - k)
      (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr e)
    rw [hl, hv hr l, comp_zero]
  · intro f
    have hs : IsIso (r • 𝟙 (Δ.obj₃⟦(-1 : ℤ)⟧)) := by
      rw [← (shiftFunctor (DerivedCategory (ModuleCat.{u} T)) (-1 : ℤ)).map_id, ← Functor.map_smul]
      exact Functor.map_isIso _ (r • 𝟙 (DerivedCategory.Q.obj (CochainComplex.mappingCone g)))
    obtain ⟨k, hk⟩ := Δ.invRotate.yoneda_exact₂ (inv_rot_of_distTriang Δ hd) f (hv hs _)
    exact ⟨k, hk.symm⟩

/-- A comparison between termwise regular complexes which is a quasi-isomorphism
modulo r exhibits its target as the derived completion, provided the target
is complete in every degree. The source may be incomplete. -/
theorem derivedCompletion_of_reduction {K L : CochainComplex (ModuleCat.{u} T) ℕ} (f : K ⟶ L)
    (hk : ∀ n, IsSMulRegular (K.X n) r) (hl : ∀ n, IsSMulRegular (L.X n) r)
    (hc : ∀ n, IsAdicComplete Ir (L.X n)) (hf : QuasiIso ((red (.up ℕ)).map f)) :
    ∃ e : (completionFunctor Ir fg).obj (DerivedCategory.Q.obj (K.extend emb)) ≅
        DerivedCategory.Q.obj (L.extend emb),
      (completionUnit Ir fg).app _ ≫ e.hom = DerivedCategory.Q.map (extendMap f emb) := by
  let X := DerivedCategory.Q.obj (K.extend emb)
  let Y := DerivedCategory.Q.obj (L.extend emb)
  let Z := (completionFunctor Ir fg).obj X
  let i := DerivedCategory.Q.map (extendMap f emb)
  let η := (completionUnit Ir fg).app X
  have hy := complete_extension r L hc
  have H := DerivedCompletion.derivedCompletion_isReflection T (completionGenerators Ir fg).val
  rw [(completionGenerators Ir fg).property] at H
  have hz : IsDerivedComplete Ir Z := H.1 X
  have hu (E : DerivedCategory (ModuleCat.{u} T)) (he : IsDerivedComplete Ir E) :
      Function.Bijective (fun g : Z ⟶ E => η ≫ g) := H.2 X E he
  have hi := precomp_cone r (extendMap f emb) (cone_invertible r f hk hl hf)
  obtain ⟨a, ha : η ≫ _ = i⟩ := (hu Y hy).surjective i
  obtain ⟨b, hb : i ≫ _ = η⟩ := (hi Z hz).surjective η
  refine ⟨⟨a, b, (hu Z hz).injective ?_, (hi Y hy).injective ?_⟩, ha⟩
  · change η ≫ a ≫ b = η ≫ 𝟙 Z
    rw [← Category.assoc, ha, hb, Category.comp_id]
  · change i ≫ b ≫ a = i ≫ 𝟙 Y
    rw [← Category.assoc, hb, ha, Category.comp_id]

/-- Classical completion of modules at a single element, retaining T-scalars. -/
@[expose] def principalModuleCompletion : ModuleCat.{u} T ⥤ ModuleCat.{u} T where
  obj M := ModuleCat.of T (AdicCompletion Ir M)
  map f := ModuleCat.ofHom ((AdicCompletion.map Ir f.hom).restrictScalars T)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun φ => φ x) (AdicCompletion.map_id Ir M)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun φ => φ x) (AdicCompletion.map_comp Ir f.hom g.hom).symm

instance principalModuleCompletion_additive : (principalModuleCompletion r).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun φ => φ x) (map_add (AdicCompletion.map Ir) f.hom g.hom)

local notation "compN" => Functor.mapHomologicalComplex (principalModuleCompletion r) (ComplexShape.up ℕ)

/-- The canonical map from a cochain complex to its degreewise completion. -/
@[expose] def principalCochainUnit (K : CochainComplex (ModuleCat.{u} T) ℕ) :
    K ⟶ (compN).obj K where
  f i := ModuleCat.ofHom (AdicCompletion.of Ir (K.X i))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (AdicCompletion.map_of Ir (K.d i j).hom x).symm

/-- Termwise completion leaves the ordinary reduction unchanged, with
no regularity or finite generation assumption on the modules. -/
theorem isIso_reduction_principalCochainUnit (K : CochainComplex (ModuleCat.{u} T) ℕ) :
    IsIso ((red (.up ℕ)).map (principalCochainUnit r K)) := by
  have hi (i : ℕ) : IsIso (((red (.up ℕ)).map (principalCochainUnit r K)).f i) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (QuotSMulTop.map r (AdicCompletion.of Ir (K.X i)))
    constructor
    · apply QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr
      simpa only [Submodule.ideal_span_singleton_smul] using
        AdicCompletion.comap_of_smul_top_le fg (K.X i)
    · apply QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mpr
      simpa only [Submodule.ideal_span_singleton_smul] using
        AdicCompletion.range_of_sup_smul_top_eq_top fg (K.X i)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- For a complex of r-regular modules, its derived principal completion is
represented by the termwise completion, compatibly with the two units. -/
theorem derivedCompletion_termwise (K : CochainComplex (ModuleCat.{u} T) ℕ)
    (hk : ∀ n, IsSMulRegular (K.X n) r) :
    ∃ e : (completionFunctor Ir fg).obj (DerivedCategory.Q.obj (K.extend emb)) ≅
        DerivedCategory.Q.obj (((compN).obj K).extend emb),
      (completionUnit Ir fg).app _ ≫ e.hom =
        DerivedCategory.Q.map (extendMap (principalCochainUnit r K) emb) := by
  have := isIso_reduction_principalCochainUnit r K
  exact derivedCompletion_of_reduction r (principalCochainUnit r K) hk
    (fun n => (hk n).adicCompletion) (fun _ => AdicCompletion.isAdicComplete fg) (by infer_instance)

end Masullo.ADIV.PrimeComparison
