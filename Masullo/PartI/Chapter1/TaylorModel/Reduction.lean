module

public import Masullo.PartI.Chapter3.PrimeComparison.PrimeEnvelope
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal

/-! §I.3.2.1. Detect quasi-isomorphisms of derived complete complexes
with regular terms by reducing the actual cochain map modulo the parameter. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Pretriangulated CochainComplex HomologicalComplex
open scoped Pointwise TensorProduct
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

section Regular

variable {R : Type} [CommRing R] {t : R}

private theorem extend_regular (K : CochainComplex (ModuleCat.{0} R) ℕ)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (n : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X n) t := by
  by_cases hn : ∃ i, ComplexShape.embeddingUpNat.f i = n
  · obtain ⟨i, hi⟩ := hn
    let e := (K.extendXIso ComplexShape.embeddingUpNat hi).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (hK i)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ComplexShape.embeddingUpNat n (fun i h => hn ⟨i, h⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

variable {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L)

private theorem cone_regular (hK : ∀ n, IsSMulRegular (K.X n) t)
    (hL : ∀ n, IsSMulRegular (L.X n) t) (n : ℤ) :
    IsSMulRegular ((mappingCone f).X n) t := by
  apply (ModuleCat.mono_iff_injective (t • 𝟙 ((mappingCone f).X n))).mp
  constructor
  intro Z u v he
  have aux {Y : ModuleCat.{0} R} (p : (mappingCone f).X n ⟶ Y)
      (hy : IsSMulRegular Y t) : u ≫ p = v ≫ p := by
    have hm : Mono (t • 𝟙 Y) := (ModuleCat.mono_iff_injective _).mpr hy
    rw [← cancel_mono (t • 𝟙 Y)]
    have hp := congrArg (· ≫ p) he
    simpa only [Linear.comp_smul, Linear.smul_comp, Category.comp_id] using hp
  exact mappingCone.ext_to f n (n+1) rfl (aux _ (hK _)) (aux _ (hL _))

private theorem cone_zero_iff :
    IsZero (DerivedCategory.Q.obj (mappingCone f)) ↔ QuasiIso f :=
  (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished f)).trans
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ f)

private theorem cone_complete (hK : IsDerivedComplete (Ideal.span {t}) (DerivedCategory.Q.obj K))
    (hL : IsDerivedComplete (Ideal.span {t}) (DerivedCategory.Q.obj L)) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (mappingCone f)) t :=
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  have ht : t ∈ Ideal.span {t} := Ideal.subset_span (Set.mem_singleton _)
  isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hT))
    (isDerivedComplete_shift _ hK 1 t ht) (isDerivedComplete_shift _ hL 1 t ht)

private theorem complete_zero_of_invertible (M : DerivedCategory (ModuleCat.{0} R))
    (hc : IsDerivedCompleteAt M t) (hi : IsIso (t • 𝟙 M)) : IsZero M := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc _ (𝟙 M)
  exact Function.bijective_iff_has_inverse.mpr ⟨fun g => inv (t • 𝟙 M) ≫ g,
    fun g => IsIso.inv_hom_id_assoc _ g, fun g => IsIso.hom_inv_id_assoc _ g⟩

end Regular

section Reduction

variable {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (t : R)

/-- The adjunction unit for a surjective ring map is the ordinary
quotient map. We use this for individual terms of the mapping cone. -/
private theorem unit_quotient (hs : Function.Surjective φ) (M : ModuleCat.{0} R) :
    let U := ModuleCat.restrictScalars φ
    let E := ModuleCat.extendScalars φ
    ∃ e : U.obj (E.obj M) ≃ₗ[R] M ⧸ (RingHom.ker φ • (⊤ : Submodule R M)),
      ∀ x : M, e ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M x) =
        Submodule.Quotient.mk x := by
  let B := (ModuleCat.restrictScalars φ).obj (ModuleCat.of T T)
  let a := (RingHom.quotientKerEquivOfSurjective hs).symm
  let b : B ≃ₗ[R] R ⧸ RingHom.ker φ := {
    a.toAddEquiv with
    map_smul' := by
      intro r x
      let y : T := x
      change a (φ r * y) = r • a y
      rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
      rfl }
  let u : B := (1 : T)
  have hu : b u = 1 := map_one a
  let q := TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker φ)
  refine ⟨(TensorProduct.congr b (LinearEquiv.refl R M)).trans q, fun x => ?_⟩
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  change q (TensorProduct.congr b (LinearEquiv.refl R M) (u ⊗ₜ[R] x)) = _
  rw [TensorProduct.congr_tmul, hu, LinearEquiv.refl_apply]
  exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker φ) x

private def unitMap (M : ModuleCat.{0} R) : M → (ModuleCat.extendScalars φ).obj M :=
  (ModuleCat.extendRestrictScalarsAdj φ).unit.app M

private theorem unit_surjective (hs : Function.Surjective φ) (M : ModuleCat.{0} R) :
    Function.Surjective (unitMap φ M) := by
  obtain ⟨e, he⟩ := unit_quotient φ hs M
  intro y
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
  exact ⟨x, e.injective ((he x).trans hx)⟩

private theorem unit_kernel (hs : Function.Surjective φ) (hk : RingHom.ker φ = Ideal.span {t})
    (M : ModuleCat.{0} R) (x : M) :
    unitMap φ M x = 0 ↔ ∃ y : M, t • y = x := by
  obtain ⟨e, he⟩ := unit_quotient φ hs M
  change (ModuleCat.extendRestrictScalarsAdj φ).unit.app M x = 0 ↔ _
  rw [← e.injective.eq_iff, map_zero, he, Submodule.Quotient.mk_eq_zero, hk,
    Submodule.ideal_span_singleton_smul]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩⟩

private theorem reduction_exact (hs : Function.Surjective φ) (hk : RingHom.ker φ = Ideal.span {t})
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (hK : ∀ n, IsSMulRegular (K.X n) t) :
    let E := (ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ).mapHomologicalComplex (.up ℤ)
    ∃ (π : K ⟶ E.obj K) (w : (t • 𝟙 K) ≫ π = 0),
      (ShortComplex.mk (t • 𝟙 K) π w).ShortExact := by
  let E := (ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ).mapHomologicalComplex (.up ℤ)
  let η := (ModuleCat.extendRestrictScalarsAdj φ).unit
  let π : K ⟶ E.obj K := {
    f := fun n => η.app (K.X n)
    comm' := fun i j _ => (η.naturality (K.d i j)).symm }
  have hπ (n : ℤ) (x : K.X n) : π.f n x = 0 ↔ ∃ y : K.X n, t • y = x :=
    unit_kernel φ t hs hk (K.X n) x
  have w : (t • 𝟙 K) ≫ π = 0 := by
    apply HomologicalComplex.Hom.ext
    exact funext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => (hπ n _).mpr ⟨x, rfl⟩)
  refine ⟨π, w, shortExact_of_degreewise_shortExact _ fun n => ?_⟩
  let s := (ShortComplex.mk (t • 𝟙 K) π w).map (HomologicalComplex.eval _ _ n)
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective s.f).mpr (hK n)) ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (hπ n x).mp hx
  · apply (ModuleCat.epi_iff_surjective s.g).mpr
    exact unit_surjective φ hs _

private theorem complete_zero_of_reduction (hs : Function.Surjective φ)
    (hk : RingHom.ker φ = Ideal.span {t}) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ n, IsSMulRegular (K.X n) t)
    (hc : IsDerivedCompleteAt (DerivedCategory.Q.obj K) t)
    (hz : IsZero (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ).mapHomologicalComplex
        (.up ℤ)).obj K))) :
    IsZero (DerivedCategory.Q.obj K) := by
  obtain ⟨π, w, hse⟩ := reduction_exact φ t hs hk K hK
  have hi : IsIso (DerivedCategory.Q.map (t • 𝟙 K)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hse)).mp hz
  rw [DerivedCategory.Q.map_smul, DerivedCategory.Q.map_id] at hi
  exact complete_zero_of_invertible _ hc hi

end Reduction

section Products

variable {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (t : R)

variable {I : Type} (M : I → ModuleCat.{0} R)

private theorem comparison_unit_π (x : (∏ᶜ M : ModuleCat.{0} R)) (i : I) :
    Pi.π (fun j => (ModuleCat.extendScalars φ).obj (M j)) i
      (piComparison (ModuleCat.extendScalars φ) M (unitMap φ _ x)) =
        unitMap φ (M i) (Pi.π M i x) := by
  rw [← ConcreteCategory.comp_apply, piComparison_comp_π]
  exact ConcreteCategory.congr_hom
    ((ModuleCat.extendRestrictScalarsAdj φ).unit.naturality (Pi.π M i)).symm x

/-- Paper: Theorem I.3.2.1.4, p. 84. Reduction by a principal ideal commutes
with arbitrary small products. The uniform generator permits assembling
the witnesses of divisibility into a single tuple. -/
theorem reduction_product_isIso (hs : Function.Surjective φ) (hk : RingHom.ker φ = Ideal.span {t}) :
    IsIso (piComparison (ModuleCat.extendScalars φ) M) := by
  let N := fun i => (ModuleCat.extendScalars φ).obj (M i)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    obtain ⟨x, rfl⟩ := unit_surjective φ hs _ u
    have hx (i : I) : ∃ y : M i, t • y = Pi.π M i x := by
      apply (unit_kernel φ t hs hk _ _).mp
      exact (comparison_unit_π φ M x i).symm.trans
        ((congrArg (Pi.π N i) hu).trans (map_zero (Pi.π N i).hom))
    choose y hy using hx
    apply (unit_kernel φ t hs hk _ _).mpr
    refine ⟨(Concrete.productEquiv M).symm y, (Concrete.productEquiv M).injective ?_⟩
    funext i
    rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply]
    exact ((Pi.π M i).hom.map_smul _ _).trans (by
      rw [Concrete.productEquiv_symm_apply_π]
      exact hy i)
  · intro u
    choose y hy using fun i => unit_surjective φ hs (M i) (Pi.π N i u)
    refine ⟨unitMap φ _ ((Concrete.productEquiv M).symm y), (Concrete.productEquiv N).injective ?_⟩
    funext i
    rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply]
    exact (comparison_unit_π φ M _ i).trans (by
      rw [Concrete.productEquiv_symm_apply_π]
      exact hy i)

/-- Degreewise reduction of cochains commutes with products via the
canonical comparison, with no boundedness or finiteness assumption on the family. -/
theorem reduction_cochain_product_isIso (hs : Function.Surjective φ)
    (hk : RingHom.ker φ = Ideal.span {t}) (K : I → CochainComplex (ModuleCat.{0} R) ℕ) :
    IsIso (piComparison ((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℕ)) K) := by
  let E := ModuleCat.extendScalars φ
  let G := E.mapHomologicalComplex (.up ℕ)
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  let F := HomologicalComplex.eval (ModuleCat.{0} R) (.up ℕ) n
  let H := HomologicalComplex.eval (ModuleCat.{0} T) (.up ℕ) n
  have h : IsIso (piComparison (F ⋙ E) K) := by
    rw [Stacks.DerivedProducts.piComparison_comp_eq]
    have := reduction_product_isIso φ t (fun i => F.obj (K i)) hs hk
    infer_instance
  have h' : IsIso (piComparison (G ⋙ H) K) := h
  rw [Stacks.DerivedProducts.piComparison_comp_eq, isIso_comp_right_iff] at h'
  exact h'

end Products

section Detection

variable {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (t : R)

/-- Restrict scalars on the reduced quasi-isomorphism to work in the
same derived category as the original map. -/
private theorem restrict_reduction {K L : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : K ⟶ L) (hr : QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)).map f)) :
    QuasiIso (((ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ).mapHomologicalComplex
      (.up ℤ)).map f) := by
  let E := (ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)
  let U := ModuleCat.restrictScalars φ
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (ModuleCat.extendScalars φ ⋙ U)) (.up ℤ)
  have h : QuasiIso ((E ⋙ U.mapHomologicalComplex (.up ℤ)).map f) :=
    quasiIso_map_of_preservesHomology (E.map f) U
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app K) (e.app L)
    (e.hom.naturality f).symm)).mp h

private theorem extend_reduction {K L : CochainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ L) (hr : QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)).map
      (extendMap f ComplexShape.embeddingUpNat)) := by
  let E := ModuleCat.extendScalars φ
  let i := ComplexShape.embeddingUpNat
  have he := (quasiIso_extendMap_iff ((E.mapHomologicalComplex (.up ℕ)).map f) i).mpr hr
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (mapHomologicalComplexExtendIso E K i).symm (mapHomologicalComplexExtendIso E L i).symm
    (mapHomologicalComplexExtendIso_inv_naturality E K f i).symm)).mpr he

/-- Paper: Theorem I.3.2.1.4, p. 84. For complexes with regular terms and
derived complete underlying objects, ordinary reduction along a surjection
with principal kernel detects quasi-isomorphisms. -/
theorem quasiIso_of_regular_reduction (hs : Function.Surjective φ)
    (hk : RingHom.ker φ = Ideal.span {t}) {K L : CochainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (hL : ∀ n, IsSMulRegular (L.X n) t)
    (hcK : IsDerivedComplete (Ideal.span {t})
      (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)))
    (hcL : IsDerivedComplete (Ideal.span {t})
      (DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat)))
    (hr : QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso f := by
  let g := extendMap f ComplexShape.embeddingUpNat
  let E := ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ
  apply (quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mp
  apply (cone_zero_iff g).mp
  apply complete_zero_of_reduction φ t hs hk (mappingCone g)
    (cone_regular g (extend_regular K hK) (extend_regular L hL)) (cone_complete g hcK hcL)
  have : (ModuleCat.extendScalars φ).Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (ModuleCat.extendScalars φ)
    exact Functor.additive_of_preservesBinaryBiproducts _
  have hg := restrict_reduction φ g (extend_reduction φ f hr)
  exact ((cone_zero_iff _).mpr hg).of_iso
    (DerivedCategory.Q.mapIso (mappingCone.mapHomologicalComplexIso g E))

end Detection

section SpecialFibre

/-- The special fibre used in the additive descent test really is the
principal quotient by the image of the parameter. -/
theorem specialFibre_quotient :
    Function.Surjective completedBaseAug ∧
      RingHom.ker completedBaseAug = Ideal.span {algebraMap S Sh h} := by
  let I : Ideal S := Ideal.span {h}
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have ker : RingHom.ker ev = I := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact Polynomial.dvd_iff_isRoot.symm
  let e : (S ⧸ I) →+* ℤ := Ideal.Quotient.lift I ev (fun _ hp => RingHom.mem_ker.mp (ker.symm ▸ hp))
  have hinj : Function.Injective e := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    ext u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact Iff.of_eq (congrArg (fun J : Ideal S => p ∈ J) ker)
  change Function.Surjective (e.comp (AdicCompletion.evalOneₐ I).toRingHom) ∧
    RingHom.ker (e.comp (AdicCompletion.evalOneₐ I).toRingHom) = _
  constructor
  · intro z
    exact ⟨algebraMap S Sh (Polynomial.C z),
      (congrArg e ((AdicCompletion.evalOneₐ I).commutes (Polynomial.C z))).trans Polynomial.eval_C⟩
  · rw [RingHom.ker_comp_of_injective _ hinj,
      AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton h),
      Ideal.map_span, Set.image_singleton]
    rfl

end SpecialFibre

end Masullo.ADII.Descent
