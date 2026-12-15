module

public import Masullo.PartI.Chapter3.PrimeComparison.PrimeEnvelope
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! §I.3.2.1. The two-term resolution of ℤ over the completed base. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits
open scoped Pointwise TensorProduct
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "t₀" => algebraMap S Sh h
local notation "U₀" => ModuleCat.restrictScalars (algebraMap ℤ Sh)
local notation "E₀" => ModuleCat.extendScalars completedBaseAug

private theorem completedBaseAug_fiber :
    Function.Surjective completedBaseAug ∧
      RingHom.ker completedBaseAug = Ideal.span {algebraMap S Sh h} := by
  let I : Ideal S := Ideal.span {h}
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have hker : RingHom.ker ev = I := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact Polynomial.dvd_iff_isRoot.symm
  let L : (S ⧸ I) →+* ℤ := Ideal.Quotient.lift I ev
    (fun p hp => RingHom.mem_ker.mp (hker.symm ▸ hp))
  have hL : Function.Injective L := by
    apply (RingHom.injective_iff_ker_eq_bot L).2
    ext u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    show ev p = 0 ↔ p ∈ I
    exact Iff.of_eq (congrArg (fun J : Ideal S => p ∈ J) hker)
  have haug : completedBaseAug = L.comp (AdicCompletion.evalOneₐ I).toRingHom := rfl
  rw [haug]
  constructor
  · refine fun z => ⟨algebraMap S Sh (Polynomial.C z), ?_⟩
    exact ((congrArg L ((AdicCompletion.evalOneₐ I).commutes (Polynomial.C z))).trans
      (Polynomial.eval_C (x := (1 : ℤ))))
  · rw [RingHom.ker_comp_of_injective _ hL,
      AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton h),
      Ideal.map_span, Set.image_singleton]
    rfl

/-- The completed parameter acts injectively on the completed base. -/
theorem completed_parameter_regular : IsRegular (algebraMap S Sh h) := by
  have hh : IsRegular (h : S) := (Polynomial.monic_X_sub_C 1).isRegular
  let : Module.Flat S Sh := AdicCompletion.flat_of_isNoetherian _
  have hm : IsSMulRegular Sh h := Module.Flat.isSMulRegular_of_isRegular hh
  have hm' : Function.Injective (algebraMap S Sh h * ·) := by
    simpa only [IsSMulRegular, Algebra.smul_def] using hm
  exact ⟨hm', fun x y hxy => hm' ((mul_comm _ x).trans (hxy.trans (mul_comm y _)))⟩

private def quotientKerScalarsEquiv {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) :
    (ModuleCat.restrictScalars f).obj (ModuleCat.of T T) ≃ₗ[R] R ⧸ RingHom.ker f :=
  let e := (RingHom.quotientKerEquivOfSurjective hf).symm
  { e.toAddEquiv with
    map_smul' := fun r x => by
      let y : T := x
      show e (f r * y) = r • e y
      rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
      rfl }

private def scalarReductionEquiv {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) (M : ModuleCat.{0} R) :
    (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) ≃ₗ[R]
      M ⧸ (RingHom.ker f • (⊤ : Submodule R M)) :=
  (TensorProduct.congr (quotientKerScalarsEquiv f hf) (LinearEquiv.refl R M)).trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f))

private theorem scalarReductionEquiv_unit {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) (M : ModuleCat.{0} R) (m : M) :
    scalarReductionEquiv f hf M ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m) =
      Submodule.Quotient.mk m := by
  let X := (ModuleCat.restrictScalars f).obj (ModuleCat.of T T)
  let one : X := (1 : T)
  let e : X ≃ₗ[R] R ⧸ RingHom.ker f := quotientKerScalarsEquiv f hf
  have h₁ : e one = 1 := map_one (RingHom.quotientKerEquivOfSurjective hf).symm
  have he := TensorProduct.congr_tmul e (LinearEquiv.refl R M) one m
  rw [h₁, LinearEquiv.refl_apply] at he
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  show (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f))
    (TensorProduct.congr e (LinearEquiv.refl R M) (one ⊗ₜ[R] m)) = _
  exact (congrArg (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f)) he).trans
    (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker f) m)

/-- Multiplication by the completed parameter on the underlying integral modules. -/
@[expose] def parameterAction : U₀ ⟶ U₀ where
  app M := (U₀).map (t₀ • 𝟙 M)
  naturality M N f := by
    rw [← Functor.map_comp, ← Functor.map_comp, Linear.comp_smul, Linear.smul_comp,
      Category.id_comp, Category.comp_id]

private def intHom (X Y : ModuleCat.{0} ℤ) (f : X →+ Y) : X ⟶ Y :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun n x => by
        simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul f ℤ ℤ n x }

/-- The scalar extension unit, viewed as an integral linear map. -/
def reductionProjection : U₀ ⟶ E₀ where
  app M := intHom ((U₀).obj M) ((E₀).obj M)
    ((ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit.app M).hom.toAddMonoidHom
  naturality M N f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom ((ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit.naturality f) x

/-- The kernel of reduction consists precisely of multiples of the parameter. -/
theorem reductionProjection_zero_iff (M : ModuleCat.{0} Sh) (x : M) :
    reductionProjection.app M x = 0 ↔ ∃ y : M, x = t₀ • y := by
  let e := scalarReductionEquiv completedBaseAug completedBaseAug_fiber.1 M
  let α := (ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit.app M
  have he : e (α x) = Submodule.Quotient.mk x := scalarReductionEquiv_unit completedBaseAug completedBaseAug_fiber.1 M x
  change α x = 0 ↔ _
  rw [← e.injective.eq_iff, he, map_zero, Submodule.Quotient.mk_eq_zero,
    completedBaseAug_fiber.2, Submodule.ideal_span_singleton_smul]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy.symm⟩⟩

/-- The parameter is zero after scalar extension. -/
theorem parameter_reduction_zero (M : ModuleCat.{0} Sh) :
    parameterAction.app M ≫ reductionProjection.app M = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (reductionProjection_zero_iff M (t₀ • (x : M))).mpr ⟨x, rfl⟩

/-- The two-term resolution remains exact on a module where the parameter acts injectively. -/
theorem reduction_shortExact (M : ModuleCat.{0} Sh) (hm : IsSMulRegular M t₀) :
    (ShortComplex.mk _ _ (parameter_reduction_zero M)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, hy⟩ := (reductionProjection_zero_iff M x).mp hx
    exact ⟨y, hy.symm⟩
  · exact (ModuleCat.mono_iff_injective (parameterAction.app M)).mpr hm
  · refine (ModuleCat.epi_iff_surjective (reductionProjection.app M)).mpr fun y => ?_
    let e := scalarReductionEquiv completedBaseAug completedBaseAug_fiber.1 M
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
    exact ⟨x, e.injective ((scalarReductionEquiv_unit completedBaseAug completedBaseAug_fiber.1 M x).trans hx)⟩

end Masullo.ADII.Descent
