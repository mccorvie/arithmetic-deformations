module

public import Masullo.PartI.Chapter1.Envelopes.PrimeAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Polynomial.Ideal
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.KFlat.Bifunctor
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-! Lemma I.1.6.4.2, p. 45. Detecting equivalences of alternating
coface complexes by reduction at h. The mapping cone argument follows the
one for the comparison in §I.3.2.3, here over the completed base. -/

noncomputable section
namespace Masullo.ADII.Affine.Comparison

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open scoped TensorProduct Pointwise Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "t" => algebraMap S Sh h
local notation "Ih" => Ideal.span (Set.singleton (algebraMap S Sh h))
local notation "qev" => Polynomial.evalRingHom (1 : ℤ)
local notation "res" => ModuleCat.restrictScalars (algebraMap S Sh)

/-- Underlying modules of the completed cosimplicial algebras. -/
@[expose] public def underlying : CommAlgCat.{0} Sh ⥤ ModuleCat.{0} Sh where
  obj A := ModuleCat.of Sh A
  map f := ModuleCat.ofHom f.hom.toLinearMap

/-- Restrict to the polynomial base and specialize at q = 1. -/
public def specialize : ModuleCat.{0} Sh ⥤ ModuleCat.{0} ℤ :=
  res ⋙ ModuleCat.extendScalars qev

/-- The quotient map on underlying integral modules. -/
public def quotient (M : ModuleCat.{0} Sh) : M →ₗ[ℤ] specialize.obj M :=
  ((ModuleCat.extendRestrictScalarsAdj qev).unit.app ((res).obj M)).hom.toAddMonoidHom.toIntLinearMap

/-- Reduction commutes with all completed-linear maps. -/
public theorem quotient_natural {M N : ModuleCat.{0} Sh} (f : M ⟶ N) (x : M) :
    specialize.map f (quotient M x) = quotient N (f x) :=
  (ConcreteCategory.congr_hom ((ModuleCat.extendRestrictScalarsAdj qev).unit.naturality
    ((res).map f)) x).symm

private theorem specialization_surjective_and_kernel (M : ModuleCat.{0} S) :
    let q := (ModuleCat.extendRestrictScalarsAdj qev).unit.app M
    Function.Surjective q ∧ ∀ x, q x = 0 → ∃ y : M, h • y = x := by
  let := (qev).toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S ℤ)
    (show Function.Surjective qev from fun n => ⟨Polynomial.C n, Polynomial.eval_C⟩)
  let e' := e.symm.toLinearEquiv.rTensor M ≪≫ₗ TensorProduct.quotTensorEquivQuotSMul M _
  have he (x : M) : e' (1 ⊗ₜ[S] x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul M _ (e.symm.toLinearEquiv.rTensor M (1 ⊗ₜ[S] x)) = _
    rw [LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply, map_one,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  constructor
  · intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e' z)
    exact ⟨x, e'.injective ((he x).trans hx)⟩
  · intro x hx
    change (1 : ℤ) ⊗ₜ[S] x = 0 at hx
    have hm := Submodule.Quotient.mk_eq_zero _ |>.mp ((he x).symm.trans ((congrArg e' hx).trans e'.map_zero))
    change x ∈ (RingHom.ker qev) • (⊤ : Submodule S M) at hm
    rw [show RingHom.ker qev = (Ideal.span {h}) by simpa only [h, map_one] using Polynomial.ker_evalRingHom (1 : ℤ),
      Submodule.ideal_span_singleton_smul] at hm
    obtain ⟨y, _, eq⟩ := hm
    exact ⟨y, eq⟩

/-- Lifting representatives and dividing elements of the kernel by h. -/
public theorem quotient_exact (M : ModuleCat.{0} Sh) :
    Function.Surjective (quotient M) ∧ ∀ x, quotient M x = 0 ↔ ∃ y : M, t • y = x := by
  obtain ⟨hs, hk⟩ := specialization_surjective_and_kernel ((res).obj M)
  refine ⟨hs, fun x => ⟨hk x, ?_⟩⟩
  rintro ⟨y, rfl⟩
  let q := (ModuleCat.extendRestrictScalarsAdj qev).unit.app ((res).obj M)
  refine (map_smul q.hom h (show (res).obj M from y)).trans ?_
  change (qev) h • (show specialize.obj M from q y) = 0
  rw [show (qev) h = 0 by simp only [h, map_sub, map_one, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, sub_self], zero_smul]

private instance specializeAdditive : specialize.Additive := by
  have : PreservesBinaryBiproducts (ModuleCat.extendScalars.{0} qev) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (ModuleCat.extendScalars.{0} qev).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  unfold specialize
  infer_instance

/-- Lift a boundary modulo the parameter and divide its error by the parameter.
Regularity makes the new error a cycle, so successive approximation gives an exact boundary. -/
private theorem exact_of_reduced (T : ShortComplex (ModuleCat.{0} Sh))
    (hX : TauCeti.IsDerivedComplete Ih T.X₁) (hY : TauCeti.IsDerivedComplete Ih T.X₂)
    (hreg : IsSMulRegular T.X₃ t) (hmod : (T.map specialize).Exact) : T.Exact := by
  apply (ShortComplex.moduleCat_exact_iff T).mpr
  intro x hx
  apply hX.subset_range_of_subset_range_add_smul hY (Ideal.mem_span_singleton_self t)
    T.f.hom («S» := (LinearMap.ker T.g.hom : Set T.X₂)) _ hx
  intro y hy
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp hmod (quotient _ y)
    (show specialize.map T.g (quotient _ y) = 0 from
      (quotient_natural _ _).trans ((congrArg (quotient _) hy).trans (map_zero _)))
  obtain ⟨a, rfl⟩ := (quotient_exact T.X₁).1 z
  have hz' : quotient _ (y - T.f a) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (hz.symm.trans (quotient_natural T.f a))
  obtain ⟨b, hb⟩ := ((quotient_exact T.X₂).2 _).mp hz'
  have hgb : T.g b = 0 := hreg (by
    change t • T.g b = t • (0 : T.X₃)
    rw [smul_zero, ← map_smul, hb, map_sub, show T.g y = 0 from hy,
      show T.g (T.f a) = 0 from ConcreteCategory.congr_hom T.zero a, sub_self])
  exact ⟨T.f a, ⟨a, rfl⟩, t • b, ⟨b, hgb, rfl⟩, by rw [hb]; exact add_sub_cancel _ _⟩

private def completeRegularTerm (M : ModuleCat.{0} Sh) : Prop :=
  TauCeti.IsDerivedComplete Ih M ∧ IsSMulRegular M t

private theorem completeRegularTerm_iso {M N : ModuleCat.{0} Sh} (e : M ≅ N) (hN : completeRegularTerm N) :
    completeRegularTerm M := by
  refine ⟨hN.1.of_linearEquiv e.symm.toLinearEquiv, fun x y eq => e.toLinearEquiv.injective (hN.2 ?_)⟩
  exact (map_smul e.toLinearEquiv t x).symm.trans ((congrArg e.toLinearEquiv eq).trans (map_smul e.toLinearEquiv t y))

private theorem completeRegularTerm_prod {M N : ModuleCat.{0} Sh}
    (hm : completeRegularTerm M) (hn : completeRegularTerm N) :
    completeRegularTerm (ModuleCat.of Sh (M × N)) := by
  have hdc : TauCeti.IsDerivedComplete Ih (M × N) :=
    TauCeti.IsDerivedComplete.of_exact (g := LinearMap.inl Sh M N) (g' := LinearMap.snd Sh M N)
      LinearMap.inl_injective (fun z => ⟨fun he => ⟨z.1, Prod.ext rfl he.symm⟩,
      fun ⟨x, hx⟩ => hx ▸ (rfl : (LinearMap.inl Sh M N x).2 = 0)⟩) (fun n => ⟨(0,n), rfl⟩) hm.1 hn.1
  exact ⟨hdc, fun x y eq => Prod.ext (hm.2 (congrArg Prod.fst eq)) (hn.2 (congrArg Prod.snd eq))⟩

private theorem completeRegularTerm_extend (C : CochainComplex (ModuleCat.{0} Sh) ℕ)
    (hC : ∀ n, completeRegularTerm (C.X n)) (j : ℤ) :
    completeRegularTerm ((C.extend ComplexShape.embeddingUpNat).X j) := by
  let e := ComplexShape.embeddingUpNat
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n, hn⟩ := hj
    exact completeRegularTerm_iso (C.extendXIso e hn) (hC n)
  · have : Subsingleton ((C.extend e).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (C.isZero_extend_X e j (fun n eq => hj ⟨n, eq⟩))
    exact ⟨TauCeti.isDerivedComplete_iff.mpr (fun _ _ =>
      ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩),
      fun _ _ _ => Subsingleton.elim ..⟩

/-- Apply the lifting criterion to the mapping cone, extending by zero to include
the kernel on degree-zero cohomology. -/
private theorem quasiIso_of_specialization {C D : CochainComplex (ModuleCat.{0} Sh) ℕ} (f : C ⟶ D)
    (hC : ∀ n, completeRegularTerm (C.X n)) (hD : ∀ n, completeRegularTerm (D.X n))
    (hred : QuasiIso ((specialize.mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso f := by
  let g := extendMap f ComplexShape.embeddingUpNat
  let K := CochainComplex.mappingCone g
  have hK (n : ℤ) : completeRegularTerm (K.X n) := completeRegularTerm_iso
    (HomologicalComplex.homotopyCofiber.XIsoBiprod g n (n+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _)
    (completeRegularTerm_prod (completeRegularTerm_extend C hC _) (completeRegularTerm_extend D hD _))
  apply (quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mp
  apply (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone g).mpr
  have hz : QuasiIso ((specialize.mapHomologicalComplex (.up ℤ)).map g) := by
    apply (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (mapHomologicalComplexExtendIso specialize C ComplexShape.embeddingUpNat).symm
        (mapHomologicalComplexExtendIso specialize D ComplexShape.embeddingUpNat).symm
        (mapHomologicalComplexExtendIso_inv_naturality specialize C f ComplexShape.embeddingUpNat).symm)).2
    exact (quasiIso_extendMap_iff _ _).2 hred
  have ha := (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mp hz
  intro n
  apply exact_of_reduced (K.sc n) (hK _).1 (hK n).1 (hK _).2
  exact (ha n).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso g specialize).symm

section

local notation "Alt" => alternatingCofaceMapComplex
variable {X Y : CosimplicialObject (ModuleCat.{0} Sh)}

private def specializeAlt (X : CosimplicialObject (ModuleCat.{0} Sh)) :
    (specialize.mapHomologicalComplex (.up ℕ)).obj ((Alt _).obj X) ≅
      (Alt _).obj (X ⋙ specialize) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change ((Alt _).obj (X ⋙ specialize)).d i (i+1) = specialize.map (((Alt _).obj X).d i (i+1))
    simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
      CochainComplex.of_d, AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl)

private theorem complete_of_recurrence (M : ModuleCat.{0} Sh)
    (hc : ∀ (r : Sh), r ∈ Ih → Function.Bijective
      (fun a : ℕ → M => fun k => a k - r • a (k+1))) :
    TauCeti.IsDerivedComplete Ih M := by
  apply TauCeti.isDerivedComplete_iff.mpr
  intro r hr
  rw [show ⇑(TauCeti.telescope M r) = (fun a : ℕ → M => fun k => a k - r • a (k+1)) from
    funext fun a => funext fun k => TauCeti.telescope_apply r a k]
  exact hc r hr

/-- Paper: Lemma I.1.6.4.2, p. 45. For h-regular terms with bijective
telescopes, a quasi-isomorphism on the alternating complexes of the reductions
lifts to a quasi-isomorphism over the completed base. -/
public theorem quasiIso_of_reduction (f : X ⟶ Y)
    (hc : ∀ n (r : Sh), r ∈ Ih → Function.Bijective
      (fun a : ℕ → X.obj ⦋n⦌ => fun k => a k - r • a (k+1)))
    (hd : ∀ n (r : Sh), r ∈ Ih → Function.Bijective
      (fun a : ℕ → Y.obj ⦋n⦌ => fun k => a k - r • a (k+1)))
    (hr : ∀ n, IsSMulRegular (X.obj ⦋n⦌) t)
    (hs : ∀ n, IsSMulRegular (Y.obj ⦋n⦌) t)
    (hf : QuasiIso ((Alt _).map (Functor.whiskerRight f specialize))) :
    QuasiIso ((Alt _).map f) := by
  apply quasiIso_of_specialization _ (fun n => ⟨complete_of_recurrence _ (hc n), hr n⟩)
    (fun n => ⟨complete_of_recurrence _ (hd n), hs n⟩)
  apply (quasiIso_iff_of_arrow_mk_iso _ ((Alt _).map (Functor.whiskerRight f specialize))
    (Arrow.isoMk (specializeAlt X) (specializeAlt Y) ?_)).mpr hf
  ext n
  rfl

end

end Masullo.ADII.Affine.Comparison
