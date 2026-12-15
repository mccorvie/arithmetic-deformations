module

public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. The Cartier fibre of the alternating
cochain complex of a cosimplicial algebra. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory HomologicalComplex AlgebraicTopology
open CochainComplex.DerivedExtensionScalars
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Diagram

variable {S : Type u} [CommRing S] (I : Ideal S)
local notation "F" => S ⧸ I
local notation "qI" => Ideal.Quotient.mk I
local notation "U" T => forget₂ (CommAlgCat T) (AlgCat T) ⋙ forget₂ (AlgCat T) (ModuleCat T)
local notation "extN" => ComplexShape.embeddingUpNat

/-- Reduction of algebras over S to algebras over S/I, using the actual
quotient by the extended ideal in each algebra. -/
@[expose] def cartierFibre : CommAlgCat.{u} S ⥤ CommAlgCat.{u} F where
  obj T := CommAlgCat.of F (T ⧸ I.map (algebraMap S T))
  map f := CommAlgCat.ofHom <| AlgHom.extendScalarsOfSurjective
    (show Function.Surjective (algebraMap S F) from Ideal.Quotient.mk_surjective)
    (Ideal.quotientMapₐ _ f.hom (by
      rw [← Ideal.map_le_iff_le_comap]
      exact (Ideal.map_map _ f.hom.toRingHom).trans_le
        (congrArg (fun g => I.map g) f.hom.comp_algebraMap).le))
  map_id T := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp f g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- In particular all the cofaces and codegeneracies reduce on representatives. -/
theorem cartierFibre_map_mk {T T' : CommAlgCat.{u} S} (f : T ⟶ T') (x : T) :
    ((cartierFibre I).map f).hom (Ideal.Quotient.mk (I.map (algebraMap S T)) x) =
      Ideal.Quotient.mk (I.map (algebraMap S T')) (f.hom x) := rfl

private def fibreTensorIso :
    cartierFibre I ⋙ (U F) ≅ (U S) ⋙ ModuleCat.extendScalars qI :=
  NatIso.ofComponents
    (fun T => (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).toLinearEquiv.toModuleIso)
    (by
      intro T T' f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)

/-- Alternating cochains of the algebra diagram, before extension by zero
from natural to integral degrees. -/
@[expose] def affineCochains (T : Type u) [CommRing T] :
    CosimplicialObject (CommAlgCat.{u} T) ⥤ CochainComplex (ModuleCat.{u} T) ℕ :=
  (CosimplicialObject.whiskering _ _).obj (U T) ⋙ alternatingCofaceMapComplex _

/-- The functor with object part `affineComplex` from ADIV §5.3. -/
@[expose] def affineComplexFunctor (T : Type u) [CommRing T] :
    CosimplicialObject (CommAlgCat.{u} T) ⥤ DerivedCategory (ModuleCat.{u} T) :=
  affineCochains T ⋙ (extN).extendFunctor _ ⋙ DerivedCategory.Q

private def fibreCochainIso :
    affineCochains S ⋙ (ModuleCat.extendScalars qI).mapHomologicalComplex (.up ℕ) ≅
      (CosimplicialObject.whiskering _ _).obj (cartierFibre I) ⋙ affineCochains F := by
  let E := ModuleCat.extendScalars.{u,u,u} qI
  let : E.Additive := (ModuleCat.extendRestrictScalarsAdj qI).left_adjoint_additive
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso E
  let a := Functor.isoWhiskerLeft ((CosimplicialObject.whiskering _ _).obj (U S)) e
  let b := (CosimplicialObject.whiskering _ _).mapIso (fibreTensorIso I).symm
  exact a ≪≫ Functor.isoWhiskerRight b (alternatingCofaceMapComplex _)

private def fibreExtendIso :
    (extN).extendFunctor (ModuleCat.{u} S) ⋙ (ModuleCat.extendScalars qI).mapHomologicalComplex (.up ℤ) ≅
      (ModuleCat.extendScalars qI).mapHomologicalComplex (.up ℕ) ⋙
        (extN).extendFunctor (ModuleCat.{u} F) :=
  NatIso.ofComponents
    (fun K => (mapHomologicalComplexExtendIso (ModuleCat.extendScalars qI) K extN).symm)
    (fun f => mapHomologicalComplexExtendIso_inv_naturality _ _ f extN)

/-- Passage from ordinary scalar extension of the integral complex to the
alternating complex of the actual quotient algebras, naturally in the diagram. -/
private def fibreOrdinaryIso :
    (affineCochains S ⋙ (extN).extendFunctor _) ⋙ extensionOfScalarsComplexGeneral.{u,0,u} qI ≅
      (CosimplicialObject.whiskering _ _).obj (cartierFibre I) ⋙ affineComplexFunctor F :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (affineCochains S) (fibreExtendIso I) ≪≫
      Functor.isoWhiskerRight (fibreCochainIso I) ((extN).extendFunctor _)) DerivedCategory.Q

/-- Canonical comparison for every diagram, without hypotheses on the terms. -/
def affineFibreComparison :
    affineComplexFunctor S ⋙ (totalDerivedExtensionScalars.{u,u,0} qI).functor ⟶
      (CosimplicialObject.whiskering _ _).obj (cartierFibre I) ⋙ affineComplexFunctor F :=
  Functor.whiskerLeft (affineCochains S ⋙ (extN).extendFunctor _)
    (totalDerivedExtensionScalars.{u,u,0} qI).comparison ≫ (fibreOrdinaryIso I).hom

private theorem extend_regular (K : CochainComplex (ModuleCat.{u} S) ℕ) (d : S)
    (h : ∀ i, IsSMulRegular (K.X i) d) (j : ℤ) :
    IsSMulRegular ((K.extend extN).X j) d := by
  by_cases hj : ∃ i, (extN).f i = j
  · obtain ⟨i, hi⟩ := hj
    exact ((K.extendXIso extN hi).toLinearEquiv.isSMulRegular_congr d).mpr (h i)
  · have : Subsingleton ((K.extend extN).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X extN j (fun i hi => hj ⟨i, hi⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The comparison with the alternating
cofaces of the fibre is invertible if the Cartier equation stays regular
in all degrees of the diagram. -/
theorem isIso_affineFibreComparison (d : S) (hI : I = Ideal.span {d}) (hd : IsRegular d)
    (D : CosimplicialObject (CommAlgCat.{u} S)) (hD : ∀ a, IsSMulRegular (D.obj a) d) :
    IsIso ((affineFibreComparison I).app D) := by
  let K := (affineCochains S).obj D
  let L := totalDerivedExtensionScalars.{u,u,0} qI
  have : IsIso (L.comparison.app (K.extend extN)) :=
    isIso_quotientComparison_of_regular I d hI hd _
      (extend_regular K d (fun i => hD ⦋i⦌))
  change IsIso (L.comparison.app (K.extend extN) ≫ (fibreOrdinaryIso I).hom.app D)
  infer_instance

/-- On any family of diagrams with regular terms the comparison is a natural
isomorphism. The arrows may be arbitrary maps of cosimplicial algebras. -/
def affineFibreNatIso {ι : Type*} [Category* ι]
    (D : ι ⥤ CosimplicialObject (CommAlgCat.{u} S)) (d : S)
    (hI : I = Ideal.span {d}) (hd : IsRegular d)
    (hD : ∀ i a, IsSMulRegular ((D.obj i).obj a) d) :
    D ⋙ affineComplexFunctor S ⋙ (totalDerivedExtensionScalars.{u,u,0} qI).functor ≅
    D ⋙ (CosimplicialObject.whiskering _ _).obj (cartierFibre I) ⋙ affineComplexFunctor F :=
  let α := Functor.whiskerLeft D (affineFibreComparison I)
  letI : ∀ i, IsIso (α.app i) := fun i => isIso_affineFibreComparison I d hI hd _ (hD i)
  letI := NatIso.isIso_of_isIso_app α
  asIso α

/-- The alternating coface differential as an additive map of the original rings. -/
@[expose] def diagonalDifferential (D : CosimplicialObject (CommAlgCat.{u} S)) (n : ℕ) :
    D.obj ⦋n⦌ →+ D.obj ⦋n+1⦌ :=
  ∑ i : Fin (n+2), ((-1 : ℤ) ^ i.val) •
    (D.map (SimplexCategory.δ i)).hom.toRingHom.toAddMonoidHom

theorem diagonalDifferential_apply (D : CosimplicialObject (CommAlgCat.{u} S)) (n : ℕ)
    (x : D.obj ⦋n⦌) :
    diagonalDifferential D n x =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • (D.map (SimplexCategory.δ i)).hom x := by
  simp only [diagonalDifferential, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
  rfl

theorem affineCochains_d_apply (D : CosimplicialObject (CommAlgCat.{u} S)) (n : ℕ)
    (x : D.obj ⦋n⦌) :
    (((affineCochains S).obj D).d n (n+1)) x = diagonalDifferential D n x := by
  let X : CosimplicialObject (ModuleCat.{u} S) := D ⋙ (U S)
  have hv (z : X.obj ⦋n⦌) :
      (AlternatingCofaceMapComplex.objD X n).hom z =
        ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • X.δ i z := by
    simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply]
  have h := Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d X n
  change (((alternatingCofaceMapComplex _).obj X).d n (n+1)).hom x = _
  rw [h]
  exact (hv x).trans (diagonalDifferential_apply D n x).symm

/-- On the quotient algebras the differential is the signed sum of the
original cofaces followed by reduction, with the signs of ADIV §6.2. -/
theorem cartierFibre_d_mk (D : CosimplicialObject (CommAlgCat.{u} S)) (n : ℕ)
    (x : D.obj ⦋n⦌) :
    (((affineCochains F).obj (D ⋙ cartierFibre I)).d n (n+1))
      (Ideal.Quotient.mk (I.map (algebraMap S (D.obj ⦋n⦌))) x) =
      Ideal.Quotient.mk (I.map (algebraMap S (D.obj ⦋n+1⦌))) (diagonalDifferential D n x) := by
  refine (affineCochains_d_apply (D ⋙ cartierFibre I) n _).trans ?_
  refine (diagonalDifferential_apply (D ⋙ cartierFibre I) n _).trans ?_
  rw [diagonalDifferential_apply D, map_sum]
  simp only [map_zsmul]
  rfl

end Diagram

section Classes

variable {S : Type u} [CommRing S] (I : Ideal S)
variable (D : CosimplicialObject (CommAlgCat.{u} S))
local notation "F" => S ⧸ I
local notation "K" => Functor.obj (affineCochains F) (D ⋙ cartierFibre I)
local notation "red" a:arg => Ideal.Quotient.mk (Ideal.map (algebraMap S (D.obj a)) I)

private theorem homology_range (L : CochainComplex (ModuleCat.{u} S) ℕ) (n : ℕ) (x : L.X n) :
    L.pOpcycles n x ∈ LinearMap.range (L.homologyι n).hom ↔ L.d n (n+1) x = 0 := by
  let t := ShortComplex.mk _ _ (L.homologyι_comp_fromOpcycles n (n+1))
  have ht : t.Exact := t.exact_of_f_is_kernel
    (L.homologyIsKernel n (n+1) (ComplexShape.next_eq' _ rfl))
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht
  exact (h (L.pOpcycles n x)).symm.trans (by
    change L.fromOpcycles n (n+1) (L.pOpcycles n x) = 0 ↔ _
    rw [← ConcreteCategory.comp_apply, p_fromOpcycles])

/-- The cohomology inside cochains modulo boundaries is precisely the
classes whose alternating coboundary vanishes modulo the extended ideal. -/
theorem mem_fibreHomology_iff (n : ℕ) (x : D.obj ⦋n⦌) :
    (K).pOpcycles n ((red ⦋n⦌) x) ∈ LinearMap.range ((K).homologyι n).hom ↔
    (red ⦋n+1⦌) (diagonalDifferential D n x) = 0 :=
  (homology_range K n _).trans (iff_of_eq (congrArg (· = 0) (cartierFibre_d_mk I D n x)))

/-- Positive-degree cochains modulo boundaries have the same kernel on
representatives as the explicit boundary quotient of §6.2. -/
theorem fibreClass_eq_zero_iff (n : ℕ) (x : D.obj ⦋n+1⦌) :
    (K).pOpcycles (n+1) ((red ⦋n+1⦌) x) = 0 ↔
      (red ⦋n+1⦌) x ∈ ((red ⦋n+1⦌).toAddMonoidHom.comp (diagonalDifferential D n)).range := by
  let t := ShortComplex.mk _ _ ((K).d_pOpcycles n (n+1))
  have ht : t.Exact := t.exact_of_g_is_cokernel
    ((K).opcyclesIsCokernel n (n+1) (ComplexShape.prev_eq' _ rfl))
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht
  refine (h _).trans ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap S (D.obj ⦋n⦌))) z
    exact ⟨y, (cartierFibre_d_mk I D n y).symm.trans hz⟩
  · rintro ⟨y, hy⟩
    exact ⟨(red ⦋n⦌) y, (cartierFibre_d_mk I D n y).trans hy⟩

/-- A linear symbol map into cochains modulo boundaries, injective with
the closed classes as image, identifies its source with fibre cohomology.
This also works in degree zero, where there are no boundaries. -/
def fibreHomologyEquivOfSymbols {M : Type u} [AddCommGroup M] [Module F M] (n : ℕ)
    (σ : M →ₗ[F] (K).opcycles n) (hi : Function.Injective σ)
    (hr : ∀ x : D.obj ⦋n⦌, (K).pOpcycles n ((red ⦋n⦌) x) ∈ LinearMap.range σ ↔
      (red ⦋n+1⦌) (diagonalDifferential D n x) = 0) :
    M ≃ₗ[F] (K).homology n := by
  let ι := ((K).homologyι n).hom
  have hι : Function.Injective ι := (ModuleCat.mono_iff_injective _).mp inferInstance
  have he : LinearMap.range σ = LinearMap.range ι := by
    ext y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((K).pOpcycles n)).mp inferInstance y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap S (D.obj ⦋n⦌))) z
    exact (hr x).trans (mem_fibreHomology_iff I D n x).symm
  exact LinearEquiv.ofInjective σ hi ≪≫ₗ LinearEquiv.ofEq _ _ he ≪≫ₗ
    (LinearEquiv.ofInjective ι hι).symm

/-- Comparison with the additive quotient used to state the symbol formula in
§6.2. This keeps the C-module on the categorical cokernel, without imposing
a new module instance on an additive quotient. -/
def fibreBoundaryQuotientEquiv (n : ℕ) :
    ((D.obj ⦋n+1⦌ ⧸ I.map (algebraMap S (D.obj ⦋n+1⦌))) ⧸
      ((red ⦋n+1⦌).toAddMonoidHom.comp (diagonalDifferential D n)).range) ≃+
      (K).opcycles (n+1) := by
  let f : (D.obj ⦋n+1⦌ ⧸ I.map (algebraMap S (D.obj ⦋n+1⦌))) →+ (K).opcycles (n+1) :=
    ((K).pOpcycles (n+1)).hom.toAddMonoidHom
  have he : ((red ⦋n+1⦌).toAddMonoidHom.comp (diagonalDifferential D n)).range = f.ker := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (fibreClass_eq_zero_iff I D n x).symm
  have hs : Function.Surjective f := (ModuleCat.epi_iff_surjective ((K).pOpcycles (n+1))).mp
    inferInstance
  exact (QuotientAddGroup.quotientAddEquivOfEq he).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hs)

/-- On representatives the quotient comparison is the canonical projection. -/
theorem fibreBoundaryQuotientEquiv_mk (n : ℕ) (x : D.obj ⦋n+1⦌) :
    fibreBoundaryQuotientEquiv I D n
      (QuotientAddGroup.mk' ((red ⦋n+1⦌).toAddMonoidHom.comp
        (diagonalDifferential D n)).range ((red ⦋n+1⦌) x)) =
      (K).pOpcycles (n+1) ((red ⦋n+1⦌) x) := by
  unfold fibreBoundaryQuotientEquiv
  rfl

/-- A symbol map in the additive quotient of §6.2 supplies the linear
symbol criterion once scalar compatibility has been checked. This isolates
the extra property needed to pass from an additive to a module comparison. -/
theorem fibreSymbols_of_additive {M : Type u} [AddCommGroup M] [Module F M] (n : ℕ)
    (σ : M →+ ((D.obj ⦋n+1⦌ ⧸ I.map (algebraMap S (D.obj ⦋n+1⦌))) ⧸
      ((red ⦋n+1⦌).toAddMonoidHom.comp (diagonalDifferential D n)).range))
    (hi : Function.Injective σ)
    (hr : ∀ x : D.obj ⦋n+1⦌,
      QuotientAddGroup.mk' ((red ⦋n+1⦌).toAddMonoidHom.comp
        (diagonalDifferential D n)).range ((red ⦋n+1⦌) x) ∈ σ.range ↔
          (red ⦋n+2⦌) (diagonalDifferential D (n+1) x) = 0)
    (hlin : ∀ (c : F) (y : M), fibreBoundaryQuotientEquiv I D n (σ (c • y)) =
      c • fibreBoundaryQuotientEquiv I D n (σ y)) :
    ∃ f : M →ₗ[F] (K).opcycles (n+1), Function.Injective f ∧
      ∀ x : D.obj ⦋n+1⦌, (K).pOpcycles (n+1) ((red ⦋n+1⦌) x) ∈ LinearMap.range f ↔
        (red ⦋n+2⦌) (diagonalDifferential D (n+1) x) = 0 := by
  let e := fibreBoundaryQuotientEquiv I D n
  let f : M →ₗ[F] (K).opcycles (n+1) :=
    { e.toAddMonoidHom.comp σ with map_smul' := hlin }
  refine ⟨f, e.injective.comp hi, fun x => ?_⟩
  rw [← hr, ← fibreBoundaryQuotientEquiv_mk]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, e.injective hy⟩, fun ⟨y, hy⟩ => ⟨y, congrArg e hy⟩⟩

end Classes

section Bockstein

variable {S : Type u} [CommRing S] (I : Ideal S)
variable (D : CosimplicialObject (CommAlgCat.{u} S))
local notation "F" => S ⧸ I
local notation "K" => Functor.obj (affineCochains F) (D ⋙ cartierFibre I)
local notation "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap S (D.obj ⦋n⦌)) I)
local notation "δ" => diagonalDifferential D

/-- Quotient a cochain first by the Cartier ideal and then by coboundaries. -/
def fibreProjection (n : ℕ) : D.obj ⦋n⦌ →+ (K).opcycles n :=
  ((K).pOpcycles n).hom.toAddMonoidHom.comp (red n).toAddMonoidHom

theorem fibreProjection_apply (n : ℕ) (x : D.obj ⦋n⦌) :
    fibreProjection I D n x = (K).pOpcycles n ((red n) x) := by
  unfold fibreProjection
  rfl

theorem fibreProjection_smul (n : ℕ) (s : S) (x : D.obj ⦋n⦌) :
    fibreProjection I D n (s • x) = Ideal.Quotient.mk I s • fibreProjection I D n x := by
  rw [fibreProjection_apply, fibreProjection_apply]
  exact ((K).pOpcycles n).hom.map_smul (Ideal.Quotient.mk I s) ((red n) x)

theorem diagonalDifferential_smul (n : ℕ) (s : S) (x : D.obj ⦋n⦌) :
    δ n (s • x) = s • δ n x := by
  rw [← affineCochains_d_apply, ← affineCochains_d_apply]
  exact (((affineCochains S).obj D).d n (n+1)).hom.map_smul s x

theorem diagonalDifferential_square (n : ℕ) (x : D.obj ⦋n⦌) :
    δ (n+1) (δ n x) = 0 := by
  rw [← affineCochains_d_apply, ← affineCochains_d_apply]
  exact ConcreteCategory.congr_hom (((affineCochains S).obj D).d_comp_d n (n+1) (n+2)) x

private theorem reduction_zero_iff (d : S) (hI : I = Ideal.span {d}) (n : ℕ)
    (x : D.obj ⦋n⦌) : (red n) x = 0 ↔ ∃ y : D.obj ⦋n⦌, x = d • y := by
  rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton]
  simp only [Algebra.smul_def, dvd_def]

/-- The oriented Bockstein is independent of the representative of a
cohomology class. If the residue of x is a boundary, the quotient of its
coboundary by the equation is itself an integral coboundary. -/
private theorem divide_boundary (d : S) (hI : I = Ideal.span {d})
    (hd : ∀ a, IsSMulRegular (D.obj a) d) (n : ℕ)
    (x : D.obj ⦋n⦌) (b : D.obj ⦋n+1⦌) (hx : fibreProjection I D n x = 0)
    (hb : δ n x = d • b) : fibreProjection I D (n+1) b = 0 := by
  rw [fibreProjection_apply] at hx ⊢
  suffices ∃ y : D.obj ⦋n⦌, δ n x = δ n (d • y) by
    obtain ⟨y, hy⟩ := this
    rw [hb, diagonalDifferential_smul] at hy
    exact (fibreClass_eq_zero_iff I D n b).mpr
      ⟨y, congrArg (red (n+1)) (hd ⦋n+1⦌ hy).symm⟩
  cases n with
  | zero =>
    have hz := (ModuleCat.mono_iff_injective ((K).pOpcycles 0)).mp inferInstance
      (hx.trans (map_zero ((K).pOpcycles 0).hom).symm)
    obtain ⟨y, hy⟩ := (reduction_zero_iff I D d hI 0 x).mp hz
    exact ⟨y, congrArg (δ 0) hy⟩
  | succ n =>
    obtain ⟨z, hz⟩ := (fibreClass_eq_zero_iff I D n x).mp hx
    have h : (red (n+1)) (x - δ n z) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hz.symm
    obtain ⟨y, hy⟩ := (reduction_zero_iff I D d hI _ _).mp h
    exact ⟨y, by rw [← hy, map_sub, diagonalDifferential_square, sub_zero]⟩

private theorem bockstein_representative (d : S) (hI : I = Ideal.span {d})
    (n : ℕ) (c : (K).homology n) :
    ∃ (x : D.obj ⦋n⦌) (b : D.obj ⦋n+1⦌),
      (K).homologyι n c = fibreProjection I D n x ∧ δ n x = d • b := by
  obtain ⟨r, hr⟩ := (ModuleCat.epi_iff_surjective ((K).pOpcycles n)).mp inferInstance
    ((K).homologyι n c)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap S (D.obj ⦋n⦌))) r
  have hx := (mem_fibreHomology_iff I D n x).mp ⟨c, hr.symm⟩
  obtain ⟨b, hb⟩ := (reduction_zero_iff I D d hI _ _).mp hx
  exact ⟨x, b, hr.symm, hb⟩

private theorem bockstein_value (d : S) (hI : I = Ideal.span {d})
    (hd : ∀ a, IsSMulRegular (D.obj a) d) (n : ℕ) (c : (K).homology n) :
    ∃ y : (K).homology (n+1), ∀ (x : D.obj ⦋n⦌) (b : D.obj ⦋n+1⦌),
      (K).homologyι n c = fibreProjection I D n x → δ n x = d • b →
      (K).homologyι (n+1) y = fibreProjection I D (n+1) b := by
  obtain ⟨x, b, hx, hb⟩ := bockstein_representative I D d hI n c
  have hz : δ (n+1) b = 0 := hd ⦋n+2⦌ (by
    change d • δ (n+1) b = d • (0 : D.obj ⦋n+2⦌)
    rw [← diagonalDifferential_smul, ← hb, diagonalDifferential_square, smul_zero])
  obtain ⟨y, hy⟩ := (mem_fibreHomology_iff I D (n+1) b).mpr (by rw [hz, map_zero])
  refine ⟨y, fun x' b' hx' hb' => ?_⟩
  have he : (K).homologyι (n+1) y = fibreProjection I D (n+1) b := hy
  rw [he, ← sub_eq_zero, ← map_sub]
  exact divide_boundary I D d hI hd n (x - x') (b - b')
    (by rw [map_sub, ← hx, ← hx', sub_self])
    (by rw [map_sub, hb, hb', smul_sub])

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. With the conormal oriented by d, the
Bockstein on ordinary fibre cohomology sends a lift x with δx = d b to
the class of b. The formula characterizes a unique linear map in every
degree, including degree zero. -/
theorem fibreBockstein_existsUnique (d : S) (hI : I = Ideal.span {d})
    (hd : ∀ a, IsSMulRegular (D.obj a) d) (n : ℕ) :
    ∃! β : (K).homology n →ₗ[F] (K).homology (n+1),
      ∀ (c : (K).homology n) (x : D.obj ⦋n⦌) (b : D.obj ⦋n+1⦌),
        (K).homologyι n c = fibreProjection I D n x → δ n x = d • b →
        (K).homologyι (n+1) (β c) = fibreProjection I D (n+1) b := by
  choose f hf using bockstein_value I D d hI hd n
  have hi := (ModuleCat.mono_iff_injective ((K).homologyι (n+1))).mp inferInstance
  have hAdd (c c' : (K).homology n) : f (c+c') = f c + f c' := by
    obtain ⟨x, b, hx, hb⟩ := bockstein_representative I D d hI n c
    obtain ⟨x', b', hx', hb'⟩ := bockstein_representative I D d hI n c'
    apply hi
    rw [hf (c+c') (x+x') (b+b') (by rw [map_add, hx, hx', map_add])
      (by rw [map_add, hb, hb', smul_add]), map_add, map_add,
      hf c x b hx hb, hf c' x' b' hx' hb']
  have hSmul (a : F) (c : (K).homology n) : f (a • c) = a • f c := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨x, b, hx, hb⟩ := bockstein_representative I D d hI n c
    apply hi
    have hw : (K).homologyι n (Ideal.Quotient.mk I s • c) =
        fibreProjection I D n (s • x) := by
      rw [fibreProjection_smul, ← hx]
      exact ((K).homologyι n).hom.map_smul _ _
    rw [hf _ (s • x) (s • b) hw (by rw [diagonalDifferential_smul, hb, smul_comm s d]),
      fibreProjection_smul, ← hf c x b hx hb]
    exact (((K).homologyι (n+1)).hom.map_smul _ _).symm
  let β : (K).homology n →ₗ[F] (K).homology (n+1) :=
    { toFun := f, map_add' := hAdd, map_smul' := hSmul }
  refine ⟨β, hf, fun g hg => ?_⟩
  apply LinearMap.ext
  intro c
  obtain ⟨x, b, hx, hb⟩ := bockstein_representative I D d hI n c
  exact hi ((hg c x b hx hb).trans (hf c x b hx hb).symm)

/-- Oriented Bockstein on the reduced cochain complex. -/
def fibreBockstein (d : S) (hI : I = Ideal.span {d})
    (hd : ∀ a, IsSMulRegular (D.obj a) d) (n : ℕ) :
    (K).homology n →ₗ[F] (K).homology (n+1) :=
  (fibreBockstein_existsUnique I D d hI hd n).exists.choose

/-- The value on a cochain lifted before reduction. -/
theorem fibreBockstein_apply (d : S) (hI : I = Ideal.span {d})
    (hd : ∀ a, IsSMulRegular (D.obj a) d) (n : ℕ)
    (c : (K).homology n) (x : D.obj ⦋n⦌) (b : D.obj ⦋n+1⦌)
    (hx : (K).homologyι n c = fibreProjection I D n x) (hb : δ n x = d • b) :
    (K).homologyι (n+1) (fibreBockstein I D d hI hd n c) = fibreProjection I D (n+1) b :=
  (fibreBockstein_existsUnique I D d hI hd n).exists.choose_spec c x b hx hb

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. The class of the divided coboundary can
be computed entirely modulo I². In the orientation d, solving the first
order lifting equation determines its residue uniquely, before passing
to cohomology. -/
theorem fibreBockstein_mod_square (d : S) (hI : I = Ideal.span {d})
    (hd : ∀ a, IsSMulRegular (D.obj a) d) (n : ℕ)
    (c : (K).homology n) (x : D.obj ⦋n⦌)
    (hx : (K).homologyι n c = fibreProjection I D n x) :
    let q := Ideal.Quotient.mk ((I ^ 2).map (algebraMap S (D.obj ⦋n+1⦌)))
    ∃ b : D.obj ⦋n+1⦌, δ n x = d • b ∧
      (∀ b' : D.obj ⦋n+1⦌, q (δ n x) = q (d • b') ↔ (red (n+1)) b = (red (n+1)) b') ∧
      (K).homologyι (n+1) (fibreBockstein I D d hI hd n c) = fibreProjection I D (n+1) b := by
  intro q
  have hz := (mem_fibreHomology_iff I D n x).mp ⟨c, hx.trans (fibreProjection_apply I D n x)⟩
  obtain ⟨b, hb⟩ := (reduction_zero_iff I D d hI n.succ _).mp hz
  refine ⟨b, hb, fun b' => ?_, fibreBockstein_apply I D d hI hd n c x b hx hb⟩
  have h2 : I ^ 2 = Ideal.span {d ^ 2} := by rw [hI, Ideal.span_singleton_pow]
  rw [hb, ← sub_eq_zero, ← map_sub, ← smul_sub, ← sub_eq_zero (a := (red (n+1)) b),
    ← map_sub, reduction_zero_iff I D d hI, reduction_zero_iff (I ^ 2) D _ h2]
  exact exists_congr fun t => by rw [pow_two, mul_smul, (hd ⦋n+1⦌).eq_iff]

/-- A divided coboundary is already a cocycle before reduction. -/
theorem fibreBockstein_square (d : S) (hI : I = Ideal.span {d})
    (hd : ∀ a, IsSMulRegular (D.obj a) d) (n : ℕ) (c : (K).homology n) :
    fibreBockstein I D d hI hd (n+1) (fibreBockstein I D d hI hd n c) = 0 := by
  obtain ⟨x, b, hx, hb⟩ := bockstein_representative I D d hI n c
  have hz : δ (n+1) b = d • (0 : D.obj ⦋n+2⦌) := hd ⦋n+2⦌ (by
    change d • δ (n+1) b = d • d • (0 : D.obj ⦋n+2⦌)
    rw [← diagonalDifferential_smul, ← hb, diagonalDifferential_square, smul_zero, smul_zero])
  apply (ModuleCat.mono_iff_injective ((K).homologyι (n+2))).mp inferInstance
  rw [fibreBockstein_apply I D d hI hd (n+1) _ b 0
    (fibreBockstein_apply I D d hI hd n c x b hx hb) hz, map_zero, map_zero]

variable {D' : CosimplicialObject (CommAlgCat.{u} S)} (α : D ⟶ D')
local notation "g" => CategoryTheory.Functor.map (affineCochains F) (Functor.whiskerRight α (cartierFibre I))
local notation "K'" => Functor.obj (affineCochains F) (D' ⋙ cartierFibre I)

/-- The map on cohomology carries a represented class to the class of
the mapped representative. -/
theorem fibreHomologyMap_apply (n : ℕ) (c : (K).homology n) (x : D.obj ⦋n⦌)
    (hx : (K).homologyι n c = fibreProjection I D n x) :
    (K').homologyι n (homologyMap g n c) =
      fibreProjection I D' n ((α.app ⦋n⦌).hom x) := by
  rw [← ConcreteCategory.comp_apply, homologyι_naturality, ConcreteCategory.comp_apply,
    hx, fibreProjection_apply, fibreProjection_apply]
  exact ConcreteCategory.congr_hom (p_opcyclesMap g n) ((red n) x)

/-- Naturality of the cochain Bockstein for arbitrary diagram maps, including
evaluation of a Čech–Alexander resolution on an Adams diagonal. -/
theorem fibreBockstein_naturality (d : S) (hI : I = Ideal.span {d})
    (hd : ∀ a, IsSMulRegular (D.obj a) d) (hd' : ∀ a, IsSMulRegular (D'.obj a) d)
    (n : ℕ) (c : (K).homology n) :
    homologyMap g (n+1) (fibreBockstein I D d hI hd n c) =
      fibreBockstein I D' d hI hd' n (homologyMap g n c) := by
  obtain ⟨x, b, hx, hb⟩ := bockstein_representative I D d hI n c
  have hδ : diagonalDifferential D' n ((α.app ⦋n⦌).hom x) = d • (α.app ⦋n+1⦌).hom b := by
    rw [← map_smul, ← hb, ← affineCochains_d_apply, ← affineCochains_d_apply]
    exact ConcreteCategory.congr_hom (((affineCochains S).map α).comm n (n+1)) x
  apply (ModuleCat.mono_iff_injective ((K').homologyι (n+1))).mp inferInstance
  exact (fibreHomologyMap_apply I D α (n+1) _ b
    (fibreBockstein_apply I D d hI hd n c x b hx hb)).trans
      (fibreBockstein_apply I D' d hI hd' n _ _ _ (fibreHomologyMap_apply I D α n c x hx) hδ).symm

end Bockstein

end Masullo.ADIV.PrimeComparison
