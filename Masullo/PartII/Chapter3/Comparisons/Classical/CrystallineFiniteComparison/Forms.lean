module

public import StacksFrontier.RingTheory.DeRham.Complex
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy
import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-! Functorial de Rham cochains and base change on affine charts. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory KaehlerDifferential HomologicalComplex
open scoped TensorProduct

universe u

section Functors

variable {S : Type u} [CommRing S] {L M : Type u} [CommRing L] [CommRing M]
  [Algebra S L] [Algebra S M]

/-- The ordered product of a function and exact one-forms. -/
@[expose] public def wedge (S : Type u) [CommRing S] {T : Type u} [CommRing T] [Algebra S T]
    {n : ℕ} (x : Fin (n+1) → T) : (deRhamComplex S T).X n :=
  x 0 • exteriorPower.ιMulti T n (fun i => D S T (x i.succ))

/-- Pullback of relative forms along an explicit algebra homomorphism. -/
public def formsMap (g : L →ₐ[S] M) : deRhamComplex S L ⟶ deRhamComplex S M := by
  let := g.toAlgebra
  have : IsScalarTower S L M := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  exact deRhamComplexMap S L M

/-- Pullback acts on every function in an ordered wedge. -/
public theorem formsMap_wedge (g : L →ₐ[S] M) {n : ℕ} (x : Fin (n+1) → L) :
    (formsMap g).f n (wedge S x) = wedge S (g ∘ x) := by
  let := g.toAlgebra
  have : IsScalarTower S L M := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  change mapExteriorPower S L M n
    (x 0 • exteriorPower.ιMulti L n (fun i => D S L (x i.succ))) = _
  rw [map_smul, mapExteriorPower_ιMulti, ← algebraMap_smul M]
  simp only [map_D]
  rfl

/-- Morphisms from the de Rham complex are determined by ordered wedges. -/
public theorem forms_ext {K : CochainComplex (ModuleCat.{u} S) ℕ}
    {g h : deRhamComplex S L ⟶ K}
    (hw : ∀ n (x : Fin (n+1) → L), g.f n (wedge S x) = h.f n (wedge S x)) : g = h := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := S) (D S L)
    (span_range_derivation S L) n) (by rintro _ ⟨x,rfl⟩; exact hw n x)

/-- Relative de Rham cochains as a functor on commutative algebras. -/
@[expose] public def formsFunctor (S : Type u) [CommRing S] :
    CommAlgCat.{u} S ⥤ CochainComplex (ModuleCat.{u} S) ℕ where
  obj T := deRhamComplex S T
  map g := formsMap g.hom
  map_id _T := forms_ext fun _ x => formsMap_wedge _ x
  map_comp g h := forms_ext fun n x =>
    (formsMap_wedge _ x).trans ((congrArg ((formsMap h.hom).f n)
      (formsMap_wedge g.hom x)).trans (formsMap_wedge h.hom _)).symm

end Functors

section ScalarChange

variable {S T : Type u} [CommRing S] [CommRing T] (q : S →+* T)
  {L M : Type u} [CommRing L] [CommRing M] [Algebra S L] [Algebra T M]
local notation "E" => ModuleCat.extendScalars q
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)
local notation "extC" => Functor.mapHomologicalComplex E (ComplexShape.up ℕ)
local notation "ΩL" => deRhamComplex S L
local notation "ΩM" => deRhamComplex T M

/-- Scalar extension of de Rham cochains along a pushout, with the formula
on ordered wedges. The formula fixes the orientation of the comparison. -/
public theorem baseChange (e : letI := q.toAlgebra; (T ⊗[S] L) ≃ₐ[T] M) :
    letI := q.toAlgebra
    ∃ b : (extC).obj ΩL ≅ ΩM,
      ∀ n (x : Fin (n+1) → L), b.hom.f n ((η).app ((ΩL).X n) (wedge S x)) =
        wedge T (fun i => e (1 ⊗ₜ[S] x i)) := by
  let := q.toAlgebra
  let := ((algebraMap T M).comp q).toAlgebra
  have : IsScalarTower S T M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : L →ₐ[S] M := (e.toAlgHom.restrictScalars S).comp Algebra.TensorProduct.includeRight
  let := j.toAlgebra
  have : IsScalarTower S L M := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have : Algebra.IsPushout S T L M := ⟨IsBaseChange.of_equiv e.toLinearEquiv fun _ => rfl⟩
  let ψ := IsLocalization.exteriorPowerMap M (KaehlerDifferential.map S T L M)
  have hw := IsLocalization.exteriorPowerMap_ιMulti M (KaehlerDifferential.map S T L M)
  have h := isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := S) (A' := T) (B := L) (B' := M) ψ hw
  let w : ∀ n, (E).obj ((ΩL).X n) ≅ (ΩM).X n := fun n => (h.1 n).equiv.toModuleIso
  have hd : ∀ n m, (ComplexShape.up ℕ).Rel n m →
      (w n).hom ≫ (ΩM).d n m = (E).map ((ΩL).d n m) ≫ (w m).hom := by
    rintro n _ rfl
    rw [deRhamComplex_d, deRhamComplex_d]
    apply ModuleCat.ExtendScalars.hom_ext
    intro z
    let ω : ⋀[L]^n Ω[L⁄S] := z
    change deRhamDifferential (A := T) (B := M) n ((h.1 n).equiv (1 ⊗ₜ[S] ω)) =
      (h.1 (n+1)).equiv (1 ⊗ₜ[S] deRhamDifferential (A := S) (B := L) n ω)
    rw [IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, one_smul, one_smul]
    exact (h.2 n ω).symm
  refine ⟨Hom.isoOfComponents w hd, fun n x => ?_⟩
  change (h.1 n).equiv (1 ⊗ₜ[S]
    (x 0 • exteriorPower.ιMulti L n (fun i => D S L (x i.succ)))) = _
  rw [IsBaseChange.equiv_tmul, one_smul, LinearMap.restrictScalars_apply, map_smul]
  simp only [ψ, hw, map_D]
  exact (algebraMap_smul M (x 0) _).symm

/-- The scalar extension of the ordered wedges still determines maps of
complexes, even for nonflat scalar extension. -/
public theorem extended_ext {K : CochainComplex (ModuleCat.{u} T) ℕ}
    {g h : (extC).obj ΩL ⟶ K}
    (hw : ∀ n (x : Fin (n+1) → L), g.f n ((η).app ((ΩL).X n) (wedge S x)) =
      h.f n ((η).app ((ΩL).X n) (wedge S x))) : g = h := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.ExtendScalars.hom_ext
  have e : (η).app ((ΩL).X n) ≫ (ModuleCat.restrictScalars q).map (g.f n) =
      (η).app ((ΩL).X n) ≫ (ModuleCat.restrictScalars q).map (h.f n) := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := S) (D S L)
      (span_range_derivation S L) n) (by rintro _ ⟨x,rfl⟩; exact hw n x)
  exact ConcreteCategory.congr_hom e

end ScalarChange

/-- Base change of the rings of affine sections, with the base on the left. -/
@[expose] public def tensorFunctor (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] :
    CommAlgCat.{u} R ⥤ CommAlgCat.{u} T where
  obj L := CommAlgCat.of T (T ⊗[R] L)
  map g := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id T T) g.hom)
  map_id _L := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, hx, hy, map_add]
    | tmul t x => rfl
  map_comp g h := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, hx, hy, map_add]
    | tmul t x => rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
