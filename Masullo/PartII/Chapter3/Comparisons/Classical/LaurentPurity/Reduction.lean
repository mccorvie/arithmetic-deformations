module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Lift
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentPurity
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Module.Torsion.Basic
import StacksFrontier.Homology.KFlat.BaseChange

/-!
# From ordinary scalar reduction to coefficients on the reduced fibre

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1838).
Complete II.3.8.4.1, pp. 210–211 (`2:thm:p-etale`, lines 17453–17523).

We test flatness and apply purity over S/J, then return to S-modules
using the projection formula. For a principal ideal we also handle the
S-module valued reduction in the crystalline Poincaré lemma.
-/

noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory MonoidalCategory HomologicalComplex

universe u
variable {S : Type u} [CommRing S]

section Quotient

variable (J : Ideal S)

local notation "q" => Ideal.Quotient.mk J
local notation "extJ" => ModuleCat.extendScalars q
local notation "resJ" => ModuleCat.restrictScalars q
local notation "reduceJ" => Functor.mapHomologicalComplex (extJ) (ComplexShape.up ℤ)

private def projectionIso (M : ModuleCat.{u} (S ⧸ J)) :
    (extJ) ⋙ tensorLeft M ⋙ (resJ) ≅ tensorLeft ((resJ).obj M) :=
  NatIso.ofComponents (projectionFormulaIso q M) (fun f => projectionFormulaIso_natural_right q M f)

/-- The closed-fibre coefficient test for a complex K, in particular a cone.
All three hypotheses on the complex concern only its ordinary reduction.
The conclusion is over S for every module annihilated by J. -/
public theorem acyclic_tensor_of_acyclic_reduction [IsNoetherianRing (S ⧸ J)]
    (K : CochainComplex (ModuleCat.{u} S) ℤ)
    (hK : ∀ i, Module.Flat (S ⧸ J) (((reduceJ).obj K).X i))
    (ha : ((reduceJ).obj K).Acyclic)
    (n : ℤ) (hn : CochainComplex.IsStrictlyGE ((reduceJ).obj K) n)
    (M : ModuleCat.{u} S) (hm : J ≤ Module.annihilator S M) :
    (((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  have hM : Module.IsTorsionBySet S M J := fun x a => Module.mem_annihilator.mp (hm a.property) x
  let := hM.module
  let N := ModuleCat.of (S ⧸ J) M
  have ht := acyclic_tensor_of_isStrictlyGE _ hK ha n hn N
  let e := NatIso.mapHomologicalComplex (projectionIso J N) (.up ℤ)
  intro i
  apply ExactAt.of_iso _ (e.app K)
  exact (ht i).map (resJ)

end Quotient

section Scalar

variable (r : S)

local notation "I" => Ideal.span {(r : S)}
local notation "π" => Ideal.Quotient.mk I
local notation "E" => ModuleCat.extendScalars π
local notation "U" => ModuleCat.restrictScalars π
local notation "red" => Functor.mapHomologicalComplex (scalarReduction r) (ComplexShape.up ℕ)

private def reductionIso : scalarReduction r ≅ (E) ⋙ (U) :=
  NatIso.ofComponents (fun M => (QuotSMulTop.equivQuotTensor r M).toModuleIso)
    (fun f => ModuleCat.hom_ext (QuotSMulTop.equivQuotTensor_naturality r f.hom))

variable {X Y : CochainComplex (ModuleCat.{u} S) ℕ}

private theorem reduction_quasiIso (f : X ⟶ Y) (hf : QuasiIso ((red).map f)) :
    QuasiIso (((E).mapHomologicalComplex (.up ℕ)).map f) := by
  apply (quasiIso_map_iff_of_preservesHomology _ (U)).mp
  let e := NatIso.mapHomologicalComplex (reductionIso r) (.up ℕ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso e (Arrow.mk f))).mp hf

/-- A quasi-isomorphism after scalar reduction stays a quasi-isomorphism
with every coefficient killed by r, assuming flatness only on the reduced
fibre. Neither multiplication by r nor the original map has to be injective. -/
public theorem quasiIso_tensor_of_scalarReduction [IsNoetherianRing (S ⧸ I)]
    (f : X ⟶ Y) (hf : QuasiIso ((red).map f))
    (hX : ∀ i, Module.Flat (S ⧸ I) ((E).obj (X.X i)))
    (hY : ∀ i, Module.Flat (S ⧸ I) ((E).obj (Y.X i)))
    (M : ModuleCat.{u} S) (hm : ∀ x : M, r • x = 0) :
    QuasiIso (((tensorLeft M).mapHomologicalComplex (.up ℕ)).map f) := by
  let := Module.IsTorsionBy.module (R := S) (M := M) (r := r) hm
  let N := ModuleCat.of (S ⧸ I) M
  have ht := quasiIso_tensor_nat _ (reduction_quasiIso r f hf) hX hY N
  have h := (quasiIso_map_iff_of_preservesHomology _ (U)).mpr ht
  let e := NatIso.mapHomologicalComplex (projectionIso I N) (.up ℕ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso e (Arrow.mk f))).mp h

/-- In particular the comparison holds over every quotient by a prime
containing r, and more generally along any ring map killing r. -/
public theorem quasiIso_extendScalars_of_scalarReduction [IsNoetherianRing (S ⧸ I)]
    (f : X ⟶ Y) (hf : QuasiIso ((red).map f))
    (hX : ∀ i, Module.Flat (S ⧸ I) ((E).obj (X.X i)))
    (hY : ∀ i, Module.Flat (S ⧸ I) ((E).obj (Y.X i)))
    {T : Type u} [CommRing T] (q : S →+* T) (hq : q r = 0) :
    QuasiIso (((ModuleCat.extendScalars q).mapHomologicalComplex (.up ℕ)).map f) := by
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q)).mp
  let M := (ModuleCat.restrictScalars q).obj (ModuleCat.of T T)
  refine quasiIso_tensor_of_scalarReduction r f hf hX hY M fun x => ?_
  change q r * (show T from x) = 0
  rw [hq, zero_mul]

end Scalar

end Masullo.ADIV.PrimeComparison.LaurentChart
