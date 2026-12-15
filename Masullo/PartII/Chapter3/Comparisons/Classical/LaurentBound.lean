module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBound.Transfer
import StacksFrontier.Homology.PseudoCoherent.Relative.Composition

/-!
# From a bounded flat comparison on the closed fibre to the Laurent chart

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1814).
Complete, Equation (II.3.8.4.2), p. 210 (`2:eq:p-etale-scalar`, lines 17471–17482).

The input complex is the ordinary reduction modulo (IB,p) of the
alternating cochains of the marked Čech–Alexander diagram, extended by
zero to the integers. The two inputs are purity over this Noetherian
closed fibre and a comparison there with a strictly bounded flat complex.
-/

public section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory HomologicalComplex
open scoped Simplicial

universe u

local notation "ι" => ComplexShape.embeddingUpNat

section Reduction

variable {S : Type u} [CommRing S] (I : Ideal S)
  (K : CochainComplex (ModuleCat.{u} S) ℕ)

private theorem reduction_extend_nonnegative :
    ((CochainComplex.extendScalars (Ideal.Quotient.mk I)).obj (K.extend ι)).IsStrictlyGE 0 := by
  apply (CochainComplex.isStrictlySupported_embeddingUpNat_iff_isStrictlyGE_zero _).mp
  exact map_isStrictlySupported (K.extend ι) (ModuleCat.extendScalars (Ideal.Quotient.mk I)) ι

private theorem reduction_extend_flat (hK : ∀ i, Module.Flat S (K.X i)) (i : ℤ) :
    Module.Flat (S ⧸ I)
      (((CochainComplex.extendScalars (Ideal.Quotient.mk I)).obj (K.extend ι)).X i) := by
  let M := (K.extend ι).X i
  have : Module.Flat S M := by
    by_cases h : ∃ j, (ι).f j = i
    · obtain ⟨j, hj⟩ := h
      have := hK j
      exact Module.Flat.of_linearEquiv (K.extendXIso ι hj).toLinearEquiv
    · have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp
        (K.isZero_extend_X ι i (fun j hj => h ⟨j, hj⟩))
      infer_instance
  have : Module.Flat (S ⧸ I) (TensorProduct S (S ⧸ I) M) := Module.Flat.baseChange _ _ _
  exact Module.Flat.of_linearEquiv
    (PseudoCoherence.extendScalarsAlgebraMapObjIso (S := S ⧸ I) M).toLinearEquiv

end Reduction

section Diagram

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    (T : PerfectTarget p N B') (D : MarkedDiagram N V p)

local notation "B" => CompletedBase G p
local notation "J₀" => Ideal.map (toCompletedBase G p) G.I ⊔ Ideal.span {(p.val : B)}
local notation "k" => B ⧸ (J₀)
local notation "C" => Functor.obj (affineCochains B) D.algebras
local notation "X" => Functor.obj (CochainComplex.extendScalars (Ideal.Quotient.mk (J₀)))
  (HomologicalComplex.extend (C) ι)

variable (p) in
/-- The closed fibre B/(IB,p) is Noetherian by the identification with (A/I)/p. -/
theorem closedFibre_isNoetherianRing (N : Normalization G) :
    IsNoetherianRing (k) := by
  let := N.noetherian
  exact isNoetherianRing_of_ringEquiv _ (closedFibreEquiv (G := G) (p := p)).symm

/-- Ordinary reduction of the extended alternating cochains has no negative terms. -/
theorem closedFibreCochains_isStrictlyGE : (X).IsStrictlyGE 0 :=
  reduction_extend_nonnegative (J₀) (C)

/-- Čech–Alexander flatness over B gives flat terms over B/(IB,p)
after extending by zero and applying ordinary scalar extension. -/
theorem closedFibreCochains_flat (hD : D.IsCechAlexander) (i : ℤ) :
    Module.Flat (k) ((X).X i) :=
  reduction_extend_flat (J₀) (C) (fun j => cechAlexander_flat_completedBase D hD ⦋j⦌) i

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The affine Laurent comparison follows
from purity and a finite zigzag of quasi-isomorphisms on the closed fibre
through strictly bounded below flat complexes ending at a bounded one. -/
theorem laurentChart_exists_of_boundedFlatZigzag (hD : D.IsCechAlexander)
    (hpure : IsNoetherianRing (k) → PrimeQuotientPurity (k))
    (hcomp : ∃ (Y : CochainComplex (ModuleCat.{u} (k)) ℤ) (n : ℤ),
      Relation.ReflTransGen FlatQuasiIsoStep.{u} (X) Y ∧ Y.IsStrictlyLE n) :
    let I := Ideal.span {(p.val : B'), T.e}
    ∃ L : LaurentChart T D,
      Nonempty (affineComplex L.charts ≅
        (completionFunctor I (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
          ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))) := by
  obtain ⟨Y, n, h, hn⟩ := hcomp
  have hbound := primeQuotientBound_of_flatZigzag (hpure (closedFibre_isNoetherianRing p N))
    (closedFibreCochains_isStrictlyGE D) (closedFibreCochains_flat D hD) h hn
  exact laurentChart_exists_of_closed T D hD (.inr (.inr ⟨n, hbound⟩))

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. For a marked Čech–Alexander diagram,
purity and a single quasi-isomorphism in either direction to a strictly
bounded flat complex over B/(IB,p) suffice for affine Laurent base change. -/
theorem laurentChart_exists_of_boundedFlatComparison (hD : D.IsCechAlexander)
    (hpure : IsNoetherianRing (k) → PrimeQuotientPurity (k))
    (hcomp : ∃ (Y : CochainComplex (ModuleCat.{u} (k)) ℤ) (b n : ℤ),
      Y.IsStrictlyGE b ∧ Y.IsStrictlyLE n ∧ (∀ i, Module.Flat (k) (Y.X i)) ∧
        ((∃ f : (X) ⟶ Y, QuasiIso f) ∨ ∃ f : Y ⟶ (X), QuasiIso f)) :
    let I := Ideal.span {(p.val : B'), T.e}
    ∃ L : LaurentChart T D,
      Nonempty (affineComplex L.charts ≅
        (completionFunctor I (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
          ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))) := by
  obtain ⟨Y, b, n, hb, hn, hY, h⟩ := hcomp
  exact laurentChart_exists_of_boundedFlatZigzag T D hD hpure
    ⟨Y, n, .single ⟨⟨b, hb⟩, hY, h⟩, hn⟩

end Diagram

end Masullo.ADIV.PrimeComparison.LaurentChart
