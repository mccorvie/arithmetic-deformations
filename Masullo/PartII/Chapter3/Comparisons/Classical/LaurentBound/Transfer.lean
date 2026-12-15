module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Coefficients
public import Mathlib.Logic.Relation
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import StacksFrontier.Homology.KFlat.Bifunctor
import StacksFrontier.RingTheory.Flat.Prod

/-!
# Transferring the Laurent cohomology bound along flat comparisons

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1814).
Complete, Equation (II.3.8.4.2), p. 210 (`2:eq:p-etale-scalar`, lines 17471–17482).

We isolate the purity input for the closed fibre. Given this input the
mapping cone argument works over any commutative ring. The strict lower
bounds may differ, and only the final complex needs a strict upper bound.
-/

public section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory MonoidalCategory CochainComplex HomologicalComplex

universe u

/-- Purity required for the Laurent comparison over the closed fibre.
The coefficients are the ordinary prime quotients of the base ring. -/
@[expose] def PrimeQuotientPurity (k : Type u) [CommRing k] : Prop :=
  ∀ (K : CochainComplex (ModuleCat.{u} k) ℤ) (a : ℤ), K.IsStrictlyGE a →
    (∀ i, Module.Flat k (K.X i)) → K.Acyclic → ∀ P : PrimeSpectrum k,
      (((tensorLeft (ModuleCat.of k (k ⧸ P.asIdeal))).mapHomologicalComplex (.up ℤ)).obj K).Acyclic

variable {k : Type u} [CommRing k] {X Y : CochainComplex (ModuleCat.{u} k) ℤ}
  {a b n : ℤ}

section Cone

private theorem flat_mappingCone_terms (f : X ⟶ Y)
    (hX : ∀ i, Module.Flat k (X.X i)) (hY : ∀ i, Module.Flat k (Y.X i)) (i : ℤ) :
    Module.Flat k ((mappingCone f).X i) := by
  have := hX (i + 1)
  have := hY i
  have : Module.Flat k (X.X (i + 1) × Y.X i) := Module.Flat.prod
  let e := homotopyCofiber.XIsoBiprod f i (i + 1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

end Cone

/-- Purity applied to the acyclic cone shows that ordinary tensoring
with each prime quotient preserves the given quasi-isomorphism. -/
theorem quasiIso_tensor_primeQuotient (hpure : PrimeQuotientPurity k)
    (ha : X.IsStrictlyGE a) (hb : Y.IsStrictlyGE b)
    (hX : ∀ i, Module.Flat k (X.X i)) (hY : ∀ i, Module.Flat k (Y.X i))
    (f : X ⟶ Y) (hf : QuasiIso f) (P : PrimeSpectrum k) :
    QuasiIso (((tensorLeft (ModuleCat.of k (k ⧸ P.asIdeal))).mapHomologicalComplex
      (.up ℤ)).map f) := by
  have hge := isStrictlyGE_mappingCone f a b (min (a - 1) b)
  have hac := (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone f).mp hf
  have h := hpure (mappingCone f) _ hge (flat_mappingCone_terms f hX hY) hac P
  apply (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mpr
  let e := mappingCone.mapHomologicalComplexIso f (tensorLeft (ModuleCat.of k (k ⧸ P.asIdeal)))
  exact fun i => (h i).of_iso e

/-- A quasi-isomorphism of strictly bounded below complexes of flats
preserves the same upper bound for all ordinary prime quotients. -/
theorem primeQuotientBound_iff_of_quasiIso (hpure : PrimeQuotientPurity k)
    (ha : X.IsStrictlyGE a) (hb : Y.IsStrictlyGE b)
    (hX : ∀ i, Module.Flat k (X.X i)) (hY : ∀ i, Module.Flat k (Y.X i))
    (f : X ⟶ Y) (hf : QuasiIso f) (n : ℤ) :
    PrimeQuotientBound X n ↔ PrimeQuotientBound Y n := by
  refine forall_congr' fun P => ?_
  have := quasiIso_tensor_primeQuotient hpure ha hb hX hY f hf P
  exact isSupported_iff_of_quasiIso
    (((tensorLeft (ModuleCat.of k (k ⧸ P.asIdeal))).mapHomologicalComplex (.up ℤ)).map f)
    (ComplexShape.embeddingUpIntLE n)

/-- Ordinary tensor products preserve strict upper bounds term by term. -/
theorem primeQuotientBound_of_isStrictlyLE (hn : Y.IsStrictlyLE n) :
    PrimeQuotientBound Y n := by
  intro P
  infer_instance

/-- Transfer the strict upper bound of a bounded flat target. -/
theorem primeQuotientBound_of_quasiIso (hpure : PrimeQuotientPurity k)
    (ha : X.IsStrictlyGE a) (hb : Y.IsStrictlyGE b) (hn : Y.IsStrictlyLE n)
    (hX : ∀ i, Module.Flat k (X.X i)) (hY : ∀ i, Module.Flat k (Y.X i))
    (f : X ⟶ Y) (hf : QuasiIso f) : PrimeQuotientBound X n :=
  (primeQuotientBound_iff_of_quasiIso hpure ha hb hX hY f hf n).mpr
    (primeQuotientBound_of_isStrictlyLE hn)

/-- Transfer the strict upper bound when the bounded flat complex is the source. -/
theorem primeQuotientBound_of_quasiIso_rev (hpure : PrimeQuotientPurity k)
    (ha : X.IsStrictlyGE a) (hb : Y.IsStrictlyGE b) (hn : Y.IsStrictlyLE n)
    (hX : ∀ i, Module.Flat k (X.X i)) (hY : ∀ i, Module.Flat k (Y.X i))
    (f : Y ⟶ X) (hf : QuasiIso f) : PrimeQuotientBound X n :=
  (primeQuotientBound_iff_of_quasiIso hpure hb ha hY hX f hf n).mp
    (primeQuotientBound_of_isStrictlyLE hn)

/-- One step from X to Y in a zigzag. The arrow can point either way.
Each step supplies the lower bound and termwise flatness at the new
vertex Y, so these facts are needed separately only at the starting vertex. -/
@[expose] def FlatQuasiIsoStep (X Y : CochainComplex (ModuleCat.{u} k) ℤ) : Prop :=
  (∃ b : ℤ, Y.IsStrictlyGE b) ∧ (∀ i, Module.Flat k (Y.X i)) ∧
    ((∃ f : X ⟶ Y, QuasiIso f) ∨ ∃ f : Y ⟶ X, QuasiIso f)

/-- Transfer the final strict upper bound through a finite zigzag.
Intermediate complexes of flats only need strict lower bounds. -/
theorem primeQuotientBound_of_flatZigzag (hpure : PrimeQuotientPurity k)
    (ha : X.IsStrictlyGE a) (hX : ∀ i, Module.Flat k (X.X i))
    (h : Relation.ReflTransGen FlatQuasiIsoStep X Y) (hn : Y.IsStrictlyLE n) :
    PrimeQuotientBound X n := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing a with
  | refl => exact primeQuotientBound_of_isStrictlyLE hn
  | head step _ ih =>
    obtain ⟨⟨b, hb⟩, hZ, hcomp⟩ := step
    have hz := ih hb hZ
    rcases hcomp with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact (primeQuotientBound_iff_of_quasiIso hpure ha hb hX hZ f hf n).mpr hz
    · exact (primeQuotientBound_iff_of_quasiIso hpure hb ha hZ hX f hf n).mp hz

end Masullo.ADIV.PrimeComparison.LaurentChart
