module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResiduePresentation
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueResult
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowAction

/-! Complete II.3.8.4.1. Termwise reductions on the entire diagram
of perfect marked tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

open CategoryTheory TauCeti Coherent Reflection PrimeComparison
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

private theorem diagram_presentation {C : Type*} [Category* C]
    {M N : C ⥤ AddCommGrpCat.{u}} (m : ℕ) (π : M ⟶ N)
    (h : ∀ X, Presents m (π.app X)) : Presents m π := by
  have hz : (m • 𝟙 M) ≫ π = 0 := by
    exact NatTrans.ext (funext fun X ↦ (h X).zero)
  let S := ShortComplex.mk _ _ hz
  have hs (X : C) : (S.map ((evaluation _ _).obj X)).ShortExact := (h X).exact
  have : ∀ X, Mono (S.f.app X) := fun X ↦ (hs X).mono_f
  have : ∀ X, Epi (S.g.app X) := fun X ↦ (hs X).epi_g
  refine ⟨hz, ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app S.f)
    (NatTrans.epi_of_epi_app S.g)⟩
  change S.Exact
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun X ↦ ?_
  have he := (ShortComplex.exact_iff_isZero_homology _).mp (hs X).exact
  exact he.of_iso (S.mapHomologyIso ((evaluation _ _).obj X)).symm

variable (p R e)

/-- Both the diagram and the comparison retain the integral coefficient universe. -/
public theorem reduce_constants :
    Presents p.val (Functor.whiskerLeft (laurentDiagram p R e) (reduceNat p)) :=
  diagram_presentation _ _ (fun X ↦ present_constants p (laurentRing e X.unop.unop))

/-- The completed Laurent coefficients are p-torsion free on all
perfect tests. Their ordinary reduction computes the residue diagram. -/
public theorem reduce_groups :
    Presents p.val (Functor.whiskerLeft (laurentDiagram p R e) (project p)) := by
  apply diagram_presentation
  intro X
  let Y := X.unop.unop
  let := Y.obj.point.delta
  exact present_groups p (laurentRing e Y)
    (Reflection.local_regular (p := p) (Completed.orbit p e Y.obj.ring) Y.property)

/-- The operation on each Laurent coefficient lifts Frobenius. -/
public theorem test_power (X : 𝒫) (x : ModP (laurentRing e X) p.val) :
    Sharp.modMap p.val ((operation p R e).app X.obj).hom x = x ^ p.val := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Reflection.local_power X.obj e z


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
