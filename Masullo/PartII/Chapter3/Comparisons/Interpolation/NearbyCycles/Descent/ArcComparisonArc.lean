module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComparisonPart
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComparisonGlobal
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Complete II.3.8.4.1. The arc model still satisfies Čech descent after
taking the degreewise torsion of the injective resolution. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComparison
universe u

open CategoryTheory Limits HomologicalComplex Generic TorsionTotal ArcHigher ArcResolution
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns

private theorem part_quasi {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℕ} (m : ℕ) (f : K ⟶ L)
    (hk : Divisible m K) (hl : Divisible m L) (hf : QuasiIso f) :
    QuasiIso ((part m C).map f) := by
  let g : sequence m K ⟶ sequence m L :=
    { τ₁ := (part m C).map f
      τ₂ := f
      τ₃ := f
      comm₁₂ := (inclusion m C).naturality f
      comm₂₃ := by
        change f ≫ (m • 𝟙 L) = (m • 𝟙 K) ≫ f
        rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id] }
  let O := HomologicalComplex.opFunctor C (.up ℕ)
  apply (quasiIso_opFunctor_map_iff _).mp
  exact HomologySequence.quasiIso_τ₃ (O.mapShortComplex.map (ShortComplex.opMap g))
    ((sequence_exact m L hl).op.map_of_exact O) ((sequence_exact m K hk).op.map_of_exact O)
    ((quasiIso_opFunctor_map_iff _).mpr hf) ((quasiIso_opFunctor_map_iff _).mpr hf)

/-- For a complex divisible in every degree and on every affine,
Čech descent implies Čech descent of its torsion subcomplex. -/
public theorem part_descent {p : ℕ}
    (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (m : ℕ) (hd : ∀ R, Divisible m (F.obj R)) (hf : DescentAt p F) :
    DescentAt p (F ⋙ part m _) := by
  intro a ha
  apply (part_edge m (a.cechConerve ⋙ F) (aug F a) (aug (F ⋙ part m _) a) rfl).mpr
  exact part_quasi m _ (hd _) (total_divisible m _ (fun i ↦ hd (a.cechConerve.obj i))) (hf a ha)

/-- Čech descent on the target of the torsion comparison. -/
public theorem arc_torsion {p : ℕ}
    (I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ)
    [∀ n, Injective (I.X n)] (m : ℕ) (hm : m ≠ 0) :
    DescentAt p (sections I ⋙ part m _) :=
  part_descent _ m (arc_divisible (I := I) m hm) (arc_descent I)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComparison
