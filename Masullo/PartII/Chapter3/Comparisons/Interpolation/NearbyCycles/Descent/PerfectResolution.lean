module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectAdjunction
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestResolution
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! Complete II.3.8.4.1. The tuple resolution remains projective
after restriction to the full category of perfect marked prisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti CategoryTheory Coherent PrimeComparison AlgebraicTopology
open scoped Simplicial
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T} (he : H = Ideal.span {e})
    (D : RelativeCech p R)

local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)
local notation "U" => ObjectProperty.ι (tests p R)

/-- Projectivity on all tests passes to perfect tests by the
adjunction, since precomposition with perfection preserves epis. -/
public theorem restrict_projective (he : H = Ideal.span {e})
    (A : Test p R ⥤ AddCommGrpCat.{u+1}) (h : Projective A) :
    Projective ((U) ⋙ A) := by
  let F := reflect (p := p) R he
  let G := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj F
  have : G.PreservesEpimorphisms := by
    constructor
    intro X Y f hf
    rw [NatTrans.epi_iff_epi_app]
    intro Z
    exact (NatTrans.epi_iff_epi_app f).mp hf (F.obj Z)
  exact ((adjunction (p := p) R he).whiskerLeft AddCommGrpCat.{u+1}).map_projective A h

/-- On the perfect category the terms of the resolution are still the
free abelian presheaves on the tuples of lifts for the original affine. -/
@[expose] public def perfectResolution (he : H = Ideal.span {e}) :
    ProjectiveResolution (Global.oneGenerator 𝒫) where
  complex := AlternatingFaceMapComplex.obj (Global.freeRows ((U) ⋙ vertices D)).left
  projective n := restrict_projective he _ (Global.projective_term D ⦋n⦌)
  π := AlternatingFaceMapComplex.ε.app (Global.freeRows ((U) ⋙ vertices D))
  quasiIso := Global.freeRows_quasiIso ((U) ⋙ vertices D)
    (fun X ↦ nonempty_vertices D X.obj)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
