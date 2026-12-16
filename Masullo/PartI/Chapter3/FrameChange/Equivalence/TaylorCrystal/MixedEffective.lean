module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Cover
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InvariantComparison
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Generation

/-! Complete I.3.5.6.1 and I.3.5.7, pp. 110–112.
Finite projective descent over a mixed pair of arbitrary frames. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
    (A : MixedTest G H p) (E : MixedTriple F G H p)

/-- On the mixed cover every finite projective cartesian system descends
to a finite projective module, recovered by extension of scalars. -/
theorem mixed_fixed_effective (S : System F p) :
    let u := includePair A E
    Module.Finite (pair A).test.B (S.fixed u) ∧ Module.Projective (pair A).test.B (S.fixed u) ∧
      IsIso (((extendRestrictScalarsAdj u.map).homEquiv
        (ModuleCat.of (pair A).test.B (S.fixed u)) (S.obj (triple E))).symm
          (ModuleCat.ofHom (X := ↥(S.fixed u))
            (Y := (restrictScalars u.map).obj (S.obj (triple E))) (S.fixed u).subtype)) :=
  fixed_effective (includePair A E) S (Relative.linear_retraction A E)
    (scalar_descent A E) (mixed_generates A E)

/-- In particular the Taylor module is computed by extending the
simultaneous equalizer, with no restriction on the three frames or prime. -/
theorem mixed_effective (M : QObj F) :
    Module.Finite (pair A).test.B (invariant M (includePair A E)) ∧
    Module.Projective (pair A).test.B (invariant M (includePair A E)) ∧
    IsIso (comparison M (includePair A E)) :=
  invariant_effective (includePair A E) M (Relative.linear_retraction A E)
    (scalar_descent A E) (mixed_generates A E)

end Masullo.ADII.Scholze.TaylorCrystal
