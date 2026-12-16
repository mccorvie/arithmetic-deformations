module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRow
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcEvaluationRow

/-! Complete II.3.8.4.1. Derived sections of a nonnegative
complex of injective arc sheaves satisfy descent on the completed
perfections of the chosen relative diagram. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology
open scoped Simplicial
universe u

open Generic Points
attribute [local instance] AffineCris.cochainSigns

/-- Evaluate the sections of a complex of arc sheaves on rings. -/
@[expose] public def sections {q : ℕ} [HasSheafify (topology.{u} q) AddCommGrpCat.{u+1}]
    (I : CochainComplex (Sheaf (topology.{u} q) AddCommGrpCat.{u+1}) ℕ) :
    CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  opOp _ ⋙ (((sheafToPresheaf _ _).mapHomologicalComplex _).obj I).asFunctor

open PrimeComparison Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
  [HasSheafify (topology.{u} p.val) AddCommGrpCat.{u+1}]

/-- The augmentation by restriction along the perfected markings. -/
@[expose] public def augmentation (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ) :
    (Functor.const SimplexCategory).obj ((sections I).obj (CommRingCat.of R)) ⟶
      rings he D ⋙ sections I where
  app a := (sections I).map ((marks he D).app a)
  naturality a b θ := by
    have h := (marks he D).naturality θ
    change 𝟙 _ ≫ _ = _ at h
    rw [Category.id_comp] at h
    change 𝟙 _ ≫ _ = _ ≫ (sections I).map ((rings he D).map θ)
    rw [Category.id_comp, ← Functor.map_comp, ← h]

/-- Each horizontal augmentation is a quasi-isomorphism. -/
public theorem rows (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ)
    (n : ℕ) [Injective (I.X n)] :
    QuasiIso (rowAugmentation (augmentation P he D I) n) := by
  let a := augmentation P he D I
  let u := evaluateRow (rings he D ⋙ sections I) n
  apply (quasiIso_iff_comp_right (rowAugmentation a n) u.hom).mp
  exact row P he D hp (I.X n) (rowAugmentation a n ≫ u.hom) (evaluateRow_zero a n)

/-- The actual total-complex edge for sections of a complex of injectives
is a quasi-isomorphism. No choice of a representative for any point is
visible in the resulting map. -/
public theorem descent (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ)
    [∀ n, Injective (I.X n)] :
    QuasiIso (totalAugmentation (augmentation P he D I)) :=
  totalAugmentation_quasiIso _ (fun n ↦ rows P he D hp I n)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
