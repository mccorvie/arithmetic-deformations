module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentEvaluation
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentFixed

/-! Complete II.3.8.4.1. The specialization map in the derived
category of presheaves on marked prisms. The roof is given by actual
natural transformations of complexes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
open TauCeti CategoryTheory PrimeComparison ArtinSchreier HomologicalComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {C : Type (u+1)} [Category.{u} C] (V : C ⥤ Type u) (A : C ⥤ CommRingCat.{u})
    (F : A ⟶ A)

/-- The constants map on fixed fibres is a quasi-isomorphism as a map
of complexes of functors. -/
public theorem quasiIso_constants (h : ∀ X, Nonempty (V.obj X)) :
    QuasiIso (transpose.map (Coherent.compare
      (Functor.whiskerRight (Functor.whiskerRight F upper) (Functor.const SimplexCategory))
      (operate V A F) (augmentation V A) (augmentation_comm V A F))) := by
  apply quasiIso_compare
  intro X
  have := h X
  let U := forget₂ CommRingCat.{u+1} RingCat.{u+1} ⋙ forget₂ RingCat.{u+1} AddCommGrpCat.{u+1}
  exact (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
    (quasiIso_augmentation V A X U)

end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
    {D : RelativeCech p R} {e : T} (L : RelativeLaurent D e)


/-- The source complex, constant at the fixed complex of the original
Laurent presentation with the additive groups in the larger universe. -/
@[expose] public def original : CochainComplex (Test p R ⥤ AddCommGrpCat.{u+1}) ℤ :=
  transpose.obj (fixed ((Functor.const (Test p R)).map (Functor.whiskerRight L.frob upper)))

/-- The local fixed complex, depending only on the tests and the generator. -/
@[expose] public def localFixed (p : Nat.Primes) [Fact p.val.Prime] {T : Type u}
    [CommRing T] [DeltaRing p.val T] {H : Ideal T} (R : CommAlgCat.{u} (T ⧸ H))
    (e : T) : CochainComplex (Test p R ⥤ AddCommGrpCat.{u+1}) ℤ :=
  transpose.obj (fixed (Functor.whiskerRight
    (Functor.whiskerRight (operation p R e) upper) (Functor.const SimplexCategory)))

/-- The common complex built from all choices on all refinements. -/
@[expose] public def resolved (D : RelativeCech p R) (e : T) : CochainComplex (Test p R ⥤ AddCommGrpCat.{u+1}) ℤ :=
  transpose.obj (fixed (operate (vertices D) (coefficients p R e) (operation p R e)))

/-- The map on complexes from the original presentation. -/
public def fromOriginal : original L ⟶ resolved D e :=
  transpose.map (Coherent.compare _ _ (evaluate L) (evaluate_comm L))

/-- The map from constant functions at each test. -/
public def fromLocal (D : RelativeCech p R) (e : T) :
    localFixed p R e ⟶ resolved D e :=
  transpose.map (Coherent.compare _ _ (augmentation (vertices D) (coefficients p R e))
    (augmentation_comm (vertices D) (coefficients p R e) (operation p R e)))

/-- The right leg is invertible in the derived category of presheaves. -/
public theorem quasiIso_fromLocal (D : RelativeCech p R) (e : T) :
    QuasiIso (fromLocal D e) :=
  quasiIso_constants (vertices D) (coefficients p R e) (operation p R e) (nonempty_vertices D)

/-- Integral specialization as one morphism of derived presheaves. -/
public def specialization : Q.obj (original L) ⟶ Q.obj (localFixed p R e) := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_fromLocal D e)
  exact Q.map (fromOriginal L) ≫ inv (Q.map (fromLocal D e))

/-- The chosen comparison computes the specialization before inverting
the augmentation. -/
public theorem specialization_fromLocal :
    specialization L ≫ Q.map (fromLocal D e) = Q.map (fromOriginal L) := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_fromLocal D e)
  rw [specialization, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
