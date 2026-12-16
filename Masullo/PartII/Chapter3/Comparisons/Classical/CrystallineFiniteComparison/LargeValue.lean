module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.DiagramScalars

/-! Semilinear maps of large diagrams in integer degrees. -/
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory HomologicalComplex
universe u
variable {C : Type u} [SmallCategory C] {R T : Type u} [CommRing R] [CommRing T]
    (q : R →+* T) {K : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ}
    {L : CochainComplex (C ⥤ ModuleCat.{u} T) ℕ}
local notation:max "W" F:arg => Functor.obj (Functor.whiskeringRight C _ _) F
local notation "E" => ComplexShape.embeddingUpNat
local notation "D" => ModuleCat.restrictScalars q

/-- The element in the enlarged diagram corresponding to a section of a
nonnegative degree of the original one. -/
@[expose] public def largeValue (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ)
    (d : ℕ) (c : C) (x : (K.X d).obj c) :
    ((largeDiagram K).obj.X (d : ℤ)).obj c :=
  ULift.up (((K.extendXIso E (i := d) (i' := (d : ℤ)) rfl).inv.app c) x)

public theorem value_cancel (d : ℕ) (c : C) (x : (K.X d).obj c) :
    ((K.extendXIso E (i := d) (i' := (d : ℤ)) rfl).hom.app c)
      (((K.extendXIso E (i := d) (i' := (d : ℤ)) rfl).inv.app c) x) = x :=
  ConcreteCategory.congr_hom ((K.extendXIso E (i := d) (i' := (d : ℤ)) rfl).app c).inv_hom_id x

/-- The semilinear step on a section computes the original step at that chart. -/
public theorem largeStep_value (φ : K ⟶ ((W D).mapHomologicalComplex _).obj L)
    (d : ℕ) (c : C) (x : (K.X d).obj c) :
    ((largeStep q φ).hom.f (d : ℤ)).app c (largeValue K d c x) =
      largeValue L d c ((φ.f d).app c x) := by
  rw [largeStep_app]
  exact congrArg (fun y => largeValue L d c ((φ.f d).app c y)) (value_cancel d c x)

/-- The linear comparison on a section computes the original map at that chart. -/
public theorem largeMap_value {M : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ}
    (a : K ⟶ M) (d : ℕ) (c : C) (x : (K.X d).obj c) :
    ((largeMap a).hom.f (d : ℤ)).app c (largeValue K d c x) =
      largeValue M d c ((a.f d).app c x) := by
  rw [largeMap_app]
  exact congrArg (fun y => largeValue M d c ((a.f d).app c y)) (value_cancel d c x)

private theorem value_surjective (d : ℕ) (c : C) :
    Function.Surjective (largeValue K d c) := by
  intro x
  let e := (K.extendXIso E (i := d) (i' := (d : ℤ)) rfl).app c
  refine ⟨e.hom x.down, ?_⟩
  exact ULift.ext (ConcreteCategory.congr_hom e.hom_inv_id x.down)

/-- Arrows from the large diagram are determined by their values on
sections of the original chart diagrams in nonnegative degrees. -/
public theorem largeValue_ext {Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R)}
    {a b : largeDiagram K ⟶ Y}
    (h : ∀ (d : ℕ) (c : C) (x : (K.X d).obj c),
      (a.hom.f (d : ℤ)).app c (largeValue K d c x) =
      (b.hom.f (d : ℤ)).app c (largeValue K d c x)) : a = b := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ d, (E).f d = i
  · obtain ⟨d, rfl⟩ := hi
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    obtain ⟨y, rfl⟩ := value_surjective (K := K) d c x
    exact h d c y
  · let U := (Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R)
    exact (U.map_isZero (K.isZero_extend_X E i (fun d hd => hi ⟨d, hd⟩))).eq_of_src _ _

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
