module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.PDCharts
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TripleTransport

/-! Complete I.3.5.6.1 and I.3.5.7, pp. 110–112. Restriction in the
chart of q-PD tests with a toric lift of one fixed frame. The maps on
the lifts need only agree modulo the test ideal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}

/-- The full diagram of tests whose chosen point is toric for F. -/
@[expose] def framed (F : ZFrame d R) (p : ℕ) [Fact p.Prime] :
    ObjectProperty (PDChart R p) := fun X =>
  ∀ i, DeltaRing.delta p (X.lift (F.lift.t i)) = 0

variable {X Y Z : ObjectProperty.FullSubcategory (framed F p)}

/-- The two ways to label the target test give endpoints for the
integral Taylor series. -/
theorem endpoints (f : X ⟶ Y) :
    Endpoints (R := R) (p := p) Y.obj.test F F Y.obj.lift (f.hom.map.comp X.obj.lift) := by
  refine ⟨Y.obj.base, ?_, ?_, Y.property, ?_⟩
  · rw [RingHom.comp_apply, X.obj.base, f.hom.toric]
  · intro a
    rw [RingHom.comp_apply, ← neg_sub]
    exact neg_mem (f.hom.label a)
  · intro i
    rw [RingHom.comp_apply, ← f.hom.delta.map_delta, X.property i, map_zero]


/-- A restriction is extension along the map of tests followed by
the integral comparison to the chosen point. -/
@[expose] def res (M : QObj F) (f : X ⟶ Y) :
    ((extendScalars X.obj.lift).obj M.M) ⟶ (restrictScalars f.hom.map).obj ((extendScalars Y.obj.lift).obj M.M) :=
  push f.hom.map (a := X.obj.lift) rfl M.M ≫
    (restrictScalars f.hom.map).map (pdTaylorTransport (R := R) (F := F) (p := p) _ _ _ (endpoints f) M)

/-- The value of restriction on a generating vector is precisely
the Taylor coaction. -/
theorem res_gen (M : QObj F) (f : X ⟶ Y) (v : M.M) :
    res M f (gen X.obj.lift M.M v) =
      pdTaylorTransport (R := R) (F := F) (p := p) _ _ _ (endpoints f) M (gen (f.hom.map.comp X.obj.lift) M.M v) := by
  exact congrArg (pdTaylorTransport (R := R) (F := F) (p := p) _ _ _ (endpoints f) M)
    (push_gen f.hom.map (a := X.obj.lift) rfl M.M v)

/-- The identity of tests acts trivially on the evaluated module. -/
theorem res_id (M : QObj F) (X : ObjectProperty.FullSubcategory (framed F p)) : res M (𝟙 X) = 𝟙 ((extendScalars X.obj.lift).obj M.M) := by
  refine ExtendScalars.hom_ext fun v => ?_
  exact (res_gen M (𝟙 X) v).trans (congrArg (fun z => z (gen X.obj.lift M.M v))
    (pdTaylorTransport_diag (endpoints (𝟙 X)) M))

private theorem after (f : X ⟶ Y) (g : Y ⟶ Z) :
    Endpoints (R := R) (p := p) Z.obj.test F F (g.hom.map.comp Y.obj.lift) ((f ≫ g).hom.map.comp X.obj.lift) := by
  refine ⟨(endpoints g).second, (endpoints (f ≫ g)).second, ?_,
    (endpoints g).y, (endpoints (f ≫ g)).y⟩
  intro r
  simpa only [sub_sub_sub_cancel_left] using
    Z.obj.test.J.sub_mem ((endpoints (f ≫ g)).agree r) ((endpoints g).agree r)

/-- The composition law follows from the scalar change identity
and the Taylor cocycle on the final test. -/
theorem res_comp (M : QObj F) (f : X ⟶ Y) (g : Y ⟶ Z) :
    res M (f ≫ g) = res M f ≫ (restrictScalars f.hom.map).map (res M g) := by
  refine ExtendScalars.hom_ext fun v => ?_
  have he := pdTaylorTransport_change (endpoints f) g.hom.map g.hom.delta
    rfl rfl (after f g) M
  have hh := congrArg (fun z => z (gen (f.hom.map.comp X.obj.lift) M.M v)) he
  change push g.hom.map (a := Y.obj.lift) rfl M.M
      (pdTaylorTransport (R := R) (F := F) (p := p) _ _ _ (endpoints f) M (gen (f.hom.map.comp X.obj.lift) M.M v)) =
    pdTaylorTransport (R := R) (F := F) (p := p) _ _ _ (after f g) M
      (push g.hom.map (a := (f.hom.map.comp X.obj.lift)) rfl M.M (gen (f.hom.map.comp X.obj.lift) M.M v)) at hh
  rw [push_gen] at hh
  have hc := pdTaylorTransport_cocycle (endpoints g) (after f g) (endpoints (f ≫ g)) M
  change res M (f ≫ g) (gen X.obj.lift M.M v) = res M g (res M f (gen X.obj.lift M.M v))
  rw [res_gen, res_gen]
  exact (congrArg (fun z => z (gen ((f ≫ g).hom.map.comp X.obj.lift) M.M v)) hc.symm).trans
    (congrArg (pdTaylorTransport (R := R) (F := F) (p := p) _ _ _ (endpoints g) M) hh.symm)

end Masullo.ADII.Scholze.TaylorCrystal
