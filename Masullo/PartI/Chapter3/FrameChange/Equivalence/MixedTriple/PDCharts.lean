module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.CrystalEvaluation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Legs

/-! Complete I.3.5.6.1, pp. 110–112. The diagram of complete q-PD
tests equipped with a lift of the structural map. A morphism need
only respect the structural map modulo the test ideal. -/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti CategoryTheory ModuleCat MixedTest CrystalEvaluation Opposite
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)

/-- A complete test labelled by a map lifting its reduction. -/
public structure PDChart (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] where
  test : PDTest p
  lift : Ah(R) →+* test.B
  base : lift (algebraMap S Ah(R) Polynomial.X) = test.q

namespace PDChart

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- A morphism of labelled q-PD tests. -/
@[ext] public structure Hom (X Y : PDChart R p) where
  map : X.test.B →+* Y.test.B
  delta : DeltaRing.IsDeltaMap p map
  ideal : X.test.J ≤ Y.test.J.comap map
  toric : map X.test.q = Y.test.q
  label : ∀ a, map (X.lift a) - Y.lift a ∈ Y.test.J

/-- The arrows point in the direction of ring maps. -/
public instance category : Category (PDChart R p) where
  Hom := Hom
  id X := ⟨RingHom.id _, ⟨fun _ => rfl⟩, fun _ h => h, rfl, fun x => by
    rw [RingHom.id_apply, sub_self]; exact Ideal.zero_mem _⟩
  comp {X Y Z} f g := ⟨g.map.comp f.map, g.delta.comp f.delta,
    fun _ h => g.ideal (f.ideal h), by rw [RingHom.comp_apply, f.toric, g.toric], fun a => by
      have h : g.map (f.map (X.lift a) - Y.lift a) ∈ Z.test.J := g.ideal (f.label a)
      rw [map_sub] at h
      simpa only [sub_add_sub_cancel, RingHom.comp_apply] using Z.test.J.add_mem h (g.label a)⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

/-- The actual ring diagram for evaluation on complete tests. -/
@[expose] public def rings (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] :
    (PDChart R p)ᵒᵖᵒᵖ ⥤ CommRingCat.{0} where
  obj X := CommRingCat.of X.unop.unop.test.B
  map f := CommRingCat.ofHom f.unop.unop.map
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluation on this chart of a finite cartesian module. -/
@[expose] public def evaluation (X : PDChart R p) :
    (Site.finiteCartesian (rings R p)).FullSubcategory ⥤ ModuleCat.{0} X.test.B :=
  CrystalEvaluation.eval (rings R p) (op (op X))

/-- Evaluation commutes with every morphism of labelled tests. -/
@[expose] public def restriction {X Y : PDChart R p} (s : X ⟶ Y) :
    X.evaluation ⋙ extendScalars s.map ≅ Y.evaluation :=
  CrystalEvaluation.baseChange (rings R p) s.op.op

end PDChart
end Masullo.ADII.Scholze
