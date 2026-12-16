module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Evaluate

/-! Complete II.3.8.4.1. Evaluate a relative Čech algebra on all
tuples of lifts, functorially in the marked test prism. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
open TauCeti CategoryTheory PrimeComparison CrystallinePullback
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} (D : RelativeCech p R)
    {C B : CommAlgCat.{u} T} (Z : RelativeMark p R C) (Y : RelativeMark p R B)

/-- One lift at each of the chosen generators. -/
public structure Vertex where
  val : D.generators → C
  residue : ∀ i, Ideal.Quotient.mk _ (val i) = Z.mark i.val

/-- No functorial choice of representatives is required. -/
public instance vertex_nonempty : Nonempty (Vertex D Z) := by
  choose w hw using fun i : D.generators ↦ Ideal.Quotient.mk_surjective (Z.mark i.val)
  exact ⟨w, hw⟩

/-- A morphism of marked prisms transports all choices. -/
@[expose] public def transport (g : C ⟶ B) (hg : Respects Z Y g) :
    Vertex D Z → Vertex D Y :=
  fun v ↦ ⟨fun i ↦ g.hom (v.val i), fun i ↦ (hg.2 _ _ (v.residue i).symm).symm⟩

/-- The δ-map on a simplex of lifts. -/
public def atTuple (a : SimplexCategory) (v : Fin (a.len+1) → Vertex D Z) :
    D.rings.obj a ⟶ C :=
  (D.universal a C Z (fun i ↦ (v i.1).val i.2) (fun i ↦ (v i.1).residue i.2)).choose

/-- Evaluation preserves δ and the full residue point. -/
public theorem atTuple_respects (a : SimplexCategory) (v : Fin (a.len+1) → Vertex D Z) :
    Respects (D.point a) Z (atTuple D Z a v) := by
  have h := (D.universal a C Z (fun i ↦ (v i.1).val i.2)
    (fun i ↦ (v i.1).residue i.2)).choose_spec.1
  exact ⟨h.1, h.2.2⟩

/-- On generators, evaluation recovers the corresponding vertex. -/
public theorem atTuple_apply (a : SimplexCategory) (v : Fin (a.len+1) → Vertex D Z)
    (i : Fin (a.len+1) × D.generators) :
    (atTuple D Z a v).hom (D.lifts a i) = (v i.1).val i.2 :=
  (D.universal a C Z (fun i ↦ (v i.1).val i.2)
    (fun i ↦ (v i.1).residue i.2)).choose_spec.1.2.1 i

/-- A marked map with these prescribed generators is the evaluation. -/
public theorem atTuple_unique (a : SimplexCategory) (v : Fin (a.len+1) → Vertex D Z)
    (f : D.rings.obj a ⟶ C) (hf : Respects (D.point a) Z f)
    (hv : ∀ i, f.hom (D.lifts a i) = (v i.1).val i.2) : f = atTuple D Z a v :=
  (D.universal a C Z (fun i ↦ (v i.1).val i.2)
    (fun i ↦ (v i.1).residue i.2)).choose_spec.2 f ⟨hf.1, hv, hf.2⟩

/-- All faces and degeneracies act by precomposition of tuples. -/
public theorem atTuple_simplex {a b : SimplexCategory} (θ : a ⟶ b)
    (v : Fin (b.len+1) → Vertex D Z) :
    D.rings.map θ ≫ atTuple D Z b v = atTuple D Z a (v ∘ θ.toOrderHom) := by
  refine atTuple_unique D Z _ _ _ ((simplex_respects D θ).comp (atTuple_respects D Z b v)) ?_
  intro i
  exact (congrArg (atTuple D Z b v).hom (D.substitution θ i)).trans (atTuple_apply D Z b v _)

/-- Evaluation is strictly compatible with any marked refinement. -/
public theorem atTuple_transport (g : C ⟶ B) (hg : Respects Z Y g)
    (a : SimplexCategory) (v : Fin (a.len+1) → Vertex D Z) :
    atTuple D Z a v ≫ g = atTuple D Y a (transport D Z Y g hg ∘ v) := by
  refine atTuple_unique D Y _ _ _ ((atTuple_respects D Z a v).comp hg) ?_
  intro i
  exact congrArg g.hom (atTuple_apply D Z a v i)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
