module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceLocal

/-! Complete II.3.8.4.1. The integral specialization is independent
of the choices of lifts and natural in changes of the test ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
open TauCeti CategoryTheory PrimeComparison CrystallinePullback
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {D : RelativeCech p R} {e : T}
    (L : RelativeLaurent D e) {C B : CommAlgCat.{u} T} {Z : RelativeMark p R C}
    {Y : RelativeMark p R B} {E A : Type u} [CommRing E] [CommRing A]
    (U : Realization Z e E) (V : Realization Y e A)

/-- Evaluation on the whole nerve with no choice of a vertex. -/
@[expose] public def family : L.rings ⟶ nerve (Vertex D Z) E where
  app a := CommRingCat.ofHom (RingHom.pi (localEval L U a))
  naturality a b θ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    funext v
    exact RingHom.congr_fun (localEval_simplex L U θ v) x

/-- Frobenius acts on the values and leaves the tuple index alone. -/
public theorem family_comm :
    L.frob ≫ family L U = family L U ≫ post (Vertex D Z) U.frob := by
  apply NatTrans.ext
  funext a
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  funext v
  exact RingHom.congr_fun (localEval_frob L U a v) x

/-- Change rings and transport all the choices along a marked refinement. -/
public theorem family_natural (g : C ⟶ B) (hg : Respects Z Y g)
    (k : E →+* A) (hk : ∀ x, k (U.loc x) = V.loc (g.hom x)) :
    family L U ≫ post (Vertex D Z) k =
      family L V ≫ reindex A (transport D Z Y g hg) := by
  apply NatTrans.ext
  funext a
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  funext v
  exact RingHom.congr_fun (localEval_transport L U V g hg k hk a v) x

/-- Evaluation on one lift at every vertex. -/
@[expose] public def atVertex (i : Vertex D Z) :
    L.rings ⟶ (Functor.const SimplexCategory).obj (CommRingCat.of E) :=
  family L U ≫ pick E i

/-- The specialization to one choice is Frobenius-equivariant. -/
public theorem atVertex_comm (i : Vertex D Z) :
    L.frob ≫ atVertex L U i = atVertex L U i ≫ constant U.frob := by
  rw [atVertex, ← Category.assoc, family_comm, Category.assoc, post_pick, Category.assoc]
  rfl

/-- Independence of the chosen lift for the integral fixed complex. -/
public theorem atVertex_eq (i j : Vertex D Z) :
    induced L.frob (constant U.frob) (atVertex L U i) (atVertex_comm L U i) =
    induced L.frob (constant U.frob) (atVertex L U j) (atVertex_comm L U j) := by
  have h (v : Vertex D Z) := induced_comp L.frob (post (Vertex D Z) U.frob)
    (constant U.frob) (family L U) (pick E v) (family_comm L U)
    (post_pick _ _ v)
  exact (h i).symm.trans ((congrArg (fun f ↦
    induced L.frob _ _ (family_comm L U) ≫ f) (pick_eq U.frob i j)).trans (h j))

/-- The specialization class on the exact integral fixed complex. -/
public def specialize : fixedObject L.frob ⟶ fixedObject (constant U.frob) :=
  let i := Classical.arbitrary (Vertex D Z)
  induced L.frob (constant U.frob) (atVertex L U i) (atVertex_comm L U i)

/-- Any vertex computes the same specialization. -/
public theorem specialize_eq (i : Vertex D Z) :
    specialize L U =
      induced L.frob (constant U.frob) (atVertex L U i) (atVertex_comm L U i) :=
  atVertex_eq L U _ _

/-- Frobenius compatibility of the constant coefficient diagram. -/
public theorem constant_comm (F : E →+* E) (G : A →+* A) (k : E →+* A)
    (h : ∀ x, k (F x) = G (k x)) :
    constant F ≫ (Functor.const SimplexCategory).map (CommRingCat.ofHom k) =
      (Functor.const SimplexCategory).map (CommRingCat.ofHom k) ≫ constant G := by
  apply NatTrans.ext
  funext a
  exact CommRingCat.hom_ext (RingHom.ext h)

/-- Naturality requires no compatible choice of lifts at source and target. -/
public theorem specialize_natural (g : C ⟶ B) (hg : Respects Z Y g)
    (k : E →+* A) (hk : ∀ x, k (U.loc x) = V.loc (g.hom x))
    (hf : ∀ x, k (U.frob x) = V.frob (k x)) :
    specialize L U ≫ induced (constant U.frob) (constant V.frob)
      ((Functor.const SimplexCategory).map (CommRingCat.ofHom k)) (constant_comm _ _ k hf) =
      specialize L V := by
  obtain ⟨i⟩ := vertex_nonempty D Z
  let j := transport D Z Y g hg i
  have h : atVertex L U i ≫ (Functor.const SimplexCategory).map (CommRingCat.ofHom k) =
      atVertex L V j := by
    apply NatTrans.ext
    funext a
    apply CommRingCat.hom_ext
    exact localEval_transport L U V g hg k hk a (fun _ ↦ i)
  rw [specialize_eq L U i, specialize_eq L V j, induced_comp]
  simp only [h]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
