module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentTests

/-! Complete II.3.8.4.1. On the full category of bounded marked
prisms each relative Čech term corepresents the tuples of lifts. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
open CategoryTheory PrimeComparison TauCeti Choices
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} (D : RelativeCech p R)

/-- The actual Čech diagram with its δ-structures and residue markings. -/
@[expose] public def chart : CosimplicialObject (Test p R) where
  obj a := ⟨D.rings.obj a, D.point a⟩
  map θ := ⟨D.rings.map θ, simplex_respects D θ⟩
  map_id a := Subtype.ext (D.rings.map_id a)
  map_comp θ τ := Subtype.ext (D.rings.map_comp θ τ)

/-- The vertices of the universal tuple in simplex degree a. -/
@[expose] public def universalTuple (a : SimplexCategory) :
    Fin (a.len+1) → (vertices D).obj ((chart D).obj a) :=
  fun j ↦ ⟨fun i ↦ D.lifts a (j,i), fun i ↦ D.residue a (j,i)⟩

/-- Vertices are determined by the chosen representatives. -/
public theorem vertex_ext {X : Test p R} {v w : Vertex D X.point}
    (h : v.val = w.val) : v = w := by
  cases v
  cases w
  congr

/-- Corepresentability at every test, with inverse the universal marked
δ-map of the chosen tuple. -/
@[expose] public def represent (a : SimplexCategory) (X : Test p R) :
    ((chart D).obj a ⟶ X) ≃ (Fin (a.len+1) → (vertices D).obj X) where
  toFun f j := (vertices D).map f (universalTuple D a j)
  invFun v := ⟨atTuple D X.point a v, atTuple_respects D X.point a v⟩
  left_inv f := by
    apply Subtype.ext
    exact (atTuple_unique D X.point _ _ f.val f.property (fun _ ↦ rfl)).symm
  right_inv v := by
    funext j
    exact vertex_ext D (X := X) (funext fun i ↦ atTuple_apply D X.point a v (j,i))

/-- The classifying map respects refinements of the test. -/
public theorem represent_post (a : SimplexCategory) {X Y : Test p R}
    (v : Fin (a.len+1) → (vertices D).obj X) (f : X ⟶ Y) :
    (represent D a X).symm v ≫ f =
      (represent D a Y).symm (fun j ↦ (vertices D).map f (v j)) :=
  Subtype.ext (atTuple_transport D X.point Y.point f.val f.property a v)

/-- The classifying map respects restriction in the simplex category. -/
public theorem represent_pre {a b : SimplexCategory} (θ : a ⟶ b) (X : Test p R)
    (v : Fin (b.len+1) → (vertices D).obj X) :
    (chart D).map θ ≫ (represent D b X).symm v =
      (represent D a X).symm (v ∘ θ.toOrderHom) :=
  Subtype.ext (atTuple_simplex D X.point θ v)

/-- The identity map classifies the universal tuple. -/
public theorem represent_id (a : SimplexCategory) :
    (represent D a ((chart D).obj a)).symm (universalTuple D a) = 𝟙 _ := by
  apply (represent D a _).injective
  rw [Equiv.apply_symm_apply]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
