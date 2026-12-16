module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestChart
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestAugmentation

/-! Complete II.3.8.4.1. Additive Yoneda on the linearized Čech
diagram, including naturality in all simplex maps and in coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
open CategoryTheory TauCeti PrimeComparison Coherent Opposite
open scoped Simplicial
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} (D : RelativeCech p R)
    (a : SimplexCategory) (A : Test p R ⥤ AddCommGrpCat.{u+1})

/-- The free presheaf on tuples of vertices. -/
@[expose] public def freeTerm : Test p R ⥤ AddCommGrpCat.{u+1} :=
  row (vertices D) a ⋙ linearize

/-- Basis element attached to a tuple over a test. -/
@[expose] public def basis (X : Test p R) (v : Fin (a.len+1) → (vertices D).obj X) :
    (freeTerm D a).obj X := FreeAddCommGroup.of (ULift.up v)

private theorem basis_ext (X : Test p R) {B : AddCommGrpCat.{u+1}}
    {f g : (freeTerm D a).obj X ⟶ B}
    (h : ∀ v, f (basis D a X v) = g (basis D a X v)) : f = g := by
  apply AddCommGrpCat.hom_ext
  exact FreeAddCommGroup.lift_ext f.hom g.hom (fun v ↦ h v.down)

/-- The element of the free presheaf corresponding to the identity. -/
@[expose] public def generator : (freeTerm D a).obj ((chart D).obj a) :=
  basis D a _ (universalTuple D a)

private def component (x : A.obj ((chart D).obj a)) (X : Test p R) :
    (freeTerm D a).obj X ⟶ A.obj X :=
  AddCommGrpCat.ofHom (FreeAddCommGroup.lift (fun v ↦ A.map ((represent D a X).symm v.down) x))

private theorem component_basis (x : A.obj ((chart D).obj a)) (X : Test p R) (v) :
    component D a A x X (basis D a X v) = A.map ((represent D a X).symm v) x :=
  FreeAddCommGroup.lift_apply_of (fun w : ULift.{u+1} (Fin (a.len+1) → (vertices D).obj X) ↦
    A.map ((represent D a X).symm w.down) x) (ULift.up v)

private def extend (x : A.obj ((chart D).obj a)) : freeTerm D a ⟶ A where
  app X := component D a A x X
  naturality X Y f := by
    apply basis_ext D a X
    intro v
    change component D a A x Y (basis D a Y (fun j ↦ (vertices D).map f (v j))) =
      A.map f (component D a A x X (basis D a X v))
    rw [component_basis, component_basis, ← represent_post, A.map_comp]
    rfl

/-- Evaluation on the universal tuple identifies natural transformations
from the free presheaf with the value of the coefficients on the Čech term. -/
public def yoneda (D : RelativeCech p R) (a : SimplexCategory)
    (A : Test p R ⥤ AddCommGrpCat.{u+1}) :
    (freeTerm D a ⟶ A) ≃+ A.obj ((chart D).obj a) where
  toFun f := f.app _ (generator D a)
  invFun x := extend D a A x
  left_inv f := by
    apply NatTrans.ext
    funext X
    apply basis_ext D a X
    intro v
    let g := (represent D a X).symm v
    have he : (freeTerm D a).map g (generator D a) = basis D a X v :=
      congrArg (basis D a X) ((represent D a X).apply_symm_apply v)
    have h := ConcreteCategory.congr_hom (f.naturality g) (generator D a)
    rw [ConcreteCategory.comp_apply, he] at h
    exact (component_basis D a A _ X v).trans h.symm
  right_inv x := by
    refine (component_basis D a A x _ (universalTuple D a)).trans ?_
    rw [represent_id, A.map_id]
    rfl
  map_add' _ _ := rfl

/-- Naturality in the coefficient presheaf. -/
public theorem yoneda_post {B : Test p R ⥤ AddCommGrpCat.{u+1}}
    (f : freeTerm D a ⟶ A) (g : A ⟶ B) :
    Global.yoneda D a B (f ≫ g) = g.app _ (Global.yoneda D a A f) := by rfl

/-- Evaluation at any tuple amounts to restriction from the universal one. -/
public theorem yoneda_value (f : freeTerm D a ⟶ A) (X : Test p R)
    (v : Fin (a.len+1) → (vertices D).obj X) :
    f.app X (basis D a X v) = A.map ((represent D a X).symm v) (Global.yoneda D a A f) := by
  let g := (represent D a X).symm v
  have he : (freeTerm D a).map g (generator D a) = basis D a X v :=
    congrArg (basis D a X) ((represent D a X).apply_symm_apply v)
  rw [← he]
  exact ConcreteCategory.congr_hom (f.naturality g) (generator D a)

/-- Compatibility of additive Yoneda with every simplex operator. -/
public theorem yoneda_simplex {a b : SimplexCategory} (θ : a ⟶ b) (f : freeTerm D a ⟶ A) :
    Global.yoneda D b A ((freeRows (vertices D)).left.map θ.op ≫ f) =
      A.map ((chart D).map θ) (Global.yoneda D a A f) := by
  have he := represent_pre D θ ((chart D).obj b) (universalTuple D b)
  rw [represent_id, Category.comp_id] at he
  rw [he]
  exact yoneda_value D a A f _ _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
