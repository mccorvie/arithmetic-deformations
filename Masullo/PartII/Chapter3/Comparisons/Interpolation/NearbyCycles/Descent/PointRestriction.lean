module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointConerve
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointNerve

/-! Complete II.3.8.4.1. The comparison from the ordinary
Čech conerve is a bijection on points whenever this holds fibrewise
for the maps to tuples of vertices. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

open scoped Simplicial
open Limits
variable {e : T}
  {A : Type u} [CommRing A]

private theorem injective (he : H = Ideal.span {e}) (D : RelativeCech p R) (a : SimplexCategory)
    (h : ∀ ρ : R →+* A, Function.Injective (toVertices he D ρ a))
    (f g : (rings he D).obj a ⟶ CommRingCat.of A)
    (eq : (compare he D).app a ≫ f = (compare he D).app a ≫ g) : f = g := by
  have hρ : (marks he D).app a ≫ f = (marks he D).app a ≫ g := by
    erw [← compare_head, Category.assoc, eq, Category.assoc]
    rfl
  let ρ := ((marks he D).app a ≫ f).hom
  let b : Fibre ρ ((terms he D).obj a) := ⟨f.hom, rfl⟩
  let c : Fibre ρ ((terms he D).obj a) := ⟨g.hom, congrArg CommRingCat.Hom.hom hρ.symm⟩
  have bc : b = c := by
    apply h ρ
    funext i
    apply Subtype.ext
    have l := congrArg (fun r ↦ leg he D a i ≫ r) eq
    change leg he D a i ≫ _ ≫ f = leg he D a i ≫ _ ≫ g at l
    rw [← Category.assoc, compare_leg, ← Category.assoc, compare_leg] at l
    exact congrArg CommRingCat.Hom.hom l
  exact CommRingCat.hom_ext (congrArg (fun r : Fibre ρ ((terms he D).obj a) ↦ r.val) bc)

private theorem surjective (he : H = Ideal.span {e}) (D : RelativeCech p R) (a : SimplexCategory)
    (h : ∀ ρ : R →+* A, Function.Surjective (toVertices he D ρ a))
    (g : (cover he D).cechConerve.obj a ⟶ CommRingCat.of A) :
    ∃ f : (rings he D).obj a ⟶ CommRingCat.of A, (compare he D).app a ≫ f = g := by
  let ρ := ((cover he D).augmentedCechConerve.hom.app a ≫ g).hom
  let v : Fin (a.len+1) → Fibre ρ ((terms he D).obj ⦋0⦌) := fun i ↦
    ⟨(leg he D a i ≫ g).hom, congrArg CommRingCat.Hom.hom
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (leg_over he D a i)))⟩
  obtain ⟨u, hu⟩ := h ρ v
  let f : (rings he D).obj a ⟶ CommRingCat.of A := CommRingCat.ofHom u.val
  refine ⟨f, WidePushout.hom_ext (fun _ : Fin (a.len+1) ↦ (cover he D).hom)
    _ _ (fun i ↦ ?_) ?_⟩
  · change leg he D a i ≫ (compare he D).app a ≫ f = leg he D a i ≫ g
    rw [← Category.assoc, compare_leg]
    exact CommRingCat.hom_ext (congrArg
      (fun r : Fibre ρ ((terms he D).obj ⦋0⦌) ↦ r.val) (congrFun hu i))
  · change (cover he D).augmentedCechConerve.hom.app a ≫ (compare he D).app a ≫ f = _
    erw [← Category.assoc, compare_head]
    exact CommRingCat.hom_ext u.property

/-- The comparison is bijective on A-points if it is so above every R-point. -/
public theorem bijective_of_vertices
    (he : H = Ideal.span {e}) (D : RelativeCech p R) (a : SimplexCategory)
    (h : ∀ ρ : R →+* A, Function.Bijective (toVertices he D ρ a)) :
    Function.Bijective (fun f : (rings he D).obj a ⟶ CommRingCat.of A ↦
      (compare he D).app a ≫ f) :=
  ⟨fun _ _ ↦ injective he D a (fun ρ ↦ (h ρ).1) _ _,
    surjective he D a (fun ρ ↦ (h ρ).2)⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
