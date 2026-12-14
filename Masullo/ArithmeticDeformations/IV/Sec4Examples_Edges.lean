module

public import Masullo.ArithmeticDeformations.IV.Sec4Examples_Jets
public import Masullo.ArithmeticDeformations.IV.Sec4Examples_Basis

/-! The upper left entry of the triple cocycle in a lifted frame. -/

noncomputable section
namespace Masullo.ADIV.Torus
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth

open Module
variable {B : CrystalSpace.{0}} {C : DiagonalChart B.toBase}
local notation "O" => PrismaticOpen.crystalRings B.toBase B.normalization
local notation "V₀" => SimplexCategory.mk 0
local notation "V₁" => SimplexCategory.mk 1
local notation "V₂" => SimplexCategory.mk 2
local notation "p₀" => SimplexCategory.const V₀ V₁ 0
local notation "p₁" => SimplexCategory.const V₀ V₁ 1

section
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

private theorem triangle (u : Basis (Fin 2) A M) (v w : Fin 2 → M)
    {a b c d e f g h : A}
    (h₁ : v 0 = a • u 0 + c • u 1) (h₂ : v 1 = b • u 0 + d • u 1)
    (h₃ : w 0 = e • v 0 + f • v 1) (h₄ : w 0 = g • u 0 + h • u 1) :
    g = e*a + f*b := by
  apply (two_eq u (e := e*c + f*d) (d := h) _).1
  rw [← h₄, h₃, h₁, h₂, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    smul_smul, add_smul, add_smul, add_add_add_comm]

private theorem coords (u : Basis (Fin 2) A M) (x : M) :
    ∃ a b : A, x = a • u 0 + b • u 1 :=
  ⟨_, _, by simpa only [Fin.sum_univ_two] using (u.sum_repr x).symm⟩

end

/-- The needed entry of the triple cocycle. -/
@[expose] public def Cocycle (a b c : R C V₁) : Prop :=
  face C (SimplexCategory.δ (n := 1) 1) a =
    face C (SimplexCategory.δ (n := 1) 0) a * face C (SimplexCategory.δ (n := 1) 2) a +
    face C (SimplexCategory.δ (n := 1) 0) c * face C (SimplexCategory.δ (n := 1) 2) b

variable (F : ObjectProperty.FullSubcategory
  (PrismaticOpen.IsBundleCrystal B.toBase B.normalization))

private theorem pushed (u : Basis (Fin 2) (R C V₀) (F.obj.obj (op (site C V₀)))) {a : SimplexCategory} (i : Fin (a.len+1)) :
    ∃ v : Basis (Fin 2) (R C a) (F.obj.obj (op (site C a))),
      ∀ j, v j = F.obj.restrictₛₗ (arr C (SimplexCategory.const V₀ a i)) (u j) := by
  let p := arr C (SimplexCategory.const V₀ a i)
  have : IsIso (chartPullback O F.obj p) := F.property.2.2 p
  obtain ⟨v, hv⟩ := pushBasis ((O).map p).hom (asIso (chartPullback O F.obj p)) u
  exact ⟨v, fun j => (hv j).trans (chartPullback_one_tmul O F.obj p (u j))⟩

private theorem on_face (u : Basis (Fin 2) (R C V₀) (F.obj.obj (op (site C V₀)))) (θ : V₁ ⟶ V₂)
    {a b : R C V₁} {j : Fin 2}
    (h : F.obj.restrictₛₗ (arr C p₁) (u j) =
      a • F.obj.restrictₛₗ (arr C p₀) (u 0) + b • F.obj.restrictₛₗ (arr C p₀) (u 1)) :
    let w := fun (i : Fin 3) (k : Fin 2) =>
      F.obj.restrictₛₗ (arr C (SimplexCategory.const V₀ V₂ i)) (u k)
    w (θ.toOrderHom 1) j =
      face C θ a • w (θ.toOrderHom 0) 0 + face C θ b • w (θ.toOrderHom 0) 1 := by
  let w := fun (i : Fin 3) (k : Fin 2) =>
    F.obj.restrictₛₗ (arr C (SimplexCategory.const V₀ V₂ i)) (u k)
  let l := F.obj.restrictₛₗ (arr C θ)
  have he (i j : Fin 2) :
      l (F.obj.restrictₛₗ (arr C (SimplexCategory.const V₀ V₁ i)) (u j)) = w (θ.toOrderHom i) j := by
    refine (F.obj.map_comp_apply (arr C (SimplexCategory.const V₀ V₁ i)) (arr C θ) (u j)).symm.trans ?_
    apply F.obj.congr_map_apply
    apply Quiver.Hom.unop_inj
    apply (PrismaticOpen.Hom.eq_iff _ _).mpr
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _)
      (SimplexCategory.Hom.ext_zero_left _ _ rfl)) (Subsingleton.elim _ _)
  refine (he 1 j).symm.trans ((congrArg l h).trans ?_)
  rw [map_add, map_smulₛₗ, map_smulₛₗ, he, he]
  rfl

/-- In a frame at the vertex, write transport from the second vertex in
the frame at the first. The presheaf law gives the triple identity. -/
public theorem entries (u : Basis (Fin 2) (R C V₀) (F.obj.obj (op (site C V₀)))) :
    ∃ a b c d : R C V₁, Cocycle a b c ∧
      F.obj.restrictₛₗ (arr C p₁) (u 0) =
        a • F.obj.restrictₛₗ (arr C p₀) (u 0) + c • F.obj.restrictₛₗ (arr C p₀) (u 1) ∧
      F.obj.restrictₛₗ (arr C p₁) (u 1) =
        b • F.obj.restrictₛₗ (arr C p₀) (u 0) + d • F.obj.restrictₛₗ (arr C p₀) (u 1) := by
  obtain ⟨v,hv⟩ := pushed F u (a := V₁) 0
  obtain ⟨a,c,ha⟩ := coords v (F.obj.restrictₛₗ (arr C p₁) (u 0))
  obtain ⟨b,d,hb⟩ := coords v (F.obj.restrictₛₗ (arr C p₁) (u 1))
  rw [hv,hv] at ha hb
  refine ⟨a,b,c,d,?_,ha,hb⟩
  obtain ⟨z,hz⟩ := pushed F u (a := V₂) 0
  let w := fun (i : Fin 3) (k : Fin 2) =>
    F.obj.restrictₛₗ (arr C (SimplexCategory.const V₀ V₂ i)) (u k)
  have he : ⇑z = w 0 := funext hz
  unfold Cocycle
  apply triangle z (w 1) (w 2) (c := face C (SimplexCategory.δ (n := 1) 2) c)
    (d := face C (SimplexCategory.δ (n := 1) 2) d)
    (h := face C (SimplexCategory.δ (n := 1) 1) c)
  · rw [he]; exact on_face F u (SimplexCategory.δ 2) ha
  · rw [he]; exact on_face F u (SimplexCategory.δ 2) hb
  · exact on_face F u (SimplexCategory.δ 0) ha
  · rw [he]; exact on_face F u (SimplexCategory.δ 1) ha

end Masullo.ADIV.Torus
