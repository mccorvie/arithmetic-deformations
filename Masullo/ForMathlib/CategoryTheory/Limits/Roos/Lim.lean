module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Basic
public import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-! Limits as degree-zero Roos cocycles. -/

public section
noncomputable section
namespace Masullo.Roos
open CategoryTheory Limits

universe u
variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J]

theorem cochain_congr (G : J ⥤ ModuleCat.{u} B) {n : ℕ} (x : Cochains G n)
    {σ σ' : Fin (n + 1) ⥤ J} (h : σ = σ') :
    x σ' = (G.map (eqToHom (by rw [h]))).hom (x σ) := by
  subst h
  rw [eqToHom_refl, G.map_id]
  rfl

/-- Restricting an element of the limit to every vertex. -/
@[expose] def εₗ (G : J ⥤ ModuleCat.{u} B) : (limit G : ModuleCat.{u} B) →ₗ[B] Cochains G 0 where
  toFun a σ := (limit.π G (σ.obj (Fin.last 0))).hom a
  map_add' x y := by funext σ; exact map_add _ _ _
  map_smul' c x := by funext σ; exact map_smul _ _ _

theorem εₗ_apply (G : J ⥤ ModuleCat.{u} B) (a : (limit G : ModuleCat.{u} B))
    (σ : Fin 1 ⥤ J) : εₗ G a σ = (limit.π G (σ.obj (Fin.last 0))).hom a := rfl

theorem εₗ_injective (G : J ⥤ ModuleCat.{u} B) : Function.Injective (εₗ G) := by
  intro a b h
  apply Concrete.limit_ext
  intro j
  exact congrFun h (ComposableArrows.mk₀ j)

/-- A degree-zero Roos cocycle is a compatible family. -/
theorem compat_of_d (G : J ⥤ ModuleCat.{u} B) (x : Cochains G 0)
    (hx : dₗ G 0 x = 0) {j j' : J} (f : j ⟶ j') :
    (G.map f).hom (x (ComposableArrows.mk₀ j)) = x (ComposableArrows.mk₀ j') := by
  have h := dₗ_apply G 0 x (ComposableArrows.mk₁ f)
  rw [Fin.sum_univ_two] at h
  have h0 : (dₗ G 0 x : Cochains G 1) (ComposableArrows.mk₁ f) = 0 := by
    rw [hx]; rfl
  have e0 : (SimplexCategory.δ (n := 0) 0).toOrderHom.monotone.functor ⋙
      ComposableArrows.mk₁ f = ComposableArrows.mk₀ j' := ComposableArrows.ext₀ rfl
  have e1 : (SimplexCategory.δ (n := 0) 1).toOrderHom.monotone.functor ⋙
      ComposableArrows.mk₁ f = ComposableArrows.mk₀ j := ComposableArrows.ext₀ rfl
  dsimp only at h
  have x0 : x ((SimplexCategory.δ (n := 0) 0).toOrderHom.monotone.functor ⋙
      ComposableArrows.mk₁ f) = x (ComposableArrows.mk₀ j') := eq_of_heq (congr_arg_heq x e0)
  have x1 : x ((SimplexCategory.δ (n := 0) 1).toOrderHom.monotone.functor ⋙
      ComposableArrows.mk₁ f) = x (ComposableArrows.mk₀ j) := eq_of_heq (congr_arg_heq x e1)
  rw [h0, x0, x1] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h
  have h' := (eq_neg_of_add_eq_zero_left h.symm).symm
  rw [neg_neg] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · rfl
  · change (G.map ((ComposableArrows.mk₁ f).map (𝟙 1))).hom _ = _
    rw [CategoryTheory.Functor.map_id, G.map_id]
    rfl

theorem cochain_zero_eq (G : J ⥤ ModuleCat.{u} B) (x : Cochains G 0) (σ : Fin 1 ⥤ J) :
    x σ = x (ComposableArrows.mk₀ (σ.obj (Fin.last 0))) :=
  eq_of_heq (congr_arg_heq x (ComposableArrows.ext₀ rfl))

/-- Every degree-zero Roos cocycle comes from the limit. -/
theorem exists_εₗ (G : J ⥤ ModuleCat.{u} B) (x : Cochains G 0)
    (hx : dₗ G 0 x = 0) : ∃ a, εₗ G a = x := by
  let c : Cone G :=
    { pt := ModuleCat.of B B
      π :=
        { app := fun j => ModuleCat.ofHom (LinearMap.toSpanSingleton B _
            (x (ComposableArrows.mk₀ j)))
          naturality := fun j j' f => by
            ext
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
              ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
              LinearMap.toSpanSingleton_apply_one]
            exact (compat_of_d G x hx f).symm } }
  refine ⟨(limit.lift G c).hom (1 : B), ?_⟩
  funext σ
  rw [εₗ_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, limit.lift_π,
    cochain_zero_eq G x σ]
  simp only [c, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one]

theorem d_εₗ (G : J ⥤ ModuleCat.{u} B) (a : (limit G : ModuleCat.{u} B)) :
    dₗ G 0 (εₗ G a) = 0 := by
  funext τ
  have h := dₗ_apply G 0 (εₗ G a) τ
  rw [Fin.sum_univ_two] at h
  dsimp only at h
  refine h.trans ?_
  simp only [εₗ_apply, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, limit.w]
  exact add_neg_cancel _

theorem εₗ_natural {G G' : J ⥤ ModuleCat.{u} B} (f : G ⟶ G') (a : (limit G : ModuleCat.{u} B)) :
    natₗ f 0 (εₗ G a) = εₗ G' ((lim.map f).hom a) := by
  funext σ
  rw [natₗ_apply, εₗ_apply, εₗ_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp]
  change _ = (limMap f ≫ _).hom a
  rw [limMap_π]

end Masullo.Roos
