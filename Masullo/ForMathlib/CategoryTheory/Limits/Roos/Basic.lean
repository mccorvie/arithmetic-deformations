module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! The Roos (cosimplicial replacement) complex of a diagram of modules. -/

public section
noncomputable section
namespace Masullo.Roos
open CategoryTheory Limits

universe u
variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J]

/-- Degree `n` Roos cochains: a value at the last vertex of every `n`-string. This is a bare
dependent function type (one level, `Pi` instances only), so it is kept reducible. -/
abbrev Cochains (G : J ⥤ ModuleCat.{u} B) (n : ℕ) : Type u :=
  ∀ σ : Fin (n + 1) ⥤ J, G.obj (σ.obj (Fin.last n))

/-- Cosimplicial structure maps of the Roos cochains. -/
@[expose] def cmapₗ (G : J ⥤ ModuleCat.{u} B) {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    Cochains G m →ₗ[B] Cochains G n where
  toFun x τ := (G.map (τ.map (homOfLE (Fin.le_last (θ (Fin.last m)))))).hom
    (x (θ.monotone.functor ⋙ τ))
  map_add' x y := by funext τ; exact map_add _ _ _
  map_smul' c x := by funext τ; exact map_smul _ _ _

theorem cmapₗ_apply (G : J ⥤ ModuleCat.{u} B) {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (x : Cochains G m) (τ : Fin (n + 1) ⥤ J) :
    cmapₗ G θ x τ = (G.map (τ.map (homOfLE (Fin.le_last (θ (Fin.last m)))))).hom
      (x (θ.monotone.functor ⋙ τ)) := rfl

theorem cmapₗ_id (G : J ⥤ ModuleCat.{u} B) (n : ℕ) :
    cmapₗ G (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = LinearMap.id := by
  ext x τ
  change (G.map (τ.map (𝟙 (Fin.last n)))).hom (x τ) = x τ
  rw [τ.map_id, G.map_id]
  rfl

theorem cmapₗ_comp (G : J ⥤ ModuleCat.{u} B) {l m n : ℕ} (θ : Fin (l + 1) →o Fin (m + 1))
    (θ' : Fin (m + 1) →o Fin (n + 1)) :
    cmapₗ G (θ'.comp θ) = (cmapₗ G θ').comp (cmapₗ G θ) := by
  ext x τ
  simp only [LinearMap.comp_apply, cmapₗ_apply]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← G.map_comp]
  change _ = (G.map (τ.map _ ≫ τ.map _)).hom _
  rw [← τ.map_comp]
  rfl

/-- Functoriality of the Roos cochains in the diagram. -/
@[expose] def natₗ {G G' : J ⥤ ModuleCat.{u} B} (f : G ⟶ G') (n : ℕ) :
    Cochains G n →ₗ[B] Cochains G' n where
  toFun x σ := (f.app _).hom (x σ)
  map_add' x y := by funext σ; exact map_add _ _ _
  map_smul' c x := by funext σ; exact map_smul _ _ _

theorem natₗ_apply {G G' : J ⥤ ModuleCat.{u} B} (f : G ⟶ G') (n : ℕ) (x : Cochains G n)
    (σ : Fin (n + 1) ⥤ J) : natₗ f n x σ = (f.app _).hom (x σ) := rfl

theorem natₗ_cmapₗ {G G' : J ⥤ ModuleCat.{u} B} (f : G ⟶ G') {m n : ℕ}
    (θ : Fin (m + 1) →o Fin (n + 1)) :
    (natₗ f n).comp (cmapₗ G θ) = (cmapₗ G' θ).comp (natₗ f m) := by
  ext x τ
  simp only [LinearMap.comp_apply, natₗ_apply, cmapₗ_apply]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, f.naturality]
  rfl

/-- The Roos cosimplicial module of a diagram. -/
@[expose] def cosimp (G : J ⥤ ModuleCat.{u} B) : CosimplicialObject (ModuleCat.{u} B) where
  obj x := ModuleCat.of B (Cochains G x.len)
  map θ := ModuleCat.ofHom (cmapₗ G θ.toOrderHom)
  map_id x := by ext1; exact cmapₗ_id G x.len
  map_comp θ θ' := by ext1; exact cmapₗ_comp G θ.toOrderHom θ'.toOrderHom

/-- The Roos cosimplicial module, functorially in the diagram. -/
@[expose] def cosimpFunctor : (J ⥤ ModuleCat.{u} B) ⥤ CosimplicialObject (ModuleCat.{u} B) where
  obj := cosimp
  map f :=
    { app x := ModuleCat.ofHom (natₗ f x.len)
      naturality _ _ θ := by ext1; exact natₗ_cmapₗ f θ.toOrderHom }
  map_id G := NatTrans.ext (funext fun _ => rfl)
  map_comp f g := NatTrans.ext (funext fun _ => rfl)

/-- The Roos complex functor (indexed by `ℕ`). -/
@[expose] def complexFunctor : (J ⥤ ModuleCat.{u} B) ⥤ CochainComplex (ModuleCat.{u} B) ℕ :=
  cosimpFunctor ⋙ AlgebraicTopology.alternatingCofaceMapComplex _

theorem complexFunctor_obj_X (G : J ⥤ ModuleCat.{u} B) (n : ℕ) :
    (complexFunctor.obj G).X n = ModuleCat.of B (Cochains G n) := rfl

theorem complexFunctor_map_f_apply {G G' : J ⥤ ModuleCat.{u} B} (f : G ⟶ G') (n : ℕ)
    (x : Cochains G n) :
    ((complexFunctor.map f).f n).hom x = natₗ f n x := rfl

/-- The Roos differential as a linear map of cochains. -/
@[expose] def dₗ (G : J ⥤ ModuleCat.{u} B) (n : ℕ) : Cochains G n →ₗ[B] Cochains G (n + 1) :=
  ((complexFunctor.obj G).d n (n + 1)).hom

theorem complexFunctor_d (G : J ⥤ ModuleCat.{u} B) (n : ℕ) :
    (((complexFunctor.obj G).d n (n + 1)).hom : Cochains G n →ₗ[B] Cochains G (n + 1)) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • cmapₗ G (SimplexCategory.δ (n := n) j).toOrderHom := by
  have hd : (complexFunctor.obj G).d n (n + 1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimp G) n :=
    CochainComplex.of_d (fun n => (cosimp G).obj (SimplexCategory.mk n))
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimp G)) n
  rw [hd]
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (cosimp G).δ i).hom = _
  rw [ModuleCat.hom_sum]
  rfl

theorem dₗ_apply (G : J ⥤ ModuleCat.{u} B) (n : ℕ) (x : Cochains G n)
    (σ : Fin (n + 2) ⥤ J) :
    dₗ G n x σ =
      ∑ j : Fin (n + 2),
        let θ := (SimplexCategory.δ (n := n) j).toOrderHom
        (-1 : ℤ) ^ j.val • (G.map (σ.map (homOfLE (Fin.le_last (θ (Fin.last n)))))).hom
          (x (θ.monotone.functor ⋙ σ)) := by
  have := congrArg (fun f : Cochains G n →ₗ[B] Cochains G (n + 1) => f x σ) (complexFunctor_d G n)
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply] at this
  exact this

end Masullo.Roos
