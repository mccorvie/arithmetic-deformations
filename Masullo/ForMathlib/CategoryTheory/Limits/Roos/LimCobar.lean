module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Cobar
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Algebra.Homology.Additive

/-! The limit of the cobar resolution is the Roos complex. -/

public section
noncomputable section
namespace Masullo.Roos
open CategoryTheory Limits

universe u
variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J]
variable (G : J ⥤ ModuleCat.{u} B)

/-- The constant families of cochains. -/
@[expose] def limπₗ (n : ℕ) (k : J) : Cochains G n →ₗ[B] (cbObj G n).obj k :=
  (LinearMap.pi fun σ : Fin (n + 1) ⥤ J => LinearMap.pi fun _ : k ⟶ σ.obj 0 =>
    (LinearMap.proj σ : Cochains G n →ₗ[B] _) : Cochains G n →ₗ[B] (∀ σ : Fin (n + 1) ⥤ J,
      (k ⟶ σ.obj 0) → G.obj (σ.obj (Fin.last n))))

theorem cbEv_limπₗ (n : ℕ) {k : J} (y : Cochains G n) (σ : Fin (n + 1) ⥤ J)
    (g : k ⟶ σ.obj 0) : cbEv G σ g (limπₗ G n k y) = y σ := rfl

/-- The cone exhibiting the Roos cochains as the limit of the cobar terms. -/
@[expose] def limCone (n : ℕ) : Cone (cbObj G n) where
  pt := ModuleCat.of B (Cochains G n)
  π :=
    { app k := ModuleCat.ofHom (limπₗ G n k)
      naturality k k' h := by
        refine ModuleCat.hom_ext (LinearMap.ext fun y => cbObj_ext G fun σ g => ?_)
        rfl }

theorem limCone_π_apply (n : ℕ) (k : J) (y : Cochains G n) :
    ((limCone G n).π.app k).hom y = limπₗ G n k y := rfl

/-- The lifting map into the cone point. -/
@[expose] def limLiftₗ (n : ℕ) (s : Cone (cbObj G n)) : s.pt →ₗ[B] Cochains G n :=
  LinearMap.pi fun σ => (cbEv G σ (𝟙 (σ.obj 0))).comp (s.π.app (σ.obj 0)).hom

theorem limLiftₗ_apply (n : ℕ) (s : Cone (cbObj G n)) (a : s.pt) (σ : Fin (n + 1) ⥤ J) :
    limLiftₗ G n s a σ = cbEv G σ (𝟙 (σ.obj 0)) ((s.π.app (σ.obj 0)).hom a) := rfl

theorem cbEv_cone (n : ℕ) (s : Cone (cbObj G n)) (a : s.pt) {k : J} (σ : Fin (n + 1) ⥤ J)
    (g : k ⟶ σ.obj 0) :
    cbEv G σ g ((s.π.app k).hom a) = cbEv G σ (𝟙 (σ.obj 0)) ((s.π.app (σ.obj 0)).hom a) := by
  rw [← s.w g]
  change _ = cbEv G σ (g ≫ 𝟙 _) _
  rw [Category.comp_id]
  rfl

/-- The cone is a limit cone. -/
@[expose] def limConeIsLimit (n : ℕ) : IsLimit (limCone G n) where
  lift s := ModuleCat.ofHom (limLiftₗ G n s)
  fac s k := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => cbObj_ext G fun σ g => ?_)
    exact (cbEv_cone G n s a σ g).symm
  uniq s m hm := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun σ => ?_)
    change (m.hom a) σ = cbEv G σ (𝟙 (σ.obj 0)) ((s.π.app (σ.obj 0)).hom a)
    rw [← hm]
    rfl

/-- Degreewise identification of the limit of the cobar resolution. -/
@[expose] def limCobarXIso (n : ℕ) :
    limit (cbObj G n) ≅ (complexFunctor.obj G).X n :=
  limit.isoLimitCone ⟨limCone G n, limConeIsLimit G n⟩

theorem limCobarXIso_hom_apply (n : ℕ) (a : (limit (cbObj G n) : ModuleCat.{u} B)) (σ : Fin (n + 1) ⥤ J) :
    ((limCobarXIso G n).hom.hom a : Cochains G n) σ =
      cbEv G σ (𝟙 (σ.obj 0)) ((limit.π (cbObj G n) (σ.obj 0)).hom a) := rfl

theorem cbEv_limit_π (n : ℕ) (a : (limit (cbObj G n) : ModuleCat.{u} B)) {k : J} (σ : Fin (n + 1) ⥤ J)
    (g : k ⟶ σ.obj 0) :
    cbEv G σ g ((limit.π (cbObj G n) k).hom a) =
      ((limCobarXIso G n).hom.hom a : Cochains G n) σ :=
  cbEv_cone G n (limit.cone _) a σ g

theorem limCobarXIso_comm_apply (i : ℕ) (a : (limit (cbObj G i) : ModuleCat.{u} B)) :
    dₗ G i ((limCobarXIso G i).hom.hom a) =
      (limCobarXIso G (i + 1)).hom.hom ((limMap ((cobar G).d i (i + 1))).hom a) := by
  funext σ
  refine (dₗ_apply G i _ σ).trans ?_
  refine Eq.trans ?_ (limCobarXIso_hom_apply G (i + 1) _ σ).symm
  change _ = cbEv G σ (𝟙 (σ.obj 0))
    (((limMap ((cobar G).d i (i + 1)) ≫ limit.π _ (σ.obj 0))).hom a)
  rw [limMap_π]
  change _ = cbEv G σ (𝟙 (σ.obj 0)) (cbDₗ G i (σ.obj 0) ((limit.π (cbObj G i) (σ.obj 0)).hom a))
  rw [cbEv_cobar_d]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [cbEv_limit_π]

/-- The limit of the cobar resolution is the Roos complex. -/
@[expose] def limCobarIso :
    (lim.mapHomologicalComplex _).obj (cobar G) ≅ complexFunctor.obj G :=
  HomologicalComplex.Hom.isoOfComponents (fun n => limCobarXIso G n) (by
    rintro i _ rfl
    exact ModuleCat.hom_ext (LinearMap.ext fun a => limCobarXIso_comm_apply G i a))

end Masullo.Roos
