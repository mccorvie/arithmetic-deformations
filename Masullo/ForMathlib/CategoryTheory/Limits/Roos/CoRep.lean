module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Algebra.Module.Injective

/-! Products of co-representable diagrams of modules, and enough injectives. -/

public section
noncomputable section
namespace Masullo.Roos
open CategoryTheory Limits

universe u
variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J]

section CoRep
variable {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B)

/-- Precomposition on families indexed by arrows out of a variable object. -/
@[expose] def coRepMapₗ {k k' : J} (g : k ⟶ k') :
    (∀ s, (k ⟶ j s) → M s) →ₗ[B] (∀ s, (k' ⟶ j s) → M s) where
  toFun x s h := x s (g ≫ h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The diagram `k ↦ ∏_s (k ⟶ j s) → M s`. -/
@[expose] def coRep : J ⥤ ModuleCat.{u} B where
  obj k := ModuleCat.of B (∀ s, (k ⟶ j s) → M s)
  map g := ModuleCat.ofHom (coRepMapₗ j M g)
  map_id k := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => funext fun h => ?_)
    change x s (𝟙 k ≫ h) = x s h
    rw [Category.id_comp]
  map_comp g g' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => funext fun h => ?_)
    change x s ((g ≫ g') ≫ h) = x s (g ≫ g' ≫ h)
    rw [Category.assoc]

variable {j M}

/-- Evaluation of a family at an index and an arrow. -/
@[expose] def evₗ {k : J} (s : S) (h : k ⟶ j s) : (coRep j M).obj k →ₗ[B] M s :=
  ((LinearMap.proj h).comp (LinearMap.proj s : (∀ s, (k ⟶ j s) → M s) →ₗ[B] _))

/-- Build a family. -/
@[expose] def coRepMk {k : J} (f : ∀ s, (k ⟶ j s) → M s) : (coRep j M).obj k := f

theorem evₗ_coRepMk {k : J} (f : ∀ s, (k ⟶ j s) → M s) (s : S) (h : k ⟶ j s) :
    evₗ s h (coRepMk f) = f s h := rfl

theorem evₗ_map {k k' : J} (g : k ⟶ k') (x : (coRep j M).obj k) (s : S) (h : k' ⟶ j s) :
    evₗ s h (((coRep j M).map g).hom x) = evₗ s (g ≫ h) x := rfl

theorem coRep_ext {k : J} {x y : (coRep j M).obj k} (H : ∀ s h, evₗ s h x = evₗ s h y) :
    x = y :=
  funext fun s => funext fun h => H s h

theorem coRepMk_evₗ {k : J} (x : (coRep j M).obj k) : coRepMk (fun s h => evₗ s h x) = x := rfl

/-- The components of a product of co-representables with injective values are injective. -/
theorem injective_coRep_obj [∀ s, Injective (M s)] (k : J) : Injective ((coRep j M).obj k) := by
  have : ∀ s, Module.Injective B (M s) := fun s =>
    Module.injective_module_of_injective_object B (M s)
  exact Module.injective_object_of_injective_module B (∀ s, (k ⟶ j s) → M s)

/-- A product of co-representables with injective values is injective. -/
theorem injective_coRep [∀ s, Injective (M s)] : Injective (coRep j M) where
  factors {A A'} g f hf := by
    have hfa : ∀ k, Mono (f.app k) := (NatTrans.mono_iff_mono_app f).mp hf
    let gs : ∀ s, A.obj (j s) ⟶ M s := fun s => g.app (j s) ≫ ModuleCat.ofHom (evₗ s (𝟙 _))
    let es : ∀ s, A'.obj (j s) ⟶ M s := fun s => Injective.factorThru (gs s) (f.app (j s))
    have hes : ∀ s, f.app (j s) ≫ es s = gs s := fun s => Injective.comp_factorThru _ _
    let happ : ∀ k, A'.obj k ⟶ (coRep j M).obj k := fun k => ModuleCat.ofHom
      (LinearMap.pi fun s => LinearMap.pi fun h => (es s).hom.comp (A'.map h).hom)
    refine ⟨{ app := happ, naturality := fun k k' g' => ?_ }, ?_⟩
    · refine ModuleCat.hom_ext (LinearMap.ext fun a => coRep_ext fun s h => ?_)
      change (es s).hom ((A'.map h).hom ((A'.map g').hom a)) =
        (es s).hom ((A'.map (g' ≫ h)).hom a)
      rw [A'.map_comp]
      rfl
    · refine NatTrans.ext (funext fun k =>
        ModuleCat.hom_ext (LinearMap.ext fun a => coRep_ext fun s h => ?_))
      change ((f.app k ≫ A'.map h) ≫ es s).hom a = evₗ s h ((g.app k).hom a)
      rw [← f.naturality, Category.assoc, hes s]
      change evₗ s (𝟙 _) ((A.map h ≫ g.app (j s)).hom a) = _
      rw [g.naturality, ModuleCat.hom_comp, LinearMap.comp_apply, evₗ_map, Category.comp_id]

end CoRep

section Enough

/-- Every diagram embeds into a product of co-representables with injective values. -/
@[expose] def toCoRep (G : J ⥤ ModuleCat.{u} B) :
    G ⟶ coRep (S := J) id (fun k => Injective.under (G.obj k)) where
  app k := ModuleCat.ofHom
    (LinearMap.pi fun j => LinearMap.pi fun h => (Injective.ι (G.obj j)).hom.comp (G.map h).hom)
  naturality k k' g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => coRep_ext fun s h => ?_)
    change (Injective.ι (G.obj s)).hom ((G.map h).hom ((G.map g).hom a)) =
      (Injective.ι (G.obj s)).hom ((G.map (g ≫ h)).hom a)
    rw [G.map_comp]
    rfl

instance mono_toCoRep (G : J ⥤ ModuleCat.{u} B) : Mono (toCoRep G) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [ModuleCat.mono_iff_injective]
  intro a b hab
  have h := congrArg (evₗ (j := (id : J → J)) (M := fun k => Injective.under (G.obj k)) k (𝟙 k))
    hab
  change (Injective.ι (G.obj k)).hom ((G.map (𝟙 k)).hom a) =
    (Injective.ι (G.obj k)).hom ((G.map (𝟙 k)).hom b) at h
  rw [G.map_id] at h
  exact (ModuleCat.mono_iff_injective _).mp inferInstance h

instance injective_coRep_under (G : J ⥤ ModuleCat.{u} B) :
    Injective (coRep (S := J) id (fun k => Injective.under (G.obj k))) :=
  injective_coRep

instance enoughInjectives : EnoughInjectives (J ⥤ ModuleCat.{u} B) where
  presentation G := ⟨⟨_, inferInstance, toCoRep G, inferInstance⟩⟩

/-- Injective diagrams are pointwise injective. -/
theorem injective_obj_of_injective (I : J ⥤ ModuleCat.{u} B) [Injective I] (k : J) :
    Injective (I.obj k) := by
  let r : Retract I (coRep (S := J) id (fun k => Injective.under (I.obj k))) :=
    { i := toCoRep I
      r := Injective.factorThru (𝟙 I) (toCoRep I)
      retract := Injective.comp_factorThru _ _ }
  have : Injective (((evaluation J (ModuleCat.{u} B)).obj k).obj
      (coRep (S := J) id (fun k => Injective.under (I.obj k)))) :=
    injective_coRep_obj k
  exact (r.map ((evaluation J (ModuleCat.{u} B)).obj k)).injective

end Enough

end Masullo.Roos
