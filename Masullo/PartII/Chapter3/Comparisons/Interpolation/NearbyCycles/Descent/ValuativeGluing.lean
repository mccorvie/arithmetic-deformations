module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeSections
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! Complete II.3.8.4.1. Isomorphisms on a product of rings can be checked
at all its ultraproducts by gluing representatives on subproducts. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDetection
universe u

open CategoryTheory Limits ValuativeBoolean
universe v
variable {B : CommRingCat.{u}} {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)]
    (b : B ⟶ CommRingCat.of (∀ i, A i))

variable {F G : Under B ⥤ AddCommGrpCat.{v}} (f : F ⟶ G)
    (hf : LocalData A b F) (hg : LocalData A b G)
    (h : ∀ U, IsIso (f.app (Under.mk (b ≫ quotient A U))))

private theorem natural {R S : Under B} (a : R ⟶ S) (x : F.obj R) :
    f.app S (F.map a x) = G.map a (f.app R x) :=
  ConcreteCategory.congr_hom (f.naturality a) x

private theorem restrict (s : Set ι) {x y : F.obj (Under.mk b)}
    (e : Agree A b F s x y) : Agree A b G s (f.app _ x) (f.app _ y) := by
  unfold Agree at *
  rw [← natural f, ← natural f, e]

include hf h in
private theorem injective : Function.Injective (f.app (Under.mk b)) := by
  intro x y e
  apply hf.all
  refine univ_of_ultrafilter (fun s ↦ Agree A b F s x y) (hf.empty x y)
    (fun s t hst ↦ smaller A b F s t hst x y) (fun s t hd ↦ hf.sep s t hd x y) ?_
  intro U
  apply hf.germ U x y
  apply (ConcreteCategory.isIso_iff_bijective _).mp (h U) |>.1
  rw [natural f, natural f, e]

include hf hg h in
private theorem surjective : Function.Surjective (f.app (Under.mk b)) := by
  intro y
  let P (s : Set ι) := ∃ x, Agree A b G s (f.app (Under.mk b) x) y
  suffices P Set.univ by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hg.all _ _ hx⟩
  refine univ_of_ultrafilter P ⟨0, hg.empty _ _⟩ ?_ ?_ ?_
  · rintro s t hst ⟨x, hx⟩
    exact ⟨x, smaller A b G s t hst _ _ hx⟩
  · rintro s t hd ⟨x, hx⟩ ⟨w, hw⟩
    obtain ⟨z, hz, hz'⟩ := hf.glue s t hd x w
    exact ⟨z, hg.sep s t hd _ _ (Eq.trans (restrict A b f s hz) hx)
      (Eq.trans (restrict A b f t hz') hw)⟩
  · intro U
    obtain ⟨z, hz⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp
      (h U)).2 (G.map (over A b (quotient A U)) y)
    obtain ⟨x, rfl⟩ := hf.onto U z
    rw [natural f] at hz
    obtain ⟨s, hs, he⟩ := hg.germ U _ _ hz
    exact ⟨s, hs, x, he⟩

include hf hg h in
/-- The map on the whole product is an isomorphism when this holds on every
ultraproduct and the two functors satisfy finite gluing and the germ conditions. -/
public theorem product_iso : IsIso (f.app (Under.mk b)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨injective A b f hf h, surjective A b f hf hg h⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDetection
