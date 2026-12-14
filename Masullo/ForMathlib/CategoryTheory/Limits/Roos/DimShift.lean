module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Acyclic

/-! Products of co-representable diagrams are Roos-acyclic (by dimension shifting). -/

public section
noncomputable section
namespace Masullo.Roos
open CategoryTheory Limits

universe u
variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J]

section Fam
variable {S : Type u} (j : S → J)

/-- Functoriality of products of co-representables in the values. -/
@[expose] def coRepFam {M M' : S → ModuleCat.{u} B} (f : ∀ s, M s ⟶ M' s) :
    coRep j M ⟶ coRep j M' where
  app k := ModuleCat.ofHom (LinearMap.pi fun s => LinearMap.pi fun h =>
    (f s).hom.comp (evₗ (j := j) (M := M) (k := k) s h) :
      (coRep j M).obj k →ₗ[B] (∀ s, (k ⟶ j s) → M' s))
  naturality k k' g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => coRep_ext fun s h => ?_)
    rfl

theorem evₗ_coRepFam {M M' : S → ModuleCat.{u} B} (f : ∀ s, M s ⟶ M' s) {k : J}
    (x : (coRep j M).obj k) (s : S) (h : k ⟶ j s) :
    evₗ s h (((coRepFam j f).app k).hom x) = (f s).hom (evₗ s h x) := rfl

end Fam

section Shift
variable {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B)

/-- Injective hulls of the values. -/
@[expose] def shE : S → ModuleCat.{u} B := fun s => Injective.under (M s)

/-- The embeddings into the injective hulls. -/
@[expose] def shι : ∀ s, M s ⟶ shE M s := fun s => Injective.ι (M s)

/-- The cokernels of the embeddings. -/
@[expose] def shN : S → ModuleCat.{u} B :=
  fun s => ModuleCat.of B (shE M s ⧸ LinearMap.range (shι M s).hom)

/-- The projections onto the cokernels. -/
@[expose] def shπ : ∀ s, shE M s ⟶ shN M s := fun _ => ModuleCat.ofHom (Submodule.mkQ _)

theorem shι_injective (s : S) : Function.Injective (shι M s).hom :=
  (ModuleCat.mono_iff_injective _).mp (inferInstanceAs (Mono (Injective.ι (M s))))

theorem shπ_eq_zero_iff (s : S) (e : shE M s) :
    (shπ M s).hom e = 0 ↔ ∃ m, (shι M s).hom m = e :=
  (Submodule.Quotient.mk_eq_zero (LinearMap.range (shι M s).hom)).trans LinearMap.mem_range

theorem shπ_surjective (s : S) : Function.Surjective (shπ M s).hom :=
  Submodule.Quotient.mk_surjective (LinearMap.range (shι M s).hom)

theorem roAcyclic_shE : RoAcyclic (coRep j (shE M)) := by
  have : ∀ s, Injective (shE M s) := fun s => inferInstanceAs (Injective (Injective.under (M s)))
  have : Injective (coRep j (shE M)) := injective_coRep
  exact roAcyclic_of_injective _

theorem shι_cancel {p : ℕ} {x x' : Cochains (coRep j M) p}
    (H : natₗ (coRepFam j (shι M)) p x = natₗ (coRepFam j (shι M)) p x') : x = x' := by
  funext σ
  refine coRep_ext fun s h => shι_injective M s ?_
  exact congrArg (fun w : Cochains (coRep j (shE M)) p => evₗ s h (w σ)) H

theorem shπ_shι {p : ℕ} (x : Cochains (coRep j M) p) :
    natₗ (coRepFam j (shπ M)) p (natₗ (coRepFam j (shι M)) p x) = 0 := by
  funext σ
  refine coRep_ext fun s h => ?_
  exact (shπ_eq_zero_iff M s _).mpr ⟨_, rfl⟩

theorem shπ_exact {p : ℕ} (z : Cochains (coRep j (shE M)) p)
    (hz : natₗ (coRepFam j (shπ M)) p z = 0) : ∃ x, natₗ (coRepFam j (shι M)) p x = z := by
  have hm : ∀ (σ : Fin (p + 1) ⥤ J) (s : S) (h : σ.obj (Fin.last p) ⟶ j s),
      ∃ m, (shι M s).hom m = evₗ s h (z σ) := fun σ s h =>
    (shπ_eq_zero_iff M s _).mp
      (congrArg (fun w : Cochains (coRep j (shN M)) p => evₗ s h (w σ)) hz)
  choose m hm using hm
  exact ⟨fun σ => coRepMk fun s h => m σ s h, funext fun σ => coRep_ext fun s h => hm σ s h⟩

theorem shπ_surj {p : ℕ} (z : Cochains (coRep j (shN M)) p) :
    ∃ x, natₗ (coRepFam j (shπ M)) p x = z := by
  have hm : ∀ (σ : Fin (p + 1) ⥤ J) (s : S) (h : σ.obj (Fin.last p) ⟶ j s),
      ∃ e, (shπ M s).hom e = evₗ s h (z σ) := fun σ s h => shπ_surjective M s _
  choose m hm using hm
  exact ⟨fun σ => coRepMk fun s h => m σ s h, funext fun σ => coRep_ext fun s h => hm σ s h⟩

theorem lift_cocycle_zero (z : Cochains (coRep j (shN M)) 0) (hz : dₗ _ 0 z = 0) :
    ∃ e : Cochains (coRep j (shE M)) 0,
      dₗ _ 0 e = 0 ∧ natₗ (coRepFam j (shπ M)) 0 e = z := by
  have hn : ∀ s, ∃ e : shE M s,
      (shπ M s).hom e = evₗ s (𝟙 (j s)) (z (ComposableArrows.mk₀ (j s))) :=
    fun s => shπ_surjective M s _
  choose e he using hn
  refine ⟨fun σ => coRepMk fun s _ => e s, ?_, ?_⟩
  · funext σ
    refine coRep_ext fun s h => ?_
    rw [dₗ_apply, map_sum, Fin.sum_univ_two]
    dsimp only
    rw [map_zsmul, map_zsmul, evₗ_map, evₗ_map, evₗ_coRepMk, evₗ_coRepMk]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      add_neg_cancel]
    rfl
  · funext σ
    refine coRep_ext fun s h => ?_
    refine (he s).trans ?_
    have e1 := congrArg (evₗ s (𝟙 (j s))) (compat_of_d _ z hz h)
    refine e1.symm.trans ?_
    rw [evₗ_map, Category.comp_id]
    exact congrArg (evₗ s h) (cochain_zero_eq _ z σ).symm

theorem shift_step (p : ℕ)
    (hlift : ∀ z : Cochains (coRep j (shN M)) p, dₗ _ p z = 0 →
      ∃ e : Cochains (coRep j (shE M)) p, dₗ _ p e = 0 ∧ natₗ (coRepFam j (shπ M)) p e = z)
    (y : Cochains (coRep j M) (p + 1)) (hy : dₗ _ (p + 1) y = 0) :
    ∃ c, dₗ _ p c = y := by
  obtain ⟨c', hc'⟩ := roAcyclic_shE j M p (natₗ (coRepFam j (shι M)) (p + 1) y)
    (by rw [d_natₗ, hy, map_zero])
  obtain ⟨e, he0, he⟩ := hlift (natₗ (coRepFam j (shπ M)) p c')
    (by rw [d_natₗ, hc', shπ_shι])
  obtain ⟨c, hc⟩ := shπ_exact j M (c' - e) (by rw [map_sub, he, sub_self])
  refine ⟨c, shι_cancel j M ?_⟩
  rw [← d_natₗ, hc, map_sub, hc', he0, sub_zero]

end Shift

theorem roAcyclic_coRep_aux : ∀ (p : ℕ) {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B)
    (y : Cochains (coRep j M) (p + 1)), dₗ _ (p + 1) y = 0 → ∃ c, dₗ _ p c = y
  | 0, _, j, M, y, hy => shift_step j M 0 (lift_cocycle_zero j M) y hy
  | p + 1, _, j, M, y, hy => shift_step j M (p + 1) (fun z hz => by
      obtain ⟨b, hb⟩ := roAcyclic_coRep_aux p j (shN M) z hz
      obtain ⟨b', hb'⟩ := shπ_surj j M b
      exact ⟨dₗ _ p b', d_d_apply _ _ _, by rw [← d_natₗ, hb', hb]⟩) y hy

/-- Products of co-representable diagrams are Roos-acyclic. -/
theorem roAcyclic_coRep {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B) :
    RoAcyclic (coRep j M) :=
  fun p => roAcyclic_coRep_aux p j M

/-- The terms of the cobar resolution are Roos-acyclic. -/
theorem roAcyclic_cbObj (G : J ⥤ ModuleCat.{u} B) (n : ℕ) : RoAcyclic (cbObj G n) :=
  roAcyclic_coRep _ _

/-- Injective diagrams are Roos-acyclic (restated). -/
theorem roAcyclic_injective (I : J ⥤ ModuleCat.{u} B) [Injective I] : RoAcyclic I :=
  roAcyclic_of_injective I

end Masullo.Roos
