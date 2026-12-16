module

public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Adjunction.Basic

/-! Complete II.3.8.4.1. Descent of a primitive when the class is killed by m.

Write A for ker d and Q for A/m. If d x = m y and z is a local primitive for y,
then x − m z lies in A. Its class in Q is independent of the choice of z and
therefore descends. After lifting the residue class to A, adjust z so that
m z is the difference between x and the lift. This new primitive is unique
since multiplication by m is injective on A. It thus descends as well.

The two kinds of local lift are epimorphic refinements in different categories.
We lift the residue class before sheafification and find the initial primitive
after sheafification. The pullback in `corrected` combines the refinements. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite

open CategoryTheory Limits Preadditive Category

variable {C : Type*} [Category* C] [Abelian C] {A B Z D Q T V : C}
  {i : A ⟶ B} {d : B ⟶ Z} {r : A ⟶ Q} {m : ℕ}

private theorem obstruction [Mono i]
    (hi : ∀ {W : C} (x : W ⟶ B), x ≫ d = 0 → ∃ a, a ≫ i = x)
    (hr : m • r = 0)
    (π : V ⟶ T) [Epi π] (x : T ⟶ B) (y : T ⟶ Z) (z : V ⟶ B) (a : V ⟶ A)
    (hz : π ≫ y = z ≫ d) (ha : a ≫ i = π ≫ x - m • z) :
    ∃ q : T ⟶ Q, π ≫ q = a ≫ r := by
  have hk : (kernel.ι π ≫ z) ≫ d = 0 := by
    rw [assoc, ← hz, kernel.condition_assoc, zero_comp]
  obtain ⟨b, hb⟩ := hi _ hk
  have e : kernel.ι π ≫ a = -(m • b) := by
    apply (cancel_mono i).mp
    rw [assoc, ha, comp_sub, kernel.condition_assoc, zero_comp, zero_sub, comp_nsmul, neg_comp,
      nsmul_comp, hb]
  have h : kernel.ι π ≫ a ≫ r = 0 := by
    rw [← assoc, e, neg_comp, nsmul_comp, ← comp_nsmul, hr, comp_zero, neg_zero]
  exact ⟨Abelian.epiDesc π _ h, Abelian.comp_epiDesc π _ h⟩

private theorem descend [Mono i] [Mono (m • 𝟙 A)]
    (hi : ∀ {W : C} (x : W ⟶ B), x ≫ d = 0 → ∃ a, a ≫ i = x)
    (π : V ⟶ T) [Epi π] (x : T ⟶ B) (y : T ⟶ Z) (z : V ⟶ B)
    (hz : π ≫ y = z ≫ d) (hx : π ≫ x = m • z) :
    ∃ w, w ≫ d = y := by
  have hk : (kernel.ι π ≫ z) ≫ d = 0 := by
    rw [assoc, ← hz, kernel.condition_assoc, zero_comp]
  obtain ⟨b, hb⟩ := hi _ hk
  have h : b = 0 := by
    apply (cancel_mono (m • 𝟙 A)).mp
    rw [zero_comp, comp_nsmul, comp_id]
    apply (cancel_mono i).mp
    rw [zero_comp, nsmul_comp, hb, ← comp_nsmul, ← hx, kernel.condition_assoc, zero_comp]
  rw [h, zero_comp] at hb
  refine ⟨Abelian.epiDesc π _ hb.symm, (cancel_epi π).mp ?_⟩
  rw [Abelian.comp_epiDesc_assoc, hz]

private theorem corrected [Mono i] [Mono (m • 𝟙 A)]
    (hi : ∀ {W : C} (x : W ⟶ B), x ≫ d = 0 → ∃ a, a ≫ i = x)
    (hid : i ≫ d = 0)
    (hr : ∀ {W : C} (b : W ⟶ A), b ≫ r = 0 → ∃ c, m • c = b)
    (π : V ⟶ T) [Epi π] (x : T ⟶ B) (y : T ⟶ Z) (z : V ⟶ B) (a : V ⟶ A)
    (hz : π ≫ y = z ≫ d) (ha : a ≫ i = π ≫ x - m • z)
    {T' : C} (σ : T' ⟶ T) (b : T' ⟶ A) (q : T ⟶ Q)
    (hq : π ≫ q = a ≫ r) (hb : σ ≫ q = b ≫ r) :
    ∃ w, w ≫ d = σ ≫ y := by
  let α := pullback.fst σ π
  let β := pullback.snd σ π
  have he : α ≫ σ = β ≫ π := pullback.condition
  obtain ⟨c, hc⟩ := hr (β ≫ a - α ≫ b) (by
    rw [sub_comp, assoc, assoc, ← hq, ← hb, ← assoc, ← he, assoc, sub_self])
  apply descend (m := m) hi α (σ ≫ x - b ≫ i) _ (β ≫ z + c ≫ i)
  · rw [add_comp, assoc c, hid, comp_zero, add_zero, assoc, ← hz, ← assoc, he, assoc]
  · rw [comp_sub, ← assoc, he, assoc, smul_add, ← nsmul_comp c i, hc, sub_comp, assoc β, ha,
      comp_sub, comp_nsmul, assoc]
    abel

variable {E : Type*} [Category* E] [Abelian E] (F : C ⥤ E) [F.Additive]
  [F.PreservesHomology] [F.PreservesMonomorphisms]

private theorem liftObstruction {g : Z ⟶ D} [Mono i] [Mono (m • 𝟙 A)]
    (hid : i ≫ d = 0) (hi : (ShortComplex.mk i d hid).Exact)
    (hdg : d ≫ g = 0) (hd : (ShortComplex.mk d g hdg).Exact)
    (hm : (m • 𝟙 A) ≫ r = 0) (hr : (ShortComplex.mk _ _ hm).Exact)
    [Epi r] (hq : Function.Surjective (F.map (X := T) (Y := Q)))
    (x : T ⟶ B) (y : T ⟶ Z) (hx : x ≫ d = m • y) (hy : F.map y ≫ F.map g = 0) :
    ∃ (T' : C) (σ : T' ⟶ T) (_ : Epi σ) (w : F.obj T' ⟶ F.obj B),
      w ≫ F.map d = F.map (σ ≫ y) := by
  have mi : (ShortComplex.mk (F.map i) (F.map d)
      (by rw [← F.map_comp, hid, F.map_zero])).Exact := hi.map F
  have mr : (ShortComplex.mk (F.map (m • 𝟙 A)) (F.map r)
      (by rw [← F.map_comp, hm, F.map_zero])).Exact := hr.map F
  have md : (ShortComplex.mk (F.map d) (F.map g)
      (by rw [← F.map_comp, hdg, F.map_zero])).Exact := hd.map F
  have hi' : ∀ {W : E} (v : W ⟶ F.obj B), v ≫ F.map d = 0 → ∃ a, a ≫ F.map i = v :=
    fun v hv ↦ mi.lift' v hv
  have reg : Mono (m • 𝟙 (F.obj A)) := by
    have h : Mono (F.map (m • 𝟙 A)) := inferInstance
    rwa [Functor.map_nsmul, F.map_id] at h
  have hr' : ∀ {W : E} (v : W ⟶ F.obj A), v ≫ F.map r = 0 → ∃ a, m • a = v := by
    intro W v hv
    obtain ⟨a, ha⟩ := mr.lift' v hv
    change W ⟶ F.obj A at a
    change a ≫ F.map (m • 𝟙 A) = v at ha
    rw [Functor.map_nsmul, F.map_id, comp_nsmul, comp_id] at ha
    exact ⟨a, ha⟩
  obtain ⟨V', π, hπ, z, hz⟩ := md.exact_up_to_refinements (F.map y) hy
  change π ≫ F.map y = z ≫ F.map d at hz
  obtain ⟨a, ha⟩ := hi' (π ≫ F.map x - m • z) (by
    rw [sub_comp, assoc, ← F.map_comp, hx, Functor.map_nsmul, comp_nsmul,
      nsmul_comp, hz, sub_self])
  have hr0 : m • F.map r = 0 := by
    rw [nsmul_comp, id_comp] at hm
    rw [← Functor.map_nsmul, hm, F.map_zero]
  obtain ⟨q, eq⟩ := obstruction hi' hr0 π _ _ _ _ hz ha
  obtain ⟨q', rfl⟩ := hq q
  obtain ⟨T', σ, hσ, b, hb⟩ := surjective_up_to_refinements_of_epi r q'
  refine ⟨T', σ, hσ, ?_⟩
  rw [F.map_comp]
  exact corrected hi' (by rw [← F.map_comp, hid, F.map_zero]) hr' π _ _ _ _ hz ha
    (F.map σ) (F.map b) _ eq (by rw [← F.map_comp, hb, F.map_comp])

/-- For a left adjoint the unit being invertible on the target suffices for fullness
and faithfulness on maps to that object. -/
public theorem local_bijective {G : E ⥤ C} (adj : F ⊣ G) (X Y : C)
    (h : IsIso (adj.unit.app Y)) :
    Function.Bijective (F.map (X := X) (Y := Y)) := by
  have he : (adj.homEquiv X (F.obj Y)) ∘ F.map = fun f ↦ f ≫ adj.unit.app Y := by
    funext f
    exact (adj.unit.naturality f).symm
  rw [← Function.Bijective.of_comp_iff' (adj.homEquiv X (F.obj Y)).bijective, he]
  exact ⟨fun _ _ e ↦ (cancel_mono _).mp e, fun f ↦ ⟨f ≫ inv (adj.unit.app Y),
    by simp only [assoc, IsIso.inv_hom_id, comp_id]⟩⟩

/-- Descent of regularity on a quotient by boundaries. The boundary source, cycles,
and reduction of the kernel must already be local objects. -/
public theorem quotient_regular {g : Z ⟶ D} [Mono i] [Mono (m • 𝟙 A)]
    (hid : i ≫ d = 0) (hi : (ShortComplex.mk i d hid).Exact)
    (hdg : d ≫ g = 0) (hd : (ShortComplex.mk d g hdg).Exact)
    (hm : (m • 𝟙 A) ≫ r = 0) (hr : (ShortComplex.mk _ _ hm).Exact)
    [Epi r] [Epi g]
    (hq : ∀ T, Function.Surjective (F.map (X := T) (Y := Q)))
    (hb : ∀ T, Function.Surjective (F.map (X := T) (Y := B)))
    (hz : ∀ T, Function.Injective (F.map (X := T) (Y := Z)))
    (h : Mono (m • 𝟙 (F.obj D))) : Mono (m • 𝟙 D) := by
  rw [mono_iff_cancel_zero]
  intro W u hu
  obtain ⟨T', π, hπ, y, hy⟩ := surjective_up_to_refinements_of_epi g u
  have hm' : (m • y) ≫ g = 0 := by
    rw [nsmul_comp, ← hy, ← comp_nsmul]
    rw [comp_nsmul, comp_id] at hu
    simp only [hu, comp_zero]
  obtain ⟨V', ρ, hρ, x, hx⟩ := hd.exact_up_to_refinements _ hm'
  change ρ ≫ (m • y) = x ≫ d at hx
  rw [comp_nsmul] at hx
  have he : F.map (ρ ≫ y) ≫ F.map g = 0 := by
    apply (cancel_mono (m • 𝟙 (F.obj D))).mp
    rw [zero_comp, comp_nsmul, comp_id, ← F.map_comp, ← Functor.map_nsmul,
      ← nsmul_comp (ρ ≫ y), hx, assoc, hdg, comp_zero, F.map_zero]
  obtain ⟨W', σ, hσ, w, hw⟩ := liftObstruction F hid hi hdg hd hm hr (hq _) x _ hx.symm he
  obtain ⟨z, rfl⟩ := hb _ w
  rw [← F.map_comp] at hw
  apply (cancel_epi π).mp
  apply (cancel_epi ρ).mp
  apply (cancel_epi σ).mp
  rw [hy, ← assoc ρ, ← assoc σ, ← hz _ hw, assoc, hdg, comp_zero, comp_zero, comp_zero, comp_zero]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
