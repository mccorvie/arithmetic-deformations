module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Puncture
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.AlgebraicTopology.CechNerve

/-! Complete II.3.8.4.1. Idempotent projections on the terms of a Čech conerve. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBoundary
open CategoryTheory Limits
universe u

section
variable {R S T D : CommRingCat.{u}}

private theorem factor (f : S ⟶ T) (hs : Function.Surjective f.hom)
    (v : S ⟶ D) (hk : ∀ x, f.hom x = 0 → v.hom x = 0) :
    ∃ w : T ⟶ D, f ≫ w = v := by
  have h : RingHom.ker f.hom ≤ RingHom.ker v.hom := fun x hx ↦ hk x hx
  refine ⟨CommRingCat.ofHom (f.hom.liftOfSurjective hs ⟨v.hom, h⟩), ?_⟩
  exact CommRingCat.hom_ext (RingHom.ext (f.hom.liftOfSurjective_comp_apply hs ⟨v.hom, h⟩))

private theorem cancel (f : S ⟶ T) (hs : Function.Surjective f.hom)
    (v w : T ⟶ D) (h : f ≫ v = f ≫ w) : v = w := by
  refine CommRingCat.hom_ext (RingHom.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := hs y
  exact congrArg (fun k : S ⟶ D ↦ k.hom x) h

private theorem legs_ext (a : R ⟶ S) (n : ℕ)
    (v w : widePushout R (fun _ : Fin (n+1) ↦ S) (fun _ ↦ a) ⟶ D)
    (h : ∀ j, WidePushout.ι (fun _ : Fin (n+1) ↦ a) j ≫ v =
      WidePushout.ι (fun _ : Fin (n+1) ↦ a) j ≫ w) : v = w := by
  refine WidePushout.hom_ext _ _ _ h ?_
  rw [← WidePushout.arrow_ι (fun _ : Fin (n+1) ↦ a) 0,
    Category.assoc, Category.assoc, h]

private theorem factor_pushout (a : R ⟶ S) (b : R ⟶ T) (f : S ⟶ T)
    (h : a ≫ f = b) (hs : Function.Surjective f.hom) (n : ℕ)
    (g : widePushout R (fun _ : Fin (n+1) ↦ S) (fun _ ↦ a) ⟶
      widePushout R (fun _ : Fin (n+1) ↦ T) (fun _ ↦ b))
    (hg : ∀ j, WidePushout.ι (fun _ : Fin (n+1) ↦ a) j ≫ g =
      f ≫ WidePushout.ι (fun _ : Fin (n+1) ↦ b) j)
    (v : widePushout R (fun _ : Fin (n+1) ↦ S) (fun _ ↦ a) ⟶ D)
    (hk : ∀ j x, f.hom x = 0 →
      (WidePushout.ι (fun _ : Fin (n+1) ↦ a) j ≫ v).hom x = 0) :
    ∃ w, g ≫ w = v := by
  choose l hl using fun j ↦ factor f hs _ (hk j)
  have hc (j) : b ≫ l j = WidePushout.head (fun _ : Fin (n+1) ↦ a) ≫ v := by
    rw [← h, Category.assoc, hl]
    exact WidePushout.arrow_ι_assoc (fun _ : Fin (n+1) ↦ a) j v
  refine ⟨WidePushout.desc _ l hc, legs_ext a n _ _ fun j ↦ ?_⟩
  rw [← Category.assoc, hg, Category.assoc, WidePushout.ι_desc, hl]

variable (a : R ⟶ S) (b : R ⟶ T) (f : S ⟶ T) (n : ℕ)
    (g : widePushout R (fun _ : Fin (n+1) ↦ S) (fun _ ↦ a) ⟶
      widePushout R (fun _ : Fin (n+1) ↦ T) (fun _ ↦ b))

private theorem surjective (h : a ≫ f = b) (hs : Function.Surjective f.hom)
    (hg : ∀ j, WidePushout.ι (fun _ : Fin (n+1) ↦ a) j ≫ g =
      f ≫ WidePushout.ι (fun _ : Fin (n+1) ↦ b) j) :
    Function.Surjective g.hom := by
  let v := CommRingCat.ofHom g.hom.rangeRestrict
  let r := CommRingCat.ofHom g.hom.range.subtype
  have hv : v ≫ r = g := rfl
  have hk (j) (x) (hx : f.hom x = 0) :
      (WidePushout.ι (fun _ : Fin (n+1) ↦ a) j ≫ v).hom x = 0 := by
    apply Subtype.ext
    change (WidePushout.ι (fun _ : Fin (n+1) ↦ a) j ≫ g).hom x = 0
    rw [hg, CommRingCat.hom_comp, RingHom.comp_apply, hx, map_zero]
  obtain ⟨w, hw⟩ := factor_pushout a b f h hs n g hg v hk
  have hid : w ≫ r = 𝟙 _ := by
    refine legs_ext b n _ _ fun j ↦ cancel f hs _ _ ?_
    rw [← Category.assoc, ← hg, Category.assoc, ← Category.assoc g,
      hw, hv, Category.comp_id, hg]
  intro y
  obtain ⟨x, hx⟩ := (w.hom y).property
  exact ⟨x, hx.trans (congrArg (fun k ↦ CommRingCat.Hom.hom k y) hid)⟩

private theorem kernel (h : a ≫ f = b) (hs : Function.Surjective f.hom)
    (hg : ∀ j, WidePushout.ι (fun _ : Fin (n+1) ↦ a) j ≫ g =
      f ≫ WidePushout.ι (fun _ : Fin (n+1) ↦ b) j)
    (z : S) (hk : ∀ x, f.hom x = 0 → z * x = 0)
    (he : IsIdempotentElem (∏ j, (WidePushout.ι (fun _ : Fin (n+1) ↦ a) j).hom z))
    (x) (hx : g.hom x = 0) :
    (∏ j, (WidePushout.ι (fun _ : Fin (n+1) ↦ a) j).hom z) * x = 0 := by
  let l := WidePushout.ι (fun _ : Fin (n+1) ↦ a)
  let e := ∏ j, (l j).hom z
  let I := Ideal.span {1 - e}
  let v := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hv (j) (y) (hy : f.hom y = 0) : (l j ≫ v).hom y = 0 := by
    have hz : e * (l j).hom y = 0 := by
      obtain ⟨c, hc⟩ : (l j).hom z ∣ e :=
        Finset.dvd_prod_of_mem (fun k ↦ (l k).hom z) (Finset.mem_univ j)
      rw [hc, mul_comm _ c, mul_assoc, ← map_mul, hk y hy, map_zero, mul_zero]
    change Ideal.Quotient.mk I ((l j).hom y) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ⟨(l j).hom y, by rw [sub_mul, one_mul, hz, sub_zero]⟩)
  obtain ⟨w, hw⟩ := factor_pushout a b f h hs n g hg v hv
  have hx' : v.hom x = 0 := by
    rw [← hw, CommRingCat.hom_comp, RingHom.comp_apply, hx, map_zero]
  have hxI : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx'
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hxI
  change e * e = e at he
  change e * x = 0
  rw [hc, ← mul_assoc, mul_sub, mul_one, he, sub_self, zero_mul]

end

/-- Paper: Complete II.3.8.4.1, p. 211. Auxiliary lemma for the generic fibre.
A surjection with kernel annihilated by an idempotent mapping to one both in the
target and on the punctured completion has the same property in each Čech degree. -/
public theorem exists_idempotent (p : ℕ) {R S T : CommRingCat.{u}} (a : R ⟶ S)
    (b : R ⟶ T) (f : S ⟶ T) (h : a ≫ f = b) (z : S) (hz : IsIdempotentElem z)
    (hone : f.hom z = 1) (hsurj : Function.Surjective f.hom)
    (hker : ∀ x, f.hom x = 0 → z * x = 0) (hinto : Completed.into (p : S) z = 1)
    (i : SimplexCategory) :
    let g := (Arrow.mapCechConerve (Arrow.homMk (f := Arrow.mk a) (g := Arrow.mk b)
      (𝟙 R) f (by simpa using h.symm))).app i
    ∃ e : (Arrow.mk a).cechConerve.obj i, IsIdempotentElem e ∧ g.hom e = 1 ∧
      Function.Surjective g.hom ∧ (∀ x, g.hom x = 0 → e * x = 0) ∧
      Completed.into (p : (Arrow.mk a).cechConerve.obj i) e = 1 := by
  intro g
  let l : Fin (i.len+1) → (S ⟶ (Arrow.mk a).cechConerve.obj i) :=
    WidePushout.ι (fun _ : Fin (i.len+1) ↦ a)
  let r : Fin (i.len+1) → (T ⟶ (Arrow.mk b).cechConerve.obj i) :=
    WidePushout.ι (fun _ : Fin (i.len+1) ↦ b)
  have hg (j) : l j ≫ g = f ≫ r j := by
    dsimp only [l, g]
    erw [Arrow.mapCechConerve_app, WidePushout.ι_desc]
    rfl
  let e := ∏ j, (l j).hom z
  have he : IsIdempotentElem e := by
    change (∏ j, (l j).hom z) * (∏ j, (l j).hom z) = ∏ j, (l j).hom z
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (hz.map (l j).hom).eq
  refine ⟨e, he, ?_, surjective a b f i.len g h hsurj hg,
    kernel a b f i.len g h hsurj hg z hker he, ?_⟩
  · dsimp only [e]
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    change (l j ≫ g).hom z = 1
    rw [hg, CommRingCat.hom_comp, RingHom.comp_apply, hone, map_one]
  · dsimp only [e]
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [← Completed.punctureMap_into (l j).hom (map_natCast _ p), hinto, map_one]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBoundary
