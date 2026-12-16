module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcOrdinaryReduction
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Tests
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcFormal
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcBoundary

/-! Complete II.3.8.4.1. Removing an inverted summand from an ordinary arc cover. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComplement
open CategoryTheory Limits
universe u

section
variable {C D : Type u} [CommRing C] [CommRing D]

private theorem split_bijective (f : C →+* D) (e : C) (he : IsIdempotentElem e)
    (hone : f e = 1) (hs : Function.Surjective f) (hk : ∀ x, f x = 0 → e * x = 0) :
    Function.Bijective (f.prod (Ideal.Quotient.mk (Ideal.span {e}))) := by
  let q := Ideal.Quotient.mk (Ideal.span {e})
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hx₁ : f x = 0 := congrArg Prod.fst hx
    have hx₂ : q x = 0 := congrArg Prod.snd hx
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx₂)
    have h := hk x hx₁
    rw [hz, ← mul_assoc, he.eq] at h
    exact hz.trans h
  · rintro ⟨y, w⟩
    obtain ⟨x, hx⟩ := hs y
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective w
    have hq : q e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self e)
    refine ⟨e * x + (1 - e) * z, Prod.ext ?_ ?_⟩
    · change f (e * x + (1 - e) * z) = y
      rw [map_add, map_mul, map_mul, map_sub, map_one, hone, sub_self, zero_mul, add_zero,
        one_mul, hx]
    · change q (e * x + (1 - e) * z) = w
      rw [map_add, map_mul, map_mul, map_sub, map_one, hq, sub_zero, zero_mul, zero_add,
        one_mul]
      exact hz

private theorem unit_on_complement (p : ℕ) (e : C) (hd : (p : C) ∣ 1 - e) :
    IsUnit (p : C ⧸ Ideal.span {e}) := by
  let q := Ideal.Quotient.mk (Ideal.span {e})
  have hq : q e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self e)
  have h := map_dvd q hd
  rw [map_natCast, map_sub, map_one, hq, sub_zero] at h
  exact isUnit_iff_dvd_one.mpr h

end

section
variable {R S T : CommRingCat.{u}}

private theorem kernel_dvd (p : ℕ) (a : R ⟶ S) (b : R ⟶ T) (f : S ⟶ T)
    (h : a ≫ f = b) (hs : Function.Surjective f.hom)
    (hk : ∀ x, f.hom x = 0 → (p : S) ∣ x) (n : ℕ)
    (g : widePushout R (fun _ : Fin (n+1) ↦ S) (fun _ ↦ a) ⟶
      widePushout R (fun _ : Fin (n+1) ↦ T) (fun _ ↦ b))
    (hg : ∀ j, WidePushout.ι (fun _ : Fin (n+1) ↦ a) j ≫ g =
      f ≫ WidePushout.ι (fun _ : Fin (n+1) ↦ b) j)
    (x) (hx : g.hom x = 0) :
    ↑p ∣ x := by
  let C := widePushout R (fun _ : Fin (n+1) ↦ S) (fun _ ↦ a)
  let I := Ideal.span {(p : C)}
  let v := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let l := WidePushout.ι (fun _ : Fin (n+1) ↦ a)
  have hfactor (j) : ∃ w, f ≫ w = l j ≫ v := by
    have hle : RingHom.ker f.hom ≤ RingHom.ker (l j ≫ v).hom := by
      intro y hy
      change Ideal.Quotient.mk I ((l j).hom y) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      simpa only [map_natCast] using map_dvd (l j).hom (hk y hy)
    refine ⟨CommRingCat.ofHom (f.hom.liftOfSurjective hs ⟨_, hle⟩), ?_⟩
    exact CommRingCat.hom_ext (RingHom.ext (f.hom.liftOfSurjective_comp_apply hs ⟨_, hle⟩))
  choose w hw using hfactor
  have hw' (j) : b ≫ w j = WidePushout.head (fun _ : Fin (n+1) ↦ a) ≫ v := by
    rw [← h, Category.assoc, hw]
    exact WidePushout.arrow_ι_assoc (fun _ : Fin (n+1) ↦ a) j v
  let d := WidePushout.desc (WidePushout.head (fun _ : Fin (n+1) ↦ a) ≫ v) w hw'
  have hlegs (j) : l j ≫ g ≫ d = l j ≫ v := by
    dsimp only [l, d]
    rw [← Category.assoc, hg, Category.assoc, WidePushout.ι_desc, hw]
  have heq : g ≫ d = v := by
    refine WidePushout.hom_ext _ _ _ hlegs ?_
    rw [← WidePushout.arrow_ι (fun _ : Fin (n+1) ↦ a) 0, Category.assoc, Category.assoc]
    exact congrArg (a ≫ ·) (hlegs 0)
  have hx' : v.hom x = 0 := by
    rw [← heq, CommRingCat.hom_comp, RingHom.comp_apply, hx, map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx')

private theorem map_iso (p : ℕ) (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (hπ : ∀ (A B : Type u) [CommRing A] [CommRing B], IsUnit (p : B) →
      IsIso (F.map (CommRingCat.ofHom (RingHom.fst A B))))
    (g : S ⟶ T) (e : S) (he : IsIdempotentElem e) (hone : g.hom e = 1)
    (hs : Function.Surjective g.hom) (hk : ∀ x, g.hom x = 0 → e * x = 0)
    (hd : (p : S) ∣ 1 - e) : IsIso (F.map g) := by
  let q := Ideal.Quotient.mk (Ideal.span {e})
  let k := CommRingCat.ofHom (g.hom.prod q)
  let r := CommRingCat.ofHom (RingHom.fst T (S ⧸ Ideal.span {e}))
  have hi : IsIso k := (ConcreteCategory.isIso_iff_bijective _).mpr
    (split_bijective g.hom e he hone hs hk)
  have hr : IsIso (F.map r) := hπ _ _ (unit_on_complement p e hd)
  have h : g = k ≫ r := rfl
  rw [h, F.map_comp]
  infer_instance

private theorem transport (p : ℕ) (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (hπ : ∀ (A B : Type u) [CommRing A] [CommRing B], IsUnit (p : B) →
      IsIso (F.map (CommRingCat.ofHom (RingHom.fst A B))))
    (a : R ⟶ S) (b : R ⟶ T) (f : S ⟶ T) (h : a ≫ f = b)
    (z : S) (hz : IsIdempotentElem z) (hone : f.hom z = 1)
    (hs : Function.Surjective f.hom) (hk : ∀ x, f.hom x = 0 → z * x = 0)
    (hd : ∀ x, f.hom x = 0 → (p : S) ∣ x) :
    ArcHigher.Descends F (Arrow.mk a) ↔ ArcHigher.Descends F (Arrow.mk b) := by
  let q : Arrow.mk a ⟶ Arrow.mk b := Arrow.homMk (𝟙 R) f (by simpa using h.symm)
  apply ArcOrdinary.transport a b q F rfl
  intro i
  -- Only the algebraic conclusions of the idempotent lemma are needed.
  -- Puncturing at zero imposes no condition on the projector.
  have hzero : Completed.into ((0 : ℕ) : S) z = 1 := by
    rw [Nat.cast_zero]
    apply (Completed.unit_into (0 : S)).mul_left_cancel
    rw [map_zero (Completed.into (0 : S)), zero_mul, zero_mul]
  obtain ⟨e, he, h₁, hs', hk', _⟩ :=
    ArcBoundary.exists_idempotent 0 a b f h z hz hone hs hk hzero i
  let g := (Arrow.mapCechConerve q).app i
  have hg (j) : WidePushout.ι (fun _ : Fin (i.len+1) ↦ a) j ≫ g =
      f ≫ WidePushout.ι (fun _ : Fin (i.len+1) ↦ b) j := by
    dsimp only [g]
    erw [Arrow.mapCechConerve_app, WidePushout.ι_desc]
    rfl
  apply map_iso p F hπ g e he h₁ hs' hk'
  apply kernel_dvd p a b f h hs hd i.len g hg
  exact (map_sub g.hom 1 e).trans (sub_eq_zero.mpr ((map_one g.hom).trans h₁.symm))

end

/-- Paper: Complete II.3.8.4.1, p. 211. Auxiliary descent criterion for the
formal base change. A functor satisfying ordinary arc descent and insensitive
to adjoining a p-inverted factor descends along maps inducing bijections on
p-complete tests. -/
public theorem descends (p : ℕ) (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (h : ArcOrdinary.Ordinary F)
    (hπ : ∀ (A B : Type u) [CommRing A] [CommRing B], IsUnit (p : B) →
      IsIso (F.map (CommRingCat.ofHom (RingHom.fst A B))))
    (a : Arrow CommRingCat.{u}) (ha : CompleteTests p a.hom.hom) :
    ArcHigher.Descends F a := by
  let R := a.left
  let S := a.right
  let B := Localization.Away (p : R)
  let b : R ⟶ CommRingCat.of (S × B) :=
    CommRingCat.ofHom (a.hom.hom.prod (algebraMap R B))
  let f := CommRingCat.ofHom (RingHom.fst S B)
  have hu : IsUnit (p : B) := by
    rw [← map_natCast (algebraMap R B) p]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hid : IsIdempotentElem ((1, 0) : S × B) := Prod.ext (one_mul _) (zero_mul _)
  have hs : Function.Surjective f.hom := fun y ↦ ⟨(y, 0), rfl⟩
  have hk : ∀ x : S × B, f.hom x = 0 → ((1, 0) : S × B) * x = 0 :=
    fun x hx ↦ Prod.ext ((one_mul x.1).trans hx) (zero_mul _)
  have hd : ∀ x : S × B, f.hom x = 0 → (p : S × B) ∣ x := by
    intro x hx
    obtain ⟨y, hy⟩ : (p : B) ∣ x.2 := hu.dvd
    exact ⟨(0, y), Prod.ext (hx.trans (mul_zero (p : S)).symm) hy⟩
  exact (transport p F hπ b a.hom f rfl (1, 0) hid rfl hs hk hd).mp
    (h (Arrow.mk b) (ArcFormal.cover_of_completeTests ha))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComplement
