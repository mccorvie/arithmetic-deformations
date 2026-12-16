module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcOrdinaryReduction
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRelative
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Complete II.3.8.4.1, p. 211. Ordinary arc comparison on a class of
rings stable under integral extensions. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidConerve
universe u

open CategoryTheory Limits HomologicalComplex ArcHigher ArcRelative
open scoped Simplicial

section

private theorem integral_head {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : f.hom.IsIntegral) (n : ℕ) :
    (WidePushout.head (fun _ : Fin (n+1) ↦ f)).hom.IsIntegral := by
  let a := fun _ : Fin (n+1) ↦ f
  let T := widePushout R (fun _ : Fin (n+1) ↦ S) a
  let b : R ⟶ T := WidePushout.head a
  let _ := b.hom.toAlgebra
  let D := (integralClosure R T).toSubring
  have h (j : Fin (n+1)) (x : S) : (WidePushout.ι a j).hom x ∈ D := by
    have e : (WidePushout.ι a j).hom.comp f.hom = b.hom :=
      congrArg CommRingCat.Hom.hom (WidePushout.arrow_ι a j)
    have hx := (hf x).map (WidePushout.ι a j).hom
    rw [e] at hx
    exact hx
  let l (j) : S ⟶ CommRingCat.of D :=
    CommRingCat.ofHom ((WidePushout.ι a j).hom.codRestrict D (h j))
  let v : CommRingCat.of D ⟶ T := CommRingCat.ofHom D.subtype
  have hl (j) : l j ≫ v = WidePushout.ι a j := rfl
  have hw (j) : a j ≫ l j = f ≫ l 0 := by
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ Subtype.ext ?_)
    exact congrArg (fun k : R ⟶ T ↦ k.hom x)
      ((WidePushout.arrow_ι a j).trans (WidePushout.arrow_ι a 0).symm)
  let d : T ⟶ CommRingCat.of D := WidePushout.desc (arrows := a) (f ≫ l 0) l hw
  have hd : d ≫ v = 𝟙 T := by
    refine WidePushout.hom_ext a _ _ (fun j ↦ ?_) ?_
    · rw [← Category.assoc, show WidePushout.ι a j ≫ d = l j from
        WidePushout.ι_desc a _ _ hw j, hl, Category.comp_id]
    · rw [← Category.assoc, show WidePushout.head a ≫ d = f ≫ l 0 from
        WidePushout.head_desc a _ _ hw, Category.assoc, hl, Category.comp_id]
      exact WidePushout.arrow_ι a 0
  intro x
  have e : v.hom (d.hom x) = x := congrArg (fun k : T ⟶ T ↦ k.hom x) hd
  exact e ▸ (show b.hom.IsIntegralElem (v.hom (d.hom x)) from (d.hom x).property)

end

/-- Every augmentation map of the Čech conerve of an integral map is integral. -/
public theorem integral_terms {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : f.hom.IsIntegral) (i : SimplexCategory) :
    ((Arrow.mk f).augmentedCechConerve.hom.app i).hom.IsIntegral :=
  integral_head f hf i.len

section
variable {F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

private theorem solved (f : F ⟶ G) {R S : CommRingCat.{u}} (a : R ⟶ S)
    (h : QuasiIso (f.app S)) (n : ℕ) (x : (F.obj R).X (n+1)) (y : (G.obj R).X n)
    (hx : (F.obj R).d (n+1) (n+2) x = 0)
    (hy : (f.app R).f (n+1) x = (G.obj R).d n (n+1) y) :
    Solved f a n x y := by
  apply ((quasiIso_iff_lift _).mp h).2 n ((F.map a).f (n+1) x) ((G.map a).f n y)
  · rw [← map_d, hx, map_zero]
  · have e : (f.app S).f (n+1) ((F.map a).f (n+1) x) =
        (G.map a).f (n+1) ((f.app R).f (n+1) x) :=
      DFunLike.congr_fun (congrArg (fun k : F.obj R ⟶ G.obj S ↦ (k.f (n+1)).hom)
        (f.naturality a)) x
    rw [e, hy, map_d]

end

/-- For two complexes with ordinary arc descent, comparison on integral arc
covers suffices on any class stable under integral maps, provided the map
detects zero cycles in degree zero on this class. -/
public theorem compare (P : CommRingCat.{u} → Prop)
    (F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (f : F ⟶ G) (hf : ArcOrdinary.Ordinary F) (hg : ArcOrdinary.Ordinary G)
    (hz : ∀ R, P R → ArcRelative.Zero (f.app R))
    (hc : ∀ R, P R →
      ∃ (S : CommRingCat.{u}) (a : R ⟶ S), a.hom.IsArcCover ∧ a.hom.IsIntegral ∧ QuasiIso (f.app S))
    (hin : ∀ (R S : CommRingCat.{u}) (a : R ⟶ S), P R → a.hom.IsIntegral → P S)
    (R : CommRingCat.{u}) (hr : P R) : QuasiIso (f.app R) := by
  refine (quasiIso_iff_lift _).mpr ⟨hz R hr, ?_⟩
  intro n
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    obtain ⟨S, a, ha, hi, h⟩ := hc R hr
    let A := Arrow.mk a
    have hp (i : SimplexCategory) : P (A.cechConerve.obj i) :=
      hin R _ (A.augmentedCechConerve.hom.app i) hr (integral_terms a hi i)
    intro x y hx hy
    apply ArcRelative.pullback (f.app R) _ _ _ (square f A) (hf A ha) (hg A ha) n x y hx hy
    exact on_total (aug F A) (aug G A) (Functor.whiskerLeft A.cechConerve f) n
      (fun i ↦ hz _ (hp ⦋i⦌)) (fun i j hj ↦ ih j hj _ (hp ⦋i⦌))
      x y (vertex f A n x y (solved f a h n x y hx hy))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidConerve
