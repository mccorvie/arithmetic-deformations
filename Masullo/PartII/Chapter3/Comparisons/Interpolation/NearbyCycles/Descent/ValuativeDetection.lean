module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComparisonGlobal

/-! Complete II.3.8.4.1. A comparison can be detected on single covers when
both sides satisfy Čech descent for the chosen maps. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDetection
universe u


open CategoryTheory Limits Generic ArcHigher ArcRelative
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
universe v

variable {C : Type (u+1)} [Category.{u} C] [HasColimits C]
    {F G : C ⥤ CochainComplex AddCommGrpCat.{v} ℕ} (f : F ⟶ G)

private theorem nat {R S : C} (a : R ⟶ S) (n : ℕ) (x : (F.obj R).X n) :
    (f.app S).f n ((F.map a).f n x) = (G.map a).f n ((f.app R).f n x) :=
  DFunLike.congr_fun (congrArg (fun k : F.obj R ⟶ G.obj S ↦ (k.f n).hom)
    (f.naturality a)) x

private theorem detect_zero (a : Arrow C) (hf : Descends F a) (h : QuasiIso (f.app a.right)) :
    ArcRelative.Zero (f.app a.left) := by
  intro x hx he
  have hz : (F.map a.hom).f 0 x = 0 :=
    ((quasiIso_iff_lift _).mp h).1 _ (by rw [← map_d, hx, map_zero])
      (by rw [nat f, he, map_zero])
  apply ((quasiIso_iff_lift _).mp hf).1 x hx
  let l : a.right ⟶ a.cechConerve.obj ⦋0⦌ := WidePushout.ι (fun _ : Fin 1 ↦ a.hom) 0
  have e : a.hom ≫ l = a.augmentedCechConerve.hom.app ⦋0⦌ :=
    WidePushout.arrow_ι (fun _ : Fin 1 ↦ a.hom) 0
  have q : ((aug F a).app ⦋0⦌).f 0 x = 0 := by
    change (F.map (a.augmentedCechConerve.hom.app ⦋0⦌)).f 0 x = 0
    erw [← e, F.map_comp a.hom l, HomologicalComplex.comp_f]
    change (F.map l).f 0 ((F.map a.hom).f 0 x) = 0
    rw [hz, map_zero]
  rw [totalAugmentation_f]
  change ((doubleComplex (a.cechConerve ⋙ F)).ιTotal (.up ℕ) 0 0 0 (Nat.zero_add 0)) (((aug F a).app ⦋0⦌).f 0 x) = 0
  rw [q]
  exact map_zero (AddCommGrpCat.Hom.hom _)

private theorem primitive {R S : C} (a : R ⟶ S) (h : QuasiIso (f.app S)) (n : ℕ)
    (x : (F.obj R).X (n+1)) (y : (G.obj R).X n)
    (hx : (F.obj R).d (n+1) (n+2) x = 0)
    (hy : (f.app R).f (n+1) x = (G.obj R).d n (n+1) y) :
    Solved f a n x y := by
  apply ((quasiIso_iff_lift _).mp h).2 n ((F.map a).f (n+1) x) ((G.map a).f n y)
  · rw [← map_d, hx, map_zero]
  · rw [nat f, hy, map_d]

/-- One may choose a different covering map at each object. Quasi-isomorphism
on those covering objects suffices, without a further condition on degree zero. -/
public theorem of_covers
    (cover : ∀ R, ∃ (S : C) (a : R ⟶ S),
      Descends F (Arrow.mk a) ∧ Descends G (Arrow.mk a) ∧ QuasiIso (f.app S))
    (R : C) : QuasiIso (f.app R) := by
  have hz (T : C) : ArcRelative.Zero (f.app T) := by
    obtain ⟨U, a, hf, _, h⟩ := cover T
    exact detect_zero f (Arrow.mk a) hf h
  refine (quasiIso_iff_lift _).mpr ⟨hz R, ?_⟩
  intro n
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    obtain ⟨S, a, hf, hg, h⟩ := cover R
    intro x y hx hy
    apply ArcRelative.pullback (f.app R) _ _ _ (square f (Arrow.mk a)) hf hg n x y hx hy
    exact solved_total f (Arrow.mk a) n hz (fun T j hj ↦ ih j hj T) x y
      (primitive f a h n x y hx hy)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDetection
