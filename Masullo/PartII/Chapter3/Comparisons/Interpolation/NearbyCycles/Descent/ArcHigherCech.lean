module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcHigherEdge
public import Mathlib.AlgebraicTopology.CechNerve

/-! Complete II.3.8.4.1. Lifting through a Čech diagram of cochain complexes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
universe u

open CategoryTheory Limits Generic
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
universe v

variable {W : Type (u+1)} [Category.{u} W] [HasColimits W]
    {F G : W ⥤ CochainComplex AddCommGrpCat.{v} ℕ} (f : F ⟶ G)

/-- Restriction to all terms of the Čech conerve. -/
@[expose] public def aug (F : W ⥤ CochainComplex AddCommGrpCat.{v} ℕ) (a : Arrow W) :
    (Functor.const SimplexCategory).obj (F.obj a.left) ⟶ a.cechConerve ⋙ F where
  app i := F.map (a.augmentedCechConerve.hom.app i)
  naturality i j k := by
    have e : a.augmentedCechConerve.hom.app i ≫ a.cechConerve.map k =
        a.augmentedCechConerve.hom.app j :=
      (a.augmentedCechConerve.hom.naturality k).symm.trans (Category.id_comp _)
    exact (Category.id_comp _).trans ((congrArg F.map e.symm).trans (F.map_comp _ _))

/-- Descent of a nonnegative cochain complex for one map. -/
@[expose] public def Descends (F : W ⥤ CochainComplex AddCommGrpCat.{v} ℕ) (a : Arrow W) :
    Prop := QuasiIso (totalAugmentation (aug F a))

/-- Compatibility of the edges of the Čech descent square. -/
public theorem square (a : Arrow W) :
    f.app a.left ≫ totalAugmentation (aug G a) =
      totalAugmentation (aug F a) ≫
        (totalCochains _).map (Functor.whiskerLeft a.cechConerve f) := by
  symm
  apply totalAugmentation_naturality
  exact NatTrans.ext (funext fun i ↦ f.naturality (a.augmentedCechConerve.hom.app i))

/-- Relative lifting for a pair after one restriction. -/
@[expose] public def Solved {R S : W} (a : R ⟶ S) (n : ℕ)
    (x : (F.obj R).X (n+1)) (y : (G.obj R).X n) : Prop :=
  ∃ u : (F.obj S).X n, (F.obj S).d n (n+1) u = (F.map a).f (n+1) x ∧
    ∃ v : (G.obj S).X (n-1),
      (f.app S).f n u = (G.map a).f n y + (G.obj S).d (n-1) n v

private theorem restrict {R S T : W} (a : R ⟶ S) (b : S ⟶ T) (n : ℕ)
    (x : (F.obj R).X (n+1)) (y : (G.obj R).X n) (h : Solved f a n x y) :
    Solved f (a ≫ b) n x y := by
  obtain ⟨u, hu, v, hv⟩ := h
  have hd (i j : ℕ) (w : (F.obj S).X i) :
      (F.obj T).d i j ((F.map b).f i w) = (F.map b).f j ((F.obj S).d i j w) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((F.map b).comm i j)) w
  have he (i j : ℕ) (w : (G.obj S).X i) :
      (G.obj T).d i j ((G.map b).f i w) = (G.map b).f j ((G.obj S).d i j w) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((G.map b).comm i j)) w
  have hg : (f.app T).f n ((F.map b).f n u) = (G.map b).f n ((f.app S).f n u) :=
    DFunLike.congr_fun (congrArg (fun k ↦ AddCommGrpCat.Hom.hom (k.f n)) (f.naturality b)) u
  refine ⟨(F.map b).f n u, ?_, (G.map b).f (n-1) v, ?_⟩
  · rw [hd, hu, F.map_comp]
    rfl
  · rw [hg, hv, he, map_add, G.map_comp]
    rfl

/-- A primitive over the covering object restricts to Čech degree zero. -/
public theorem vertex (a : Arrow W) (n : ℕ)
    (x : (F.obj a.left).X (n+1)) (y : (G.obj a.left).X n) (h : Solved f a.hom n x y) :
    Solved f (a.augmentedCechConerve.hom.app ⦋0⦌) n x y := by
  let b : a.right ⟶ a.cechConerve.obj ⦋0⦌ := WidePushout.ι (fun _ : Fin 1 ↦ a.hom) 0
  have e : a.hom ≫ b = a.augmentedCechConerve.hom.app ⦋0⦌ :=
    WidePushout.arrow_ι (fun _ : Fin 1 ↦ a.hom) 0
  rw [← e]
  exact restrict f a.hom b n x y h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
