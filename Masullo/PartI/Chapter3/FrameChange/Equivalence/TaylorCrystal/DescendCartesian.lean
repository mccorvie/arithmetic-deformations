module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Descend

/-! Complete I.3.5.7. A restriction map between effective equalizers
is cartesian by comparison over the second cover. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System
open TauCeti CategoryTheory ModuleCat MixedTest

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  (S : System F p) {X Y : PDChart R p} {U V : (framed F p).FullSubcategory}
  (u : X ⟶ U.obj) (v : Y ⟶ V.obj) (a : X ⟶ Y) (f : U ⟶ V)

theorem descend_cartesian (hf : u ≫ f.hom = a ≫ v)
    (hu : IsIso (extension u.map (S.inc u)))
    (hv : IsIso (extension v.map (S.inc v)))
    (hr : letI := v.map.toAlgebra
          ∃ r : V.obj.test.B →ₗ[Y.test.B] Y.test.B, r 1 = 1) :
    IsIso (extension a.map (S.descend u v a f hf)) := by
  let w : S.down u ⟶ (restrictScalars (v.map.comp a.map)).obj (S.obj V) :=
    S.descend u v a f hf ≫ (restrictScalars a.map).map (S.inc v) ≫
      (restrictScalarsComp a.map v.map).inv.app (S.obj V)
  have he (x : S.down u) : w x = S.inc v (S.descend u v a f hf x) := rfl
  apply cartesian_cancel a.map v.map (S.descend u v a f hf) (S.inc v) rfl w he hv _ hr
  exact cartesian_comp u.map f.hom.map (S.inc u) (S.move f)
    (congrArg PDChart.Hom.map hf) w (fun x => rfl) hu (S.cartesian f)

end Masullo.ADII.Scholze.TaylorCrystal.System
