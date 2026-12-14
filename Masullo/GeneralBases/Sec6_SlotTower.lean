module

public import Masullo.GeneralBases.Sec6_SlotLimit

/-! Coordinatewise interpolation of two endomorphisms of a framed tower.
The parameter on the line runs from zero to the difference of the two lifts. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory Crystalline
open scoped TensorProduct Pointwise Classical
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

open CategoryTheory.Limits Opposite

/-- A system of étale coordinates at all precisions, specified by its
mapping property against bounded thickenings. -/
public structure Framing (T : ℕᵒᵖ ⥤ Cris S) (ι : Type) where
  bounded : ∀ n, Bound (T.obj n) n.unop
  x : ∀ n, ι → (T.obj n).B
  change : ∀ {n m} (a : n ⟶ m) i, (T.map a).hom (x n i) = x m i
  lifts : ∀ (n) (Z : Cris S), Bound Z n.unop → ∀ v : ι → Z.B,
    (∀ i, Z.augmentation (v i) = (T.obj n).augmentation (x n i)) →
      ∃! u : T.obj n ⟶ Z, ∀ i, u.hom (x n i) = v i

namespace Framing
variable {T : ℕᵒᵖ ⥤ Cris S} {ι : Type} (R : Framing T ι)
variable {F : Crystal S} (M : Model F)

private theorem unique {n} {Z : Cris S} (hz : Bound Z n.unop)
    (f g : T.obj n ⟶ Z) (h : ∀ i, f.hom (R.x n i) = g.hom (R.x n i)) : f = g :=
  (R.lifts n Z hz _ (fun i ↦ AlgHom.congr_fun g.over (R.x n i))).unique h (fun _ ↦ rfl)

private theorem commute (f : T ⟶ T) {n m} (a : n ⟶ m) (i : ι) :
    (T.map a).hom ((f.app n).hom (R.x n i)) = (f.app m).hom (R.x m i) := by
  rw [← R.change a]
  exact congrArg (fun g : T.obj n ⟶ T.obj m ↦ g.hom (R.x n i)) (f.naturality a).symm

private def higher (n : ℕᵒᵖ) := op (2*n.unop+1+1)

private def lower (n : ℕᵒᵖ) : higher n ⟶ n :=
  (homOfLE (show n.unop ≤ 2*n.unop+1+1 by omega)).op

private theorem endpoint (f : T ⟶ T) (n : ℕᵒᵖ) {Z : Cris S}
    (p : T.obj (higher n) ⟶ Z) (e : Z ⟶ T.obj n)
    (he : ∀ i, e.hom (p.hom (R.x (higher n) i)) = (f.app n).hom (R.x n i)) :
    limit.π (T ⋙ M.D) (higher n) ≫ M.D.map p ≫ M.D.map e =
      lim.map (Functor.whiskerRight f M.D) ≫ limit.π _ n := by
  have eq : p ≫ e = T.map (lower n) ≫ f.app n := by
    apply R.unique ((R.bounded n).mono (leOfHom (lower n).unop))
    intro i
    change e.hom (p.hom _) = (f.app n).hom ((T.map (lower n)).hom _)
    rw [R.change,he]
  rw [← M.D.map_comp, eq, M.D.map_comp, limit.map_π]
  exact limit.w_assoc (T ⋙ M.D) (lower n) _

private theorem interpolate (f g : T ⟶ T) (i : ι) (n : ℕᵒᵖ) :
    ∃ P : Path (T.obj n) n.unop, ∃ p : T.obj (higher n) ⟶ P.C.Y,
      P.s = (f.app n).hom (R.x n i) - (g.app n).hom (R.x n i) ∧
      ∀ j, p.hom (R.x (higher n) j) = P.C.incl.hom ((g.app n).hom (R.x n j)) +
        (if j = i then P.C.t else 0) := by
  let X := T.obj n
  let s := (f.app n).hom (R.x n i) - (g.app n).hom (R.x n i)
  have hs : s ∈ X.B.ideal := by
    rw [← X.ker_eq]
    exact RingHom.mem_ker.mpr ((X.augmentation.map_sub _ _).trans (sub_eq_zero.mpr
      ((AlgHom.congr_fun (f.app n).over _).trans (AlgHom.congr_fun (g.app n).over _).symm)))
  obtain ⟨C⟩ := line_exists X (higher n).unop
  let v (j : ι) := C.incl.hom ((g.app n).hom (R.x n j)) + (if j = i then C.t else 0)
  have hv (j) : C.Y.augmentation (v j) =
      (T.obj (higher n)).augmentation (R.x (higher n) j) := by
    have ht : C.Y.augmentation C.t = 0 := RingHom.mem_ker.mp (C.Y.ker_eq.symm ▸ C.mem)
    have ha : C.Y.augmentation (if j = i then C.t else 0) = 0 := by
      split; exact ht; exact map_zero _
    unfold v
    rw [map_add,ha,add_zero]
    refine (AlgHom.congr_fun (C.incl).over _).trans ((AlgHom.congr_fun (g.app n).over _).trans ?_)
    rw [← R.change (lower n)]
    exact AlgHom.congr_fun (T.map (lower n)).over _
  obtain ⟨p,hp,-⟩ := R.lifts _ _ C.bound v hv
  exact ⟨⟨R.bounded n,C,s,hs⟩,p,rfl,hp⟩

private theorem one_step (f g : T ⟶ T) (i : ι)
    (same : ∀ n j, j ≠ i → (f.app n).hom (R.x n j) = (g.app n).hom (R.x n j)) :
    Nonempty (Homotopy (lim.map (Functor.whiskerRight f M.D))
      (lim.map (Functor.whiskerRight g M.D))) := by
  choose P p hs hp using R.interpolate f g i
  have incl (n b) (z : (T.obj n).B) :
      ((P n).ev b).hom ((P n).C.incl.hom z) = z :=
    congrArg (fun u : T.obj n ⟶ T.obj n ↦ u.hom z) ((P n).ev_incl b)
  refine paths_limit M T _ _ P
    (fun n ↦ limit.π _ (higher n) ≫ M.D.map (p n)) ?_ ?_ ?_
  · intro n m a
    obtain ⟨v,⟨hi,ht⟩,-⟩ := Path.induced (P n) (P m) (T.map a) (leOfHom a.unop)
    refine ⟨v,hi,ht,?_,?_⟩
    · rw [hs, hs, map_sub, R.commute, R.commute]
    let d : higher n ⟶ higher m := (homOfLE (show (higher m).unop ≤ (higher n).unop by
      have := leOfHom a.unop; dsimp only [higher,unop_op]; omega)).op
    have h : p n ≫ v = T.map d ≫ p m := by
      apply R.unique ((P m).C.bound.mono (leOfHom d.unop))
      intro j
      change v.hom ((p n).hom _) = (p m).hom ((T.map d).hom _)
      have ev (z) : v.hom ((P n).C.incl.hom z) = (P m).C.incl.hom ((T.map a).hom z) :=
        congrArg (fun u : T.obj n ⟶ (P m).C.Y ↦ u.hom z) hi
      rw [R.change,hp,hp,map_add,ev,R.commute,apply_ite v.hom,ht,map_zero]
    rw [Category.assoc, ← M.D.map_comp,h,M.D.map_comp]
    exact limit.w_assoc (T ⋙ M.D) d _
  · intro n
    rw [Category.assoc]
    apply R.endpoint
    intro j
    rw [hp, map_add, incl]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, Path.ev_t, ite_eq_left rfl, hs, add_sub_cancel]
    · rw [ite_eq_right hj, map_zero, add_zero, same n j hj]
  · intro n
    rw [Category.assoc]
    apply R.endpoint
    intro j
    rw [hp, map_add, incl, apply_ite ((P n).ev false).hom, Path.ev_t, map_zero]
    simp

private theorem replace_one (f g : T ⟶ T) (i : ι) :
    ∃ p : T ⟶ T, ∀ n j, (p.app n).hom (R.x n j) =
      if j = i then (g.app n).hom (R.x n j) else (f.app n).hom (R.x n j) := by
  let v n (j : ι) := if j = i then (g.app n).hom (R.x n j) else (f.app n).hom (R.x n j)
  have hv (n j) : (T.obj n).augmentation (v n j) = (T.obj n).augmentation (R.x n j) := by
    unfold v; split
    · exact AlgHom.congr_fun (g.app n).over _
    · exact AlgHom.congr_fun (f.app n).over _
  choose p hp using fun n ↦ (R.lifts n _ (R.bounded n) _ (hv n)).exists
  refine ⟨⟨p,?_⟩,hp⟩
  intro n m a
  apply R.unique ((R.bounded m).mono (leOfHom a.unop))
  intro j
  change (p m).hom ((T.map a).hom _) = (T.map a).hom ((p n).hom _)
  rw [R.change,hp,hp]
  unfold v
  rw [apply_ite (T.map a).hom, R.commute,R.commute]

private theorem steps (J : Finset ι) (f g : T ⟶ T)
    (same : ∀ n j, j ∉ J → (f.app n).hom (R.x n j) = (g.app n).hom (R.x n j)) :
    Nonempty (Homotopy (lim.map (Functor.whiskerRight f M.D))
      (lim.map (Functor.whiskerRight g M.D))) := by
  induction J using Finset.induction_on generalizing f with
  | empty =>
    have he : f = g := NatTrans.ext (funext fun n ↦ R.unique (R.bounded n) _ _
      (fun j ↦ same n j (Finset.notMem_empty j)))
    subst f; exact ⟨Homotopy.refl _⟩
  | @insert i J _ ih =>
    obtain ⟨p,hp⟩ := R.replace_one f g i
    obtain ⟨a⟩ := R.one_step M f p i (fun n j h ↦ by rw [hp,ite_eq_right h])
    obtain ⟨b⟩ := ih p (fun n j hj ↦ by
      rw [hp]
      split
      · rfl
      · exact same _ _ (by simp only [Finset.mem_insert,not_or]; exact ⟨‹_›,hj⟩))
    exact ⟨a.trans b⟩

include R in
/-- Paper: GB §4.3, pp. 21–23. Any two substitutions in a framed tower
act by homotopic maps of the completed coefficient complex. -/
public theorem homotopic [Fintype ι] (f g : T ⟶ T) :
    Nonempty (Homotopy (lim.map (Functor.whiskerRight f M.D))
      (lim.map (Functor.whiskerRight g M.D))) :=
  R.steps M Finset.univ f g (fun _ j h ↦ (h (Finset.mem_univ j)).elim)

end Framing
end Masullo.Slot
