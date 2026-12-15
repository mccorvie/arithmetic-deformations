module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Tangent
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.PD
public import Mathlib.Data.Fin.Tuple.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Differentiate a cochain on near PD points by moving its first vertex.
Two successive first derivatives commute by exchanging the square-zero
parameters. The exchange respects the full divided powers. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open Crystalline HodgeTateForms TrivSqZeroExt

universe u

section Dual

variable {M N : DividedPowerRing.{u}}

/-- Transport both components of a dual number. -/
@[expose] def onDual (f : M →+* N) : DualNumber M →+* DualNumber N where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) (by
    change f (x * y).snd = f x.fst * f y.snd + f x.snd * f y.fst
    rw [DualNumber.snd_mul, map_add, map_mul, map_mul])

private theorem dual_dpow (M : DividedPowerRing.{u}) {x : DualNumber M}
    (hx : x.fst ∈ M.ideal) (n : ℕ) :
    (infinitesimal M).dividedPowers.dpow (n+1) x =
      (⟨M.dividedPowers.dpow (n+1) x.fst, M.dividedPowers.dpow n x.fst * x.snd⟩ :
        DualNumber M) := by
  cases n with
  | zero =>
    erw [(infinitesimal M).dividedPowers.dpow_one hx, M.dividedPowers.dpow_one hx,
      M.dividedPowers.dpow_zero hx, one_mul]
    rfl
  | succ n =>
    obtain ⟨a,b⟩ := (firstOrderExtension_dividedPowers M M).choose_spec.1 (n+2) x (by omega) hx
    exact TrivSqZeroExt.ext a b

private theorem onDual_pd (f : M →+* N)
    (hf : M.dividedPowers.IsDPMorphism N.dividedPowers f) :
    (infinitesimal M).dividedPowers.IsDPMorphism (infinitesimal N).dividedPowers
      (onDual (M := M) (N := N) f) := by
  have hm (x : DualNumber M) (hx : x.fst ∈ M.ideal) : f x.fst ∈ N.ideal :=
    hf.ideal_comp (Ideal.mem_map_of_mem _ hx)
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx => hm x hx), fun {n} x hx => ?_⟩
  cases n with
  | zero =>
    erw [(infinitesimal M).dividedPowers.dpow_zero hx, map_one,
      (infinitesimal N).dividedPowers.dpow_zero (hm x hx)]
  | succ n =>
    erw [dual_dpow M (x := x) hx, dual_dpow N (x := onDual (M := M) (N := N) f x) (hm x hx)]
    symm
    exact TrivSqZeroExt.ext (hf.map_dpow (show (x : DualNumber M).fst ∈ M.ideal from hx))
      ((map_mul f _ _).trans (congrArg (· * f (x : DualNumber M).snd)
        (hf.map_dpow (show (x : DualNumber M).fst ∈ M.ideal from hx))))

private def flipDual (A : Type u) [CommRing A] :
    DualNumber (DualNumber A) →+* DualNumber (DualNumber A) where
  toFun x := ⟨⟨x.fst.fst,x.snd.fst⟩,⟨x.fst.snd,x.snd.snd⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' x y := TrivSqZeroExt.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl (by
    change (x * y).snd.snd = x.fst.fst * y.snd.snd + x.snd.fst * y.fst.snd +
      (x.fst.snd * y.snd.fst + x.snd.snd * y.fst.fst)
    simp only [DualNumber.snd_mul, snd_add]
    abel))

private theorem flipDual_pd (M : DividedPowerRing.{u}) :
    (infinitesimal (infinitesimal M)).dividedPowers.IsDPMorphism
      (infinitesimal (infinitesimal M)).dividedPowers (flipDual M) := by
  let L := infinitesimal M
  let P := infinitesimal L
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun _ h => h), fun {n} x hx => ?_⟩
  have hx' : flipDual M x ∈ P.ideal := hx
  rcases n with _ | _ | n
  · erw [P.dividedPowers.dpow_zero hx, map_one, P.dividedPowers.dpow_zero hx']
  · erw [P.dividedPowers.dpow_one hx, P.dividedPowers.dpow_one hx']
    rfl
  let a : DualNumber (DualNumber M) := x
  have ha : a.fst.fst ∈ M.ideal := hx
  have hb : (flipDual M a).fst.fst ∈ M.ideal := hx
  erw [dual_dpow L (x := x) hx, dual_dpow L (x := flipDual M x) hx']
  erw [dual_dpow M (x := a.fst) ha (n+1), dual_dpow M (x := a.fst) ha n,
    dual_dpow M (x := (flipDual M a).fst) hb (n+1), dual_dpow M (x := (flipDual M a).fst) hb n]
  symm
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl ?_)
  exact congrArg (M.dividedPowers.dpow (n+1) a.fst.fst * a.snd.snd + ·)
    (mul_right_comm (M.dividedPowers.dpow n a.fst.fst) a.fst.snd a.snd.fst)

end Dual

/-- A tuple of pairwise near points of an algebra in a PD test ring. -/
@[ext] structure Points (Z R : Type u) [CommRing Z] [CommRing R] [Algebra Z R] (n : ℕ)
    (M : DividedPowerRing.{u}) where
  pt : Fin (n+1) → R →+* M
  near : ∀ i j, Near (algebraMap Z R) M (pt i) (pt j)

variable {Z R : Type u} [CommRing Z] [CommRing R] [Algebra Z R]
    {n m : ℕ} {M N : DividedPowerRing.{u}}

/-- Select or duplicate vertices. -/
@[expose] def Points.reindex (f : Points Z R n M) (u : Fin (m+1) → Fin (n+1)) :
    Points Z R m M := ⟨f.pt ∘ u, fun _ _ => f.near _ _⟩

/-- Apply a PD morphism to the entire tuple. -/
@[expose] def Points.map (f : Points Z R n M) (t : M →+* N)
    (ht : M.dividedPowers.IsDPMorphism N.dividedPowers t) : Points Z R n N :=
  ⟨fun i => t.comp (f.pt i), fun i j =>
    ⟨fun a => congrArg t ((f.near i j).1 a), fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
      exact ht.ideal_comp (Ideal.mem_map_of_mem _ ((f.near i j).2 a))⟩⟩

/-- The universal constant tuple on the trivial PD thickening. -/
@[expose] def origin (Z R : Type u) [CommRing Z] [CommRing R] [Algebra Z R] :
    Points Z R 0 (botDPRing R) :=
  ⟨fun _ => RingHom.id R, fun _ _ => ⟨fun _ => rfl,fun _ => sub_self _⟩⟩

/-- Naturality on all near PD tuples. -/
@[expose] def Natural (F : (P : DividedPowerRing.{u}) → Points Z R n P → P) : Prop :=
  ∀ {M N : DividedPowerRing.{u}} (t : M →+* N)
    (ht : M.dividedPowers.IsDPMorphism N.dividedPowers t)
    (f : Points Z R n M), t (F M f) = F N (f.map t ht)

section Move

/-- The first-order motion of a point along a derivation. -/
@[expose] def step (d : Derivation Z R R) (f : R →+* M) : R →+* DualNumber M :=
  (onDual (M := botDPRing R) (N := M) f).comp (graph d)

/-- Insert a new first point just ahead of the old one. -/
@[expose] def Points.insert (f : Points Z R n M) (d : Derivation Z R R) :
    Points Z R (n+1) (infinitesimal M) where
  pt := Fin.cons (α := fun _ => R →+* DualNumber M) (step (M := M) d (f.pt 0))
    (fun i => (inlHom M M).comp (f.pt i))
  near := by
    intro i j
    constructor
    · intro z
      induction i using Fin.cases <;> induction j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ] <;>
        apply TrivSqZeroExt.ext <;> first
        | rfl
        | exact (f.near _ _).1 z
        | change f.pt 0 (d (algebraMap Z R z)) = 0
          rw [Derivation.map_algebraMap, map_zero]
        | change 0 = f.pt 0 (d (algebraMap Z R z))
          rw [Derivation.map_algebraMap, map_zero]
    · intro a
      induction i using Fin.cases <;> induction j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ] <;> exact (f.near _ _).2 a

/-- Duplicate the initial point, differentiate in the new initial vertex,
then negate. This orientation sends the edge from 0 to 1 to positive velocity. -/
@[expose] def cut (d : Derivation Z R R) (F : (P : DividedPowerRing.{u}) → Points Z R (n+1) P → P)
    (P : DividedPowerRing.{u}) (f : Points Z R n P) : P :=
  -(F (infinitesimal P) (f.insert d) : DualNumber P).snd

/-- Differentiate in the initial point, leaving all other vertices fixed. -/
@[expose] def front (d : Derivation Z R R) (F : (P : DividedPowerRing.{u}) → Points Z R n P → P)
    (P : DividedPowerRing.{u}) (f : Points Z R n P) : P :=
  (F (infinitesimal P) ((f.insert d).reindex (1 : Fin (n+2)).succAbove) : DualNumber P).snd

theorem cut_natural (d : Derivation Z R R) {F : (P : DividedPowerRing.{u}) → Points Z R (n+1) P → P}
    (hF : Natural F) : Natural (cut d F) := by
  intro M N t ht f
  let u := onDual (M := M) (N := N) t
  have e : (f.insert d).map (N := infinitesimal N) u (onDual_pd t ht) = (f.map t ht).insert d := by
    apply Points.ext
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      apply RingHom.ext
      intro a
      exact TrivSqZeroExt.ext rfl (map_zero t)
  unfold cut
  rw [map_neg, ← e, ← hF (N := infinitesimal N) (M := infinitesimal M) u (onDual_pd t ht)]
  rfl

theorem cut_front (d e : Derivation Z R R) (h : Function.Commute d e)
    {F : (P : DividedPowerRing.{u}) → Points Z R (n+1) P → P} (hF : Natural F) :
    cut d (front e F) = cut e (front d F) := by
  funext M f
  let H := flipDual_pd M
  have eq : (((f.insert d).insert e).reindex (1 : Fin (n+3)).succAbove).map
      (N := infinitesimal (infinitesimal M)) (flipDual M) H =
      ((f.insert e).insert d).reindex (1 : Fin (n+3)).succAbove := by
    apply Points.ext
    funext i
    induction i using Fin.cases with
    | zero =>
      apply RingHom.ext
      intro a
      exact TrivSqZeroExt.ext (TrivSqZeroExt.ext rfl rfl)
        (TrivSqZeroExt.ext rfl (congrArg (f.pt 0) (h a)))
    | succ i =>
      rfl
  unfold cut front
  erw [← eq, ← hF (N := infinitesimal (infinitesimal M)) _ H]
  rfl

theorem front_zero (d : Derivation Z R R)
    {F : (P : DividedPowerRing.{u}) → Points Z R 0 P → P} (hF : Natural F) :
    front d F (botDPRing R) (origin Z R) = d (F (botDPRing R) (origin Z R)) := by
  have hg := HodgeTateZero.pd_vanish (botDPRing R) (infinitesimal (botDPRing R))
    (graph (R := R) d) bot_le
  have e : ((origin Z R).insert d).reindex (1 : Fin 2).succAbove =
      (origin Z R).map (N := infinitesimal (botDPRing R)) (graph (R := R) d) hg := by
    apply Points.ext
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  unfold front
  erw [e, ← hF (N := infinitesimal (botDPRing R)) _ hg]
  rfl

end Move

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
