module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TripleRegular
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Invariant

/-! Complete I.3.5.7. Invariance on the integral triple for a change in
one coordinate of the first lift. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing Relative MixedTest
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R} {T : PDTest p}
  (A : MixedTest G H p) (E : MixedTriple F G H p)

theorem moveLeft_base (i : Fin d) :
    (E.moveLeft i).comp (A.toTest E.bc) = A.toTest E.bc := by
  rw [E.moveLeft_eq]
  obtain ⟨hd,hi,_,hm,hr⟩ := E.toTest_spec (shift_left E.ab i) E.bc
  obtain ⟨ha,hj,hl,hb⟩ := A.toTest_spec E.bc
  apply (A.universal _ _ _ E.bc).unique _ (A.toTest_spec E.bc)
  refine ⟨hd.comp ha, fun _ h => hi (hj h),?_,?_⟩
  · rw [RingHom.comp_assoc,hl]; exact hm
  · rw [RingHom.comp_assoc,hb]; exact hr

theorem moveLeft_coord (i j : Fin d) :
    E.moveLeft i (E.left (F.lift.t j)) =
      if j = i then E.test.q * E.left (F.lift.t j) else E.left (F.lift.t j) := by
  have he : (E.moveLeft i).comp E.left = E.left.comp (F.lift.shift i).toRingHom :=
    by rw [E.moveLeft_eq]; exact (E.toTest_spec (shift_left E.ab i) E.bc).2.2.1
  rw [← RingHom.comp_apply,he,RingHom.comp_apply]
  change E.left (F.lift.shift i (F.lift.t j)) = _
  rw [F.lift.shift_t]
  split
  · rw [map_mul,E.ab.first]
  · rfl

theorem fixed_coord (hT : RegularTranslates T) (i : Fin d) (f g : E.test.B →+* T.B)
    (fd : IsDeltaMap p f) (gd : IsDeltaMap p g)
    (fq : f E.test.q = T.q) (gq : g E.test.q = T.q)
    (hb : f.comp (A.toTest E.bc) = g.comp (A.toTest E.bc))
    (ht : g (E.left (F.lift.t i)) - f (E.left (F.lift.t i)) ∈ T.J)
    (hs : ∀ j, j ≠ i → f (E.left (F.lift.t j)) = g (E.left (F.lift.t j)))
    (x : E.test.B) (hx : E.moveLeft i x = x) : f x = g x := by
  have spec := E.toTest_spec (shift_left E.ab i) E.bc
  rw [← E.moveLeft_eq] at spec
  have hq : E.moveLeft i E.test.q = E.test.q :=
    (congrArg (E.moveLeft i) E.bc.first.symm).trans
      ((RingHom.congr_fun spec.2.2.2.1 _).trans E.bc.first)
  let N : NewtonData E.test T :=
    { t := E.left (F.lift.t i)
      toric := E.ab.x i
      σ := E.moveLeft i
      sd := spec.1
      sq := hq
      st := (moveLeft_coord E i i).trans (ite_eq_left rfl)
      regular := regular_bound _ (first_bound E i)
      bound := first_bound E i
      f := f, g := g, fd := fd, gd := gd, fq := fq, gq := gq
      near := ht
      translates := hT }
  apply N.fixed_eq _ x hx
  apply N.dense_of_evaluation (A.toTest E.bc) (fun i => A.left (F.lift.t i))
    (fun i => E.left (F.lift.t i)) (A.toTest_spec E.bc).1 (includePair A E).toric E.ab.x
    _ _ _ (triple_dense A E)
  · intro j
    rw [← RingHom.comp_apply,(A.toTest_spec E.bc).2.2.1]
    exact E.ab.agree _
  · intro b
    exact ⟨RingHom.congr_fun (moveLeft_base A E i) b,RingHom.congr_fun hb b⟩
  · intro j
    by_cases hj : j = i
    · subst j; exact Or.inr rfl
    · exact Or.inl ⟨(moveLeft_coord E i j).trans (ite_eq_right hj),hs j hj⟩

end Masullo.ADII.Scholze.TaylorCrystal
