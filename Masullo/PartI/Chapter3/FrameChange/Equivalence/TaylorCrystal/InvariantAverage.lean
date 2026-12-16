module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NaturalAverage

/-! Complete I.3.5.6.1. Invariant elements by averaging on successive overlaps. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory MixedTest Relative
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  {A : MixedTest G H p} {E : MixedTriple F G H p}
  {X Z : (framed F p).FullSubcategory} {a : pair A ⟶ X.obj} {b : pair A ⟶ Z.obj}

/-- A scalar average and its induced additive map on the cartesian system. -/
structure Integral (S : System F p) (r : E.test.B →+ A.test.B) (D : Square A E a) where
  L : D.W.obj.test.B →+ X.obj.test.B
  linear : ∀ x y, L (D.i.hom.map x * y) = x * L y
  right : ∀ y : E.test.B, L (D.j.hom.map y) = a.map (r y)
  u : S.obj D.W →+ S.obj X
  eval : ∀ (w : D.W.obj.test.B) m, u (w • S.go D.i m) = L w • m

theorem integral_exists (S : System F p) (D : Square A E a)
    (r : E.test.B →+ A.test.B) (hr : ∀ x y, r (A.toTest E.bc x * y) = x * r y) :
    Nonempty (Integral S r D) := by
  obtain ⟨L,hl,hk⟩ := D.average r hr
  obtain ⟨u,hu⟩ := S.integrate D.i L hl
  exact ⟨L,hl,hk,u,hu⟩

variable {S : System F p} {r : E.test.B →+ A.test.B}
  {D : Square A E a} {C : Square A E b}

theorem Integral.smul (U : Integral S r D) (x : X.obj.test.B) (t : S.obj D.W) :
    U.u (D.i.hom.map x • t) = x • U.u t := by
  refine S.induct D.i (fun t => U.u (D.i.hom.map x • t) = x • U.u t) ?_ ?_ t
  · intro y z hy hz
    rw [smul_add,map_add,hy,hz,map_add,smul_add]
  · intro w m
    rw [← mul_smul,U.eval,U.linear,mul_smul,U.eval]

theorem Integral.left (U : Integral S r D) (h1 : r 1 = 1) (m : S.obj X) :
    U.u (S.go D.i m) = m := by
  have ht := U.right 1
  erw [h1,map_one a.map,map_one D.j.hom.map] at ht
  have h := U.eval 1 m
  rw [one_smul,ht,one_smul] at h
  exact h

theorem Integral.push (U : Integral S r D) (V : Integral S r C)
    (f : X ⟶ Z) (hf : a ≫ f.hom = b) (m : S.obj (triple E)) :
    S.go f (U.u (S.go D.j m)) = V.u (S.go C.j m) := by
  obtain ⟨w,hi,hj⟩ := D.lift (f ≫ C.i) C.j (by
    change a ≫ f.hom ≫ C.i.hom = _
    rw [← Category.assoc,hf,C.comm])
  have h := D.natural C f hf w hi hj r U.L V.L U.linear V.linear U.right V.right
  have hmove (t : S.obj D.W) : S.go f (U.u t) = V.u (S.go w t) := by
    refine S.induct D.i (fun t => S.go f (U.u t) = V.u (S.go w t)) ?_ ?_ t
    · intro y z hy hz
      rw [map_add,map_add,hy,hz,map_add,map_add]
    · intro x y
      rw [U.eval,S.go_smul,S.go_smul,← S.go_comp,hi,S.go_comp,V.eval,h]
  rw [hmove,← S.go_comp,hj]

theorem Integral.invariant {D : Square A E (Z := triple E) (includePair A E)}
    (U : Integral S r D) (hr : ∀ x y, r (A.toTest E.bc x * y) = x * r y)
    (m : S.obj (triple E)) {T : (framed F p).FullSubcategory}
    (f g : triple E ⟶ T) (h : includePair A E ≫ f.hom = includePair A E ≫ g.hom) :
    S.go f (U.u (S.go D.j m)) = S.go g (U.u (S.go D.j m)) := by
  obtain ⟨C⟩ := square_exists A E (Z := D.W) (includePair A E ≫ D.i.hom) D.bound
  obtain ⟨V⟩ := integral_exists S C r hr
  obtain ⟨w,hf,hg⟩ := D.lift f g h
  rw [← hf,← hg,S.go_comp,S.go_comp,U.push V D.i rfl,U.push V D.j D.comm.symm]

end Masullo.ADII.Scholze.TaylorCrystal
