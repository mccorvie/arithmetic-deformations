module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InvariantAverage
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DualFrame

/-! Complete I.3.5.6.1. Generation by invariant elements on the mixed cover. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory MixedTest Relative
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  {A : MixedTest G H p} {E : MixedTriple F G H p}
  {X Z : (framed F p).FullSubcategory} {a : pair A ⟶ X.obj} {b : pair A ⟶ Z.obj}
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

variable {S : System F p} {r : E.test.B →+ A.test.B} {D : Square A E a}

theorem Integral.small (U : Integral S r D) (w : D.W.obj.test.B)
    (hw : w ∈ I(D.W.obj.test) ^ 1) (t : S.obj D.W) :
    U.u (w • t) ∈ I(X.obj.test) • (⊤ : Submodule X.obj.test.B (S.obj X)) := by
  let M := I(X.obj.test) • (⊤ : Submodule X.obj.test.B (S.obj X))
  refine S.induct D.i (fun t => U.u (w • t) ∈ M) ?_ ?_ t
  · intro y z hy hz
    rw [smul_add,map_add]
    exact M.add_mem hy hz
  · intro x m
    rw [← mul_smul,U.eval]
    have h := small_average D.i U.L U.linear 1 _ ((I(D.W.obj.test) ^ 1).mul_mem_right x hw)
    rw [pow_one] at h
    exact Submodule.smul_mem_smul h Submodule.mem_top

theorem Integral.spans (U : Integral S r D) (h1 : r 1 = 1)
    (V : Set (S.obj X)) (hV : ∀ m, U.u (S.go D.j m) ∈ V) :
    Submodule.span X.obj.test.B V = ⊤ := by
  let := X.obj.test.complete
  have := S.finite X
  let P := Submodule.span X.obj.test.B V
  let N := I(X.obj.test) • (⊤ : Submodule X.obj.test.B (S.obj X))
  let M := P ⊔ N
  have h (t : S.obj D.W) : U.u t ∈ M := by
    refine S.induct D.j (fun t => U.u t ∈ M) ?_ ?_ t
    · intro y z hy hz
      rw [map_add]
      exact M.add_mem hy hz
    · intro w m
      refine D.induct 1 (fun x => U.u (x • S.go D.j m) ∈ M) ?_ ?_ ?_ w
      · intro z y
        erw [mul_smul,← S.go_smul,U.smul]
        exact (show P ≤ M from le_sup_left) (P.smul_mem z (Submodule.subset_span (hV _)))
      · intro y z hy hz
        rw [add_smul,map_add]
        exact M.add_mem hy hz
      · intro x hx
        exact (show N ≤ M from le_sup_right) (U.small x hx _)
  refine span_top_of_mod (I(X.obj.test)) (IsAdicComplete.le_jacobson _) V (fun x => ?_)
  have hX := h (S.go D.i x)
  rw [U.left h1] at hX
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hX
  exact ⟨y,hy,by rw [← he,add_sub_cancel_left]; exact hz⟩

theorem mixed_generates (A : MixedTest G H p) (E : MixedTriple F G H p)
    (S : System F p) :
    Submodule.span (triple E).obj.test.B {x : S.obj (triple E) |
      ∀ ⦃T : (framed F p).FullSubcategory⦄ (f g : triple E ⟶ T),
        includePair A E ≫ f.hom = includePair A E ≫ g.hom →
        (show S.obj T from S.move f x) = S.move g x} = ⊤ := by
  obtain ⟨D⟩ := square_exists A E (Z := triple E) (includePair A E) (triple_bound A E)
  obtain ⟨r,h1,hr⟩ := average_exists A E
  obtain ⟨U⟩ := integral_exists S D r hr
  apply U.spans h1
  intro m T f g h
  exact U.invariant hr m f g h

end Masullo.ADII.Scholze.TaylorCrystal
