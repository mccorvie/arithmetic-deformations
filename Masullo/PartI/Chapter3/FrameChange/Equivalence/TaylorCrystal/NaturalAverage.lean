module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ScalarDescent
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ModuleAverage

/-! Complete I.3.5.6.1. Naturality of averaging on the overlap. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory MixedTest Relative
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  {A : MixedTest G H p} {E : MixedTriple F G H p}
  {X Z : (framed F p).FullSubcategory} {a : pair A ⟶ X.obj} {b : pair A ⟶ Z.obj}
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

theorem small_average (f : X ⟶ Z) (L : Z.obj.test.B →+ X.obj.test.B)
    (hL : ∀ x y, L (f.hom.map x * y) = x * L y)
    (n : ℕ) (x) (hx : x ∈ I(Z.obj.test) ^ n) : L x ∈ I(X.obj.test) ^ n := by
  let := f.hom.map.toAlgebra
  rw [← test_ideal_map f.hom.map f.hom.toric,← Ideal.map_pow] at hx
  change x ∈ (Ideal.map (algebraMap X.obj.test.B Z.obj.test.B)
    (I(X.obj.test) ^ n)).restrictScalars X.obj.test.B at hx
  rw [← Ideal.smul_top_eq_map] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro u hu v _
    rw [show u • v = f.hom.map u * v from rfl,hL]
    exact Ideal.mul_mem_right _ _ hu
  · intro u v hu hv
    rw [map_add]
    exact Ideal.add_mem _ hu hv

theorem small_map (f : X ⟶ Z) (n : ℕ) (x) (hx : x ∈ I(X.obj.test) ^ n) :
    f.hom.map x ∈ I(Z.obj.test) ^ n := by
  rw [← test_ideal_map f.hom.map f.hom.toric, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hx

theorem Square.natural (D : Square A E a) (C : Square A E b)
    (f : X ⟶ Z) (hf : a ≫ f.hom = b) (w : D.W ⟶ C.W)
    (hi : D.i ≫ w = f ≫ C.i) (hj : D.j ≫ w = C.j)
    (r : E.test.B →+ A.test.B)
    (L : D.W.obj.test.B →+ X.obj.test.B) (K : C.W.obj.test.B →+ Z.obj.test.B)
    (hL : ∀ x y, L (D.i.hom.map x * y) = x * L y)
    (hK : ∀ x y, K (C.i.hom.map x * y) = x * K y)
    (hl : ∀ y : E.test.B, L (D.j.hom.map y) = a.map (r y))
    (hk : ∀ y : E.test.B, K (C.j.hom.map y) = b.map (r y))
    (x : D.W.obj.test.B) : K (w.hom.map x) = f.hom.map (L x) := by
  let := Z.obj.test.complete
  apply (IsHausdorff.eq_iff_smodEq (I := I(Z.obj.test))).mpr
  intro n
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top]
  refine D.induct n (fun y => K (w.hom.map y) - f.hom.map (L y) ∈ I(Z.obj.test) ^ n)
    ?_ ?_ ?_ x
  · intro z y
    have h₁ : w.hom.map (D.i.hom.map z) = C.i.hom.map (f.hom.map z) :=
      congrArg (fun m => m.hom.map z) hi
    have h₂ : w.hom.map (D.j.hom.map y) = C.j.hom.map y :=
      congrArg (fun m => m.hom.map y) hj
    have h₃ : f.hom.map (a.map (r y)) = b.map (r y) :=
      congrArg (fun m => m.map (r y)) hf
    rw [map_mul,h₁,h₂,hK,hk,hL,hl,map_mul,h₃,sub_self]
    exact Ideal.zero_mem _
  · intro y z hy hz
    rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
    exact Ideal.add_mem _ hy hz
  · intro y hy
    exact Ideal.sub_mem _ (small_average C.i K hK n _ (small_map w n _ hy))
      (small_map f n _ (small_average D.i L hL n y hy))

end Masullo.ADII.Scholze.TaylorCrystal
