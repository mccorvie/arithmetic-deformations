module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PlaceNatural
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FixedDescent
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartSeparation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CoordinateLift
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentModule

/-! Complete I.3.5.6.1. Sections invariant under the first family of shifts
come from the completed second chart and are detected on the ordinary diagonals. -/
public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)
local notation "u(" R ")" => algebraMap S Ah(R) h

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)

theorem pair_fixed_scalar (H : Chart G p) (z : B.test.B)
    (hz : ∀ i, (leftShift B i).map z = z) : ∃ w, H.right B w = z := by
  let D := mixedTriple F G G p
  let A := mixedTest G G p
  have hs (j) : D.moveLeft j (B.toTest D.ab z) = B.toTest D.ab z := by
    have h : B.toTest (shift_left B.endpoints j) z = z := hz j
    rw [← RingHom.comp_apply,left_compat,RingHom.comp_apply,h]
  obtain ⟨w,hw,_⟩ := left_descends A D _ hs
  have rr : Endpoints B.test G G B.right B.right :=
    ⟨B.endpoints.second,B.endpoints.second,fun _ => by rw [sub_self]; exact B.test.J.zero_mem,
      B.endpoints.y,B.endpoints.y⟩
  obtain ⟨hd,hi,hl,hm,hr⟩ := D.toTest_spec B.endpoints rr
  have h : A.toTest rr w = z := by
    rw [A.toTest_change D.bc rr _ hd hi hm hr,RingHom.comp_apply,hw,
      ← RingHom.comp_apply,← B.toTest_change D.ab B.endpoints _ hd hi hl hm]
    have he : B.toTest B.endpoints = RingHom.id _ :=
      (B.universal _ _ _ B.endpoints).unique (B.toTest_spec _) ⟨⟨fun _ => rfl⟩,le_rfl,rfl,rfl⟩
    rw [he]
    rfl
  have hi' : H.T.J ≤ B.test.J.comap (H.right B) := by
    rw [H.base,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_sub,map_one,
      H.right_q B (H.right_spec B).2]
    exact B.test.base
  exact ⟨H.project A w,(RingHom.congr_fun
    (A.toTest_change H.point rr _ (H.right_spec B).1 hi' (H.right_spec B).2
      (H.right_spec B).2).symm w).trans h⟩

namespace PairInvariant

variable (M : ModuleCat.{0} Ah(R))

@[expose] def Fixed (x : (extendScalars B.right).obj M) : Prop :=
  ∀ i, moved B.right (leftShift B i).map (leftShift_right B i) M x = x

theorem of_gen (v : M) : Fixed B M (gen B.right M v) :=
  fun _ => moved_gen _ _ _ _ _

theorem coord_fixed (x : (extendScalars B.right).obj M) (hx : Fixed B M x)
    (l : M →ₗ[Ah(R)] Ah(R)) (i : Fin d) :
    (leftShift B i).map (coordinate B.right M l x) = coordinate B.right M l x :=
  (coordinate_change B.right M l (leftShift B i).map (leftShift_right B i) x).symm.trans
    (congrArg (coordinate B.right M l) (hx i))

theorem integral [Module.Finite Ah(R) M] [Module.Projective Ah(R) M]
    (x : (extendScalars B.right).obj M) (hx : Fixed B M x)
    (m : ℕ) (y : C(R,m,p) ⊗[Ah(R)] M)
    (he : moved B.right (B.diagonal m) (B.diagonal_spec m).2.1 M x =
      (tensorIso _ (structure_eq R m p) M).hom y) :
    ∃ z : L(R,m,p) ⊗[Ah(R)] M, y =
      (IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)).toLinearMap.rTensor M z := by
  obtain ⟨H⟩ := chart_exists (p := p) G
  obtain ⟨t,_,_,ht⟩ := chart_reduction H B (mixedTest G G p) m
  apply (lattice_iff B.right M (B.diagonal m) _ (B.diagonal_spec m).2.1
    (structure_eq R m p) _ x y he).mpr
  intro l
  obtain ⟨w,hw⟩ := pair_fixed_scalar B H _ (coord_fixed B M x hx l)
  rw [← hw]
  exact ⟨t w,RingHom.congr_fun ht.symm w⟩

end PairInvariant
end Masullo.ADII.Scholze.TaylorCrystal
