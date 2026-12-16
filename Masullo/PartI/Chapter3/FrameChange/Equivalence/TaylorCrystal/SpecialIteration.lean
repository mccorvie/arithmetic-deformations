module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PrimeReduction
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.IntegralHorizontal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Ordinary
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.FrameEvaluation

/-! Complete I.3.5.6.1. Detection of iterates at order one. -/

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
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)
  (X : QObj F) (D : MixedTriple F F G p) (H : Chart G p)
  (A : MixedTest G G p) (E : MixedTriple F G G p)

open QObj
local notation "V" => System.single (system p X) H A E
local notation "η" => targetGen X B D H A E

local notation "I(" n ")" => Ideal.span {(p : Ah(R))^n,algebraMap S Ah(R) h}

theorem special_iterate (T : QConnection G X.M)
    (hc : ∀ j v, precOf 1 (T.D j v) =
      ((precBaseChange F 1 X).changeFrame G).D j (precOf 1 v))
    (v : X.M) (y : V)
    (he : gen r(R,1,p) X.M v =
      moved B.left (B.diagonal 1) (B.diagonal_spec 1).1 X.M (η y))
    (j : Fin e) (k : ℕ) :
    gen r(R,1,p) X.M ((⇑(T.D j))^[k] v) =
      moved B.left (B.diagonal 1) (B.diagonal_spec 1).1 X.M
        (η ((⇑((system p X).singleD H A E j))^[k] y)) := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ y,
      ← D.overlap_gen 1 X.M,hc]
    apply overlap_horizontal
    rw [D.overlap_gen]
    exact ih

theorem special_coordinates
    (f : (system p X).single H A E ≅ (extendScalars H.a).obj X.M)
    (hf : ordinary X B D H A E f 1 = Iso.refl _)
    (t : H.T.B →+* L(R,1,p)) (ht : t.comp H.a = π(R,1,p))
    (he : (ι(R,1,p)).comp t = (B.diagonal 1).comp (H.right B))
    (y : V) :
    moved π(R,1,p) ι(R,1,p) rfl X.M (moved H.a t ht X.M (f.hom y)) =
      moved B.left (B.diagonal 1) (B.diagonal_spec 1).1 X.M (η y) := by
  have h := coordinates_apply (H.right_spec B).2 (mixedIso X B D H A E) f
    t ht ι(R,1,p) rfl (B.diagonal 1) (B.diagonal_spec 1).1 (B.diagonal_spec 1).2.1
    he (f.hom y)
  rw [Iso.hom_inv_id_apply] at h
  unfold ordinary at hf
  rw [hf] at h
  exact h

theorem special_detect
    (f : (system p X).single H A E ≅ (extendScalars H.a).obj X.M)
    (hf : ordinary X B D H A E f 1 = Iso.refl _)
    (x : X.M) (y : V)
    (he : gen r(R,1,p) X.M x =
      moved B.left (B.diagonal 1) (B.diagonal_spec 1).1 X.M (η y))
    (n : ℕ) (hy : letI : Module Ah(R) V := Module.compHom V H.a
                  y ∈ I(n) • (⊤ : Submodule Ah(R) V)) :
    x ∈ I(n) • (⊤ : Submodule Ah(R) X.M) := by
  have := X.finite
  have := X.projective
  obtain ⟨t,ht,_,hg⟩ := chart_reduction H B A 1
  have hh := (special_coordinates B X D H A E f hf t ht hg y).trans he.symm
  exact detect_special X.M t ht ι(R,1,p) rfl (completed_injective F 1 p) I(n)
    (detect_power_special p n _) x (f.hom y) hh (send_power H.a f.hom I(n) y hy)

end Masullo.ADII.Scholze.TaylorCrystal
