module

public import Masullo.AppendixA.Relative.Construction.IntegralComparison

/-! Complete A.7.3.6. Compatibility of the lifted comparison on
generators for a change of the coefficient lattice. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory RelativeTotal RelativeTotal.Precision
open scoped TensorProduct
open RelFrame.Precision (gen gen_induction)
local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
variable {B D C T : Type} [CommRing B] [CommRing D] [CommRing C] [CommRing T]

/-- The two routes around a commuting coefficient square agree. -/
theorem lower_square (a : R →+* B) (b : B →+* D) (u : B →+* C)
    (a' : R →+* C) (b' : C →+* T) (v : D →+* T)
    (e : u.comp a = a') (h : v.comp b = b'.comp u)
    (e' : v.comp (b.comp a) = b'.comp a') (M : ModuleCat.{0} R)
    (x : (ModuleCat.extendScalars a).obj M) :
    lower a' b' (b'.comp a') rfl M (lower a u a' e M x) =
      lower (b.comp a) v (b'.comp a') e' M (lower a b (b.comp a) rfl M x) := by
  induction x using gen_induction a M with
  | ht r z =>
    simp only [down_smul, down_gen]
    rw [show v (b r) = b' (u r) from RingHom.congr_fun h r]
  | ha x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Compatibility with reduction in m, more generally with any square
of extensions of integral coefficients and their rational overrings. -/
theorem integral_transition {f : (A) →+* B} {b : B →+* D} {f' : (A) →+* C}
    {b' : C →+* T} (L : Lattice f b) (L' : Lattice f' b')
    (u : B →+* C) (v : D →+* T) (e : u.comp f = f') (h : v.comp b = b'.comp u)
    (E : (smoothAlgebras R).FullSubcategory) (n : ℕ) (x : ((relativeComplex F).obj E).X n) :
    lower (f.comp (constIncl R)) u (f'.comp (constIncl R))
      (congrArg (fun a => RingHom.comp a (constIncl R)) e) (((relDeRham R).obj E).X n)
      (((integralComparison F L).app E).f n (gen f _ x)) =
        ((integralComparison F L').app E).f n (gen f' _ x) := by
  have e' : v.comp (b.comp f) = b'.comp f' := by
    rw [← e, ← RingHom.comp_assoc, h, RingHom.comp_assoc]
  apply L'.injective E n
  rw [integralComparison_gen]
  refine (lower_square (f.comp (constIncl R)) b u (f'.comp (constIncl R)) b' v
    (congrArg (fun a => RingHom.comp a (constIncl R)) e) h
    (congrArg (fun a => RingHom.comp a (constIncl R)) e') _ _).trans ?_
  erw [integralComparison_gen]
  exact forms_transition F E (b.comp f) L.q v (b'.comp f') L'.q L.nil L'.nil e' n _

end Masullo.ADI.Scholze.Construction.IntegralOrbit
