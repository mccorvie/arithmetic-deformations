module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Action
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`), lines 7848–7850.
Compare the two maps into the actual toric coefficients using formal
unramifiedness in the given parameters and h-adic separatedness. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech

open Masullo.ADII.Affine
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "hIdeal(" B ")" => Ideal.span {algebraMap S B h}
local notation "hat(" B ")" => AdicCompletion (hIdeal(B)) B

section Uniqueness

private theorem etale_ext {B C T : Type} [CommRing B] [CommRing C] [CommRing T]
    (g : B →+* C) (hg : g.Etale) (J : Ideal T) [IsHausdorff J T]
    (u v : C →+* T) (hc : u.comp g = v.comp g)
    (hm : ∀ x, Ideal.Quotient.mk J (u x) = Ideal.Quotient.mk J (v x)) : u = v := by
  let : Algebra B C := g.toAlgebra
  let : Algebra B T := (v.comp g).toAlgebra
  have : Algebra.Etale B C := hg
  let f : C →ₐ[B] T := { u with commutes' := RingHom.congr_fun hc }
  let f' : C →ₐ[B] T := { v with commutes' := fun _ => rfl }
  have hsep : (⨅ n : ℕ, J ^ n) = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsHausdorff.iInf_pow_smul (I := J) (M := T) inferInstance)
  exact RingHom.ext (AlgHom.congr_fun
    (Algebra.FormallyUnramified.ext_of_iInf J hsep (g₁ := f) (g₂ := f') hm))

private theorem tensor_ext {B T : Type} [CommRing B] [CommRing T]
    (u v : S ⊗[ℤ] B →+* T)
    (hs : u.comp (algebraMap S _) = v.comp (algebraMap S _))
    (hc : ∀ a : B, u (1 ⊗ₜ a) = v (1 ⊗ₜ a)) : u = v := by
  refine RingHom.ext fun r => ?_
  induction r using TensorProduct.inductionOn with
  | tmul p a =>
    have hp : (p ⊗ₜ[ℤ] a : S ⊗[ℤ] B) = (p ⊗ₜ 1) * (1 ⊗ₜ a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hp, map_mul, map_mul, hc]
    exact congrArg (· * v (1 ⊗ₜ a)) (RingHom.congr_fun hs p)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {A : SmoothZ} {d : ℕ}
local notation "R" => S ⊗[ℤ] A.obj
local notation "ι" => algebraMap R hat(R)

-- The scalar maps may be twisted. Identifying their common value on q
-- makes the two maps algebra homomorphisms over the same polynomial chart.
private theorem frame_ext {T : Type} [CommRing T] (J : Ideal T) [IsHausdorff J T]
    (E : EtaleFrame d R) (u v : hat(R) →+* T)
    (hu : u (algebraMap S hat(R) h) ∈ J)
    (hq : u (algebraMap S hat(R) Polynomial.X) = v (algebraMap S hat(R) Polynomial.X))
    (hc : ∀ i, u (E.t i) = v (E.t i))
    (hm : ∀ a : A.obj, u (ι (1 ⊗ₜ a)) - v (ι (1 ⊗ₜ a)) ∈ J) : u = v := by
  let f := u.comp ι
  let g := v.comp ι
  have hs : f.comp (algebraMap S R) = g.comp (algebraMap S R) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp only [f, g, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hq]
  have hc' : f.comp E.g.toRingHom = g.comp E.g.toRingHom := by
    apply Parameter.toric_ext
    · change f (E.g (algebraMap S _ Polynomial.X)) = g (E.g (algebraMap S _ Polynomial.X))
      rw [E.g.commutes]
      exact RingHom.congr_fun hs _
    · exact hc
  let π := Ideal.Quotient.mk J
  have he : π.comp f = π.comp g := tensor_ext _ _
    (congrArg (fun m => π.comp m) hs) (fun a => Ideal.Quotient.eq.mpr (hm a))
  have hf : f = g := etale_ext _ E.etale J f g hc' (RingHom.congr_fun he)
  have hu' : (hIdeal(R)).map f ≤ J := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    change u (ι (algebraMap S R h)) ∈ J
    rwa [← IsScalarTower.algebraMap_apply]
  apply AdicCompletion.ringHom_ext (J := J) (Submodule.fg_span_singleton _) _ _ hf
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact hu'
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    rw [hf] at hu'
    exact hu'

end Uniqueness

section Section

variable (A : SmoothZ) {d k : ℕ}
local notation "R" => S ⊗[ℤ] A.obj

/-- The chosen section sends each étale parameter to the corresponding
presentation variable, including after passage to the mixed completion. -/
theorem sectionQ_t (P : FramedPresentation d k R) (i : Fin d) :
    P.sectionQ (P.t i) = P.presentation.polynomial (MvPolynomial.X (Fin.castAdd k i)) := by
  refine (P.exists_sectionQ.exists.choose_spec (P.g (MvPolynomial.X i))).trans ?_
  exact (congrArg P.fromAdic (P.exists_section.exists.choose_spec.1 i)).trans
    (P.exists_fromAdic.exists.choose_spec.1 _)

private theorem map_q {B T : Type} [CommRing B] [CommRing T]
    (f : B →+* T) (g : B →+* B) (a : T →+* T) (b : ℤ)
    (q : Bˣ) (t : Tˣ) (hft : f q = t) (hg : g q = ↑(q ^ b)) (ha : a t = ↑(t ^ b)) :
    a (f q) = f (g q) := by
  have he : Units.map f.toMonoidHom q = t := Units.ext hft
  rw [hft, ha, hg, ← he, ← map_zpow]
  rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. The action on the coefficients of the
framed presentation commutes with the étale section. Only the d parameters
are assumed constant, with no restriction on the other k generators. -/
theorem sectionQ_apply (P : FramedPresentation d k R)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a)
    (b : ℤ) (hb : IsUnit (b : A.obj)) (s : IntegralOp P.presentation (qPow b))
    (x : hat(R)) :
    s.s (P.sectionQ x) = P.sectionQ (constantAction A b hb x) := by
  let U := P.presentation
  let J := Ideal.span {U.polynomial (algebraMap S _ h)}
  have : IsAdicComplete J U.coeff := Parameter.complete U
  let f := P.sectionQ.toRingHom
  let g := (constantAction A b hb).toRingHom
  let a := s.s.toRingHom
  suffices a.comp f = f.comp g from RingHom.congr_fun this x
  refine frame_ext (A := A) J P.toEtaleFrame _ _ ?_ ?_ ?_ ?_
  · change s.s (P.sectionQ (algebraMap S _ h)) ∈ J
    rw [P.sectionQ.commutes]
    exact Ideal.mem_span_singleton.mpr ((dvd_sub_left (dvd_refl _)).mp (s.mod_h _))
  · obtain ⟨q, hq⟩ := (constantAction_spec A b hb).2
    obtain ⟨w, hw⟩ := qPow_X b
    let j : Sh →+* U.coeff := algebraMap Sh (coefficient U)
    let t := Units.map j.toMonoidHom w.unit
    have ht : (t : U.coeff) = U.polynomial (algebraMap S _ Polynomial.X) :=
      Parameter.scalar_poly U Polynomial.X
    have hft : f q.unit = t := (P.sectionQ.commutes Polynomial.X).trans ht.symm
    have ha : a t = ↑(t ^ b) := by
      refine (s.scalar (algebraMap S Sh Polynomial.X)).trans ?_
      rw [hw]
      change j (↑(w.unit ^ b)) = ↑((Units.map j.toMonoidHom w.unit) ^ b)
      rw [← map_zpow]
      rfl
    exact map_q f g a b q.unit t hft hq ha
  · intro i
    obtain ⟨r, hr⟩ := hc i
    have ht : P.t i = algebraMap R hat(R) (1 ⊗ₜ r) := congrArg _ hr
    have hz : g (P.t i) = P.t i := by rw [ht]; exact (constantAction_spec A b hb).1 r
    change s.s (P.sectionQ (P.t i)) = P.sectionQ (g (P.t i))
    rw [hz, sectionQ_t]
    exact s.fix _
  · intro r
    let y := algebraMap R hat(R) (1 ⊗ₜ r)
    have hy : g y = y := (constantAction_spec A b hb).1 r
    change s.s (P.sectionQ y) - P.sectionQ (g y) ∈ J
    rw [hy]
    exact Ideal.mem_span_singleton.mpr (s.mod_h _)

end Section

end Masullo.ADII.Scholze.QPowerCech
