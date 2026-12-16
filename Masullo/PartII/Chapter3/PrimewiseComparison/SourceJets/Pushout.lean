module

public import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets.Fibre
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import StacksFrontier.RingTheory.Flat.QuotientMap
import Mathlib.RingTheory.Flat.Localization

/-! Extension of flatness for localized polynomial quotients along arbitrary coefficient maps. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.FibreCriterion

open MvPolynomial
open scoped TensorProduct

universe u v

private theorem quotient_flat_pushout (A B U W : Type*)
    [CommRing A] [CommRing B] [CommRing U] [CommRing W] [Algebra A B] [Algebra A U]
    [Algebra B W] [Algebra U W] [Algebra A W] [IsScalarTower A B W] [IsScalarTower A U W]
    [Algebra.IsPushout A B U W] (I : Ideal U) [Module.Flat A (U ⧸ I)] :
    Module.Flat B (W ⧸ (I.map (algebraMap U W))) := by
  let e := Algebra.IsPushout.equiv A B U W
  let i : U →+* B ⊗[A] U := Algebra.TensorProduct.includeRight.toRingHom
  have he : (e : B ⊗[A] U →+* W).comp i = algebraMap U W := by
    refine RingHom.ext fun x => ?_
    change Algebra.IsPushout.equiv A B U W (1 ⊗ₜ[A] x) = _
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  let d := Ideal.quotientEquivAlg (I.map i) (I.map (algebraMap U W)) e (by rw [Ideal.map_map, he])
  let r := (Algebra.TensorProduct.tensorQuotientEquiv (R := A) B U B I).trans d
  exact Module.Flat.of_linearEquiv r.symm.toLinearEquiv

private theorem further_localization {B P : Type*} [CommRing B] [CommRing P] [Algebra B P]
    (D E : Submonoid P) (h : D ≤ E) (I : Ideal P)
    [Module.Flat B (Localization D ⧸ I.map (algebraMap P (Localization D)))] :
    Module.Flat B (Localization E ⧸ I.map (algebraMap P (Localization E))) := by
  let W := Localization D
  let Y := Localization E
  let := IsLocalization.localizationAlgebraOfSubmonoidLe W Y D E h
  have := IsLocalization.localization_isScalarTower_of_submonoid_le W Y D E h
  have := IsLocalization.isLocalization_of_submonoid_le W Y D E h
  have hf := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat Y (E.map (algebraMap P W)))
  have hg := RingHom.flat_quotientMap _ hf (I.map (algebraMap P W))
  have hh : (I.map (algebraMap P W)).map (algebraMap W Y) = I.map (algebraMap P Y) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let g := Ideal.quotientMap (I.map (algebraMap P Y)) (algebraMap W Y)
    (Ideal.map_le_iff_le_comap.mp hh.le)
  have hflat : g.Flat := by
    suffices ∀ (J : Ideal Y) (e : (I.map (algebraMap P W)).map (algebraMap W Y) = J),
        (Ideal.quotientMap J (algebraMap W Y) (Ideal.map_le_iff_le_comap.mp e.le)).Flat from
      this _ hh
    rintro _ rfl
    exact hg
  have hcomp : g.comp (algebraMap B (W ⧸ I.map (algebraMap P W))) =
      algebraMap B (Y ⧸ I.map (algebraMap P Y)) := by
    refine RingHom.ext fun x => ?_
    change Ideal.Quotient.mk _ (algebraMap W Y (algebraMap B W x)) =
      Ideal.Quotient.mk _ (algebraMap B Y x)
    rw [IsScalarTower.algebraMap_apply B P W, ← IsScalarTower.algebraMap_apply P W Y,
      ← IsScalarTower.algebraMap_apply]
  exact RingHom.flat_algebraMap_iff.mp
    (hcomp ▸ RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance) hflat :
      (algebraMap B (Y ⧸ I.map (algebraMap P Y))).Flat)

section

variable {A B : Type u} {R S : Type v} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
    [Algebra A B] [Algebra A R] [Algebra A S] [Algebra R S] [Algebra B S]
    [IsScalarTower A R S] [IsScalarTower A B S] [Algebra.IsPushout A R B S]

private theorem flat_quotient_at (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra A R] [Algebra A S] [Algebra B S]
    [IsScalarTower A R S] [IsScalarTower A B S] [Algebra.IsPushout A R B S]
    (z : Ideal S) [z.IsPrime] (I : Ideal R) :
    let y := z.comap (algebraMap R S)
    let U := Localization.AtPrime y
    let V := Localization.AtPrime z
    Module.Flat A (U ⧸ I.map (algebraMap R U)) →
      Module.Flat B (V ⧸ (I.map (algebraMap R S)).map (algebraMap S V)) := by
  intro y U V hf
  let D := Algebra.algebraMapSubmonoid S y.primeCompl
  let W := Localization D
  let g : U →+* W := IsLocalization.map W (algebraMap R S)
    (show y.primeCompl ≤ D.comap (algebraMap R S) from fun x hx => ⟨x,hx,rfl⟩)
  let := g.toAlgebra
  have : IsScalarTower R U W := .of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply R S W x).trans (IsLocalization.map_eq _ x).symm
  have : IsScalarTower A U W := IsScalarTower.to₁₃₄ A R U W
  have : Algebra.IsPushout R S U W :=
    Algebra.isPushout_of_isLocalization y.primeCompl U S W
  have : Algebra.IsPushout R U S W := Algebra.IsPushout.symm inferInstance
  have : Algebra.IsPushout A U B W := (Algebra.IsPushout.comp_iff A R B S).mpr inferInstance
  have : Algebra.IsPushout A B U W := Algebra.IsPushout.symm inferInstance
  have hm : (I.map (algebraMap R U)).map (algebraMap U W) =
      (I.map (algebraMap R S)).map (algebraMap S W) := by
    rw [Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  have h := quotient_flat_pushout A B U W (I.map (algebraMap R U))
  rw [hm] at h
  exact further_localization D z.primeCompl (by
    rintro _ ⟨x, hx, rfl⟩
    exact hx) _

end

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Extend a flat local polynomial quotient to an arbitrary coefficient ring,
then localize at a prime of the new polynomial ring. -/
public theorem flat_polynomial_quotient {A B : Type u} {σ : Type v} [CommRing A] [CommRing B]
    (k : A →+* B) (z : Ideal (MvPolynomial σ B)) [z.IsPrime] (xs : List (MvPolynomial σ A)) :
    let y := z.comap (MvPolynomial.map k)
    let l := algebraMap _ (Localization.AtPrime y)
    let m := algebraMap _ (Localization.AtPrime z)
    ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp C)).Flat →
    ((Ideal.Quotient.mk ((Ideal.ofList (xs.map (MvPolynomial.map k))).map m)).comp
      (m.comp C)).Flat := by
  let := k.toAlgebra
  intro y l m h
  rw [← Ideal.map_ofList]
  have hf := flat_quotient_at (R := MvPolynomial σ A) A B z (Ideal.ofList xs)
  have he {T : Type u} [CommRing T] {q : Ideal (MvPolynomial σ T)} [q.IsPrime]
      (I : Ideal (Localization.AtPrime q)) :
      (Ideal.Quotient.mk I).comp ((algebraMap (MvPolynomial σ T) (Localization.AtPrime q)).comp C) =
      algebraMap T (Localization.AtPrime q ⧸ I) := by
    rw [IsScalarTower.algebraMap_eq T (Localization.AtPrime q),
      IsScalarTower.algebraMap_eq T (MvPolynomial σ T) (Localization.AtPrime q)]
    rfl
  dsimp only [l,m] at h ⊢
  rw [he, RingHom.flat_algebraMap_iff] at h ⊢
  exact hf h


end Masullo.ADIV.PrimeComparison.FibreCriterion
