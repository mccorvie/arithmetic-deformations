module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Fibre
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Spanning and the degree-one twisted comparison on the marked Adams diagonal. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

open HodgeTateZero

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "dₚ" => algebraMap A B (N.d p)
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)

local notation "j" => RingHom.comp (π) (algebraMap A B)
local notation "ι" => RingHom.comp (algebraMap C Y) (j)
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "Q" => (U 1) ⧸ Ideal.map (algebraMap B (U 1)) J
local notation "K" => Functor.obj (affineCochains C) (D.algebras ⋙ cartierFibre J)
local notation "π₁" => (ModuleCat.Hom.hom (pOpcycles (K) 1) :
  Q →ₗ[C] ModuleCat.carrier (opcycles (K) 1))

section Approximation

private theorem approximate_symbol (h : A) (hI : G.I = Ideal.span {h})
    (i : V.generators) (b : U 1)
    (hb : diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) =
      algebraMap B (U 1) dₚ * b) (y : Y) :
    ∃ a : Y, ι h ∣ y - a ∧ π₁ ((m 1) a * red 1 b) ∈ symbols D := by
  let := (completedResidue G p).toAlgebra
  let X := C ⊗[A₀] R
  let α := algebraMap X (AdicCompletion (pI X) X)
  obtain ⟨x,hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (I := pI X) (Submodule.fg_span_singleton _) 1 y
  rw [pow_one,Ideal.map_span,Set.image_singleton,map_natCast,Ideal.mem_span_singleton] at hx
  refine ⟨α x,(pullback_parameter N R p h hI).1.trans hx,?_⟩
  clear hx
  induction x using TensorProduct.inductionOn with
  | add x z hx hz =>
    erw [map_add,map_add,add_mul,map_add]
    exact (symbols D).add_mem hx hz
  | tmul c t =>
    have he : α (c ⊗ₜ[A₀] t) = algebraMap C Y c * r t := by
      rw [show algebraMap C Y c = α (algebraMap C X c) from
        IsScalarTower.algebraMap_apply C X (AdicCompletion (pI X) X) c]
      change α _ = α _ * α (1 ⊗ₜ[A₀] t)
      rw [← map_mul,Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
        Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    have hc : (m 1) (algebraMap C Y c) = algebraMap C Q c := by
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (D.point ⦋1⦌).over c
    have he' : (m 1) (α (c ⊗ₜ[A₀] t)) * red 1 b =
        c • ((m 1) (r t) * red 1 b) := by
      erw [he,map_mul (m 1),hc,mul_assoc,Algebra.smul_def]
    erw [he',map_smul]
    apply (symbols D).smul_mem
    exact Submodule.subset_span ⟨t,i.val,_,b,D.residue ⦋0⦌ (0,i),hb,rfl⟩

end Approximation

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The divided differences span
modulo the original parameter. Regularity of that parameter is needed
only when lifting from this statement. -/
theorem spansModulo (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    SpansModulo D h := by
  classical
  intro w hw
  obtain ⟨t,a,b,hb,ha⟩ := closed_spanning D hD h hI w hw
  choose u hu hs using fun i => approximate_symbol D h hI i (b i) (hb i) (a i)
  let s (v : V.generators → Y) := ∑ i, (m 1) (v i) * red 1 (b i)
  have hm : π₁ (s u) ∈ symbols D := by
    unfold s
    erw [map_sum]
    exact Submodule.sum_mem _ (fun i _ => hs i)
  have hd : (m 1) (ι h) ∣ s a - s u := by
    unfold s
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← sub_mul,← map_sub]
    exact dvd_mul_of_dvd_left (map_dvd (m 1) (hu i)) _
  let v := red 1 (diagonalDifferential D.algebras 0 t)
  have hv : π₁ v = 0 := (fibreClass_eq_zero_iff J D.algebras 0 _).mpr ⟨t,rfl⟩
  have he : (m 1) (ι h) ∣ red 1 w - (v + s u) := by
    have ha' : (m 1) (ι h) ∣ red 1 w - (v + s a) := ha
    convert dvd_add ha' hd using 1
    abel
  obtain ⟨z,hz⟩ := he
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hc : (m 1) (ι h) = algebraMap C Q (j h) := (D.point ⦋1⦌).over _
  refine ⟨_,hm,z,?_⟩
  rw [hc,← Algebra.smul_def] at hz
  erw [sub_eq_iff_eq_add'.mp hz,map_add,map_add,hv,zero_add,map_smul]

/-- Paper: ADIV Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The canonical comparison on completed one-forms twisted by the dual
conormal is bijective on the marked Adams diagonal. -/
theorem comparison_bijective (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (comparison D) := by
  let := (completedResidue G p).toAlgebra
  exact (comparison_bijective_iff D hD).mpr fun h hI _ => spansModulo D hD h hI

end Masullo.ADIV.PrimeComparison.HodgeTateForms
