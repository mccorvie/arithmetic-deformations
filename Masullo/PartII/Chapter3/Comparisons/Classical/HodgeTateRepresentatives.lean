module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateRepresentatives.Classes
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateRepresentatives.BaseChange
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateRepresentatives.Edges

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32 (`thm:p-ht`), Complete,
Theorem II.3.8.3.1, p. 209 (`2:thm:p-ht`).

* `crystallineOrdinaryForms_increments` and `crystallineOrdinaryForms_pdSymbol`
  compute the integral product and the image of the symbol modulo p.
* `pdSpans_iff_reduced_cartier` and `pdIndependent_iff_reduced_cartier`
  are the tests in the reduction of the lift's de Rham complex.
* The tests below work on the smooth algebra over S/p itself. In the
  spanning test the coefficients may be arbitrary elements of S/p. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory
open scoped TensorProduct

universe u

section Wedges

variable (k : Type u) [CommRing k] {T : Type u} [CommRing T] [Algebra k T]
    (p : ℕ) {ι : Type u} (v : ι → T)

/-- A Cartier wedge on an algebra equipped with a family of coordinates.
Its first component is any base coefficient. -/
@[expose] def cartierWedge (n : ℕ) (s : k × List ι × (Fin n → ι)) :
    ⋀[T]^n Ω[T⁄k] :=
  (algebraMap k T s.1 * (s.2.1.map (fun t => v t ^ p)).prod) •
    exteriorPower.ιMulti T n
      (fun i => v (s.2.2 i) ^ (p-1) • KaehlerDifferential.D k T (v (s.2.2 i)))

/-- The de Rham generation statement in degree n+1 over a base of
characteristic p, expressed without any choice of lifts. -/
@[expose] def CartierSpans (n : ℕ) : Prop :=
  ∀ ω : ⋀[T]^(n+1) Ω[T⁄k], KaehlerDifferential.deRhamDifferential (n+1) ω = 0 →
    ∃ (l : List (k × List ι × (Fin (n+1) → ι))) (b : ⋀[T]^n Ω[T⁄k]),
      ω = (l.map (cartierWedge k p v (n+1))).sum + KaehlerDifferential.deRhamDifferential n b

end Wedges

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {p : Nat.Primes}
    (N : Normalization G) (Z : CrystallineFibre G R p) (V : Chart G R)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "L" => TensorProduct A₀ S R
local notation "k" => S ⧸ Ideal.span {(p.val : S)}
local notation "T" => TensorProduct S k L
local notation "x" => (fun t : V.generators => (1 ⊗ₜ[A₀] t.val : L))
local notation "v" => (fun t : V.generators => (1 ⊗ₜ[S] x t : T))
local notation "Term" n:arg => B × List V.generators × (Fin n → V.generators)
local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (p.val : S)) (ComplexShape.up ℕ)
local notation "Y" => Functor.obj red ΩL
local notation:max "w" n:arg => reducedCartierRepresentative p V n
local notation:max "e" n:arg => cartierFormsEquiv S L p.val T n
local notation:max "δ" n:arg => KaehlerDifferential.deRhamDifferential (A := k) («B» := T) n
local notation "c" => RingHom.comp (Ideal.Quotient.mk (Ideal.span {(p.val : S)}))
  (Ideal.Quotient.mk IB)
local notation:max "res" n:arg => (fun s : Term n => (c (Prod.fst s), Prod.snd s))
local notation:max "u₀" n:arg => cartierWedge k p.val v n

/-- On the ordinary special fibre the same representative is the
explicit Cartier wedge with coefficient B → S → S/p. -/
theorem cartierFormsEquiv_representative (n : ℕ) (s : Term n) :
    letI := (ρ).toAlgebra
    e n (w n s) = u₀ n (res n s) := by
  let := (ρ).toAlgebra
  let a := algebraMap S L (Ideal.Quotient.mk IB s.1) *
    (s.2.1.map (fun t => x t ^ p.val)).prod
  refine (cartierFormsEquiv_wedge S L p.val T n a (fun i => x (s.2.2 i))).trans ?_
  have hc (z : S) : algebraMap L T (algebraMap S L z) =
      algebraMap k T (algebraMap S k z) :=
    (IsScalarTower.algebraMap_apply S L T z).symm.trans
      (IsScalarTower.algebraMap_apply S k T z)
  dsimp only [a, cartierWedge]
  rw [map_mul, hc, map_list_prod, List.map_map]
  simp only [Function.comp_def, map_pow]
  rfl

private theorem res_surjective (n : ℕ) : Function.Surjective (res n) := by
  rintro ⟨b,t⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨(a,t),rfl⟩

private theorem representative_sum (n : ℕ) (l : List (Term n)) :
    letI := (ρ).toAlgebra
    e n (l.map (w n)).sum = ((l.map (res n)).map (u₀ n)).sum := by
  let := (ρ).toAlgebra
  rw [map_list_sum, List.map_map, List.map_map]
  exact congrArg (fun f => (l.map f).sum) (funext (cartierFormsEquiv_representative V n))

include N in
/-- In every positive degree the PD spanning condition is equivalent
to ordinary Cartier spanning on the smooth base change to S/p. -/
theorem pdSpans_iff_cartier (n : ℕ) :
    letI := (ρ).toAlgebra
    PDSpans V Z n ↔ CartierSpans k p.val v n := by
  let := (ρ).toAlgebra
  rw [pdSpans_iff_reduced_cartier N Z V n]
  have hd := cartierFormsEquiv_d S L p.val T
  constructor
  · intro h ω hω
    obtain ⟨y,rfl⟩ := (e (n+1)).surjective ω
    obtain ⟨l,b,hb⟩ := h y ((e (n+2)).injective ((hd (n+1) y).trans
      (hω.trans (map_zero _).symm)))
    exact ⟨l.map (res (n+1)), e n b, by rw [hb, map_add, representative_sum, hd]⟩
  intro h y hy
  obtain ⟨l,b,hb⟩ := h (e (n+1) y)
    ((hd (n+1) y).symm.trans ((congrArg (e (n+2)) hy).trans (map_zero _)))
  obtain ⟨l,rfl⟩ := (List.map_surjective_iff.mpr (res_surjective (p := p) V (n+1))) l
  obtain ⟨b,rfl⟩ := (e n).surjective b
  exact ⟨l,b,(e (n+1)).injective (by rw [map_add, representative_sum, hd, hb])⟩

include N in
/-- Cartier generation on the ordinary smooth fibre gives spanning by
symbols in the toric PD envelopes of the original chart. -/
theorem pdSpans_of_cartier (n : ℕ) :
    letI := (ρ).toAlgebra
    CartierSpans k p.val v n → PDSpans V Z n := by
  let := (ρ).toAlgebra
  exact (pdSpans_iff_cartier N Z V n).mpr

variable (p) in
/-- The input for a smooth-algebra generation theorem. The coefficient
ring kills p, and the specified coordinates generate the smooth fibre. -/
theorem cartierFibre_coordinates :
    letI := (ρ).toAlgebra
    (p.val : k) = 0 ∧ Algebra.Smooth k T ∧ Algebra.adjoin k (Set.range v) = ⊤ := by
  let := (ρ).toAlgebra
  have hs := crystallineLift_smooth p V
  have hgen : Algebra.adjoin S (Set.range x) = ⊤ := by
    have h : Set.range x = ((1 : S) ⊗ₜ[A₀] ·) '' (V.generators : Set R) := by
      ext a
      exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, ha⟩ => ⟨⟨t, ht⟩, ha⟩⟩
    rw [h]
    exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ V.generate
  refine ⟨?_,inferInstance,?_⟩
  · exact (map_natCast (Ideal.Quotient.mk (Ideal.span {(p.val : S)})) _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have h : Set.range v = ((1 : k) ⊗ₜ[S] ·) '' Set.range x := by
    rw [← Set.range_comp]
    rfl
  rw [h]
  exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hgen

include N in
/-- The boundary test on the special fibre of the ordinary lift.
It applies to any finite list with its original coefficients in B. -/
theorem pdSymbol_boundary_iff_cartier (n : ℕ) (l : List (Term (n+1))) :
    letI := (ρ).toAlgebra
    (∃ a, (l.map (pdSymbol V Z (n+1))).sum = pdDifferential V Z n a) ↔
      ∃ b, ((l.map (res (n+1))).map (u₀ (n+1))).sum = δ n b := by
  let := (ρ).toAlgebra
  rw [pdSymbol_boundary_iff_reduced_cartier N Z V n l, ← representative_sum]
  have hd := cartierFormsEquiv_d S L p.val T n
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨e n a, by rw [ha, hd]⟩
  rintro ⟨b,hb⟩
  obtain ⟨a,rfl⟩ := (e n).surjective b
  exact ⟨a, (e (n+1)).injective (hb.trans (hd a).symm)⟩

local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "j" => RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B)
local notation:max "Alg" n:arg => C ⊗[A₀] (⋀[R]^n (KaehlerDifferential A₀ R))

include N in
/-- Testing all de Rham relations on the ordinary fibre gives exactly
the original independence test over the Adams base. -/
theorem pdIndependent_iff_cartier (h : A) (n : ℕ) :
    letI := (ρ).toAlgebra
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    PDIndependent V Z h n ↔ ∀ (l : List (Term (n+1))) (b : ⋀[T]^n Ω[T⁄k]),
      ((l.map (res (n+1))).map (u₀ (n+1))).sum = δ n b →
        ∃ u : Alg (n+1), (l.map (algebraicSymbol V p (n+1))).sum = j h • u := by
  let := (ρ).toAlgebra
  let : Algebra A₀ C := (completedResidue G p).toAlgebra
  constructor
  · intro hI l b hb
    obtain ⟨a,ha⟩ := (pdSymbol_boundary_iff_cartier N Z V n l).mpr ⟨b,hb⟩
    exact hI l a ha
  intro hI l a ha
  obtain ⟨b,hb⟩ := (pdSymbol_boundary_iff_cartier N Z V n l).mp ⟨a,ha⟩
  exact hI l b hb

end Masullo.ADIV.PrimeComparison.HodgeTateCup
