module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Generators for the base change of differential forms and their values
in cochains modulo boundaries. A term consists of a scalar in B, a word
of chart generators for the coefficient, and an ordered tuple for the wedge. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex HodgeTateForms
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Approximation

variable {S M : Type u} [CommRing S] [AddCommGroup M] [Module S M] {s a : S}

/-- Reduction modulo a divisor of the completion parameter sees only
the original module, even without any finiteness assumption. -/
theorem of_divisible_iff (ha : a ∣ s) (x : M) :
    (∃ z, AdicCompletion.of (Ideal.span {s}) M x = a • z) ↔ ∃ y, x = a • y := by
  refine ⟨?_, fun ⟨y,hy⟩ => ⟨_,by rw [hy,map_smul]⟩⟩
  rintro ⟨z,hz⟩
  let I := Ideal.span {s}
  obtain ⟨w,hw⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I M 1 z)
  have hx : x - a • w ∈ (I ^ 1 • ⊤ : Submodule S M) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (I ^ 1 • (⊤ : Submodule S M)).mkQ (x - a • w) = 0
    rw [map_sub, map_smul, hw, ← AdicCompletion.eval_of, hz, map_smul, sub_self]
  rw [pow_one] at hx
  have h : x - a • w ∈ (Ideal.span {a} • ⊤ : Submodule S M) :=
    Submodule.smul_mono_left (Ideal.span_singleton_le_span_singleton.mpr ha) hx
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨v,_,hv⟩ := h
  exact ⟨v + w,by rw [smul_add, hv, sub_add_cancel]⟩

end Approximation

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "j" => RingHom.comp π (algebraMap A B)
local notation "r" => pullbackCoordinate G R p
local notation "E" => D.algebras ⋙ cartierFibre J
local notation "K" => Functor.obj (affineCochains C) E
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation "Q" n:arg => (U n) ⧸ Ideal.map (algebraMap B (U n)) J
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "P" => Ideal.span {(p.val : C)}
local notation "Ω" => KaehlerDifferential A₀ R
local notation "F" n:arg => C ⊗[A₀] (⋀[R]^n Ω)
local notation "W" n:arg => AdicCompletion P (F n)

local notation "Term" n:arg => B × List V.generators × (Fin n → V.generators)
local notation "dₚ" => algebraMap A B (N.d p)
local notation:max "prodR" l:arg => List.prod (List.map (fun i : V.generators => i.val) l)

variable (V p) in
/-- A monomial times a wedge of coordinate differentials, before completion.
The scalar uses the Cartier quotient and the tensor product uses the Adams map. -/
@[expose] def algebraicSymbol (n : ℕ) (s : Term n) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    F n :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  π s.1 ⊗ₜ[A₀] (prodR s.2.1 • exteriorPower.ιMulti R n
    (fun i => KaehlerDifferential.D A₀ R (s.2.2 i).val))

local notation:max "φ" n:arg => algebraicSymbol V p n

section Generation

variable (V)

private theorem differentials_span :
    Submodule.span R (Set.range (fun i : V.generators =>
      KaehlerDifferential.D A₀ R i.val)) = ⊤ := by
  apply top_le_iff.mp
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ Algebra.adjoin A₀ (V.generators : Set R) := V.generate.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  | algebraMap c => rw [Derivation.map_algebraMap]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)

private theorem word_of_mem {x : R} (hx : x ∈ Submonoid.closure (V.generators : Set R)) :
    ∃ l : List V.generators, prodR l = x := by
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact ⟨[⟨x,hx⟩],by rw [List.map_singleton,List.prod_singleton]⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨m',rfl⟩ := hy
    exact ⟨l ++ m',by rw [List.map_append,List.prod_append]⟩

variable (p)

private theorem coefficient_span (n : ℕ) (v : Fin n → V.generators) (t : R) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ c : C, ∃ l : List (Term n), (l.map (φ n)).sum = c ⊗ₜ[A₀]
      (t • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (v i).val)) := by
  let := (completedResidue G p).toAlgebra
  have ht : t ∈ Submodule.span A₀ (Submonoid.closure (V.generators : Set R) : Set R) := by
    rw [← Algebra.adjoin_eq_span, V.generate]
    trivial
  induction ht using Submodule.span_induction with
  | mem t ht =>
    intro c
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨l,rfl⟩ := word_of_mem V ht
    exact ⟨[(b,l,v)],by rw [List.map_singleton,List.sum_singleton]; rfl⟩
  | zero => intro c; exact ⟨[],by rw [zero_smul, TensorProduct.tmul_zero]; rfl⟩
  | add x y _ _ hx hy =>
    intro c
    obtain ⟨l,hl⟩ := hx c
    obtain ⟨s,hs⟩ := hy c
    exact ⟨l ++ s,by rw [List.map_append,List.sum_append,hl,hs,add_smul,TensorProduct.tmul_add]⟩
  | smul a t _ ht =>
    intro c
    rw [smul_assoc, ← TensorProduct.smul_tmul]
    exact ht _

/-- Every form in the ordinary base change is a finite sum of the displayed
terms, even if the chosen chart generators satisfy relations. -/
theorem algebraicSymbol_sum (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ x : F n, ∃ l : List (Term n), (l.map (φ n)).sum = x := by
  let := (completedResidue G p).toAlgebra
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨l,hl⟩ := hx
    obtain ⟨s,hs⟩ := hy
    exact ⟨l ++ s,by rw [List.map_append,List.sum_append,hl,hs]⟩
  | tmul c w =>
    have hw : w ∈ Submodule.span R (exteriorPower.ιMulti R n ''
        {a | Set.range a ⊆ Set.range (fun i : V.generators =>
          KaehlerDifferential.D A₀ R i.val)}) := by
      rw [exteriorPower.ιMulti_span_of_span _ _ _ (differentials_span V)]
      trivial
    suffices ∀ t : R, ∃ l : List (Term n), (l.map (φ n)).sum = c ⊗ₜ[A₀] (t • w) by
      simpa only [one_smul] using this 1
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      choose v hv using fun i => ha (Set.mem_range_self i)
      rw [← funext hv]
      exact fun t => coefficient_span V p n v t c
    | zero => intro t; exact ⟨[], by rw [smul_zero, TensorProduct.tmul_zero]; rfl⟩
    | add x y _ _ hx hy =>
      intro t
      obtain ⟨l,hl⟩ := hx t
      obtain ⟨s,hs⟩ := hy t
      exact ⟨l ++ s,by rw [List.map_append,List.sum_append,hl,hs,smul_add,TensorProduct.tmul_add]⟩
    | smul a w _ hw => intro t; rw [smul_smul]; exact hw _

include N in
/-- The same generators span the completed source modulo the image of
the normalization parameter, since that image divides p in C. -/
theorem approximate_symbols (h : A) (hI : G.I = Ideal.span {h}) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ x : W n, ∃ (l : List (Term n)) (y : W n),
      x = AdicCompletion.of P _ (l.map (φ n)).sum + j h • y := by
  let := (completedResidue G p).toAlgebra
  intro x
  obtain ⟨u,w,hw⟩ := approximate (p.val : C) x 1
  obtain ⟨l,rfl⟩ := algebraicSymbol_sum V p n u
  obtain ⟨s,hs⟩ := (parameter_dvd (N := N) (p := p) h hI).1
  rw [pow_one] at hw
  have hw := hw.trans ((congrArg (· • w) hs).trans (mul_smul _ _ _))
  exact ⟨l,s • w,sub_eq_iff_eq_add'.mp hw⟩

end Generation

section Representatives

/-- A representative of a term with the chosen divided differences on
the consecutive edges. -/
@[expose] def edgeSymbol (b : V.generators → U 1) (n : ℕ) (s : Term n) : Q n :=
  let t : Q n := (m n) (r (prodR s.2.1))
  let z : Q n := edges E n (fun i => red 1 (b (s.2.2 i)))
  π s.1 • (t * z)

/-- The cochain formula for the completed sum of the displayed terms,
in the basis obtained by contracting the dual conormal power. -/
theorem continuous_sum_edges (hD : D.IsAdamsDiagonal) (b : V.generators → U 1)
    (hb : ∀ i, diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) =
      algebraMap B (U 1) dₚ * b i) (n : ℕ) (l : List (Term n)) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (K).homologyι n (continuous D hD n (AdicCompletion.of P _ (l.map (φ n)).sum)) =
      (K).pOpcycles n (l.map (edgeSymbol D b n)).sum := by
  let := (completedResidue G p).toAlgebra
  have val (s : Term n) :
      (K).homologyι n (continuous D hD n (AdicCompletion.of P _ (φ n s))) =
        (K).pOpcycles n (edgeSymbol D b n s) := by
    obtain ⟨a,t,v⟩ := s
    let x := fun i => (v i).val
    have he := comparison_edges D hD n (prodR t) x
      (fun i => D.lift ⦋0⦌ (0,v i)) (b ∘ v)
      (fun i => D.residue ⦋0⦌ (0,v i)) (fun i => hb (v i))
    rw [comparison_tmul, LinearEquiv.apply_symm_apply, one_smul] at he
    let w := prodR t • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (x i))
    have hφ : φ n (a,t,v) = π a • ((1 : C) ⊗ₜ[A₀] w) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    rw [hφ,map_smul,map_smul,map_smul]
    refine (congrArg (π a • ·) he).trans ?_
    exact (map_smul (project E n) (π a) _).symm
  induction l with
  | nil => erw [List.map_nil,List.sum_nil,List.map_nil,List.sum_nil,map_zero,map_zero,map_zero]
  | cons s l ih =>
    erw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      map_add,map_add,map_add,map_add,val,ih]

end Representatives

end Masullo.ADIV.PrimeComparison.HodgeTateCup
