module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.Cochains
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.PD
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.Reduction

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The two PD tests are exactly spanning and independence for the
termwise reduction of the comparison. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex HodgeTateForms
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Transport

variable {S : Type u} [CommRing S] (K : CochainComplex (ModuleCat.{u} S) ℕ)
    (a : S) (n : ℕ) {L M T : Type u} [AddCommGroup L] [AddCommGroup M]
    [AddCommGroup T] [Module S M]
local notation "π" => ModuleCat.Hom.hom (K.pOpcycles (n+1))
local notation "ι" => ModuleCat.Hom.hom (K.homologyι (n+1))
local notation "d" => ModuleCat.Hom.hom (K.d n (n+1))
local notation "d'" => ModuleCat.Hom.hom (K.d (n+1) (n+2))

private theorem congr_mod_boundary (r : K.X n →+ L) (s : K.X (n+1) →+ T)
    (δ : L →+ T) (hr : Function.Surjective r)
    (hs : ∀ x, s x = 0 ↔ ∃ y, x = a • y)
    (hd : ∀ x, s (d x) = δ (r x)) (x w : K.X (n+1)) :
    (∃ y, s x = s w + δ y) ↔ ∃ v, π x = π w + a • π v := by
  have exactness : Function.Exact (d) (π) := by
    let t := ShortComplex.mk _ _ (K.d_pOpcycles n (n+1))
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (t.exact_of_g_is_cokernel (K.opcyclesIsCokernel n (n+1) (ComplexShape.prev_eq' _ rfl)))
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := hr y
    obtain ⟨v,hv⟩ := (hs (x - w - d z)).mp (by
      rw [map_sub,map_sub,hd,hy,add_sub_cancel_left,sub_self])
    have hz := (exactness _).mpr ⟨z,rfl⟩
    have he := congrArg (π) hv
    rw [map_sub,map_sub,hz,sub_zero,map_smul] at he
    exact ⟨v,sub_eq_iff_eq_add'.mp he⟩
  rintro ⟨v,hv⟩
  obtain ⟨z,hz⟩ := (exactness (x - w - a • v)).mp
    (by rw [map_sub,map_sub,map_smul,hv,add_sub_cancel_left,sub_self])
  refine ⟨r z,?_⟩
  rw [← hd,hz,map_sub,map_sub,(hs _).mpr ⟨v,rfl⟩,sub_zero,add_sub_cancel]

variable {U : Type u} (f : M →ₗ[S] K.homology (n+1)) (s : K.X (n+1) →+ T)
    (δ : L →+ T) (u : U → M) (z : U → T)

private theorem span_test {T' : Type u} [AddCommGroup T'] (δ' : T →+ T')
    (hs : Function.Surjective s)
    (hd : ∀ x, δ' (s x) = 0 ↔ ∃ y, d' x = a • y)
    (hu : ∀ b, ∃ i v, b = u i + a • v)
    (hz : ∀ x i, (∃ y, s x = z i + δ y) ↔ ∃ v, π x = ι (f (u i)) + a • π v) :
    SpansClosed K a (n+1) f ↔ ∀ t, δ' t = 0 → ∃ i y, t = z i + δ y := by
  constructor
  · intro h t ht
    obtain ⟨x,rfl⟩ := hs t
    obtain ⟨y,hy⟩ := (hd x).mp ht
    obtain ⟨b,w,hw⟩ := h x y hy
    obtain ⟨i,v,rfl⟩ := hu b
    obtain ⟨q,hq⟩ := (ModuleCat.epi_iff_surjective (K.pOpcycles (n+1))).mp
      inferInstance (ι (f v))
    refine ⟨i,(hz x i).mpr ⟨q+w,?_⟩⟩
    change π q = _ at hq
    rw [hw,map_add,map_smul,map_add,map_smul,map_add,hq,smul_add,add_assoc]
  intro h x y hx
  obtain ⟨i,hi⟩ := h (s x) ((hd x).mpr ⟨y,hx⟩)
  exact ⟨u i,(hz x i).mp hi⟩

private theorem independent_test
    (hu : ∀ b, ∃ i v, b = u i + a • v)
    (hz : ∀ i, (∃ y, z i = δ y) ↔ ∃ v, ι (f (u i)) = a • π v) :
    IndependentClosed K a (n+1) f ↔ ∀ i y, z i = δ y → ∃ v, u i = a • v := by
  constructor
  · intro h i y hy
    obtain ⟨v,hv⟩ := (hz i).mp ⟨y,hy⟩
    exact h _ v hv
  intro h b w hw
  obtain ⟨i,v,rfl⟩ := hu b
  obtain ⟨q,hq⟩ := (ModuleCat.epi_iff_surjective (K.pOpcycles (n+1))).mp
    inferInstance (ι (f v))
  change π q = _ at hq
  rw [map_add,map_smul,map_add,map_smul] at hw
  obtain ⟨y,hy⟩ := (hz i).mpr ⟨w-q,by rw [map_sub,hq,smul_sub,← hw,add_sub_cancel_right]⟩
  obtain ⟨t,ht⟩ := h i y hy
  exact ⟨t+v,by rw [ht,smul_add]⟩

end Transport

open Crystalline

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
local notation "E" => D.algebras ⋙ cartierFibre J
local notation "K" => Functor.obj (affineCochains C) E
local notation "P" => Ideal.span {(p.val : C)}

local notation "Term" n:arg => B × List V.generators × (Fin n → V.generators)
local notation:max "φ" n:arg => algebraicSymbol V p n

variable (Z : CrystallineFibre G R p)

local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "env" n:arg => CrystallineFibre.envelope Z (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "PD" n:arg => DividedPowerEnvelope.object (env n)
local notation "T" n:arg => DividedPowerRing.carrier (PD n)
local notation:max "bar" n:arg => (T n) ⧸ pI (T n)

local notation:max "fd" n:arg => pdDifferential V Z n
local notation:max "pr" n:arg => ModuleCat.Hom.hom (pOpcycles (K) n)
local notation:max "ι" n:arg => ModuleCat.Hom.hom (homologyι (K) n)

section Relations

include N in
private theorem parameter_exists : ∃ h : A, G.I = Ideal.span {h} := by
  rcases N.principal with e | ⟨h,_,e⟩
  · exact ⟨0,e.trans Ideal.span_singleton_zero.symm⟩
  exact ⟨h,e⟩

/-- On the closed fibre of the marked diagonal the PD differential squares to zero. -/
theorem pdDifferential_sq (hD : D.IsAdamsDiagonal) (n : ℕ) (x : bar n) :
    fd (n+1) (fd n x) = 0 := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨h,hI⟩ := parameter_exists (N := N)
  obtain ⟨k,hs,_,hd,_⟩ := reduce_symbols D Z hD h hI
  obtain ⟨w,rfl⟩ := hs n x
  refine (congrArg (fd (n+1)) (hd n w).symm).trans ((hd (n+1) _).symm.trans ?_)
  have he : (K).d (n+1) (n+2) ((K).d n (n+1) w) = 0 :=
    ConcreteCategory.congr_hom ((K).d_comp_d n (n+1) (n+2)) w
  exact (congrArg (k (n+2)) he).trans (map_zero _)

/-- Every product of consecutive coordinate increments with the displayed
coefficient is a PD cocycle. This includes products in characteristic two. -/
theorem pdSymbol_closed (hD : D.IsAdamsDiagonal) (n : ℕ) (s : Term n) :
    fd n (pdSymbol V Z n s) = 0 := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨h,hI⟩ := parameter_exists (N := N)
  obtain ⟨k,_,_,hd,hv⟩ := reduce_symbols D Z hD h hI
  obtain ⟨x,hx,hk⟩ := hv n [s]
  rw [List.map_singleton,List.sum_singleton] at hk
  have he := (homology_iff E n x).mp ⟨_,hx⟩
  rw [← hk,← hd]
  exact (congrArg (k (n+1)) ((affineCochains_d_apply E n x).trans he)).trans (map_zero _)

/-- Algebraic relations modulo the parameter already hold up to a PD
boundary. In particular, taking the second list empty gives the reverse
implication to the test in `PDIndependent`. -/
theorem pdSymbol_congr (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h})
    (n : ℕ) (l t : List (Term (n+1))) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (∃ z, (l.map (φ (n+1))).sum = (t.map (φ (n+1))).sum + j h • z) →
      ∃ y, (l.map (pdSymbol V Z (n+1))).sum =
        (t.map (pdSymbol V Z (n+1))).sum + fd n y := by
  let := (completedResidue G p).toAlgebra
  rintro ⟨z,hz⟩
  obtain ⟨k,hs,hk,hd,hv⟩ := reduce_symbols D Z hD h hI
  obtain ⟨x,hx,hx'⟩ := hv (n+1) l
  obtain ⟨w,hw,hw'⟩ := hv (n+1) t
  rw [← hx',← hw']
  let r (i : ℕ) : (K).X i →+ bar i := (k i).toAddMonoidHom
  apply (congr_mod_boundary (K) (j h) n (r n) (r (n+1)) (fd n)
    (hs n) (hk _) (hd n) x w).mpr
  obtain ⟨v,he⟩ := representative E (n+1) (continuous D hD (n+1) (AdicCompletion.of P _ z))
  refine ⟨v,?_⟩
  rw [hz,map_add,map_smul,map_add,map_smul] at hx
  change ι (n+1) (_ + j h • _) = pr (n+1) x at hx
  rw [map_add,map_smul] at hx
  exact hx.symm.trans (congrArg₂ (· + ·) hw (congrArg (j h • ·) he))

end Relations

/-- The exact closed-fibre tests in positive degree. The parameter h
belongs to A. Its image acts on cochains and on algebraic forms over C. -/
theorem closed_iff_pd (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h})
    (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (SpansClosed (K) (j h) (n+1) (continuous D hD (n+1)) ↔ PDSpans V Z n) ∧
    (IndependentClosed (K) (j h) (n+1) (continuous D hD (n+1)) ↔ PDIndependent V Z h n) := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨k,hs,hk,hd,hv⟩ := reduce_symbols D Z hD h hI
  let f := continuous D hD (n+1)
  let u (l : List (Term (n+1))) := AdicCompletion.of P _ (l.map (φ (n+1))).sum
  let z (l : List (Term (n+1))) := (l.map (pdSymbol V Z (n+1))).sum
  let r' (i : ℕ) : (K).X i →+ bar i := (k i).toAddMonoidHom
  have hc := congr_mod_boundary (K) (j h) n (r' n) (r' (n+1)) (fd n)
    (hs n) (hk _) (hd n)
  have hu : ∀ b, ∃ l v, b = u l + j h • v := approximate_symbols V p (N := N) h hI (n+1)
  constructor
  · apply (span_test (K) (j h) n f (r' (n+1)) (fd n) u z (fd (n+1)) (hs _) _ hu _)
    · intro x
      exact (iff_of_eq (congrArg (· = 0) (hd (n+1) x).symm)).trans (hk _ _)
    intro x l
    obtain ⟨w,hw,hw'⟩ := hv (n+1) l
    have he : ι (n+1) (f (u l)) = pr (n+1) w := hw
    have he' : r' (n+1) w = z l := hw'
    rw [he,← he']
    exact hc x w
  refine (independent_test (K) (j h) n f (fd n) u z hu ?_).trans ?_
  · intro l
    obtain ⟨w,hw,hw'⟩ := hv (n+1) l
    have he : ι (n+1) (f (u l)) = pr (n+1) w := hw
    have he' : r' (n+1) w = z l := hw'
    specialize hc w 0
    rw [he,← he']
    simpa only [map_zero,zero_add] using hc
  apply forall_congr'
  intro l
  apply forall_congr'
  intro y
  exact imp_congr Iff.rfl (of_divisible_iff
    (parameter_dvd (N := N) (p := p) h hI).1 (l.map (φ (n+1))).sum)

end Masullo.ADIV.PrimeComparison.HodgeTateCup
