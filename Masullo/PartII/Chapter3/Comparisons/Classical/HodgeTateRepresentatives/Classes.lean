module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateRepresentatives.Symbols
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.Criterion
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32 (Complete II.3.8.3.1, p. 209).
Transfer cycles and boundaries by the reduced ordered quasi-isomorphism.
Both the spanning and the relation tests are equivalences. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex
open scoped TensorProduct Pointwise

universe u

section Classes

variable {S : Type u} [CommRing S]

private theorem short_classes {K Y : ShortComplex (ModuleCat.{u} S)} (g : K ⟶ Y)
    (hg : ShortComplex.QuasiIso g) :
    (∀ x, K.g x = 0 → g.τ₂ x ∈ LinearMap.range Y.f.hom → x ∈ LinearMap.range K.f.hom) ∧
    ∀ y, Y.g y = 0 → ∃ x, K.g x = 0 ∧ y - g.τ₂ x ∈ LinearMap.range Y.f.hom := by
  have lift (T : ShortComplex (ModuleCat.{u} S)) (x : T.X₂) (h : T.g x = 0) :
      ∃ a, T.iCycles a = x := by
    refine ⟨T.moduleCatCyclesIso.inv ⟨x,h⟩, ?_⟩
    rw [← ModuleCat.comp_apply, ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  have rep (T : ShortComplex (ModuleCat.{u} S)) (a : T.cycles) :
      T.homologyι (T.homologyπ a) = T.pOpcycles (T.iCycles a) :=
    ConcreteCategory.congr_hom T.homology_π_ι a
  let f := ShortComplex.homologyMap g
  have act (a : K.cycles) :
      Y.homologyι (f (K.homologyπ a)) = Y.pOpcycles (g.τ₂ (K.iCycles a)) :=
    ConcreteCategory.congr_hom (ShortComplex.π_homologyMap_ι g) a
  have h : Function.Bijective f :=
    (ConcreteCategory.isIso_iff_bijective _).mp ((ShortComplex.quasiIso_iff g).mp hg)
  constructor
  · intro x hx
    obtain ⟨a,rfl⟩ := lift K x hx
    rw [← Y.moduleCat_pOpcycles_eq_zero_iff, ← act, ← K.moduleCat_pOpcycles_eq_zero_iff,
      ← rep, map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).mp inferInstance),
      map_eq_zero_iff _ h.injective]
    exact fun ha => (congrArg K.homologyι ha).trans (map_zero K.homologyι.hom)
  intro y hy
  obtain ⟨b,rfl⟩ := lift Y y hy
  obtain ⟨a,ha⟩ := h.surjective (Y.homologyπ b)
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective K.homologyπ).mp inferInstance a
  refine ⟨K.iCycles a, ConcreteCategory.congr_hom K.iCycles_g a, ?_⟩
  rw [← Y.moduleCat_pOpcycles_eq_iff, ← act, ha, rep]

variable {K Y : CochainComplex (ModuleCat.{u} S) ℕ} (g : K ⟶ Y) (n : ℕ)

local notation:max "bnd" T:arg =>
  LinearMap.range (ModuleCat.Hom.hom (HomologicalComplex.d T n (n+1)))

private theorem classes (hg : QuasiIso g) :
    (∀ x, K.d (n+1) (n+2) x = 0 → g.f (n+1) x ∈ bnd Y → x ∈ bnd K) ∧
    ∀ y, Y.d (n+1) (n+2) y = 0 →
      ∃ x, K.d (n+1) (n+2) x = 0 ∧ y - g.f (n+1) x ∈ bnd Y := by
  have h := (quasiIso_iff g).mp hg (n+1)
  rw [quasiIsoAt_iff' g n (n+1) (n+2) (ComplexShape.up ℕ |>.prev_eq' rfl) (by simp)] at h
  exact short_classes _ h

variable {U T H : Type u} [AddCommGroup U] [AddCommGroup T] [AddCommGroup H]
    (a : U ≃+ K.X n) (e : T ≃+ K.X (n+1)) (c : H ≃+ K.X (n+2))
    (d : U →+ T) (δ : T →+ H) {I : Type u}
    (z : I → T) (w : I → Y.X (n+1))

private theorem transfer (hg : QuasiIso g)
    (hd : ∀ x, e (d x) = K.d n (n+1) (a x))
    (hδ : ∀ x, c (δ x) = K.d (n+1) (n+2) (e x))
    (hz : ∀ i, δ (z i) = 0) (hw : ∀ i, g.f (n+1) (e (z i)) = w i) :
    ((∀ x, δ x = 0 → ∃ i y, x = z i + d y) ↔
      ∀ x, Y.d (n+1) (n+2) x = 0 → ∃ i y, x = w i + Y.d n (n+1) y) ∧
    ∀ i, (∃ y, z i = d y) ↔ ∃ y, w i = Y.d n (n+1) y := by
  obtain ⟨hinj,hsur⟩ := classes g n hg
  let f : T →+ Y.X (n+1) := (g.f (n+1)).hom.toAddMonoidHom.comp e.toAddMonoidHom
  have hc (x : T) : δ x = 0 ↔ K.d (n+1) (n+2) (e x) = 0 := by
    rw [← hδ, map_eq_zero_iff _ c.injective]
  have he (x : T) (hx : δ x = 0) : (∃ y, x = d y) ↔ ∃ y, f x = Y.d n (n+1) y := by
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨g.f n (a y), ?_⟩
      change g.f (n+1) (e (d y)) = _
      rw [hd]
      exact (ConcreteCategory.congr_hom (g.comm n (n+1)) (a y)).symm
    rintro ⟨y,hy⟩
    obtain ⟨v,hv⟩ := hinj _ ((hc x).mp hx) ⟨y,hy.symm⟩
    obtain ⟨u,rfl⟩ := a.surjective v
    exact ⟨u,e.injective (hv.symm.trans (hd u).symm)⟩
  have h (i : I) : f (z i) = w i := hw i
  refine ⟨?_,fun i => by rw [← h]; exact he _ (hz i)⟩
  constructor
  · intro hspan y hy
    obtain ⟨x,hx,v,hv⟩ := hsur y hy
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨i,u,rfl⟩ := hspan x ((hc x).mpr hx)
    obtain ⟨b,hb⟩ := (he (d u) (by
      have := (hc _).mpr hx
      rwa [map_add,hz,zero_add] at this)).mp ⟨u,rfl⟩
    change Y.d n (n+1) v = y - f (z i + d u) at hv
    refine ⟨i,b+v,?_⟩
    rw [map_add,h,hb] at hv
    rw [map_add, ← add_assoc, ← sub_eq_iff_eq_add', hv]
  intro hspan x hx
  have hfx : Y.d (n+1) (n+2) (f x) = 0 :=
    (ConcreteCategory.congr_hom (g.comm (n+1) (n+2)) (e x)).trans
      ((congrArg (g.f (n+2)) ((hc x).mp hx)).trans (map_zero (g.f (n+2)).hom))
  obtain ⟨i,y,hy⟩ := hspan _ hfx
  obtain ⟨v,hv⟩ := (he (x - z i) (by rw [map_sub,hx,hz,sub_self])).mpr
    ⟨y,by rw [map_sub,h,hy,add_sub_cancel_left]⟩
  exact ⟨i,v,sub_eq_iff_eq_add'.mp hv⟩

end Classes

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {p : Nat.Primes}
    (N : Normalization G) (Z : CrystallineFibre G R p) (V : Chart G R)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "L" => TensorProduct A₀ S R
local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "Ω" => KaehlerDifferential S L
local notation "Term" n:arg => B × List V.generators × (Fin n → V.generators)
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (p.val : S)) (ComplexShape.up ℕ)
local notation "Y" => Functor.obj red ΩL
local notation "F" => CategoryTheory.Functor.map red (crystallineOrdinaryForms N Z V)
local notation:max "π" n:arg => Submodule.mkQ ((p.val : S) • (⊤ : Submodule S (⋀[L]^n Ω)))
local notation:max "z" n:arg => pdSymbol V Z n
variable (p) in
/-- The residue of the explicit wedge in the reduced cochain complex. -/
@[expose] def reducedCartierRepresentative (n : ℕ) (s : Term n) :
    letI := (ρ).toAlgebra
    (Y).X n := by
  let := (ρ).toAlgebra
  exact π n (cartierRepresentative p V n s)

local notation:max "w" n:arg => reducedCartierRepresentative p V n
local notation:max "d" n:arg => pdDifferential V Z n

include N in
/-- Each term of the symbol sum is closed on the toric fibre. The
normalization supplies the marked diagonal needed by the cocycle lemma. -/
theorem pdSymbol_sum_closed (n : ℕ) (l : List (Term n)) :
    d n (l.map (z n)).sum = 0 := by
  obtain ⟨_,D,_,hD⟩ := resolutions_exist N V p
  induction l with
  | nil => exact map_zero _
  | cons s l ih =>
    rw [List.map_cons, List.sum_cons, map_add, pdSymbol_closed D Z hD, ih, zero_add]

include N in
private theorem symbol_tests (n : ℕ) :
    letI := (ρ).toAlgebra
    (PDSpans V Z n ↔ ∀ y, (Y).d (n+1) (n+2) y = 0 →
      ∃ (l : List (Term (n+1))), ∃ b, y = (l.map (w (n+1))).sum + (Y).d n (n+1) b) ∧
    ∀ l : List (Term (n+1)),
      (∃ b, (l.map (z (n+1))).sum = d n b) ↔
        ∃ b, (l.map (w (n+1))).sum = (Y).d n (n+1) b := by
  let := (ρ).toAlgebra
  let r (l : List (Term (n+1))) : (Y).X (n+1) := (l.map (w (n+1))).sum
  refine transfer (F) n (pdReductionEquiv N Z V n) (pdReductionEquiv N Z V (n+1))
    (pdReductionEquiv N Z V (n+2)) (d n) (d (n+1)) (fun l => (l.map (z (n+1))).sum) r
    (crystallineOrdinaryForms_reduced_quasiIso N Z V)
    (pdReductionEquiv_d N Z V n) (pdReductionEquiv_d N Z V (n+1))
    (pdSymbol_sum_closed N Z V (n+1)) ?_
  let t := ((F).f (n+1)).hom.toAddMonoidHom.comp
    (pdReductionEquiv N Z V (n+1)).toAddMonoidHom
  have ht (s : Term (n+1)) : t (z (n+1) s) = w (n+1) s :=
    crystallineOrdinaryForms_pdSymbol N Z V _ s
  intro l
  change t (l.map (z (n+1))).sum = r l
  rw [map_list_sum, List.map_map]
  exact congrArg (fun f => (l.map f).sum) (funext ht)

include N in
/-- Generation of the reduced de Rham cohomology by the displayed
Cartier forms is equivalent to the original PD spanning condition. -/
theorem pdSpans_iff_reduced_cartier (n : ℕ) :
    letI := (ρ).toAlgebra
    PDSpans V Z n ↔ ∀ y, (Y).d (n+1) (n+2) y = 0 →
      ∃ (l : List (Term (n+1))), ∃ b, y = (l.map (w (n+1))).sum + (Y).d n (n+1) b := by
  let := (ρ).toAlgebra
  exact (symbol_tests N Z V n).1

include N in
/-- A list of symbols is a PD boundary exactly when its sum of
Cartier forms is a boundary in the reduced de Rham complex. -/
theorem pdSymbol_boundary_iff_reduced_cartier (n : ℕ) (l : List (Term (n+1))) :
    letI := (ρ).toAlgebra
    (∃ b, (l.map (z (n+1))).sum = d n b) ↔
      ∃ b, (l.map (w (n+1))).sum = (Y).d n (n+1) b := by
  let := (ρ).toAlgebra
  exact (symbol_tests N Z V n).2 l

include N Z in
/-- All the displayed representatives are cocycles after reduction, in
particular for the degree-zero symbol and for the prime two. -/
theorem reducedCartierRepresentative_closed (n : ℕ) (s : Term n) :
    letI := (ρ).toAlgebra
    (Y).d n (n+1) (w n s) = 0 := by
  let := (ρ).toAlgebra
  have h : d n (z n s) = 0 := by
    simpa only [List.map_singleton, List.sum_singleton] using pdSymbol_sum_closed N Z V n [s]
  have he : (F).f n (pdReductionEquiv N Z V n (z n s)) = w n s :=
    crystallineOrdinaryForms_pdSymbol N Z V n s
  rw [← he]
  refine (ConcreteCategory.congr_hom ((F).comm n (n+1)) _).trans ?_
  have hz := (pdReductionEquiv_d N Z V n (z n s)).symm.trans
    ((congrArg (pdReductionEquiv N Z V (n+1)) h).trans (map_zero _))
  exact (congrArg ((F).f (n+1)) hz).trans (map_zero ((F).f (n+1)).hom)

local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "j" => RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B)
local notation:max "Alg" n:arg => C ⊗[A₀] (⋀[R]^n (KaehlerDifferential A₀ R))

include N in
/-- The independence test can be made entirely on the reduced de Rham
complex. The algebraic form on the Adams base is unchanged. -/
theorem pdIndependent_iff_reduced_cartier (h : A) (n : ℕ) :
    letI := (ρ).toAlgebra
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    PDIndependent V Z h n ↔ ∀ (l : List (Term (n+1))) (b : (Y).X n),
      (l.map (w (n+1))).sum = (Y).d n (n+1) b →
        ∃ u : Alg (n+1), (l.map (algebraicSymbol V p (n+1))).sum = j h • u := by
  let := (ρ).toAlgebra
  let : Algebra A₀ C := (completedResidue G p).toAlgebra
  constructor
  · intro hI l b hb
    obtain ⟨a,ha⟩ := (pdSymbol_boundary_iff_reduced_cartier N Z V n l).mpr ⟨b,hb⟩
    exact hI l a ha
  intro hI l a ha
  obtain ⟨b,hb⟩ := (pdSymbol_boundary_iff_reduced_cartier N Z V n l).mp ⟨a,ha⟩
  exact hI l b hb

end Masullo.ADIV.PrimeComparison.HodgeTateCup
