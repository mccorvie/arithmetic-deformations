module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.Forms

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The oriented comparison in positive degree, expressed in the additive
quotient of the reduced cochains by the alternating boundaries. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory HodgeTateCup
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Fibre

variable {S : Type u} [CommRing S] (I : Ideal S) (E : CosimplicialObject (CommAlgCat.{u} S))
local notation "U" n:arg => E.obj ⦋n⦌
local notation "Q" n:arg => (U n) ⧸ I.map (algebraMap S (U n))
local notation:max "red" n:arg => Ideal.Quotient.mk (I.map (algebraMap S (U n)))
local notation "K" => Functor.obj (affineCochains (S ⧸ I)) (E ⋙ cartierFibre I)

/-- Transport a cohomology parametrization to the additive quotient, retaining
the projection formula for every reduced cochain, including products. -/
private theorem boundary_classes (j : ℕ) {M : Type u} [AddCommGroup M] [Module (S ⧸ I) M]
    (f : M →ₗ[S ⧸ I] (K).homology (j+1)) (hf : Function.Bijective f) :
    let boundaries := ((red (j+1)).toAddMonoidHom.comp (diagonalDifferential E j)).range
    let q := QuotientAddGroup.mk' boundaries
    ∃ σ : M →+ ((Q (j+1)) ⧸ boundaries), Function.Injective σ ∧
      (∀ z, q (red (j+1) z) ∈ σ.range ↔ red (j+2) (diagonalDifferential E (j+1) z) = 0) ∧
      ∀ (x : M) (y : Q (j+1)), (K).homologyι (j+1) (f x) = (K).pOpcycles (j+1) y →
        σ x = q y := by
  intro boundaries q
  let e := fibreBoundaryQuotientEquiv I E j
  let ι := ((K).homologyι (j+1)).hom
  have hi : Function.Injective ι := (ModuleCat.mono_iff_injective _).mp inferInstance
  let σ := e.symm.toAddMonoidHom.comp (ι.comp f).toAddMonoidHom
  have hσ (x : M) (y : Q (j+1)) : σ x = q y ↔ ι (f x) = (K).pOpcycles (j+1) y := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact e.symm_apply_eq.trans (iff_of_eq (congrArg (ι (f x) = ·)
      (fibreBoundaryQuotientEquiv_mk I E j z)))
  refine ⟨σ, e.symm.injective.comp (hi.comp hf.1), ?_, fun x y => (hσ x y).mpr⟩
  intro z
  rw [← mem_fibreHomology_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨f x, (hσ x _).mp hx⟩
  · rintro ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := hf.2 a
    exact ⟨x, (hσ x _).mpr ha⟩

/-- A length-one subinterval has precisely the two endpoints of the edge.
Reduction therefore commutes with the ordered product of the edge lifts. -/
private theorem reduce_edges (n : ℕ) (b : Fin n → U 1) :
    edges (E ⋙ cartierFibre I) n (fun i => red 1 (b i)) =
      red n (∏ i, (E.map (SimplexCategory.intervalEdge i.val 1 i.isLt)).hom (b i)) := by
  have hd : SimplexCategory.diag 1 = 𝟙 ⦋1⦌ := SimplexCategory.Hom.ext_one_left _ _
  unfold HodgeTateCup.edges
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← SimplexCategory.diag_subinterval_eq, hd, Category.id_comp]
  exact cartierFibre_map_mk I _ _

end Fibre

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)
local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Given bijectivity of the cup comparison
in degree j+1, the completed forms identify with the closed classes modulo
boundaries. In the orientation given by dₚ, any lifts give the symbol by
multiplying their divided differences along consecutive edges. -/
theorem hodgeTate_symbols_of_bijective {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    (V : Chart G R) (D : MarkedDiagram N V p) (_hD : D.IsAdamsDiagonal) (j : ℕ)
    (hbij : Function.Bijective (HodgeTateCup.comparison D _hD (j+1))) :
    let J := Ideal.map (toCompletedBase G p) (G.J p)
    let C := B ⧸ J
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    let n := j+1
    let Ω := ⋀[R]^n (KaehlerDifferential A₀ R)
    let W := C ⊗[A₀] Ω
    let m := Ideal.span {(p.val : C)}
    let Jq := fun a : SimplexCategory => J.map (algebraMap B (D.algebras.obj a))
    let red := fun a : SimplexCategory => Ideal.Quotient.mk (Jq a)
    let d := fun a : ℕ => ∑ i : Fin (a+2), ((-1 : ℤ) ^ i.val) •
      (D.algebras.map (SimplexCategory.δ i)).hom.toRingHom.toAddMonoidHom
    let boundaries := ((red ⦋n⦌).toAddMonoidHom.comp (d j)).range
    let q := QuotientAddGroup.mk' boundaries
    let edge := fun i : Fin n => SimplexCategory.intervalEdge i.val 1 i.isLt
    ∃ symb : AdicCompletion m W →+ ((D.algebras.obj ⦋n⦌ ⧸ Jq ⦋n⦌) ⧸ boundaries),
      Function.Injective symb ∧
      (∀ z, q (red ⦋n⦌ z) ∈ symb.range ↔ red ⦋n+1⦌ (d n z) = 0) ∧
      ∀ (x : Fin n → R) (w : Fin n → D.algebras.obj ⦋0⦌),
        (∀ i, red ⦋0⦌ (w i) = (D.point ⦋0⦌).mark (pullbackCoordinate G R p (x i))) →
        ∃ b : Fin n → D.algebras.obj ⦋1⦌,
          (∀ i, d 0 (w i) = algebraMap B _ (toCompletedBase G p (N.d p)) * b i) ∧
          ∀ r : R, let form := r • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (x i))
            let coeff : (D.algebras.obj ⦋n⦌) ⧸ Jq ⦋n⦌ := (D.point ⦋n⦌).mark (pullbackCoordinate G R p r)
            symb (AdicCompletion.of m W (1 ⊗ₜ[A₀] form)) =
              q (coeff * red ⦋n⦌ (∏ i, (D.algebras.map (edge i)).hom (b i))) := by
  let J := Ideal.map (algebraMap A B) (G.J p)
  let := (completedResidue G p).toAlgebra
  let n := j+1
  obtain ⟨symb, hinj, hrange, hclass⟩ := boundary_classes J D.algebras j
    (continuous D _hD n) ((comparison_bijective_iff_continuous D _hD n).mp hbij)
  refine ⟨symb, hinj, hrange, ?_⟩
  intro x w hw
  obtain ⟨_, hβ⟩ := markedBockstein_exists D
  choose b hb _ using fun i => (hβ _ _ (hw i)).exists
  refine ⟨b, hb, ?_⟩
  intro r form coeff
  apply hclass
  have he := comparison_edges D _hD n r x w b hw hb
  rw [comparison_tmul, LinearEquiv.apply_symm_apply, one_smul, reduce_edges] at he
  exact he

end Masullo.ADIV.PrimeComparison
