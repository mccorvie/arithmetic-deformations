module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Natural
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Continuous
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Spanning

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.

Degree one on the marked Adams diagonal. The connecting morphism is
computed by the alternating coface differential divided by the normalized
equation dₚ. Its conormal-valued form is independent of the generator.
The completed twisted map `comparison` is natural under restrictions, and
injective. Surjectivity reduces to `SpansModulo`, a closed-fibre calculation
with liftable cocycles which is still open in general. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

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
local notation "dₚ" => algebraMap A B (N.d p)
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "K" => Functor.obj (affineCochains C) (D.algebras ⋙ cartierFibre J)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. Computing with any other regular
equation of J gives the same conormal-valued Bockstein. -/
theorem conormalBeta_independent (d : J) (he : J = Ideal.span {d.val})
    (hr : ∀ a, IsSMulRegular (D.algebras.obj a) d.val) (y : Y) :
    conormalBeta D y =
      fibreBockstein J D.algebras d.val he hr 0 (structureMap D y) ⊗ₜ[C] (J).toCotangent d := by
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective ((m 0) y)
  have hx : (K).homologyι 0 (structureMap D y) = fibreProjection J D.algebras 0 w := by
    rw [structureMap_apply, fibreProjection_apply, hw]
  obtain ⟨b,hb,_,hv⟩ := fibreBockstein_mod_square J D.algebras d.val he hr 0 (structureMap D y) w hx
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp ((equation N p).le d.property)
  have hc : (J).toCotangent d = π a • (J).toCotangent (generator N p) := by
    have hd : d = a • generator N p := Subtype.ext (ha.trans (mul_comm _ _))
    exact (congrArg (J).toCotangent hd).trans (map_smul _ _ _)
  have hβ : beta D y = π a • fibreBockstein J D.algebras d.val he hr 0 (structureMap D y) := by
    apply (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
    rw [beta_eq, fibreBockstein_apply J D.algebras _ (equation N p) (markedGenerator_regular D)
      0 _ w (a • b) hx (by rw [hb, ha, mul_smul]), fibreProjection_smul, map_smul, hv]
  rw [conormalBeta_apply, hc, hβ, TensorProduct.smul_tmul]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. On the actual structure map the
first-order lifting equation modulo J² suffices to evaluate the symbol. -/
theorem beta_mod_square (y : Y) (w : U 0) (b : U 1)
    (hw : (red 0) w = (m 0) y)
    (hb : let q := Ideal.Quotient.mk (Ideal.map (algebraMap B (U 1)) (J ^ 2))
          q (diagonalDifferential D.algebras 0 w) = q (dₚ • b)) :
    (K).homologyι 1 (beta D y) = (K).pOpcycles 1 ((red 1) b) := by
  obtain ⟨v,_,he,hv⟩ := fibreBockstein_mod_square J D.algebras _ (equation N p)
    (markedGenerator_regular D) 0 (structureMap D y) w
      (by rw [structureMap_apply, fibreProjection_apply, hw])
  rw [beta_eq, hv, fibreProjection_apply, (he b).mp hb]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Injectivity in degree one from
the completed twisted forms into derived Cartier-fibre cohomology,
with precisely the hypotheses of the affine comparison. -/
theorem comparison_injective (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Injective (comparison D) := by
  let := (completedResidue G p).toAlgebra
  exact (comparison_iff D).1.mpr (oriented_injective D hD)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The remaining assertion for the
canonical comparison in degree one is equivalent to the indicated
spanning problem. The zero ideal is covered by the choice h = 0. -/
theorem comparison_bijective_iff (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (comparison D) ↔
      ∀ h : A, G.I = Ideal.span {h} → (h = 0 ∨ IsLeftRegular h) → SpansModulo D h := by
  let := (completedResidue G p).toAlgebra
  constructor
  · intro hb h hI hh
    exact (oriented_surjective_iff D hD h hI hh).mp ((comparison_iff D).2.mp hb.2)
  intro hs
  refine ⟨comparison_injective D hD, (comparison_iff D).2.mpr ?_⟩
  obtain ⟨h,hI,hh⟩ : ∃ h : A, G.I = Ideal.span {h} ∧ (h = 0 ∨ IsLeftRegular h) := by
    rcases N.principal with hI | ⟨h,hh,hI⟩
    · exact ⟨0,hI.trans Ideal.span_singleton_zero.symm,Or.inl rfl⟩
    · exact ⟨h,hI,Or.inr hh⟩
  exact (oriented_surjective_iff D hD h hI hh).mpr (hs h hI hh)

end Masullo.ADIV.PrimeComparison.HodgeTateForms
