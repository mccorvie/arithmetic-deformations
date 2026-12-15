module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Cochains
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
The affine cochain map from the crystalline PD diagonals to the completed
de Rham complex of the ordinary lift. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline CategoryTheory HomologicalComplex MvPolynomial
open scoped Simplicial TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {p : Nat.Primes}
    (N : Normalization G) (W : CrystallineFibre G R p) (V : Chart G R)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "I" => Ideal.span {(p.val : S)}
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "L" => TensorProduct A₀ S R
local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "D" => KaehlerDifferential.D S L
local notation "𝓢" => CrystallineFibre.situation N W
local notation "ε" => CrystallineFibre.presentation N W V
local notation "surj" => CrystallineFibre.presentation_surjective N W V
local notation "P" => MvPolynomial V.generators S
local notation "x" => (fun t : V.generators => (1 ⊗ₜ[A₀] t.val : L))
local notation "ev" => aeval (R := S) x
local notation "word" => crystallineWord 𝓢 ε
local notation:max "E" n:arg => DividedPowerRing.carrier
  (DividedPowerEnvelope.object (tensorPowerEnvelope 𝓢 ε n))
local notation:max "η" n:arg => AdicCompletion.of (Ideal.span {(p.val : E n)}) (E n)
local notation "K" => Functor.obj (affineCochains S) (ordinaryPDChart 𝓢 ε)
local notation "PD" => Functor.obj (affineCochains S) (CrystallineFibre.diagram N W V)
local notation "hat" => Functor.mapHomologicalComplex
  (principalModuleCompletion (p.val : S)) (ComplexShape.up ℕ)
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (p.val : S)) (ComplexShape.up ℕ)

section Ordinary

private theorem ordinary_forms_exists :
    letI := (ρ).toAlgebra
    ∃ g : K ⟶ ΩL, (∀ n, Function.Surjective (g.f n)) ∧
      ∀ n (a : Fin (n+1) → P), g.f n (word a) =
        ev (a 0) • exteriorPower.ιMulti L n (fun i => D (ev (a i.succ))) := by
  let := (ρ).toAlgebra
  obtain ⟨w, hw, hw'⟩ := crystallineLift_fibre p N W
  let J := Ideal.span {(p.val : L)}
  let : Algebra (𝓢).A L := inferInstanceAs (Algebra S L)
  let e : L →ₐ[(𝓢).A] (𝓢).C :=
    { w.toRingHom.comp (Ideal.Quotient.mk J) with commutes' := hw }
  have he : RingHom.ker e.toRingHom ≤ TauCeti.factorialDvdPowIdeal L := by
    intro z hz
    have hz' : z ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
      (w.injective (show w (Ideal.Quotient.mk J z) = w 0 from
        (show w (Ideal.Quotient.mk J z) = 0 from hz).trans (map_zero w).symm))
    have hJ : J = (I).map (algebraMap S L) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [hJ] at hz'
    exact Ideal.map_le_iff_le_comap.mpr
      (W.powers.le_factorialDvdPowIdeal.trans
        (TauCeti.factorialDvdPowIdeal_le_comap (algebraMap S L))) hz'
  have hx : ε = e.comp (aeval x) := by
    ext t
    rw [AlgHom.comp_apply, aeval_X]
    exact (aeval_X (R := (𝓢).A) (S₁ := (𝓢).C)
      (fun y : V.generators => Ideal.Quotient.mk (Ideal.span {(p.val : R)}) y.val) t).trans
        (hw' t.val).symm
  have hgen : Algebra.adjoin S (Set.range x) = ⊤ := by
    have h : Set.range x = ((1 : S) ⊗ₜ[A₀] ·) '' (V.generators : Set R) := by
      ext z
      exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, hz⟩ => ⟨⟨t, ht⟩, hz⟩⟩
    rw [h]
    exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ V.generate
  have : Algebra.Smooth (𝓢).A L := crystallineLift_smooth p V
  exact crystallineEnvelopeCochain 𝓢 ε e he x hx hgen fun k =>
    (crystallineBase_regular p N).isSMulRegular.natCast_of_coprime_isUnit
      (crystallineBase_isUnit p N) (Nat.factorial_ne_zero k)

/-- The map on ordinary envelopes, with the alternating coface differential
in the source and the ordinary de Rham differential in the target. -/
def crystallineOrdinaryForms : letI := (ρ).toAlgebra
    K ⟶ ΩL := by
  let := (ρ).toAlgebra
  exact (ordinary_forms_exists N W V).choose

/-- On vertex products the comparison takes values in ordered wedges. -/
theorem crystallineOrdinaryForms_word :
    letI := (ρ).toAlgebra
    ∀ n (a : Fin (n+1) → P), (crystallineOrdinaryForms N W V).f n (word a) =
      ev (a 0) • exteriorPower.ιMulti L n (fun i => D (ev (a i.succ))) := by
  let := (ρ).toAlgebra
  exact (ordinary_forms_exists N W V).choose_spec.2

/-- Every ordinary form is hit by an element of the ordinary envelope. -/
theorem crystallineOrdinaryForms_surjective :
    letI := (ρ).toAlgebra
    ∀ n, Function.Surjective ((crystallineOrdinaryForms N W V).f n) := by
  let := (ρ).toAlgebra
  exact (ordinary_forms_exists N W V).choose_spec.1

local notation:max "d₀" i:arg => envelopeReindexAlgHom 𝓢 ε (SimplexCategory.δ i)

/-- Each ordinary face has the stated image on *all* elements of the
PD envelope. The zeroth face has sign +1 in the alternating sum. -/
theorem crystallineOrdinaryForms_faces :
    letI := (ρ).toAlgebra
    ∀ (n : ℕ) (i : Fin (n+2)) (z : E n),
      (crystallineOrdinaryForms N W V).f (n+1) (d₀ i z) =
        if i = 0 then ((ΩL).d n (n+1)) ((crystallineOrdinaryForms N W V).f n z)
        else 0 := by
  let := (ρ).toAlgebra
  let : Algebra (𝓢).A L := inferInstanceAs (Algebra S L)
  have : Algebra.Smooth (𝓢).A L := crystallineLift_smooth p V
  have hr (k : ℕ) : IsSMulRegular S (k.factorial : S) :=
    (crystallineBase_regular p N).isSMulRegular.natCast_of_coprime_isUnit
      (crystallineBase_isUnit p N) (Nat.factorial_ne_zero _)
  intro n i z
  have hf := crystallineEnvelopeForms_faces 𝓢 ε («L» := L) (n := n) x hr
  exact hf
    ((crystallineOrdinaryForms N W V).f n).hom ((crystallineOrdinaryForms N W V).f (n+1)).hom
    (crystallineOrdinaryForms_word N W V n) (crystallineOrdinaryForms_word N W V (n+1)) i z

end Ordinary

section Completed

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The affine map from the completed PD
coface complex to the termwise p-completed de Rham complex of the
ordinary lift, in all degrees. -/
def crystallineForms : letI := (ρ).toAlgebra
    PD ⟶ (hat).obj ΩL := by
  let := (ρ).toAlgebra
  exact completePDMap 𝓢 ε surj (crystallineOrdinaryForms N W V)

/-- Compatibility with completion on each ordinary envelope element. -/
theorem crystallineForms_of :
    letI := (ρ).toAlgebra
    ∀ (n : ℕ) (z : E n), (crystallineForms N W V).f n (η n z) =
      AdicCompletion.of I ((ΩL).X n) ((crystallineOrdinaryForms N W V).f n z) := by
  let := (ρ).toAlgebra
  exact completePDMap_of 𝓢 ε surj (crystallineOrdinaryForms N W V)

/-- The formula for completed polynomial representatives in all degrees.
The undifferentiated factor is always at vertex zero. -/
theorem crystallineForms_word :
    letI := (ρ).toAlgebra
    ∀ n (a : Fin (n+1) → P), (crystallineForms N W V).f n (η n (word a)) =
      AdicCompletion.of I ((ΩL).X n)
        (ev (a 0) • exteriorPower.ιMulti L n (fun i => D (ev (a i.succ)))) := by
  let := (ρ).toAlgebra
  intro n a
  exact (crystallineForms_of N W V n (word a)).trans
    (congrArg (AdicCompletion.of I ((ΩL).X n)) (crystallineOrdinaryForms_word N W V n a))

/-- The comparison on completed cochains is surjective term by term. -/
theorem crystallineForms_surjective :
    letI := (ρ).toAlgebra
    ∀ n, Function.Surjective ((crystallineForms N W V).f n) := by
  let := (ρ).toAlgebra
  exact completePDMap_surjective 𝓢 ε surj (crystallineOrdinaryForms N W V)
    (crystallineOrdinaryForms_surjective N W V)

/-- The quasi-isomorphism test modulo p can be made on the uncompleted
cochain map. -/
theorem crystallineForms_reduction_iff :
    letI := (ρ).toAlgebra
    QuasiIso ((red).map (crystallineForms N W V)) ↔
      QuasiIso ((red).map (crystallineOrdinaryForms N W V)) := by
  let := (ρ).toAlgebra
  exact completePDMap_reduction_iff 𝓢 ε surj (crystallineOrdinaryForms N W V)

include N V in
/-- Every positive integer acts injectively on the completed forms.
For the chosen prime this uses smoothness of the lift. The other
primes are units on the coefficient ring. -/
theorem crystallineCompletedForms_regular :
    letI := (ρ).toAlgebra
    ∀ (n k : ℕ), k ≠ 0 → IsSMulRegular (((hat).obj ΩL).X n) (k : S) := by
  let := (ρ).toAlgebra
  intro n k hk
  apply (TauCeti.isSMulRegular_natCast_iff_forall_mem_primeFactors hk).mpr
  intro q hq
  by_cases he : p.val = q
  · subst q
    exact (crystallineLift_regular p N V n).adicCompletion
  · have hu := crystallineBase_isUnit p N q
      ((Nat.coprime_primes p.property (Nat.prime_of_mem_primeFactors hq)).mpr he)
    exact hu.isSMulRegular (((hat).obj ΩL).X n)

private theorem form_ext :
    letI := (ρ).toAlgebra
    ∀ (n m : ℕ) (a b : (PD).X n →ₗ[S] ((hat).obj ΩL).X m),
      (∀ t : Fin (n+1) → P, a (η n (word t)) = b (η n (word t))) → a = b := by
  let := (ρ).toAlgebra
  intro n m a b hab
  let : Module (𝓢).A (((hat).obj ΩL).X m) := inferInstanceAs (Module S _)
  have hc : IsAdicComplete I (((hat).obj ΩL).X m) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have : IsHausdorff (Ideal.span {((𝓢).p : (𝓢).A)}) (((hat).obj ΩL).X m) :=
    hc.toIsHausdorff
  exact completedPDMap_ext 𝓢 ε surj (M := ((hat).obj ΩL).X m)
    (fun k => crystallineCompletedForms_regular N V m _ (Nat.factorial_ne_zero k)) n a b hab

/-- The values on completed vertex products determine the comparison
uniquely. This also removes dependence on choices in the jet construction. -/
theorem crystallineForms_unique :
    letI := (ρ).toAlgebra
    ∀ g : PD ⟶ (hat).obj ΩL,
      (∀ n (a : Fin (n+1) → P), g.f n (η n (word a)) =
        AdicCompletion.of I ((ΩL).X n)
          (ev (a 0) • exteriorPower.ιMulti L n (fun i => D (ev (a i.succ))))) →
      g = crystallineForms N W V := by
  let := (ρ).toAlgebra
  intro g hg
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply form_ext N W V n n
  intro a
  exact (hg n a).trans (crystallineForms_word N W V n a).symm

local notation:max "δ" i:arg => CommAlgCat.Hom.hom
  (CategoryTheory.Functor.map (CrystallineFibre.diagram N W V) (SimplexCategory.δ i))
local notation "H" => Functor.obj hat ΩL

/-- The same individual face equations hold on the p-completed
diagonals, before summing over the faces. -/
theorem crystallineForms_faces :
    letI := (ρ).toAlgebra
    ∀ (n : ℕ) (i : Fin (n+2)) (z : (PD).X n),
      (crystallineForms N W V).f (n+1) (δ i z) =
        if i = 0 then ((H).d n (n+1)) ((crystallineForms N W V).f n z)
        else 0 := by
  let := (ρ).toAlgebra
  intro n i z
  let g := crystallineForms N W V
  let b := crystallineOrdinaryForms N W V
  let face : (PD).X n →ₗ[S] (PD).X (n+1) := (δ i).toLinearMap
  let a : (PD).X n →ₗ[S] (H).X (n+1) := (g.f (n+1)).hom.comp face
  let c : (PD).X n →ₗ[S] (H).X (n+1) := ((H).d n (n+1)).hom.comp (g.f n).hom
  have ha (y : E n) :
      a (η n y) = AdicCompletion.of I ((ΩL).X (n+1))
        (if i = 0 then ((ΩL).d n (n+1)) (b.f n y) else 0) := by
    let d := SimplexCategory.δ i
    have hd : δ i (η n y) = η (n+1) (envelopeReindexAlgHom 𝓢 ε d y) :=
      adicCompletionRingMap_of (envelopeReindex 𝓢 ε d).val.toRingHom (map_pAdicIdeal_le p.val _) y
    exact (congrArg (g.f (n+1)) hd).trans
      ((crystallineForms_of N W V (n+1) _).trans
        (congrArg (AdicCompletion.of I ((ΩL).X (n+1))) (crystallineOrdinaryForms_faces N W V n i y)))
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    have he : a = c := by
      apply form_ext N W V
      intro t
      rw [ha, ite_eq_left hi]
      exact (AdicCompletion.map_of I ((ΩL).d n (n+1)).hom (b.f n (word t))).symm.trans
        (congrArg ((H).d n (n+1)) (crystallineForms_of N W V n (word t)).symm)
    exact DFunLike.congr_fun he z
  · rw [ite_eq_right hi]
    have he : a = 0 := by
      apply form_ext N W V
      intro t
      rw [ha, ite_eq_right hi, map_zero]
      rfl
    exact DFunLike.congr_fun he z

end Completed

section Marked

variable {N V} (Z : MarkedDiagram N V p)

local notation "F" => Z.algebras ⋙ cartierFibre IB
local notation:max "T" n:arg => pAdicCompletedTensorPowerEnvelope 𝓢 ε surj n
local notation "H" => Functor.obj hat ΩL
local notation:max "π" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (Z.algebras.obj ⦋n⦌)) IB)
local notation:max "j" n:arg => tensorPowerEnvelopeMap 𝓢 ε surj n

/-- The comparison on the IB-fibre of the original marked diagram,
using the cosimplicial identification with the completed PD envelopes. -/
def crystallineFibreForms (hZ : Z.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    (affineCochains S).obj (F) ⟶ H := by
  let := (ρ).toAlgebra
  exact (affineCochains S).map (crystallineDiagramIso W Z hZ).hom ≫ crystallineForms N W V

/-- On the whole IB-fibre, the map factors through the crystalline chart
equivalence in each degree. -/
theorem crystallineFibreForms_apply (hZ : Z.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    ∀ n (z : (F).obj ⦋n⦌), (crystallineFibreForms W Z hZ).f n z =
      (crystallineForms N W V).f n (crystallineChartEquiv W Z hZ ⦋n⦌ z) := by
  let := (ρ).toAlgebra
  intro n z
  exact congrArg ((crystallineForms N W V).f n) (crystallineDiagramIso_apply W Z hZ ⦋n⦌ z)

/-- The IB-fibre also maps onto the completed forms in every degree. -/
theorem crystallineFibreForms_surjective (hZ : Z.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    ∀ n, Function.Surjective ((crystallineFibreForms W Z hZ).f n) := by
  let := (ρ).toAlgebra
  intro n y
  obtain ⟨w, rfl⟩ := crystallineForms_surjective N W V n y
  obtain ⟨z, rfl⟩ := (crystallineChartEquiv W Z hZ ⦋n⦌).surjective w
  exact ⟨z, crystallineFibreForms_apply W Z hZ n z⟩

/-- The same test on the ordinary envelopes governs the reduced map
on the IB-fibre. -/
theorem crystallineFibreForms_reduction_iff (hZ : Z.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    QuasiIso ((red).map (crystallineFibreForms W Z hZ)) ↔
      QuasiIso ((red).map (crystallineOrdinaryForms N W V)) := by
  let := (ρ).toAlgebra
  let i := (affineCochains S).mapIso (crystallineDiagramIso W Z hZ)
  change QuasiIso ((red).map (i.hom ≫ crystallineForms N W V)) ↔ _
  rw [Functor.map_comp, quasiIso_iff_comp_left, crystallineForms_reduction_iff]

private theorem fibre_eval (hZ : Z.IsAdamsDiagonal) (n : ℕ)
    (y : Fin (n+1) → V.generators → (F).obj ⦋n⦌) (b : V.generators → P)
    (hy : ∀ i t, crystallineChartEquiv W Z hZ ⦋n⦌ (y i t) =
      j n (mvPolynomialCoprojection S i (b t))) (a : Fin (n+1) → P) :
    letI := (ρ).toAlgebra
    (crystallineFibreForms W Z hZ).f n (∏ i, aeval (y i) (a i) : (F).obj ⦋n⦌) =
      AdicCompletion.of I ((ΩL).X n)
        (ev (aeval b (a 0)) • exteriorPower.ιMulti L n
          (fun i => D (ev (aeval b (a i.succ))))) := by
  let := (ρ).toAlgebra
  let : Algebra S (T n) := inferInstanceAs (Algebra (𝓢).A (T n))
  let e : (F).obj ⦋n⦌ ≃ₐ[S] T n := crystallineChartEquiv W Z hZ ⦋n⦌
  let k : MvPolynomial (Fin (n+1) × V.generators) S →ₐ[S] T n :=
    { j n with
      commutes' := fun r =>
        congrArg (algebraMap (E n) (T n))
          (RingHom.congr_fun (tensorPowerEnvelope 𝓢 ε n).algebraMap_comp r) }
  have h (i : Fin (n+1)) : e.toAlgHom.comp (aeval (y i)) =
      (k.comp (mvPolynomialCoprojection S i)).comp (aeval b) := by
    ext t
    simp only [AlgHom.comp_apply, aeval_X]
    exact hy i t
  have he : e (∏ i, aeval (y i) (a i)) = η n (word (fun i => aeval b (a i))) := by
    rw [map_prod]
    change _ = algebraMap (E n) (T n) (word (fun i => aeval b (a i)))
    unfold crystallineWord
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => DFunLike.congr_fun (h i) (a i)
  exact (crystallineFibreForms_apply W Z hZ n _).trans
    ((congrArg ((crystallineForms N W V).f n) he).trans
      (crystallineForms_word N W V n (fun i => aeval b (a i))))

/-- At the original polynomial coordinates, use the ordinary lift at
every vertex. The coefficients come from S. -/
theorem crystallineFibreForms_coordinates (hZ : Z.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    ∀ n (a : Fin (n+1) → P), (crystallineFibreForms W Z hZ).f n
      (∏ i, aeval (fun t : V.generators =>
        (π n (Z.polynomialMap hZ ⦋n⦌ (X (i,t))) : (F).obj ⦋n⦌)) (a i) : (F).obj ⦋n⦌) =
      AdicCompletion.of I ((ΩL).X n)
        (ev (a 0) • exteriorPower.ιMulti L n (fun i => D (ev (a i.succ)))) := by
  let := (ρ).toAlgebra
  intro n a
  have h := fibre_eval W Z hZ n (fun i t => π n (Z.polynomialMap hZ ⦋n⦌ (X (i,t)))) X
    (fun i t => by
      rw [mvPolynomialCoprojection, rename_X]
      exact crystallineChartEquiv_variable W Z hZ ⦋n⦌ (i,t)) a
  simp only [aeval_X_left_apply] at h
  exact h

/-- At the Adams lifts each variable is raised to p before the de Rham
differential is taken. The evaluation is still S-linear. -/
theorem crystallineFibreForms_lifts (hZ : Z.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    ∀ n (a : Fin (n+1) → P), (crystallineFibreForms W Z hZ).f n
      (∏ i, aeval (fun t : V.generators =>
        (π n (Z.lift ⦋n⦌ (i,t)) : (F).obj ⦋n⦌)) (a i) : (F).obj ⦋n⦌) =
      let w := aeval (R := S) (fun t : V.generators => x t ^ p.val)
      AdicCompletion.of I ((ΩL).X n)
        (w (a 0) • exteriorPower.ιMulti L n (fun i => D (w (a i.succ)))) := by
  let := (ρ).toAlgebra
  intro n a
  have h := fibre_eval W Z hZ n (fun i t => π n (Z.lift ⦋n⦌ (i,t))) (fun t => X t ^ p.val)
    (fun i t => by
      rw [mvPolynomialCoprojection, map_pow, rename_X]
      exact (crystallineChartEquiv_lift W Z hZ ⦋n⦌ (i,t)).trans (map_pow (j n) _ _).symm) a
  simp only [comp_aeval_apply, map_pow, aeval_X] at h
  exact h

end Marked

section Derived

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {N V} (Z : MarkedDiagram N V p)

local notation "emb" => ComplexShape.embeddingUpNat
local notation "comp" => completionFunctor I (Submodule.fg_span_singleton _)
local notation "raw" => Functor.obj (scalarExtension (Ideal.Quotient.mk IB))
  (affineComplex (MarkedDiagram.algebras Z))

/-- For the Adams diagonal, the affine comparison follows from the sole
quasi-isomorphism test on the ordinary map reduced modulo p. Use the
completed PD complex itself as the common regular complex. -/
theorem affine_crystalline_of_reduced_forms (hZ : Z.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    QuasiIso ((red).map (crystallineOrdinaryForms N W V)) →
      Nonempty (raw ≅ (comp).obj (DerivedCategory.Q.obj ((ΩL).extend emb))) := by
  let := (ρ).toAlgebra
  intro h
  exact affine_crystalline_of_reduced_span W Z hZ (PD)
    (fun n => (crystallineChart_terms W Z hZ ⦋n⦌).2)
    (𝟙 _) (crystallineForms N W V) (by infer_instance)
    ((crystallineForms_reduction_iff N W V).mpr h)

end Derived

end Masullo.ADIV.PrimeComparison
