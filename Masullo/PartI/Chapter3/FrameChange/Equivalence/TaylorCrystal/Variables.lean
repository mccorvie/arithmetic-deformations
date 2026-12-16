module

public import Masullo.PartI.Chapter1.Envelopes.SpecialFibre.Regular
public import TauCeti.RingTheory.DeltaRing.QDividedPower

/-! Complete I.3.5.7, pp. 111–112. Relative equations for adjoining
source points over a given q-PD test. At level zero the variable is
toric. The positive levels are the free δ-jets of one quotient. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable (ι : Type) {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B] [DeltaRing p B]
local notation "P" => MvPolynomial (ι × ℕ) B

/-- The first variable is toric and each positive-order variable has
the next one as its δ-derivative. -/
@[expose] def next (B : Type) [CommRing B] (i : ι × ℕ) : MvPolynomial (ι × ℕ) B :=
  if i.2 = 0 then 0 else X (i.1, i.2 + 1)

/-- Frobenius of the ambient polynomial algebra. -/
@[expose] def shift (p : ℕ) [Fact p.Prime] (B : Type) [CommRing B] [DeltaRing p B] :
    MvPolynomial (ι × ℕ) B →+* MvPolynomial (ι × ℕ) B :=
  eval₂Hom (C.comp (DeltaRing.frobenius p B)) fun i =>
    X i ^ p + (p : MvPolynomial (ι × ℕ) B) * next ι B i

theorem shift_lift : IsFrobeniusLift p (shift ι p B) := by
  have hc : Subring.closure (Set.range (C (σ := ι × ℕ) (R := B)) ∪
      Set.range (X (σ := ι × ℕ) (R := B))) = ⊤ := by
    refine top_unique fun f hf => ?_
    clear hf
    induction f using MvPolynomial.induction_on with
    | C a => exact Subring.subset_closure (Or.inl (Set.mem_range_self a))
    | add f g hf hg => exact Subring.add_mem _ hf hg
    | mul_X f i hf => exact Subring.mul_mem _ hf (Subring.subset_closure (Or.inr (Set.mem_range_self i)))
  refine isFrobeniusLift_of_closure_eq_top hc _ ?_
  rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
  · simpa only [shift, eval₂Hom_C, RingHom.comp_apply, map_natCast, map_sub, map_pow] using
      map_dvd (C (σ := ι × ℕ)) (natCast_dvd_frobenius_sub_pow (p := p) a)
  · exact ⟨next ι B i, by rw [shift, eval₂Hom_X', add_sub_cancel_left]⟩



theorem regular (hp : IsRegular (p : B)) : IsRegular (p : P) := by
  rw [← map_natCast (C (σ := ι × ℕ) (R := B)), C_apply]
  exact hp.monomial

/-- The relative δ-structure. -/
@[expose, instance_reducible] def structureMap (hp : IsRegular (p : B)) : DeltaRing p P :=
  ofFrobeniusLift (regular ι hp) (shift ι p B) (shift_lift ι)

theorem frob (hp : IsRegular (p : B)) :
    letI := structureMap ι hp
    DeltaRing.frobenius p P = shift ι p B :=
  frobenius_ofFrobeniusLift (regular ι hp) _ _

theorem coeff (hp : IsRegular (p : B)) :
    letI := structureMap ι hp
    IsDeltaMap p (C (σ := ι × ℕ) (R := B)) := by
  let := structureMap ι hp
  apply (isDeltaMap_iff_comp_frobenius (regular ι hp) _).mpr
  ext a
  simp only [RingHom.comp_apply, frob ι hp, shift, eval₂Hom_C]

theorem variable_delta (hp : IsRegular (p : B)) (i : ι × ℕ) :
    letI := structureMap ι hp
    delta p (X i : P) = next ι B i := by
  let := structureMap ι hp
  apply (regular ι hp).left
  calc
    _ = DeltaRing.frobenius p P (X i) - X i ^ p := (frobenius_sub_pow _).symm
    _ = _ := by rw [frob ι hp, shift, eval₂Hom_X', add_sub_cancel_left]

/-- The relation at order zero is [p] Y = φ(x − c), with c the
chosen coordinate in the target ring. All its δ-iterates are imposed. -/
@[expose] def relation (hp : IsRegular (p : B)) (q : B) (c : ι → B) (i : ι) (n : ℕ) : P :=
  letI := structureMap ι hp
  (delta p)^[n] (QCrys.qInteger (C q) p * X (i, 1) -
    DeltaRing.frobenius p P (X (i, 0) - C (c i)))

end Masullo.ADII.Scholze.TaylorCrystal.Relative
