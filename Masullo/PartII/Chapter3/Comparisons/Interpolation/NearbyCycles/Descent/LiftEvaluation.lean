module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftFibres

/-! Complete II.3.8.4.1. Functorial additive evaluation of locally
constant functions and invariance under Frobenius lifts. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants

variable {A B L : Type*} [CommRing A] [CommRing B] [CommRing L]
    {q : A →+* B} {ι : L →+* A} {f g : LocallyConstant (PrimeSpectrum B) L} {a b : A}

/-- The additive map determined by the closed-fibre values. -/
public def evaluate (h : Lifting q) (ι : L →+* A) : LocallyConstant (PrimeSpectrum B) L →+ A where
  toFun f := (exists_rep h ι f).choose
  map_zero' := (exists_rep h ι 0).choose_spec.unique (by
    intro x
    exact ⟨1, by rw [map_one]; exact x.isPrime.one_notMem,
      by change 1 * (0 : A) = 1 * ι 0; rw [map_zero]⟩) h.surj h.radical
  map_add' f g := (exists_rep h ι (f + g)).choose_spec.unique
    ((exists_rep h ι f).choose_spec.add (exists_rep h ι g).choose_spec) h.surj h.radical

/-- The pointwise characterization of evaluation. -/
public theorem specification (h : Lifting q) (ι : L →+* A) (f : LocallyConstant (PrimeSpectrum B) L) :
    Represents q ι f (evaluate h ι f) :=
  (exists_rep h ι f).choose_spec

/-- Evaluation is natural for all maps respecting the quotient and coefficients. -/
public theorem natural (h : Lifting q) {A' B' : Type*} [CommRing A'] [CommRing B']
    {q' : A' →+* B'} (h' : Lifting q') (u : A →+* A') (v : B →+* B')
    (hu : ∀ r, q' (u r) = v (q r)) (ι : L →+* A) (ι' : L →+* A')
    (hi : ∀ l, u (ι l) = ι' l) (f : LocallyConstant (PrimeSpectrum B) L) :
    u (evaluate h ι f) = evaluate h' ι' (LocallyConstant.comap (Sharp.pull v) f) :=
  ((specification h ι f).map u v hu hi).unique (specification h' ι' _) h'.surj h'.radical

/-- A lift of Frobenius fixing the scalar coefficients fixes all these sections.
No reducedness of the closed fibre is needed. -/
public theorem invariant (h : Lifting q) (φ : A →+* A) (p : ℕ)
    (hφ : ∀ r, q (φ r) = q r ^ p) (ι : L →+* A) (hi : ∀ l, φ (ι l) = ι l)
    (f : LocallyConstant (PrimeSpectrum B) L) :
    φ (evaluate h ι f) = evaluate h ι f := by
  have hrs := specification h ι f
  refine Represents.unique ?_ hrs h.surj h.radical
  intro x
  obtain ⟨s, hs, he⟩ := hrs x
  refine ⟨φ s, ?_, ?_⟩
  · rw [hφ]
    exact fun hx ↦ hs (x.isPrime.mem_of_pow_mem p hx)
  · rw [← hi, ← map_mul, ← map_mul, he]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
