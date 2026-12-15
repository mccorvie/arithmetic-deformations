module

public import Masullo.PartII.Chapter1.Factorial.ToricFiltration
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FactorialLimit.Reduction

/-!
# The coefficient ring of the factorial completion

Complete (2026-12-13), Proposition II.1.5.3.1, pp. 153–154, `2:prop:new-h`.
The coefficient tower H_A has levels Iʳ times the scalar factorial ideal.
After reduction modulo Iˢ, every level of order at least s is just A/Iˢ.
-/

public section
noncomputable section

namespace Masullo.ADIV.FactorialLimit

open CategoryTheory CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
universe u
variable {A : Type u} [CommRing A]

section
variable (T : Masullo.System A) (I : Ideal A)
local notation "U" => T.addIdeal (I.map (algebraMap A A))

/-- If a level lies in I, the reduced tower is constant from there on. -/
private theorem constant_bijective (i : ℕ) (hi : T.level i ≤ I) :
    letI := reducedAlgebra T I
    Function.Bijective (algebraMap (A ⧸ I) (U).limit) := by
  let := reducedAlgebra T I
  have hU (n : ℕ) : (U).level n = T.level n ⊔ I := by
    rw [Masullo.System.addIdeal_level, Algebra.algebraMap_self, Ideal.map_id]
  have he : (U).level i = I := (hU i).trans (sup_eq_right.mpr hi)
  constructor
  · intro x y hxy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    have e : Ideal.Quotient.mk ((U).level i) b = Ideal.Quotient.mk _ c :=
      congrArg (fun z : (U).limit => z.val i) hxy
    rwa [he] at e
  · intro x
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val i)
    refine ⟨Ideal.Quotient.mk I b, Subtype.ext ?_⟩
    funext n
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (x.val (max n i))
    have e : c - b ∈ I := by
      have ec := (U).compat x (le_max_right n i)
      rwa [← hc, ← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, he] at ec
    change Ideal.Quotient.mk ((U).level n) b = x.val n
    rw [← (U).compat x (le_max_left n i), ← hc, Ideal.Quotient.factor_mk, eq_comm,
      Ideal.Quotient.eq, hU]
    exact Ideal.mem_sup_right e

private def constantEquiv (i : ℕ) (hi : T.level i ≤ I) :
    letI := reducedAlgebra T I
    (U).limit ≃ₐ[A ⧸ I] (A ⧸ I) :=
  letI := reducedAlgebra T I
  (AlgEquiv.ofBijective (Algebra.ofId (A ⧸ I) (U).limit) (constant_bijective T I i hi)).symm

end

variable {G : GlobalPrism A} (N : Normalization G)

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. The compatible families in
the quotients of A by Iʳ times the factorial ideal form H_A. -/
@[expose] def coefficientSystem : Masullo.System A where
  level n := G.I ^ (n + 1) * factorialIdeal G (n + 1)
  anti := fun _ _ h => Ideal.mul_mono (Ideal.pow_le_pow_right (Nat.succ_le_succ h))
    (factorialIdeal_antitone N (Nat.succ_le_succ h))

local notation "H" => coefficientSystem N
local notation "HA" => Masullo.System.limit H

/-- In the coefficient ring the deeper level is contained in hˢ times the
requested level. This gives the colon bound by cancellation on A. -/
theorem coefficient_shrinks (h : A) (hi : G.I = Ideal.span {h}) (s : ℕ+) :
    (H).Shrinks (h ^ s.val) := by
  intro n
  refine ⟨n + s.val, Nat.le_add_right _ _, fun x hx => ?_⟩
  apply Ideal.mem_span_singleton_mul.mp
  change x ∈ G.I ^ (n + s.val + 1) * factorialIdeal G (n + s.val + 1) at hx
  change x ∈ Ideal.span {h ^ s.val} * (G.I ^ (n + 1) * factorialIdeal G (n + 1))
  rw [← Ideal.span_singleton_pow, ← hi, ← mul_assoc, ← pow_add,
    show s.val + (n + 1) = n + s.val + 1 by omega]
  exact Ideal.mul_mono le_rfl (factorialIdeal_antitone N (by omega)) hx

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. Reduction of the coefficient
tower satisfies the hypotheses both for a regular generator and for I = 0. -/
theorem coefficient_hypotheses (s : ℕ+) : ReductionHypotheses H (G.I ^ s.val) := by
  rcases N.principal with hI | ⟨h, hh, hi⟩
  · exact Or.inl (by rw [hI, Ideal.bot_pow s.ne_zero])
  · refine Or.inr ⟨h ^ s.val, hh.pow _, by rw [hi, Ideal.span_singleton_pow], ?_⟩
    exact (H).colonShrinks_of_shrinks _ (hh.pow _) (coefficient_shrinks N h hi s)

section
private def coefficientTail (s : ℕ+) :
    letI := reducedAlgebra H (G.I ^ s.val)
    ((H).addIdeal ((G.I ^ s.val).map (algebraMap A A))).limit ≃ₐ[A ⧸ G.I ^ s.val]
      (A ⧸ G.I ^ s.val) :=
  constantEquiv H _ s.natPred (by
    change G.I ^ (s.natPred + 1) * factorialIdeal G (s.natPred + 1) ≤ G.I ^ s.val
    rw [s.natPred_add_one]
    exact Ideal.mul_le_left)
end

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. The natural comparison
H_A/IˢH_A ≃ A/Iˢ uses the constant tail of the reduced tower. -/
def coefficientReduction (s : ℕ+) :
    letI := limitAlgebra H A
    (HA ⧸ (G.I ^ s.val).map (algebraMap A HA)) ≃ₐ[A ⧸ G.I ^ s.val] (A ⧸ G.I ^ s.val) :=
  letI := limitAlgebra H A
  letI := reducedAlgebra H (G.I ^ s.val)
  (quotientEquiv H _ (coefficient_hypotheses N s)).trans (coefficientTail N s)

/-- Constant families reduce to the original residue class. -/
theorem coefficientReduction_mk (s : ℕ+) (x : A) :
    letI := limitAlgebra H A
    coefficientReduction N s (Ideal.Quotient.mk _ ((H).of x)) =
      Ideal.Quotient.mk (G.I ^ s.val) x :=
  (coefficientReduction N s).commutes (Ideal.Quotient.mk _ x)

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. Derived reduction of H_A
to A/Iˢ is A/Iˢ in degree zero. -/
def coefficientDerived (s : ℕ+) :
    letI := limitAlgebra H A
    (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk (G.I ^ s.val))).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A HA)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I ^ s.val)) 0).obj
        (ModuleCat.of (A ⧸ G.I ^ s.val) (A ⧸ G.I ^ s.val)) := by
  letI := limitAlgebra H A
  letI := reducedAlgebra H (G.I ^ s.val)
  exact derivedEquiv H _ (coefficient_hypotheses N s) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I ^ s.val)) 0).mapIso
      (coefficientTail N s).toLinearEquiv.toModuleIso

end Masullo.ADIV.FactorialLimit
