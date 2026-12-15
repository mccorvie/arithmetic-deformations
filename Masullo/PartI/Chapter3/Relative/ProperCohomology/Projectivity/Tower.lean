module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Fibre

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27. Passing to any representative with
termwise regular parameter, for example a termwise flat K-flat resolution,
identifies the whole principal system with ordinary quotient complexes.
In particular, an isomorphism compatible with the ordinary truncations
gives the derived rational comparison needed for the Bockstein argument. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory CochainComplex DerivedCategory
open PrincipalTorsionTower
attribute [local instance] HasDerivedCategory.standard
variable {A : Type} [CommRing A] (t : A)
local notation "π(" n ")" => Ideal.Quotient.mk ((Ideal.span (Set.singleton t)) ^ (n+1))

section Quotients

variable (C : CochainComplex (ModuleCat.{0} A) ℤ)

/-- Ordinary reduction of each term modulo the power with exponent `n+1`. -/
@[expose] def quotientComplex (n : ℕ) : CochainComplex (ModuleCat.{0} A) ℤ :=
  ((ModuleCat.extendScalars π(n) ⋙ ModuleCat.restrictScalars π(n)).mapHomologicalComplex
    (.up ℤ)).obj C

private theorem quotient_exact (n : ℕ) (h : ∀ i, IsSMulRegular (C.X i) t) :
    ∃ w : (t ^ (n+1) • 𝟙 C) ≫ scalarProjection π(n) C = 0,
      (ShortComplex.mk _ _ w).ShortExact :=
  scalarProjection_exact _ _ Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact Ideal.span_singleton_pow _ _) C (fun i => (h i).pow _)

private theorem factor (n : ℕ) (h : ∀ i, IsSMulRegular (C.X i) t) :
    ∃ p : quotientComplex t C (n+1) ⟶ quotientComplex t C n,
      scalarProjection π(n+1) C ≫ p = scalarProjection π(n) C := by
  obtain ⟨w, he⟩ := quotient_exact t C (n+1) h
  have := he.epi_g
  apply he.exact.desc'
  change (t ^ (n+1+1) • 𝟙 C) ≫ scalarProjection π(n) C = 0
  obtain ⟨w', _⟩ := quotient_exact t C n h
  rw [pow_succ' t (n+1), mul_smul, Linear.smul_comp, w', smul_zero]

/-- Reduction from exponent `n+2` to `n+1` on ordinary quotient complexes. -/
def quotientTransition (h : ∀ i, IsSMulRegular (C.X i) t) (n : ℕ) :
    quotientComplex t C (n+1) ⟶ quotientComplex t C n :=
  (factor t C n h).choose

/-- The transition sends each class to its class at the previous precision. -/
theorem projection_transition (h : ∀ i, IsSMulRegular (C.X i) t) (n : ℕ) :
    scalarProjection π(n+1) C ≫ quotientTransition t C h n = scalarProjection π(n) C :=
  (factor t C n h).choose_spec

/-- The tower of termwise ordinary reductions, starting at exponent one. -/
@[expose] def quotientTower (h : ∀ i, IsSMulRegular (C.X i) t) : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} A) ℤ :=
  Functor.ofOpSequence (quotientTransition t C h)

private theorem to_quotient (h : ∀ i, IsSMulRegular (C.X i) t) :
    Nonempty (principalComplexSystem A t C ⋙ Q ≅ quotientTower t C h ⋙ Q) := by
  choose w hw using fun n => quotient_exact t C n h
  let s := fun n => ShortComplex.mk _ _ (w n)
  let p : principalComplexSystem A t C ⟶ quotientTower t C h :=
    NatTrans.ofOpSequence (fun n => mappingCone.descShortComplex (s n)) (by
      intro n
      let f : s (n+1) ⟶ s n :=
        ShortComplex.homMk (t • 𝟙 C) (𝟙 C) (quotientTransition t C h n) (by
          change (t • 𝟙 C) ≫ (t ^ (n+1) • 𝟙 C) = (t ^ (n+1+1) • 𝟙 C) ≫ 𝟙 C
          rw [Linear.smul_comp, Category.id_comp, Category.comp_id, smul_smul, pow_succ' t (n+1)])
          (by rw [Category.id_comp]; exact (projection_transition t C h n).symm)
      simp only [principalComplexSystem, quotientTower, Functor.ofOpSequence_map_homOfLE_succ]
      exact mappingCone.map_descShortComplex _ _ f)
  have hi (n : ℕᵒᵖ) : IsIso ((Functor.whiskerRight p Q).app n) := by
    have := mappingCone.quasiIso_descShortComplex (hw n.unop)
    exact inferInstanceAs (IsIso (Q.map (mappingCone.descShortComplex (s n.unop))))
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight p Q)
  exact ⟨asIso (Functor.whiskerRight p Q)⟩

/-- For any termwise regular representative, the quotient complexes with
their actual reductions model the entire principal derived tensor system. -/
theorem quotientTower_iso (h : ∀ i, IsSMulRegular (C.X i) t)
    (K : DerivedCategory (ModuleCat.{0} A)) (e : Q.obj C ≅ K) :
    Nonempty (principalDerivedTensorSystem A t K ≅ quotientTower t C h ⋙ Q) := by
  obtain ⟨a⟩ := change_representative t K e
  obtain ⟨b⟩ := to_quotient t C h
  exact ⟨a ≪≫ b⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107, (I.3.5.5.2). A rational comparison compatible
with ordinary reductions on one regular model suffices. -/
theorem RationalComparison.of_quotients {R : Type} [CommRing R]
    (h : ∀ i, IsSMulRegular (C.X i) t)
    (K : DerivedCategory (ModuleCat.{0} A)) (L : DerivedCategory (ModuleCat.{0} R))
    (e : Q.obj C ≅ K)
    (u : (quotientTower t C h ⋙ Q) ⋙ rationalize A ≅ polynomialTower ((rationalize R).obj L)) :
    RationalComparison t K L := by
  obtain ⟨a⟩ := quotientTower_iso t C h K e
  exact ⟨Functor.isoWhiskerRight a (rationalize A) ≪≫ u⟩

end Quotients

end Masullo.ADII.Scholze.Projectivity
