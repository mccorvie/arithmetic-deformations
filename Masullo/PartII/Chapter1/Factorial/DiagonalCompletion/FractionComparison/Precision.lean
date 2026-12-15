module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FractionComparison.Algebra

/-!
# Finite coefficients of the h-factorial limit

Compare Complete (2026-12-13), (II.1.5.1.1), p. 152, and (II.3.3.2.2),
p. 179, with ADIV v1, (3.1.2), p. 14. The projections from D(P,K)
to F/(IˢF + Gᵣ) are natural in all four indices. They give a map to the
two-parameter completion of ADIV v1. We compare the reductions without
identifying the two completions over A.
-/

public section
noncomputable section

namespace Masullo.ADIV

open AlgebraicGeometry CategoryTheory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

namespace DiagonalChart
section AtChart
variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G)
local notation "T" => C.fractionFactorialSystem a N
local notation "F" => N.fractions (C.polynomialLambda a N) (C.kernel a)
local notation "D" => C.fractionFactorialLimit a N
local notation "toE" => C.fractionCompletion a N

section

private theorem level_le_precision (s r : ℕ+) :
    (T).level r.natPred ≤ C.fractionPrecisionIdeal a N s r := by
  change C.fractionWeightedIdeal a N r.natPred.succPNat ≤ _
  rw [PNat.succPNat_natPred]
  exact le_sup_right

end

/-- Project from D(P,K) to the actual finite coefficient ring on F.
Only the order r is needed to select the coordinate of the input family. -/
def fractionProject (s r : ℕ+) : D →ₐ[A] (F ⧸ C.fractionPrecisionIdeal a N s r) :=
  let π : D →+* F ⧸ (T).level r.natPred :=
    { toFun := fun x => x.val r.natPred
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  { (Ideal.Quotient.factor (level_le_precision C a N s r)).comp π with
    commutes' := fun _ => rfl }

/-- Any representative at order at least r computes the projection. -/
theorem fractionProject_apply (s r : ℕ+) (n : ℕ) (hr : r ≤ n.succPNat) (x : D) (y : F)
    (hy : Ideal.Quotient.mk ((T).level n) y = x.val n) :
    C.fractionProject a N s r x = Ideal.Quotient.mk _ y := by
  have h : r.natPred ≤ n := by
    simpa only [Nat.natPred_succPNat] using PNat.natPred_monotone hr
  change Ideal.Quotient.factor (level_le_precision C a N s r) (x.val r.natPred) = _
  rw [← (T).compat x h, ← hy, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]

/-- Every finite coefficient is realized by a constant family from F. -/
theorem fractionProject_surjective (s r : ℕ+) : Function.Surjective (C.fractionProject a N s r) := by
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨(T).of y, rfl⟩

/-- At base precision one the positive coordinate of the comparison is
the finite quotient isomorphism followed by the upper-bound projection. -/
theorem fractionQuotientComparison_project [Smooth f] (hc : G.IsICrystalline) (x : D) (n : ℕ) :
    (C.fractionQuotientComparison a N hc (Ideal.Quotient.mk _ x)).val (n+1) =
      Ideal.Quotient.factor (C.fractionWeightedIdeal_upper a N n.succPNat)
        (C.fractionPrecisionFibreEquiv a N n.succPNat
          (C.fractionProject a N 1 n.succPNat x)) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [fractionQuotientComparison_mk, C.fractionFactorialToPD_apply a N x n y hy,
    C.fractionProject_apply a N 1 n.succPNat n le_rfl x y hy, fractionPrecisionFibreEquiv_mk,
    Ideal.Quotient.factor_mk]
  rfl

/-- Completion sends Gᵣ into the diagonal precision (r,r) in E. -/
theorem fractionFactorial_le_precision (n : ℕ) :
    (T).level n ≤ ((C.precisionSystem a N).level n).comap toE :=
  Ideal.map_le_iff_le_comap.mp
    ((C.fractionWeightedIdeal_map_completion a N n.succPNat).trans le_sup_right)

/-- Comparison to the two-parameter completion of ADIV v1, Definition 3.1.1,
p. 14. This map is induced by completion F → E at each order. -/
@[expose] def fractionToCompleted : D →ₐ[A] C.completedEnvelope a N := by
  refine { (T).map (C.precisionSystem a N) toE id monotone_id (C.fractionFactorial_le_precision a N)
      with commutes' := ?_ }
  intro x
  exact ((T).map_of _ toE id monotone_id (C.fractionFactorial_le_precision a N)
    (algebraMap A F x)).trans
    (congrArg (C.precisionSystem a N).of (RingHom.congr_fun (C.fractionCompletion_base a N) x))

/-- The comparison with ADIV v1 realizes the given finite equivalences
at every independent pair of precisions. -/
theorem fractionToCompleted_project (s r : ℕ+) (x : D) :
    C.project a N s r (C.fractionToCompleted a N x) =
      C.fractionPrecisionEquiv a N s r (C.fractionProject a N s r x) := by
  let n := max s.natPred r.natPred
  have hs : s ≤ n.succPNat := (PNat.succPNat_natPred s) ▸ Nat.succPNat_mono (le_max_left _ _)
  have hr : r ≤ n.succPNat := (PNat.succPNat_natPred r) ▸ Nat.succPNat_mono (le_max_right _ _)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.Quotient.factor (C.precisionIdeal_le a N hs hr)
    (Ideal.quotientMap _ _ (C.fractionFactorial_le_precision a N n) (x.val n)) = _
  rw [← hy, C.fractionProject_apply a N s r n hr x y hy, fractionPrecisionEquiv_mk]
  rfl

/-- The diagram comparing the two editions commutes after reduction.
Both maps to the given completed PD envelope reduce the same fractions. -/
theorem fractionToCompleted_reduction [Smooth f] (x : D) :
    C.completedReduction a N (C.fractionToCompleted a N x) = C.fractionFactorialToPD a N x := by
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ _ (C.precision_le_pd a N n)
    (Ideal.quotientMap _ _ (C.fractionFactorial_le_precision a N n) (x.val n)) =
    Ideal.quotientMap _ _ (C.fractionFactorial_le_pd a N n) (x.val n)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy]
  rfl

end AtChart

section Naturality
variable {C C' : DiagonalChart f} {a b : SimplexCategory} (N : Normalization G)

/-- The finite projections commute with all substitutions and decreases
in either precision. -/
theorem fractionProject_natural (g : C.Refines C') (θ : a ⟶ b) {s r s' r' : ℕ+}
    (hs : s' ≤ s) (hr : r' ≤ r) (x : C.fractionFactorialLimit a.len N) :
    C'.fractionProject b.len N s' r' (fractionFactorialMap N g θ x) =
      fractionCoefficientMap N g θ hs hr (C.fractionProject a.len N s r x) := by
  let n := r.natPred
  have h : r ≤ n.succPNat := (PNat.succPNat_natPred r).ge
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have he : Ideal.Quotient.mk ((C'.fractionFactorialSystem b.len N).level n) (fractionMap N g θ y) =
      (fractionFactorialMap N g θ x).val n := by
    rw [fractionFactorialMap_apply, ← hy]
    rfl
  rw [C'.fractionProject_apply b.len N s' r' n (hr.trans h) _ _ he,
    C.fractionProject_apply a.len N s r n h _ _ hy]
  rfl

/-- The comparison to the completed charts of ADIV v1 is natural. -/
theorem fractionToCompleted_natural [Smooth f] (g : C.Refines C') (θ : a ⟶ b)
    (x : C.fractionFactorialLimit a.len N) :
    C'.fractionToCompleted b.len N (fractionFactorialMap N g θ x) =
      completedMap N g θ (C.fractionToCompleted a.len N x) := by
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ _ (C'.fractionFactorial_le_precision b.len N n)
    ((fractionFactorialMap N g θ x).val n) = Ideal.quotientMap _ _
      (precision_map N g θ (le_refl n.succPNat) (le_refl n.succPNat))
      (Ideal.quotientMap _ _ (C.fractionFactorial_le_precision a.len N n) (x.val n))
  rw [fractionFactorialMap_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy]
  exact congrArg (Ideal.Quotient.mk ((C'.precisionSystem b.len N).level n))
    (RingHom.congr_fun (fractionCompletion_natural N g θ) y).symm

end Naturality
end DiagonalChart

namespace PrecisionIndex
open DiagonalChart
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

/-- The comparison to the full coefficient diagram on F, before any
assumption of smoothness or I-crystallinity. -/
@[expose] def fractionProjections :
    (CategoryTheory.Prod.fst (DiagonalChart f × SimplexCategory) (ℕ+ × ℕ+)ᵒᵈ ⋙
      fractionFactorialDiagram f N) ⟶ fractionCoefficients f N where
  app i := ConcreteCategory.ofHom (C := CommAlgCat A)
    (i.1.1.fractionProject i.1.2.len N i.2.1 i.2.2)
  naturality _ _ g := CommAlgCat.hom_ext (AlgHom.ext
    (fractionProject_natural N (leOfHom g.1.1) g.1.2 (leOfHom g.2).1 (leOfHom g.2).2))

end PrecisionIndex
end Masullo.ADIV
