module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Nerve

/-! Complete, Proposition I.3.5.4.1, p. 106. The base rule on the entire
completed polynomial block. Here differentiation preserves each (aᵣ)
and can be computed without refining the representative. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}

section

private theorem base_extension (i : Fin d) :
    ∃ D : (baseSystem d).limit →+ (baseSystem d).limit,
      Residue.Extends (baseSystem d) id (jacksonPolynomial i).toAddMonoidHom D := by
  refine Residue.exists_extension _ _ _ monotone_id ?_
  intro r p hp
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  change jacksonPolynomial i (algebraMap S P[d] (Hab.a r) * q) ∈ (baseSystem d).level r
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

private theorem base_extension_mul (i : Fin d) (x y : (baseSystem d).limit) :
    (base_extension i).choose (x * y) = (base_extension i).choose x * y +
      (x + (baseSystem d).of (MvPolynomial.C h * MvPolynomial.X i) *
        (base_extension i).choose x) * (base_extension i).choose y := by
  refine (base_extension i).choose_spec.mul (fun _ => le_rfl) _ ?_ x y
  intro p q
  change jacksonPolynomial i (p * q) = jacksonPolynomial i p * q +
    (p + MvPolynomial.C h * MvPolynomial.X i * jacksonPolynomial i p) * jacksonPolynomial i q
  rw [jacksonPolynomial_mul, jacksonPolynomial_difference, add_sub_cancel]

private theorem base_extension_const (i : Fin d) (c : Habiro) :
    (base_extension i).choose (habiroBase d c) = 0 := by
  apply Subtype.ext
  funext r
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (proj r c)
  rw [proj_apply] at hs
  have he : (habiroBase d c).val r = Ideal.Quotient.mk _ (MvPolynomial.C s) :=
    Residue.map habiroSystem (baseSystem d) (algebraMap S P[d])
      (fun _ => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _)))
      (x := c) hs.symm
  refine ((base_extension i).choose_spec r _ _ he).trans ?_
  exact (congrArg (Ideal.Quotient.mk _) (polynomial_C i s)).trans (map_zero _)

end

/-- The Habiro-linear Jackson derivative on lim A₀[q]/(aᵣ). -/
def completedPartial (i : Fin d) : (baseSystem d).limit →+ (baseSystem d).limit :=
  (base_extension i).choose

/-- Linearity over the Habiro ground ring. -/
theorem completedPartial_habiro (i : Fin d) (c : Habiro) (x : (baseSystem d).limit) :
    completedPartial i (habiroBase d c * x) = habiroBase d c * completedPartial i x := by
  rw [completedPartial, base_extension_mul, base_extension_const, zero_mul, mul_zero, add_zero,
    zero_add]

/-- Compute the derivative modulo the same factorial as the input. -/
theorem completedPartial_residue (i : Fin d) :
    Residue.Extends (baseSystem d) id (jacksonPolynomial i).toAddMonoidHom
      (completedPartial i) := (base_extension i).choose_spec

/-- Commutation on the whole completed base. -/
theorem completedPartial_commute (i j : Fin d) :
    Function.Commute (completedPartial i) (completedPartial j) :=
  (completedPartial_residue i).commute (completedPartial_residue j) (polynomial_commute i j)

/-- The dilation on the completed base. -/
def completedShift (i : Fin d) : (baseSystem d).limit →+* (baseSystem d).limit :=
  (baseSystem d).map (baseSystem d) (jacksonShift i).toRingHom id monotone_id fun r => by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change jacksonShift i (algebraMap S P[d] (Hab.a r)) ∈ (baseSystem d).level r
    rw [AlgHom.commutes]
    exact Ideal.mem_span_singleton_self _

/-- The difference formula holds without h-torsion cancellation. -/
theorem completedShift_apply (i : Fin d) (x : (baseSystem d).limit) :
    completedShift i x = x + (baseSystem d).of (MvPolynomial.C h * MvPolynomial.X i) *
      completedPartial i x := by
  apply Subtype.ext
  funext r
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val r)
  have hx : ((completedShift i) x).val r = Ideal.Quotient.mk _ (jacksonShift i p) := by
    unfold completedShift
    exact Residue.map _ _ _ _ hp.symm
  have hd : (completedPartial i x).val r =
      Ideal.Quotient.mk _ (jacksonPolynomial i p) := completedPartial_residue i r x p hp.symm
  change _ = x.val r + Ideal.Quotient.mk _ (MvPolynomial.C h * MvPolynomial.X i) *
    (completedPartial i x).val r
  rw [hx, hd, ← hp, ← map_mul, jacksonPolynomial_difference, map_sub, add_sub_cancel]

/-- Twisted product rule on the entire completed polynomial base. -/
theorem completedPartial_mul (i : Fin d) (x y : (baseSystem d).limit) :
    completedPartial i (x * y) = completedPartial i x * y +
      completedShift i x * completedPartial i y := by
  rw [completedShift_apply]
  exact base_extension_mul i x y

/-- Each finite presentation intertwines the two continuous extensions.
A precision finer than r is used just on the envelope side. -/
theorem stageBase_partial (V : generators F E) (a : SimplexCategory) (i : Fin d)
    (x : (baseSystem d).limit) :
    stagePartial F V a i (stageBase F V a x) = stageBase F V a (completedPartial i x) := by
  let U := toric F V a
  let k := indices F V a (.inl i)
  have hd : Residue.Extends (baseSystem d) (fun r => 3 * (r + 1))
      (jacksonPolynomial i).toAddMonoidHom (completedPartial i) :=
    fun r x p hp => completedPartial_residue i r x p
      (Residue.lower (baseSystem d) (m := r) (n := 3 * (r + 1)) (by omega) hp)
  refine (hd.natural (envelopePartial_residue U k) (fractionalBase F V a)
    (fractionalBase_level F V a) ?_ x).symm
  intro p
  exact (congrArg (algebraMap _ (U.toAmbient.Bf U.J)) (basePolynomial_jackson F V a i p)).trans
    (fractionPartial_coeff U k _).symm

/-- The colimit derivative acts on all completed base scalars. -/
theorem nerveBase_partial (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (x : (baseSystem d).limit) :
    nervePartial F E a i (nerveBase F E a x) = nerveBase F E a (completedPartial i x) := by
  let := generators_filtered F E
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
  rw [nerveBase_apply F V, nerveBase_apply F V, nervePartial_inclusion, stageBase_partial]

/-- The common dilation extends the completed polynomial dilation. -/
theorem nerveBase_shift (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (x : (baseSystem d).limit) :
    nerveShift F E a i (nerveBase F E a x) = nerveBase F E a (completedShift i x) := by
  rw [nerveShift_apply, nerveBase_partial, completedShift_apply, map_add, map_mul]
  rfl

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The twisted
base rule on terms before Taylor completion, for arbitrary completed scalars. -/
theorem nerveBase_leibniz (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (r : (baseSystem d).limit) (x : (nerve F E).obj a) :
    nervePartial F E a i (nerveBase F E a r * x) =
      nerveBase F E a (completedPartial i r) * x +
        nerveBase F E a (completedShift i r) * nervePartial F E a i x := by
  rw [nervePartial_mul, ← nerveShift_apply, nerveBase_partial, nerveBase_shift]

end Masullo.ADII.Scholze.RelativeNerve
