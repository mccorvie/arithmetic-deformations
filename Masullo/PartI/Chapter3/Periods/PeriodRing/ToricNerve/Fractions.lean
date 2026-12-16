module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Lift

/-! Complete I.3.5.3.1, p. 102. Uncompleted lifts induce the original
maps of the fractional factors. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory TauCeti TauCeti.DeltaRing
local notation "S" => Polynomial ℤ
variable (p : Nat.Primes)
local instance factFractions : Fact p.val.Prime := ⟨p.property⟩
variable {P R : Type} [CommRing P] [Algebra S P] [CommRing R] [Algebra S R] (V : Setup P R)
  {P' R' : Type} [CommRing P'] [Algebra S P'] [CommRing R'] [Algebra S R'] (W : Setup P' R')

private theorem prime_unit (L : Ambient P) : IsUnit (p.val : Localization (L.denoms p)) := by
  have hp : (p.val : P) ∈ L.denoms p := by
    apply (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom ≤ L.denoms p)
    exact ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero),
      Int.cast_natCast _⟩
  simpa only [map_natCast] using IsLocalization.map_units (Localization (L.denoms p))
    (⟨_, hp⟩ : L.denoms p)

private theorem q_unit (L : Ambient P) :
    IsUnit (algebraMap P (Localization (L.denoms p)) (algebraMap S P (qInt p.val))) := by
  have hd : algebraMap S P (qInt p.val) ∈ L.denoms p := by
    apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
    exact Submonoid.subset_closure ⟨0, rfl⟩
  exact IsLocalization.map_units _ (⟨_, hd⟩ : L.denoms p)

local notation "L(" U ")" => Presentation.toAmbient (Setup.toPresentation U)
local notation "J(" U ")" => Presentation.J (Setup.toPresentation U)
local notation "frac(" U ")" =>
  Classical.choose (ExistsUnique.exists (Setup.exists_factorComparison U p))

private def toLoc : V.E p →+* Localization (V.denoms p) :=
  (V.Ef V.J p).val.toRingHom.comp (frac(V)).toRingHom

private theorem loc_coeff (x : P) : toLoc p V (algebraMap P (V.E p) x) =
    algebraMap P (Localization (V.denoms p)) x :=
  ((V.Ef V.J p).val.comp frac(V)).commutes x

private theorem loc_delta :
    letI := V.localizationDelta p
    IsDeltaMap p.val (toLoc p V) := by
  let L := V.toAmbient
  let A := L.Ef V.J p
  let := L.deltaRing p
  let := L.localizationDelta p
  have hx (s : V.indices) : V.x s ∈ V.toPresentation.J := by
    rw [← show Ideal.span (Set.range V.x) = V.toPresentation.J from V.generates]
    exact Ideal.subset_span ⟨s, rfl⟩
  let u (s : V.indices) : A := L.fractionGenerator V.J p (V.x s) (hx s) 0
  have hc : IsDeltaMap p.val (algebraMap P A) :=
    (L.localizationCoeff_isDeltaMap p).codRestrict A.toSubring
      (L.delta_mem_Ef V.J p) (fun x => A.algebraMap_mem x)
  have hmul (s : V.indices) : algebraMap P A (algebraMap S P (qInt p.val)) * u s =
      algebraMap P A (V.lambda.adams p.val (V.x s)) := by
    let d : L.denoms p := ⟨algebraMap S P (qInt p.val), by
      apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
      exact Submonoid.subset_closure ⟨0, rfl⟩⟩
    exact Subtype.ext ((congrArg (algebraMap P (Localization (L.denoms p)) d.val * ·)
      (Localization.mk_eq_mk'_apply (L.lambda.adams p.val (V.x s)) d)).trans
        (IsLocalization.mk'_spec' _ _ d))
  obtain ⟨f, ⟨hf, hfu⟩, _⟩ := V.existsUnique_deltaLift p A hc u hmul
  have hinc : IsDeltaMap p.val A.val.toRingHom :=
    isDeltaMap_subtype_subring A.toSubring (L.delta_mem_Ef V.J p)
  have he : frac(V) = f := by
    refine (V.exists_factorComparison p).unique (V.exists_factorComparison p).exists.choose_spec ?_
    intro s j
    have hcomm : Function.Semiconj (A.val.toRingHom.comp f.toRingHom)
        (delta p.val) (delta p.val) := (hinc.comp hf).map_delta
    exact (hcomm.iterate_right j (V.generator p s)).trans
      (congrArg ((L.localizationDelta p).delta^[j]) (congrArg Subtype.val (hfu s)))
  unfold toLoc
  rw [he]
  exact hinc.comp hf

private theorem local_delta (f : PresentationMap L(V) J(V) L(W) J(W)) :
    letI := V.localizationDelta p
    letI := W.localizationDelta p
    IsDeltaMap p.val (f.localized p) := by
  let := V.localizationDelta p
  let := W.localizationDelta p
  let := V.toAmbient.deltaRing p
  let := W.toAmbient.deltaRing p
  have hc (x : P) : f.localized p (algebraMap P _ x) =
      algebraMap P' (Localization (W.denoms p)) (f.toRingHom x) :=
    IsLocalization.map_eq _ _
  rw [isDeltaMap_iff_comp_frobenius (prime_unit p W.toAmbient).isRegular]
  apply IsLocalization.ringHom_ext (V.denoms p)
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, hc, ← (V.localizationCoeff_isDeltaMap p).map_frobenius,
    ← (W.localizationCoeff_isDeltaMap p).map_frobenius,
    (PeriodEnvelope.presentation_delta p f).map_frobenius]

/-- The fractional interpretation of any delta lift is the original map
of localizations. The regularity argument takes place after localization. -/
theorem lift_fraction (f : PresentationMap L(V) J(V) L(W) J(W))
    (g : V.E p →+* W.E p) (hg : IsDeltaMap p.val g)
    (hc : g.comp (algebraMap P (V.E p)) = (algebraMap P' (W.E p)).comp f.toRingHom)
    (x : V.E p) : f.localized p (frac(V) x) = (frac(W) (g x)).val := by
  let := V.localizationDelta p
  let := W.localizationDelta p
  have ht (a : P) :
      ((f.localized p).comp (toLoc p V)) (algebraMap P (V.E p) a) =
        algebraMap P' (Localization (W.denoms p)) (f.toRingHom a) := by
    rw [RingHom.comp_apply, loc_coeff]
    exact IsLocalization.map_eq _ _
  refine RingHom.congr_fun (lift_unique p V _ _ ((local_delta p V W f).comp (loc_delta p V))
    ((loc_delta p W).comp hg) ?_ ?_) x
  · apply RingHom.ext
    intro a
    rw [RingHom.comp_apply, ht, RingHom.comp_assoc, hc, RingHom.comp_apply,
      RingHom.comp_apply, loc_coeff]
  · rw [ht, f.over]
    exact (q_unit p W.toAmbient).isRegular

end Masullo.ADII.Scholze.ToricNerve
