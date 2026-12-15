module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Resolution

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27, (9.3.1).
Complete, Theorem I.3.5.5.1, p. 108, (I.3.5.5.2).
Compatible rational towers after finite Mayer–Vietoris descent. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry Opposite Masullo.ADII.Higher

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "t(" R ")" => algebraMap S Ah(R) h

variable {X : Scheme.{0}} {R B : Type} [CommRing R] [CommRing B]
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]

section Cover

variable {n : ℕ} (F : cube n (Discrete Unit) ⥤ (↥X.affineOpens)ᵒᵖ)

/-- Integral comparison restricted to one finite diagram of affine opens.
Only the indicated vertices and the restrictions between them need to
be compared, with no rationalization or precision variable. -/
@[expose] def CoverComparison
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
    (J : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ) : Prop :=
  ∃ u : F ⋙ (affineCharts X).op ⋙ relChartRings f ⋙ G ⋙
        ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} B) ⟶
      F ⋙ affineInclusion X ⋙ (openEtale X).op ⋙ sections (J.extend ComplexShape.embeddingUpNat),
    ∀ i, QuasiIso (u.app i)

/-- An affine étale comparison works on each finite open diagram. -/
theorem AffineComparison.on_cover
    {G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    {J : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ}
    (h : AffineComparison f G J) : CoverComparison f F G J := by
  obtain ⟨u, hu⟩ := compare_affineOpens f G J h
  exact ⟨Functor.whiskerLeft F u, fun i => hu (F.obj i)⟩

/-- The integral input for one sheaf complex. A complex of sections on
opens computes the given global sections at the top, is exact on pairs,
and admits the chart comparison on the specified finite diagram. -/
@[expose] def IntegralSections
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
    (L : DerivedCategory (ModuleCat.{0} B)) : Prop :=
  ∃ P : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{0} B) ℤ, ExactOnPairs P ∧
    Nonempty (Q.obj (P.obj (op ⊤)) ≅ L) ∧
    ∃ u : F ⋙ (affineCharts X).op ⋙ relChartRings f ⋙ G ⋙
        ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} B) ⟶ F ⋙ affineInclusion X ⋙ P,
      ∀ i, QuasiIso (u.app i)

/-- A chart comparison against an injective resolution supplies all the
integral input. In particular two-open exactness is automatic. -/
theorem IntegralSections.of_cover
    {G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    {J : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ}
    (hi : ∀ i, Injective (J.X i)) (h : CoverComparison f F G J)
    {L : DerivedCategory (ModuleCat.{0} B)} (e : atIdentity J ≅ L) :
    IntegralSections f F G L := by
  let K := J.extend ComplexShape.embeddingUpNat
  have hK (i : ℤ) : Injective (K.X i) := by unfold K; infer_instance
  exact ⟨(openEtale X).op ⋙ sections K, exactOnPairs_injective K hK,
    ⟨identityIso J ≪≫ e⟩, h⟩

/-- The same finite diagram of affine opens computes either integral
complex. The result makes no change of coefficients. -/
theorem IntegralSections.totalIso
    {G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    {L : DerivedCategory (ModuleCat.{0} B)} (h : IntegralSections f F G L)
    (hc : Computes ((Functor.const (Discrete Unit)).obj (op (⊤ : X.Opens))) n
      (F ⋙ affineInclusion X)) :
    Nonempty (Q.obj (chartTotal n (F ⋙ (affineCharts X).op ⋙ relChartRings f) G
      (Discrete.mk ())) ≅ L) := by
  obtain ⟨P, hp, ⟨e⟩, u, hu⟩ := h
  obtain ⟨v, hv⟩ := hc B P hp
  let i := Discrete.mk ()
  have := hv i
  have hq := total_quasi n (I := Discrete Unit) u hu i
  let a := ((total _ n (Discrete Unit)).map u).app i
  have : IsIso (Q.map a) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  let b := asIso (Q.map a)
  let c := asIso (Q.map (v.app i))
  exact ⟨b ≪≫ c.symm ≪≫ e⟩

/-- Paper: ADII Theorem 9.3.1, p. 27, (9.3.1), and Complete Theorem
I.3.5.5.1, p. 108, (I.3.5.5.2). From the affine rational diagrams and
integral section models, obtain the compatible rational tower isomorphism
on the two global complexes. -/
theorem rational_of_integral
    (hc : Computes ((Functor.const (Discrete Unit)).obj (op (⊤ : X.Opens))) n
      (F ⋙ affineInclusion X))
    {G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ}
    {L : DerivedCategory (ModuleCat.{0} Ah(R))} {M : DerivedCategory (ModuleCat.{0} R)}
    (hg : RationalDiagrams G) (hG : IntegralSections f F G L)
    (hΩ : IntegralSections f F (relDeRham R) M) :
    RationalComparison t(R) L M := by
  obtain ⟨e⟩ := IntegralSections.totalIso f F hG hc
  obtain ⟨a⟩ := IntegralSections.totalIso f F hΩ hc
  let D := F ⋙ (affineCharts X).op ⋙ relChartRings f
  have hp := Paired.totalize n ((paired_of_rational G hg).restrict D)
  exact hp.comparison (Discrete.mk ()) (constAug R) (regular_parameter R)
    (constAug_comp_constIncl R) (ker_constAug R) e a

private theorem integral_chosen
    {H : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    (h : CoverComparison f F H (exists_relResolution f H).choose)
    {L : DerivedCategory (ModuleCat.{0} B)} (e : resolutionSections f H ≅ L) :
    IntegralSections f F H L := by
  obtain ⟨_, _, hi⟩ := (exists_relResolution f H).choose_spec
  exact IntegralSections.of_cover f F hi h e

end Cover

section Relative

variable [IsProper f]
  {G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ}

/-- Paper: ADII Theorem 9.3.1, p. 27, and Complete Theorem I.3.5.5.1,
p. 108. One finite diagram works simultaneously for both integral
resolutions. The tower isomorphism on the chart totals is unconditional
given the affine rational diagrams. To identify the towers on the
resolutions it suffices to compare sections on just this diagram. -/
theorem proper_finite_reduction (hg : RationalDiagrams G) :
    ∃ (n : ℕ) (F : cube n (Discrete Unit) ⥤ (↥X.affineOpens)ᵒᵖ),
      let D := F ⋙ (affineCharts X).op ⋙ relChartRings f
      Computes ((Functor.const (Discrete Unit)).obj (op (⊤ : X.Opens))) n
        (F ⋙ affineInclusion X) ∧
      RationalComparison t(R) (Q.obj (chartTotal n D G (Discrete.mk ())))
        (Q.obj (chartTotal n D (relDeRham R) (Discrete.mk ()))) ∧
      (CoverComparison f F G (exists_relResolution f G).choose →
        CoverComparison f F (relDeRham R) (exists_relResolution f (relDeRham R)).choose →
        RationalComparison t(R) (resolutionSections f G) (resolutionSections f (relDeRham R))) := by
  obtain ⟨n, F, hc⟩ := proper_diagram f
  refine ⟨n, F, hc, rational_chartTotal hg n _ (Discrete.mk ()), fun hG hΩ => ?_⟩
  exact rational_of_integral f F hc hg (integral_chosen f F hG (Iso.refl _))
    (integral_chosen f F hΩ (Iso.refl _))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For the actual chosen injective
resolutions the only further inputs are affine étale descent for each
integral complex. No compatibility in precision is assumed globally. -/
theorem rational_resolution (hg : RationalDiagrams G)
    (hG : AffineComparison f G (exists_relResolution f G).choose)
    (hΩ : AffineComparison f (relDeRham R) (exists_relResolution f (relDeRham R)).choose) :
    RationalComparison t(R) (resolutionSections f G) (resolutionSections f (relDeRham R)) := by
  obtain ⟨n, F, _, _, h⟩ := proper_finite_reduction f hg
  exact h (AffineComparison.on_cover f F hG) (AffineComparison.on_cover f F hΩ)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The third condition of
`GlobalComparisons` for a relative model, given affine descent.
The last two isomorphisms identify the chosen resolution evaluations with
`relEtaleSections`, whose defining body is private to `Sec9e2`. -/
theorem rational_of_model {d : ℕ} {F : ZFrame d R}
    {K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R))}
    (h : IsRelativeComplexModel F K G)
    (hG : AffineComparison f G (exists_relResolution f G).choose)
    (hΩ : AffineComparison f (relDeRham R) (exists_relResolution f (relDeRham R)).choose)
    (eG : resolutionSections f G ≅ relEtaleSections f G)
    (eΩ : resolutionSections f (relDeRham R) ≅ relEtaleSections f (relDeRham R)) :
    RationalComparison t(R) (relEtaleSections f G) (relEtaleSections f (relDeRham R)) := by
  obtain ⟨n, D, hc⟩ := proper_diagram f
  exact rational_of_integral f D hc h.2.1
    (integral_chosen f D (AffineComparison.on_cover f D hG) eG)
    (integral_chosen f D (AffineComparison.on_cover f D hΩ) eΩ)

end Relative
end Masullo.ADII.Scholze.Projectivity.GlobalRational
