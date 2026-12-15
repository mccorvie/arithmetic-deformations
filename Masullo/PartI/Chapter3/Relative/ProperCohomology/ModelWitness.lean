module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Connections
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComparisons
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete
import Masullo.PartI.Chapter3.Relative.ProperCohomology.IdentityComparison

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1 and Corollary 9.3.2, pp. 26–28.
Complete, Theorem I.3.5.5.1 and Corollary I.3.5.5.2, pp. 107–110.

The witnesses in `Sec9e2` for a given relative complex model. The framed
calculation and the comparison with the nonnegative complex use the same
chain algebra. For the identity scheme we also evaluate affine descent at
the identity chart to pass from that complex to derived global sections. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII.Higher
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "Qn(" R ")" =>
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Ah(R) : Type 1) ⋙ DerivedCategory.Q

section Model

variable {R : Type} [CommRing R] {F : ZFrame 1 R}
  {K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R))}
  {G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ}

/-- Both witnesses use the framed computation of the supplied model at a smooth algebra. -/
private theorem framedModelIso (hm : IsRelativeComplexModel F K G)
    (E : (smoothAlgebras R).FullSubcategory) {e : ℕ} (L : RelFrame 1 e R E.obj)
    (hF : L.base = F) :
    Nonempty ((Qn(R)).obj L.relComplex ≅ (Qn(R)).obj (G.obj E)) := by
  obtain ⟨a⟩ := hm.1.2.1 E L hF
  obtain ⟨κ, hκ⟩ := hm.2.2.2.2.2
  have : IsIso (DerivedCategory.Q.map (κ.app E)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hκ E)
  exact ⟨a.symm ≪≫ asIso (DerivedCategory.Q.map (κ.app E))⟩

/-- Transport the unit class through both comparisons, undoing the extension by
zero to negative degrees on each side. -/
private theorem lineModelH0 (hm : IsRelativeComplexModel F K G)
    (E : (smoothAlgebras R).FullSubcategory) [Nontrivial E.obj] (U : RelFrame 1 1 R E.obj)
    (hF : U.base = F) : ¬ Limits.IsZero ((G.obj E).homology 0) := by
  obtain ⟨a⟩ := framedModelIso hm E U hF
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} Ah(R)) 0
  let c (M : CochainComplex (ModuleCat.{0} Ah(R)) ℕ) : H.obj ((Qn(R)).obj M) ≅ M.homology 0 :=
    (DerivedCategory.homologyFunctorFactors _ 0).app (M.extend ComplexShape.embeddingUpNat) ≪≫
      M.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl
  let i := (c U.relComplex).symm ≪≫ H.mapIso a ≪≫ c (G.obj E)
  intro hz
  have := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso i)
  exact U.unitClass_ne_zero (Subsingleton.elim _ _)

open Projectivity

/-- On the identity affine chart the comparison with the chosen resolution
evaluates to the comparison with global sections. -/
private theorem identityModelSections (hm : IsRelativeComplexModel F K G) :
    Nonempty ((Qn(R)).obj F.identityChart.relComplex ≅
      relEtaleSections (𝟙 (Spec (CommRingCat.of R))) G) := by
  let f := 𝟙 (Spec (CommRingCat.of R))
  let U := Scheme.AffineEtale.mk f
  let E : (smoothAlgebras R).FullSubcategory := ⟨CommAlgCat.of R R, smoothAlgebras_self R⟩
  let i : (relChartRings f).obj (op U) ≅ E :=
    (smoothAlgebras R).isoMk (relChartRing_witness (R := R)).some
  obtain ⟨a⟩ := framedModelIso hm E F.identityChart rfl
  obtain ⟨u, hu⟩ := relChartComparison_quasiIso f G (smoothScheme_of_frame f F)
    (relEtaleComplex_choice f G) (relChart_satisfies f F G hm fun g => relDeRhamMap_choice g)
  let v := (((evaluation _ (ModuleCat.{0} Ah(R))).obj (op U)).mapHomologicalComplex
    (.up ℕ)).map u
  have hv : QuasiIso v := (HomologicalComplex.quasiIso_iff_evaluation u).mp hu (op U)
  have : IsIso ((Qn(R)).map v) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr hv)
  let b := asIso ((Qn(R)).map v)
  rw [relEtaleSections_choice]
  exact ⟨a ≪≫ (G ⋙ Qn(R)).mapIso i.symm ≪≫ b⟩

/-- Paper: Complete Theorem I.3.5.5.1 and Corollary I.3.5.5.2, pp. 107, 109.
For this model, the base with its identity map has finite projective de Rham
cohomology and a nonzero degree-zero group with nonzero base operator. -/
theorem IsRelativeComplexModel.relative_joint_witness [Nontrivial R]
    (hm : IsRelativeComplexModel F K G) :
    let f := 𝟙 (Spec (CommRingCat.of R))
    ∃ C : QConnection F (relCoh (R := R) f G 0),
      IsRelativeComplexModel F K G ∧ ProperProjective G ∧
      IsProper f ∧ (∀ i : ℤ, Module.Finite R (relDeRhamCoh f i) ∧
        Module.Projective R (relDeRhamCoh f i)) ∧ Nontrivial (relCoh (R := R) f G 0) ∧
      C.D 0 ≠ 0 := by
  let f := 𝟙 (Spec (CommRingCat.of R))
  obtain ⟨a⟩ := identityModelSections hm
  obtain ⟨hp, hd⟩ := relDeRhamCoh_witness R
  exact ⟨relCohConnectionOfFrame f G F.identityChart a rfl 0, hm, properProjective_of_model hm,
    hp, hd, relCohConnectionOfFrame_nontrivial f G F.identityChart a rfl 0⟩

/-- Paper: Complete Theorem I.3.5.5.1 and Corollary I.3.5.5.2, pp. 107, 109.
The conclusion of `relative_joint_witness` with the supplied model as witness. -/
theorem relative_joint_witness_of_model [Nontrivial R] (hm : IsRelativeComplexModel F K G) :
    let f := 𝟙 (Spec (CommRingCat.of R))
    ∃ (K' : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R)))
      (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ)
      (C : QConnection F (relCoh (R := R) f L 0)),
      IsRelativeComplexModel F K' L ∧ ProperProjective L ∧
      IsProper f ∧ (∀ i : ℤ, Module.Finite R (relDeRhamCoh f i) ∧
        Module.Projective R (relDeRhamCoh f i)) ∧ Nontrivial (relCoh (R := R) f L 0) ∧
      C.D 0 ≠ 0 :=
  ⟨K, G, hm.relative_joint_witness⟩

end Model

section PolynomialLine

/-- For one fibre parameter the single coefficient of its differential is one. -/
private theorem lineDifferential_ne_zero {R E : Type} [CommRing R] [CommRing E]
    [Algebra R E] [Nontrivial E] (U : RelFrame 1 1 R E) :
    U.relDifferential 0 ≠ 0 := by
  let j := Fin.natAdd 1 (0 : Fin 1)
  let y := U.total.lift.t j
  have hy : U.relPartial 0 y = 1 := by
    have hh : algebraMap S Ah(E) h = algebraMap S Ah(E) Polynomial.X - 1 :=
      (map_sub (algebraMap S Ah(E)) Polynomial.X 1).trans (by rw [map_one])
    apply U.total.lift.ht_regular j
    beta_reduce
    rw [RelFrame.relPartial, U.total.lift.partial_difference, U.total.lift.shift_t,
      ite_eq_left rfl, hh, sub_mul, one_mul, mul_one]
  let I : Fin 1 ↪o Fin 1 := RelEmbedding.refl _
  let ω : (Fin 0 ↪o Fin 1) → RelFrame.relCoeff R E := fun _ => y
  have hdy : (U.relDifferential 0).hom ω I = (1 : Ah(E)) := by
    rw [RelFrame.relDifferential, ModuleCat.hom_ofHom, LinearMap.pi_apply,
      Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul]
    exact hy
  intro h0
  rw [h0] at hdy
  have : Nontrivial Ah(E) := (constAug E).domain_nontrivial
  exact zero_ne_one (α := Ah(E)) hdy

/-- The identity pullback fixes the nonzero empty wedge. -/
private theorem relDeRham_id_ne_zero {R : Type} [CommRing R]
    (E : (smoothAlgebras R).FullSubcategory) [Nontrivial E.obj] :
    (relDeRham R).map (𝟙 E) ≠ 0 := by
  rw [(relDeRham R).map_id]
  intro he
  let e := exteriorPower.zeroEquiv E.obj (KaehlerDifferential R E.obj)
  have h0 := congrArg (fun f : (relDeRham R).obj E ⟶ (relDeRham R).obj E => f.f 0) he
  have hx : e.symm 1 = 0 := ConcreteCategory.congr_hom h0 (e.symm 1)
  exact one_ne_zero (e.symm.injective (hx.trans (map_zero _).symm))

local notation "P" => MvPolynomial (Fin 1) ℤ

variable {K : (smoothAlgebras P).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(P))}
  {G : (smoothAlgebras P).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(P)) ℕ}

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For this model over the
polynomial base, the smooth polynomial line has a nonzero relative
differential, a nonzero de Rham identity and nonzero degree-zero cohomology. -/
theorem IsRelativeComplexModel.relative_line_witness
    (hm : IsRelativeComplexModel (ZFrame.polynomial 1) K G) :
    ∃ (E : (smoothAlgebras P).FullSubcategory) (U : RelFrame 1 1 P E.obj),
      IsRelativeComplexModel (ZFrame.polynomial 1) K G ∧ ProperProjective G ∧
      U.base = ZFrame.polynomial 1 ∧ U.relDifferential 0 ≠ 0 ∧
      (relDeRham P).map (𝟙 E) ≠ 0 ∧
      ¬ Limits.IsZero ((G.obj E).homology 0) := by
  let E : (smoothAlgebras P).FullSubcategory :=
    ⟨CommAlgCat.of P (MvPolynomial (Fin 1) P),
      inferInstanceAs (Algebra.Smooth P (MvPolynomial (Fin 1) P))⟩
  let U : RelFrame 1 1 P E.obj :=
    ⟨ZFrame.polynomial 1, AlgHom.id _ _, RingHom.Etale.of_bijective Function.bijective_id⟩
  have : Nontrivial E.obj := inferInstanceAs (Nontrivial (MvPolynomial (Fin 1) P))
  exact ⟨E, U, hm, properProjective_of_model hm, rfl, lineDifferential_ne_zero U,
    relDeRham_id_ne_zero E, lineModelH0 hm E U rfl⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The conclusion of
`relative_line_witness` with the supplied model as witness. -/
theorem relative_line_witness_of_model (hm : IsRelativeComplexModel (ZFrame.polynomial 1) K G) :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    ∃ (K' : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R)))
      (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ)
      (E : (smoothAlgebras R).FullSubcategory) (U : RelFrame 1 1 R E.obj),
      IsRelativeComplexModel F K' L ∧ ProperProjective L ∧
      U.base = F ∧ U.relDifferential 0 ≠ 0 ∧
      (relDeRham R).map (𝟙 E) ≠ 0 ∧
      ¬ Limits.IsZero ((L.obj E).homology 0) :=
  ⟨K, G, hm.relative_line_witness⟩

end PolynomialLine

end Masullo.ADII.Scholze
