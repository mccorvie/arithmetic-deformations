module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeForms.Reduction
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# The derived special fibre on a relative étale chart

ADII v1, Theorem 9.3.1, pp. 26–27 (`thm:s2-rel`, lines 1741–1796).
Complete, Theorem I.3.5.5.1, pp. 107–108 (`1:thm:s2-rel`, lines 8357–8419).

For a fixed `RelFrame` we identify the reduction of `relComplex` with the
relative de Rham complex. The coordinate calculation uses increasing embeddings
as in §6.2, with the derivation taken over the framed base. The final comparison
uses the canonical scalar extension map on the extension by zero to ℤ.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelFrame

open CategoryTheory KaehlerDifferential CochainComplex.DerivedExtensionScalars
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)

variable {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable (L : RelFrame d e R E)

section Coordinates

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The basis of relative differentials
obtained by étale base change from the polynomial fibre variables. -/
def differentialBasis : Module.Basis (Fin e) E (Ω[E⁄R]) :=
  let P := MvPolynomial (Fin e) R
  letI : Algebra P E := L.y.toRingHom.toAlgebra
  letI : IsScalarTower R P E := IsScalarTower.of_algebraMap_eq (fun r => (L.y.commutes r).symm)
  letI : Algebra.Etale P E := L.etale
  ((mvPolynomialBasis R (Fin e)).baseChange E).map (tensorKaehlerEquivOfFormallyEtale R P E)

/-- The basis vector corresponding to a parameter is its universal relative differential. -/
theorem differentialBasis_apply (i : Fin e) :
    L.differentialBasis i = D R E (L.y (MvPolynomial.X i)) := by
  let P := MvPolynomial (Fin e) R
  let : Algebra P E := L.y.toRingHom.toAlgebra
  have : IsScalarTower R P E := IsScalarTower.of_algebraMap_eq (fun r => (L.y.commutes r).symm)
  have : Algebra.Etale P E := L.etale
  rw [differentialBasis, Module.Basis.map_apply]
  apply (tensorKaehlerEquivOfFormallyEtale R P E).eq_symm_apply.mp
  rw [Module.Basis.baseChange_apply, mvPolynomialBasis_apply]
  exact (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R P E _).symm

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The reduced Jackson derivative is
the corresponding coordinate of the universal relative derivation. -/
theorem coord_D_constAug (i : Fin e) (x : Ah(E)) :
    L.differentialBasis.coord i (D R E (constAug E x)) = constAug E (L.relPartial i x) := by
  obtain ⟨δ, hδ, ht⟩ := L.reduced_relPartial i
  have hc : L.differentialBasis.coord i = δ.liftKaehlerDifferential := by
    apply L.differentialBasis.ext
    intro j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, differentialBasis_apply,
      Derivation.liftKaehlerDifferential_comp_D, ht]
  rw [hc, Derivation.liftKaehlerDifferential_comp_D, hδ]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The basis of relative forms in
the indexing used by `relComplex`, including the empty wedge in degree zero. -/
def formsBasis (p : ℕ) : Module.Basis (Fin p ↪o Fin e) E (⋀[E]^p (Ω[E⁄R])) :=
  (L.differentialBasis.exteriorPower p).reindex Set.powersetCard.ofFinEmbEquiv.symm

/-- The increasing symbol is the ordered exterior product of the indicated differentials. -/
theorem formsBasis_apply (p : ℕ) (I : Fin p ↪o Fin e) :
    L.formsBasis p I = exteriorPower.ιMulti E p (fun i => D R E (L.y (MvPolynomial.X (I i)))) := by
  simp only [formsBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply,
    Function.comp_def, differentialBasis_apply]

private theorem repr_wedge (p : ℕ) (I : Fin p ↪o Fin e) (v : Fin p → Ω[E⁄R]) :
    (L.formsBasis p).repr (exteriorPower.ιMulti E p v) I =
      (Matrix.of fun i j => L.differentialBasis.coord (I j) (v i)).det := by
  simp only [formsBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    Equiv.symm_apply_apply]

/-- Expand along the first row, belonging to the differentiated coefficient.
The minor in column j is the coordinate of the original wedge at the omitted index. -/
private theorem coord_summand (p : ℕ) (K : Fin p ↪o Fin e) (J : Fin (p + 1) ↪o Fin e) (x : E) :
    (L.formsBasis (p + 1)).repr (deRhamDifferential (A := R) p (x • L.formsBasis p K)) J =
      ∑ j, (-1 : ℤ) ^ j.val • L.differentialBasis.coord (J j)
        (D R E ((L.formsBasis p).repr (x • L.formsBasis p K) (j.succAboveOrderEmb.trans J))) := by
  classical
  let c : Fin (p + 1) → E := Fin.cons x (fun i => L.y (MvPolynomial.X (K i)))
  have hd := deRhamDifferential_smul_ιMulti_D (A := R) p c
  simp only [c, Fin.cons_zero, Fin.cons_succ, ← formsBasis_apply] at hd
  rw [hd, repr_wedge, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  let I := j.succAboveOrderEmb.trans J
  have hminor : ((Matrix.of fun i l =>
      L.differentialBasis.coord (J l) (D R E (c i))).submatrix Fin.succ j.succAbove).det =
      (L.formsBasis p).repr (L.formsBasis p K) I := by
    rw [formsBasis_apply L p K, repr_wedge]
    congr 1
  rw [hminor]
  change (-1 : E) ^ j.val * L.differentialBasis.coord (J j) (D R E x) * _ =
    (-1 : ℤ) ^ j.val • L.differentialBasis.coord (J j)
      (D R E ((L.formsBasis p).repr (x • L.formsBasis p K) I))
  by_cases he : K = I
  · subst K
    simp [Module.Basis.repr_self, zsmul_eq_mul]
  · simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm he)]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. In the frame basis the relative exterior
derivative uses the alternating sum over deletions with the signs of `relDifferential`. -/
theorem deRhamDifferential_coord (p : ℕ) (J : Fin (p + 1) ↪o Fin e) (ω : ⋀[E]^p (Ω[E⁄R])) :
    (L.formsBasis (p + 1)).repr (deRhamDifferential (A := R) p ω) J =
      ∑ j, (-1 : ℤ) ^ j.val • L.differentialBasis.coord (J j)
        (D R E ((L.formsBasis p).repr ω (j.succAboveOrderEmb.trans J))) := by
  classical
  conv_lhs => rw [← (L.formsBasis p).sum_repr ω]
  simp only [map_sum, Finsupp.finsetSum_apply, coord_summand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum, ← map_sum, ← map_sum, ← Finsupp.finsetSum_apply, ← map_sum,
    Module.Basis.sum_repr]

end Coordinates

section OrdinaryReduction

/-- Write the actual differential of §9.3 on underlying completed coefficients. -/
private theorem relDifferential_apply (p : ℕ) (x : (Fin p ↪o Fin e) → relCoeff R E)
    (J : Fin (p + 1) ↪o Fin e) :
    (L.relDifferential p).hom x J =
      ∑ j : Fin (p + 1), (-1 : ℤ) ^ j.val •
        L.relPartial (J j) (x (j.succAboveOrderEmb.trans J)) := by
  have he : (L.relDifferential p).hom x J = ∑ j : Fin (p + 1), (((-1 : ℤ) ^ j.val) •
      ((L.relPartialBase (J j)).hom.comp (LinearMap.proj (R := Ah(R))
        (φ := fun _ => relCoeff R E) (j.succAboveOrderEmb.trans J)))) x :=
    LinearMap.sum_apply _ _ _
  exact he

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Augmenting each coefficient in
the relative Jackson differential gives the exterior derivative of the reduced form. -/
theorem deRhamDifferential_reduction (p : ℕ) (x : (Fin p ↪o Fin e) → relCoeff R E) :
    deRhamDifferential (A := R) p
        ((L.formsBasis p).equivFun.symm (fun I => constAug E (x I))) =
      (L.formsBasis (p + 1)).equivFun.symm
        (fun J => constAug E ((L.relDifferential p).hom x J)) := by
  rw [LinearEquiv.eq_symm_apply]
  funext J
  refine (L.deRhamDifferential_coord p J _).trans ?_
  refine Eq.trans ?_ (congrArg (constAug E) (L.relDifferential_apply p x J)).symm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ • L.differentialBasis.coord (J j)
    (D R E ((L.formsBasis p).equivFun ((L.formsBasis p).equivFun.symm _) _)) = _
  rw [LinearEquiv.apply_symm_apply, map_zsmul]
  exact congrArg ((-1 : ℤ) ^ j.val • ·) (L.coord_D_constAug _ _)

local notation "redF" => ModuleCat.extendScalars (constAug R)

private theorem relComplex_d (p : ℕ) : L.relComplex.d p (p + 1) = L.relDifferential p :=
  CochainComplex.of_d (fun n => ModuleCat.of Ah(R) ((Fin n ↪o Fin e) → relCoeff R E))
    L.relDifferential p

/-- The degreewise map is the augmentation on coefficients, followed by the
inverse of the exterior coordinate map. -/
private def formIso (p : ℕ) :
    (redF).obj (ModuleCat.of Ah(R) ((Fin p ↪o Fin e) → relCoeff R E)) ≅
      ModuleCat.of R ↥(⋀[E]^p (Ω[E⁄R])) :=
  ((reduced_coefficients R E (Fin p ↪o Fin e)).choose.trans
    ((L.formsBasis p).equivFun.symm.restrictScalars R)).toModuleIso

private theorem formIso_apply (p : ℕ) (x : (Fin p ↪o Fin e) → relCoeff R E) :
    letI := (constAug R).toAlgebra
    (L.formIso p).hom ((1 : R) ⊗ₜ[Ah(R)] x) =
      (L.formsBasis p).equivFun.symm (fun I => constAug E (x I)) :=
  congrArg (L.formsBasis p).equivFun.symm
    ((reduced_coefficients R E (Fin p ↪o Fin e)).choose_spec x)

/-- Check a square out of an extended module just on the images of generators. -/
private theorem extension_square {A T : Type} [CommRing A] [CommRing T] (q : A →+* T)
    {X Y : ModuleCat.{0} A} {X' Y' : ModuleCat.{0} T}
    (u : X ⟶ Y) (v : X' ⟶ Y') (a : (ModuleCat.extendScalars q).obj X ≅ X')
    (b : (ModuleCat.extendScalars q).obj Y ≅ Y')
    (comm : letI := q.toAlgebra
            ∀ x : X, v (a.hom ((1 : T) ⊗ₜ[A] x)) = b.hom ((1 : T) ⊗ₜ[A] u x)) :
    a.hom ≫ v = (ModuleCat.extendScalars q).map u ≫ b.hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  exact comm

private theorem formIso_comm (p q : ℕ) (hpq : (ComplexShape.up ℕ).Rel p q) :
    (L.formIso p).hom ≫ (deRhamComplex R E).d p q =
      (((redF).mapHomologicalComplex (.up ℕ)).obj L.relComplex).d p q ≫ (L.formIso q).hom := by
  obtain rfl : p + 1 = q := hpq
  change _ = (redF).map (L.relComplex.d p (p + 1)) ≫ _
  rw [deRhamComplex_d, relComplex_d]
  refine extension_square (constAug R) (L.relDifferential p) _ _ _ ?_
  intro x
  exact (congrArg (deRhamDifferential (A := R) p) (L.formIso_apply p x)).trans
    ((L.deRhamDifferential_reduction p x).trans (L.formIso_apply (p + 1) _).symm)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Termwise scalar extension of the
relative Aomoto–Jackson complex along `constAug R` gives the relative de Rham complex. -/
def reductionIso :
    ((ModuleCat.extendScalars (constAug R)).mapHomologicalComplex (.up ℕ)).obj L.relComplex ≅
      deRhamComplex R E :=
  HomologicalComplex.Hom.isoOfComponents L.formIso L.formIso_comm

/-- On a generator of the extended module, the comparison sends the increasing
symbols to the corresponding wedges and reduces the coefficients. -/
theorem reductionIso_apply (p : ℕ) (x : (Fin p ↪o Fin e) → relCoeff R E) :
    letI := (constAug R).toAlgebra
    L.reductionIso.hom.f p ((1 : R) ⊗ₜ[Ah(R)] x) =
      (L.formsBasis p).equivFun.symm (fun I => constAug E (x I)) :=
  L.formIso_apply p x

/-- The inverse sends a form to the array of constant lifts of its coordinates,
viewed in the extended module. -/
theorem reductionIso_inv_apply (p : ℕ) (ω : ⋀[E]^p (Ω[E⁄R])) :
    letI := (constAug R).toAlgebra
    let x : (Fin p ↪o Fin e) → relCoeff R E := fun I => constIncl E ((L.formsBasis p).repr ω I)
    L.reductionIso.inv.f p ω = (1 : R) ⊗ₜ[Ah(R)] x := by
  intro x
  have hw : (L.formsBasis p).equivFun.symm (fun I => constAug E (x I)) = ω := by
    rw [LinearEquiv.symm_apply_eq]
    exact funext fun I => constAug_constIncl E ((L.formsBasis p).repr ω I)
  let u := HomologicalComplex.Hom.isoApp L.reductionIso p
  exact (congrArg u.inv ((L.reductionIso_apply p x).trans hw).symm).trans (u.hom_inv_id_apply _)

end OrdinaryReduction

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For any fixed relative frame, the
derived special fibre of the exact complex of §9.3 is the ordinary relative
de Rham complex in the derived category of the base. -/
def derivedReductionIso :
    (totalDerivedExtensionScalars.{0,0,0} (constAug R)).functor.obj
        (DerivedCategory.Q.obj (L.relComplex.extend ComplexShape.embeddingUpNat)) ≅
      DerivedCategory.Q.obj ((deRhamComplex R E).extend ComplexShape.embeddingUpNat) := by
  let D := totalDerivedExtensionScalars.{0,0,0} (constAug R)
  let F := ModuleCat.extendScalars (constAug R)
  let ι := ComplexShape.embeddingUpNat
  have := L.relComplex_comparison_isIso
  exact asIso (D.comparison.app (L.relComplex.extend ι)) ≪≫
    DerivedCategory.Q.mapIso
      (HomologicalComplex.mapHomologicalComplexExtendIso F L.relComplex ι).symm ≪≫
    DerivedCategory.Q.mapIso ((ι.extendFunctor (ModuleCat.{0} R)).mapIso L.reductionIso)

end Masullo.ADII.Scholze.RelFrame
