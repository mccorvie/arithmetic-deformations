module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Connections.Transfer
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Additive
import Mathlib.Algebra.Category.ModuleCat.Products

/-! Complete, Part I, Chapter 3.

ADII v1, proof of Corollary 9.3.2, p. 27 (TeX 1894–1907).
Operators on the columns of a first-quadrant bicomplex pass to its total complex
when they commute with the horizontal differential. In the additive hypercover
model of §7.3 this follows from commutation with the cofaces. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ComplexQConnection

open CategoryTheory Limits HomologicalComplex₂ Preadditive Descent
open scoped TensorProduct DirectSum Simplicial
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] ToricPresentation.affineTensorSigns

variable {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}

section Coproduct

variable {J : Type} [DecidableEq J] (M : J → ModuleCat.{0} Ah(R))
  (C : ∀ j, QConnection F (M j))

/-- Only additive extension from the summands is needed. -/
private def sumOp (i : Fin d) :
    (∐ M : ModuleCat.{0} Ah(R)) →+ (∐ M : ModuleCat.{0} Ah(R)) :=
  (DirectSum.toAddMonoid fun j => (Sigma.ι M j).hom.toAddMonoidHom.comp ((C j).D i)).comp
    (ModuleCat.coprodIsoDirectSum M).hom.hom.toAddMonoidHom

private theorem sumOp_ι (i : Fin d) (j : J) (x : M j) :
    sumOp M C i (Sigma.ι M j x) = Sigma.ι M j ((C j).D i x) := by
  have h : (ModuleCat.coprodIsoDirectSum M).hom (Sigma.ι M j x) =
      DirectSum.of (fun k => M k) j x :=
    ConcreteCategory.congr_hom (ModuleCat.ι_coprodIsoDirectSum_hom M j) x
  let g := fun k => (Sigma.ι M k).hom.toAddMonoidHom.comp ((C k).D i)
  exact (congrArg (DirectSum.toAddMonoid g) h).trans (DirectSum.toAddMonoid_of g j x)

private theorem sum_induction (P : (∐ M : ModuleCat.{0} Ah(R)) → Prop) (hz : P 0)
    (hι : ∀ j x, P (Sigma.ι M j x)) (ha : ∀ x y, P x → P y → P (x + y))
    (x : (∐ M : ModuleCat.{0} Ah(R))) : P x := by
  let a := ModuleCat.coprodIsoDirectSum M
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective a.inv).mp inferInstance x
  refine DirectSum.induction_on (motive := fun z : (⨁ j, M j) => P (a.inv z)) y ?_ ?_ ?_
  · rw [map_zero]; exact hz
  · intro j x
    have h : a.inv (DirectSum.of (fun k => M k) j x) = Sigma.ι M j x :=
      ConcreteCategory.congr_hom (ModuleCat.lof_coprodIsoDirectSum_inv M j) x
    rw [h]
    exact hι _ _
  · intro v w hv hw
    rw [map_add]
    exact ha _ _ hv hw

private def sumConnection : QConnection F (∐ M : ModuleCat.{0} Ah(R)) where
  D := sumOp M C
  comm i k x := by
    refine sum_induction M (fun v => sumOp M C i (sumOp M C k v) =
      sumOp M C k (sumOp M C i v)) ?_ ?_ ?_ x
    · simp only [map_zero]
    · intro j v
      rw [sumOp_ι, sumOp_ι, sumOp_ι, sumOp_ι, (C j).comm]
    · intro v w hv hw
      rw [map_add, map_add, map_add, map_add, hv, hw]
  leibniz i r x := by
    refine sum_induction M (fun v => sumOp M C i (r • v) =
      F.lift.partialOp i r • v + F.lift.shift i r • sumOp M C i v) ?_ ?_ ?_ x
    · simp only [smul_zero, map_zero, add_zero]
    · intro j v
      rw [← map_smul, sumOp_ι, (C j).leibniz, map_add, map_smul, map_smul, sumOp_ι]
    · intro v w hv hw
      rw [smul_add, map_add, hv, hw, smul_add, map_add, smul_add, add_add_add_comm]

end Coproduct

section Total

variable {K : HomologicalComplex₂ (ModuleCat.{0} Ah(R)) upN upN}
    (C : ∀ p, ComplexQConnection F (K.X p))

section Summands

private def totalTerm (n : ℕ) : QConnection F ((K.total upN).X n) :=
  sumConnection (K.toGradedObject.mapObjFun (ComplexShape.π upN upN upN) n)
    (fun j => (C j.val.1).term j.val.2)

private theorem totalTerm_ι (p q n : ℕ) (h : p + q = n) (i : Fin d) (x : (K.X p).X q) :
    (totalTerm C n).D i (K.ιTotal upN p q n h x) =
      K.ιTotal upN p q n h (((C p).term q).D i x) :=
  sumOp_ι (K.toGradedObject.mapObjFun (ComplexShape.π upN upN upN) n)
    (fun j => (C j.val.1).term j.val.2) i ⟨(p, q), h⟩ x

private theorem total_induction (n : ℕ) (P : (K.total upN).X n → Prop)
    (hz : P 0) (hι : ∀ p q (h : p + q = n) x, P (K.ιTotal upN p q n h x))
    (ha : ∀ x y, P x → P y → P (x + y)) (x : (K.total upN).X n) : P x :=
  sum_induction (K.toGradedObject.mapObjFun (ComplexShape.π upN upN upN) n) P hz
    (fun j => hι j.val.1 j.val.2 j.property) ha x

private theorem d_ι (p q n : ℕ) (h : p + q = n) (x : (K.X p).X q) :
    (K.total upN).d n (n + 1) (K.ιTotal upN p q n h x) =
      K.ιTotal upN (p + 1) q (n + 1) (show p + 1 + q = n + 1 by omega)
        ((K.d p (p + 1)).f q x) +
      (ComplexShape.ε₂ upN upN upN (p, q) : ℤ) •
        K.ιTotal upN p (q + 1) (n + 1) (show p + (q + 1) = n + 1 by omega)
          ((K.X p).d q (q + 1) x) := by
  have hz₁ : p + 1 + q = n + 1 := by omega
  have hz₂ : p + (q + 1) = n + 1 := by omega
  rw [← ModuleCat.comp_apply, K.total_d, comp_add, K.ι_D₁, K.ι_D₂,
    K.d₁_eq upN (show (upN).Rel p (p + 1) from rfl) q (n + 1) hz₁,
    K.d₂_eq upN p (show (upN).Rel q (q + 1) from rfl) (n + 1) hz₂,
    show ComplexShape.ε₁ upN upN upN (p, q) = 1 from rfl, one_smul]
  rfl

end Summands

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. Compatible column operators induce
a connection on the total complex, with the vertical sign in column `p` equal
to `(-1)^p`. -/
def total (horizontal : ∀ p q i x, (K.d p (p + 1)).f q (((C p).term q).D i x) =
    ((C (p + 1)).term q).D i ((K.d p (p + 1)).f q x)) :
    ComplexQConnection F (K.total upN) where
  term := totalTerm C
  comm_d m n i x := by
    by_cases hmn : m + 1 = n
    · subst n
      refine total_induction (K := K) m (fun v =>
        (K.total upN).d m (m + 1) ((totalTerm C m).D i v) =
          (totalTerm C (m + 1)).D i ((K.total upN).d m (m + 1) v)) ?_ ?_ ?_ x
      · simp only [map_zero]
      · intro p q h v
        rw [totalTerm_ι, d_ι, d_ι, map_add, map_zsmul, totalTerm_ι, totalTerm_ι,
          horizontal, (C p).comm_d]
      · intro v w hv hw
        rw [map_add, map_add, map_add, map_add, hv, hw]
    · rw [(K.total upN).shape m n hmn]
      exact (map_zero ((totalTerm C n).D i)).symm

/-- The operator on a pure summand of the total complex is the operator of that
bidegree, with no change of sign. -/
theorem total_D (horizontal : ∀ p q i x, (K.d p (p + 1)).f q (((C p).term q).D i x) =
    ((C (p + 1)).term q).D i ((K.d p (p + 1)).f q x))
    (p q n : ℕ) (h : p + q = n) (i : Fin d) (x : (K.X p).X q) :
    ((total C horizontal).term n).D i (K.ιTotal upN p q n h x) =
      K.ιTotal upN p q n h (((C p).term q).D i x) :=
  totalTerm_ι C p q n h i x

end Total

section Cofaces

open AlgebraicTopology

variable {Y : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ}
  (C : ∀ p : ℕ, ComplexQConnection F (Y.obj ⦋p⦌))

section Alternating

private theorem coface_d (p q : ℕ) (x : (Y.obj ⦋p⦌).X q) :
    ((additiveBicomplex Y).d p (p + 1)).f q x =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val • (Y.map (SimplexCategory.δ j)).f q x := by
  have hd : ((additiveBicomplex Y).d p (p + 1)).f q =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val • (Y.map (SimplexCategory.δ j)).f q := by
    change (CochainComplex.of.d _ (AlternatingCofaceMapComplex.objD Y) p (p + 1)).f q = _
    rw [CochainComplex.of_d, AlternatingCofaceMapComplex.objD]
    exact (map_sum (HomologicalComplex.Hom.fAddMonoidHom
      (C₁ := Y.obj ⦋p⦌) (C₂ := Y.obj ⦋p + 1⦌) q)
      (fun j : Fin (p + 2) => (-1 : ℤ) ^ j.val • Y.map (SimplexCategory.δ j)) Finset.univ).trans rfl
  refine (ConcreteCategory.congr_hom hd x).trans ?_
  change (∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val •
    (Y.map (SimplexCategory.δ j)).f q).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]

private theorem coface_comm (hδ : ∀ p (j : Fin (p + 2)) q i x,
    (Y.map (SimplexCategory.δ j)).f q (((C p).term q).D i x) =
      ((C (p + 1)).term q).D i ((Y.map (SimplexCategory.δ j)).f q x))
    (p q : ℕ) (i : Fin d) (x : (Y.obj ⦋p⦌).X q) :
    ((additiveBicomplex Y).d p (p + 1)).f q (((C p).term q).D i x) =
      ((C (p + 1)).term q).D i (((additiveBicomplex Y).d p (p + 1)).f q x) := by
  rw [coface_d, coface_d, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hδ]

end Alternating

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. For a cosimplicial diagram of cochain
complexes with operators commuting with the cofaces, the additive total complex of
§7.3 carries the induced base operators. -/
def ofCofaces (hδ : ∀ p (j : Fin (p + 2)) q i x,
    (Y.map (SimplexCategory.δ j)).f q (((C p).term q).D i x) =
      ((C (p + 1)).term q).D i ((Y.map (SimplexCategory.δ j)).f q x)) :
    ComplexQConnection F ((additiveTotal Ah(R)).obj Y) :=
  total (K := additiveBicomplex Y) C (coface_comm C hδ)

/-- The total operator on a summand is precisely the given operator on that term
of the cosimplicial diagram. -/
theorem ofCofaces_D (hδ : ∀ p (j : Fin (p + 2)) q i x,
    (Y.map (SimplexCategory.δ j)).f q (((C p).term q).D i x) =
      ((C (p + 1)).term q).D i ((Y.map (SimplexCategory.δ j)).f q x))
    (p q n : ℕ) (h : p + q = n) (i : Fin d) (x : (Y.obj ⦋p⦌).X q) :
    ((ofCofaces C hδ).term n).D i ((additiveBicomplex Y).ιTotal upN p q n h x) =
      (additiveBicomplex Y).ιTotal upN p q n h (((C p).term q).D i x) :=
  total_D (K := additiveBicomplex Y) C (coface_comm C hδ) p q n h i x

end Cofaces

end Masullo.ADII.Scholze.ComplexQConnection
