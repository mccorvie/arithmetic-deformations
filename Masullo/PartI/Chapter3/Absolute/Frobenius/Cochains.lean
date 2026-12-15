module

public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! The semilinear cochain map on the completed common algebra of §I.3.5.2. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Masullo.ADII.Affine
open scoped Simplicial
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "SmoothZ" => smoothRings.FullSubcategory

section CochainAction
namespace Frobenius
open SimplexCategory HomologicalComplex

private theorem normalized_mem {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ) (n : ℕ) (x : normalizedTerm (completedCommon p A) n) :
    F.phi A ⦋n⦌ x.val ∈ normalizedTerm (completedCommon p A) n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have hx := x.property
    simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
      at hx ⊢
    intro i
    rw [← F.laws.cosimplicial, hx i, map_zero]

private def normalized_component {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ) (n : ℕ) :
    (normalize (completedCommon p A)).X n ⟶ (ModuleCat.restrictScalars (qPow (p : ℕ))).obj ((normalize (completedCommon p A)).X n) :=
  ModuleCat.ofHom (X := ((normalize (completedCommon p A)).X n : Type))
    (Y := ((ModuleCat.restrictScalars (qPow (p : ℕ))).obj ((normalize (completedCommon p A)).X n) : Type))
    { toFun := fun x => ⟨F.phi A ⦋n⦌ x.val, normalized_mem F A n x⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
      map_smul' := fun c x => by
        apply Subtype.ext
        change F.phi A ⦋n⦌ (c • x.val) = qPow (p : ℕ) c • F.phi A ⦋n⦌ x.val
        erw [Algebra.smul_def, map_mul, F.laws.semilinear, Algebra.smul_def] }

private theorem cochains_d_val {p : Nat.Primes} (A : SmoothZ) (n : ℕ) (x : (normalize (completedCommon p A)).X n) :
    ((normalize (completedCommon p A)).d n (n + 1) x).val =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (completedCommon p A).map (δ i) x.val := by
  have hd : (normalize (completedCommon p A)).d n (n + 1) =
      ModuleCat.ofHom (X := (normalize (completedCommon p A)).X n) (Y := (normalize (completedCommon p A)).X (n+1))
        (differential (completedCommon p A) n) :=
    CochainComplex.of_d (fun j => ModuleCat.of Sh (normalizedTerm (completedCommon p A) j))
      (fun j => ModuleCat.ofHom (differential (completedCommon p A) j)) n
  rw [hd]
  have he (y : normalizedTerm (completedCommon p A) n) :
      (differential (completedCommon p A) n y).val =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (completedCommon p A).map (δ i) y.val := by
    simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  exact he x

private theorem normalized_comm {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ)
    (n : ℕ) (x : (normalize (completedCommon p A)).X n) :
    ((normalize (completedCommon p A)).d n (n + 1) (normalized_component F A n x)).val =
      F.phi A ⦋n+1⦌ (((normalize (completedCommon p A)).d n (n + 1) x).val) := by
    refine (cochains_d_val A n (normalized_component F A n x)).trans ?_
    refine Eq.trans ?_ (congrArg (F.phi A ⦋n+1⦌) (cochains_d_val A n x)).symm
    rw [map_sum]
    simp only [map_zsmul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z : (completedCommon p A).obj ⦋n+1⦌ => (-1 : ℤ)^i.val • z)
      (F.laws.cosimplicial A (δ i) x.val).symm

/-- Paper: Proposition I.3.5.2.2, p. 101. The normalized semilinear Frobenius. -/
def normalizedMap {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ) :
    normalize (completedCommon p A) ⟶ ((ModuleCat.restrictScalars (qPow (p : ℕ))).mapHomologicalComplex (.up ℕ)).obj
      (normalize (completedCommon p A)) :=
  CochainComplex.ofHom (normalized_component F A) (fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    symm
    exact normalized_comm F A n x)

/-- Paper: Proposition I.3.5.2.2, p. 101. The normalized map has the given
action on every cosimplicial coefficient. -/
theorem normalizedMap_apply_val {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ)
    (n : ℕ) (x : (normalize (completedCommon p A)).X n) :
    ((F.normalizedMap A).f n x).val = F.phi A ⦋n⦌ x.val :=
  by rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. Frobenius acts naturally on the
normalized complexes, with the target scalars restricted along q ↦ q^p. -/
theorem normalizedMap_natural {p : Nat.Primes} (F : Frobenius p) {A B : SmoothZ} (f : A ⟶ B) :
    let g : completedCommon p A ⟶ completedCommon p B :=
      Functor.whiskerRight (commonMap f) (primeCompletionFunctor p)
    let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
    normalizeMap g ≫ F.normalizedMap B =
      F.normalizedMap A ≫ (Rσ.mapHomologicalComplex (.up ℕ)).map (normalizeMap g) := by
  intro g Rσ
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((F.normalizedMap B).f n ((normalizeMap g).f n x)).val =
    ((normalizeMap g).f n ((F.normalizedMap A).f n x)).val
  refine (normalizedMap_apply_val F B n _).trans ?_
  refine Eq.trans ?_ (normalizeMap_apply_val g n _).symm
  refine (congrArg (F.phi B ⦋n⦌) (normalizeMap_apply_val g n x)).trans ?_
  refine (F.laws.natural f ⦋n⦌ x.val).trans ?_
  exact congrArg (g.app ⦋n⦌) (normalizedMap_apply_val F A n x).symm

/-- Paper: Proposition I.3.5.2.2, p. 101. Normalization and extension by zero
carry the completed Frobenius to a semilinear map with the specified coefficients. -/
def cochainMap {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ) :
    let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
    let extC := (normalize (completedCommon p A)).extend ComplexShape.embeddingUpNat
    extC ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extC :=
  let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
  let e := ComplexShape.embeddingUpNat
  let K := normalize (completedCommon p A)
  extendMap (F.normalizedMap A) e ≫ (mapHomologicalComplexExtendIso Rσ K e).hom

/-- Paper: Proposition I.3.5.2.2, p. 101. Extension by zero preserves the prescribed
action in nonnegative degrees. -/
theorem cochainMap_apply {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ) :
      ∀ (n : ℕ) (x : (normalize (completedCommon p A)).X n),
        (((normalize (completedCommon p A)).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
          ((F.cochainMap A).f (n : ℤ)
            (((normalize (completedCommon p A)).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x))).val =
          F.phi A ⦋n⦌ x.val := by
  unfold cochainMap
  let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
  let e := ComplexShape.embeddingUpNat
  let K := normalize (completedCommon p A)
  let f := normalizedMap F A
  intro n x
  have h : e.f n = (n : ℤ) := rfl
  rw [extendMap_mapHomologicalComplexExtendIso_f Rσ K f e h]
  let i := K.extendXIso e h
  change (i.hom (i.inv (f.f n (i.hom (i.inv x))))).val = _
  erw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. For a fixed Frobenius the coefficient
formula determines its cochain realization uniquely. -/
theorem existsUnique_cochainMap {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ) :
    let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
    let extC := (normalize (completedCommon p A)).extend ComplexShape.embeddingUpNat
    ∃! frobCoh : extC ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extC,
      ∀ (n : ℕ) (x : (normalize (completedCommon p A)).X n),
        (((normalize (completedCommon p A)).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
          (frobCoh.f (n : ℤ)
            (((normalize (completedCommon p A)).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x))).val =
          F.phi A ⦋n⦌ x.val := by
  intro Rσ extC
  refine ⟨F.cochainMap A, F.cochainMap_apply A, ?_⟩
  intro g hg
  apply HomologicalComplex.Hom.ext
  funext j
  let K := normalize (completedCommon p A)
  let e := ComplexShape.embeddingUpNat
  by_cases hj : ∃ n, (n : ℕ) = (j : ℤ)
  · obtain ⟨n, rfl⟩ := hj
    let i := K.extendXIso e (i := n) (i' := (n : ℤ)) rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    have h := (hg n (i.hom y)).trans (F.cochainMap_apply A n (i.hom y)).symm
    have he : i.hom (g.f (n : ℤ) (i.inv (i.hom y))) =
        i.hom ((F.cochainMap A).f (n : ℤ) (i.inv (i.hom y))) := Subtype.ext h
    have hh := congrArg (fun z => i.inv z) he
    erw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at hh
    exact hh
  · exact (K.isZero_extend_X e j fun n h => hj ⟨n, h⟩).eq_of_src _ _

end Frobenius
end CochainAction

end Masullo.ADII.Scholze
