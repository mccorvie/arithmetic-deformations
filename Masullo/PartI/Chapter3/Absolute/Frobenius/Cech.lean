module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.CompletedLift
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Cochains

/-! Complete I.3.5.2.2. Frobenius on the finite Čech model, using the
normalization calculation of Frobenius.Cochains. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricCochains
open CategoryTheory Masullo.ADII.Affine PrimeAction SimplexCategory
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

variable (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation l R)
local notation "D" => finiteCech U ⋙ primeCompletionFunctor p

/-- Paper: Proposition I.3.5.2.2, p. 101. The action on the completed
algebra of a simplex of a finite toric presentation. -/
@[expose] def phi (a : SimplexCategory) : (D).obj a →+* (D).obj a :=
  toricOperation (U.blocks a.len) p

theorem simplex {a b : SimplexCategory} (f : a ⟶ b) (x : (D).obj a) :
    phi p U b ((D).map f x) = (D).map f (phi p U a x) := by
  let B := U.blocks a.len
  let C := U.blocks b.len
  let g := (B.exists_rename C (ToricPresentation.blockIndex f.toOrderHom)
    (U.blockIndex_eval f.toOrderHom)).choose
  exact toricOperation_map B C p g x

theorem scalar (a : SimplexCategory) (s : Sh) :
    phi p U a (algebraMap Sh _ s) = algebraMap Sh _ (qPow (p : ℕ) s) := by
  obtain ⟨u, hu⟩ := qPow_X (p.val : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hu
  exact toricOperation_base (U.blocks a.len) p _ hu s

section General

private structure Compatible (E : SimplexCategory ⥤ CommAlgCat.{0} Sh) (σ : Sh →+* Sh) where
  op (a : SimplexCategory) : E.obj a →+* E.obj a
  simpMap {a b : SimplexCategory} (f : a ⟶ b) (x : E.obj a) :
    op b (E.map f x) = E.map f (op a x)
  base (a : SimplexCategory) (s : Sh) : op a (algebraMap Sh _ s) = algebraMap Sh _ (σ s)

variable {E : SimplexCategory ⥤ CommAlgCat.{0} Sh} {σ : Sh →+* Sh}

private theorem normalized_mem (act : Compatible E σ) (n : ℕ) (x : normalizedTerm E n) :
    act.op ⦋n⦌ x.val ∈ normalizedTerm E n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have hx := x.property
    simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
      at hx ⊢
    intro i
    rw [← act.simpMap, hx i, map_zero]

private def normalized_component (act : Compatible E σ) (n : ℕ) :
    (normalize E).X n ⟶ (ModuleCat.restrictScalars σ).obj ((normalize E).X n) :=
  ModuleCat.ofHom (X := ((normalize E).X n : Type))
    (Y := ((ModuleCat.restrictScalars σ).obj ((normalize E).X n) : Type))
    { toFun := fun x => ⟨act.op ⦋n⦌ x.val, normalized_mem act n x⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
      map_smul' := fun c x => by
        apply Subtype.ext
        change act.op ⦋n⦌ (c • x.val) = σ c • act.op ⦋n⦌ x.val
        erw [Algebra.smul_def, map_mul, act.base, Algebra.smul_def] }

private theorem cochains_d_val (n : ℕ) (x : (normalize E).X n) :
    ((normalize E).d n (n + 1) x).val =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • E.map (δ i) x.val := by
  have hd : (normalize E).d n (n + 1) =
      ModuleCat.ofHom (X := (normalize E).X n) (Y := (normalize E).X (n+1))
        (differential E n) :=
    CochainComplex.of_d (fun j => ModuleCat.of Sh (normalizedTerm E j))
      (fun j => ModuleCat.ofHom (differential E j)) n
  rw [hd]
  have he (y : normalizedTerm E n) :
      (differential E n y).val =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • E.map (δ i) y.val := by
    simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  exact he x

private theorem normalized_comm (act : Compatible E σ) (n : ℕ) (x : (normalize E).X n) :
    ((normalize E).d n (n + 1) (normalized_component act n x)).val =
      act.op ⦋n+1⦌ (((normalize E).d n (n + 1) x).val) := by
    refine (cochains_d_val (E := E) n (normalized_component act n x)).trans ?_
    refine Eq.trans ?_ (congrArg (act.op ⦋n+1⦌) (cochains_d_val (E := E) n x)).symm
    rw [map_sum]
    simp only [map_zsmul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z : E.obj ⦋n+1⦌ => (-1 : ℤ)^i.val • z)
      (act.simpMap (δ i) x.val).symm

private def onCochains (act : Compatible E σ) :
    normalize E ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℕ)).obj
      (normalize E) :=
  CochainComplex.ofHom (normalized_component act) (fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    symm
    exact normalized_comm act n x)

private theorem onCochains_val (act : Compatible E σ) (n : ℕ) (x : (normalize E).X n) :
    ((onCochains act).f n x).val = act.op ⦋n⦌ x.val := by rfl

end General

private def toricAction : Compatible (D) (qPow (p : ℕ)) where
  op := phi p U
  simpMap := simplex p U
  base := scalar p U

/-- Paper: Proposition I.3.5.2.2, p. 101. The normalized semilinear Frobenius. -/
def normalizedMap :
    normalize (D) ⟶ ((ModuleCat.restrictScalars (qPow (p : ℕ))).mapHomologicalComplex (.up ℕ)).obj
      (normalize (D)) :=
  onCochains (toricAction p U)

/-- Paper: Proposition I.3.5.2.2, p. 101. The normalized map has the given
action on every cosimplicial coefficient. -/
theorem normalizedMap_apply_val (n : ℕ) (x : (normalize (D)).X n) :
    ((normalizedMap p U).f n x).val = phi p U ⦋n⦌ x.val :=
  onCochains_val (toricAction p U) n x

/-- Paper: Proposition I.3.5.2.2, p. 101. The last arrow commutes with
semilinear Frobenius as a cochain map on arbitrary normalized cochains. -/
theorem lift_square (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    let f := Functor.whiskerRight (liftMap U A φ) (primeCompletionFunctor p)
    let σ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
    normalizeMap f ≫ (envelopeFrobenius p).normalizedMap A =
      normalizedMap p U ≫ (σ.mapHomologicalComplex (.up ℕ)).map (normalizeMap f) := by
  intro f σ
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine ((envelopeFrobenius p).normalizedMap_apply_val A n _).trans ?_
  refine Eq.trans ?_ (normalizeMap_apply_val f n _).symm
  refine (congrArg ((envelopeFrobenius p).phi A ⦋n⦌) (normalizeMap_apply_val f n x)).trans ?_
  refine (envelopeFrobenius_completedLift p U A φ ⦋n⦌ x.val).trans ?_
  exact congrArg (f.app ⦋n⦌) (normalizedMap_apply_val p U n x).symm

end Masullo.ADII.Scholze.ToricCochains
