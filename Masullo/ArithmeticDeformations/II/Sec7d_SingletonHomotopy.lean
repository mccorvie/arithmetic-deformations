module

public import Masullo.ArithmeticDeformations.II.Sec7d_WeightedHom
public import Masullo.ArithmeticDeformations.II.Sec7d_SimplexChains

/-!
# Alternating coface homotopies on the singleton weighted total

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–854).
For the resolution of the constant diagram on Δ, linear Yoneda identifies a cochain
of total degree `n` with an unrestricted family in bidegrees `(p, n - p)`.
In the Hom differential the coface term has sign `(-1)^(n+1)`, so a homotopy in
the coface direction acts with sign `(-1)^n`. The two internal differential
terms then cancel, also for unbounded coefficient complexes.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory AlgebraicTopology CochainComplex CochainComplex.HomComplex
open scoped Simplicial

variable {R : Type} [CommRing R]
variable (X : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
variable {Y : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

local notation "T" => total (simplexChains R)

section Families

/-- Evaluate the degree `-p` part of a cochain at the identity simplex.
Keeping the internal degree `q` explicit avoids transports in component formulas. -/
@[expose] def singletonComponent (n : ℤ) (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q) :
    ((T).obj X).X n →ₗ[R] (X.obj ⦋p⦌).X q where
  toFun z := simplexChainsHomEquiv p (((transpose R).obj X).X q) (Cochain.v z _ _ h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem singletonComponent_apply (n : ℤ) (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q)
    (z : ((T).obj X).X n) :
    singletonComponent X n p q h z =
      simplexChainsHomEquiv p (((transpose R).obj X).X q) (Cochain.v z _ _ h) := rfl

/-- Evaluating a projection on any simplex transports the corresponding
component along the structure map of the input diagram. -/
theorem projection_simplexChainGen (n : ℤ) (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q)
    (z : ((T).obj X).X n) {a : SimplexCategory} (u : ⦋p⦌ ⟶ a) :
    projection (simplexChains R) X n (-(p : ℤ)) q h a z (simplexChainGen R u) =
      (X.map u).f q (singletonComponent X n p q h z) :=
  simplexChainGen_app u (Cochain.v z _ _ h)

/-- The identity simplices detect equality in the singleton weighted total. -/
theorem singleton_ext {n : ℤ} {z w : ((T).obj X).X n}
    (h : ∀ p : ℕ, singletonComponent X n p (n - p) (by omega) z =
      singletonComponent X n p (n - p) (by omega) w) : z = w := by
  apply Cochain.ext
  intro i q hiq
  by_cases hi : 0 < i
  · exact ((simplexChains R).isZero_of_isStrictlyLE 0 i hi).eq_of_src _ _
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = -(p : ℤ) := ⟨(-i).toNat, by omega⟩
  obtain rfl : q = n - p := by omega
  exact (simplexChainsHomEquiv p (((transpose R).obj X).X (n - p))).injective (h p)

section Assemble

private def singletonEntry (n : ℤ) (x : (p : ℕ) → (X.obj ⦋p⦌).X (n - p))
    (i q : ℤ) (p : ℕ) (hi : i = -(p : ℤ)) (hq : q = n - p) :
    (simplexChains R).X i ⟶ ((transpose R).obj X).X q := by
  subst i q
  exact (simplexChainsHomEquiv p (((transpose R).obj X).X (n - p))).symm (x p)

private def assembleSingleton (n : ℤ) (x : (p : ℕ) → (X.obj ⦋p⦌).X (n - p)) :
    ((T).obj X).X n :=
  Cochain.mk fun i q hiq ↦
    if hi : i ≤ 0 then singletonEntry X n x i q (-i).toNat (by omega) (by omega)
    else 0

private theorem singletonComponent_assemble (n : ℤ) (x : (p : ℕ) → (X.obj ⦋p⦌).X (n - p))
    (p : ℕ) :
    singletonComponent X n p (n - p) (by omega) (assembleSingleton X n x) = x p := by
  rw [singletonComponent_apply, assembleSingleton, Cochain.mk_v, dite_eq_left (by omega)]
  simp only [neg_neg, Int.toNat_natCast]
  exact LinearEquiv.apply_symm_apply (simplexChainsHomEquiv p
    (((transpose R).obj X).X (n - p))) (x p)

end Assemble

/-- Total cochains are arbitrary families. The inverse constructs a cochain from
all its coordinates, with no support restriction. -/
def singletonFamilyEquiv (n : ℤ) :
    ((T).obj X).X n ≃ₗ[R] ((p : ℕ) → (X.obj ⦋p⦌).X (n - p)) where
  toFun z p := singletonComponent X n p (n - p) (by omega) z
  invFun := assembleSingleton X n
  left_inv z := singleton_ext X (fun p ↦ singletonComponent_assemble X n _ p)
  right_inv x := funext (singletonComponent_assemble X n x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem singletonFamilyEquiv_apply (n : ℤ) (z : ((T).obj X).X n) (p : ℕ) :
    singletonFamilyEquiv X n z p = singletonComponent X n p (n - p) (by omega) z := by rfl

@[simp] theorem singletonComponent_family_symm (n : ℤ)
    (x : (p : ℕ) → (X.obj ⦋p⦌).X (n - p)) (p : ℕ) :
    singletonComponent X n p (n - p) (by omega) ((singletonFamilyEquiv X n).symm x) = x p :=
  congrFun ((singletonFamilyEquiv X n).apply_symm_apply x) p

section Lift

variable {M : Type} [AddCommGroup M] [Module R M]

/-- Assemble a linear family of cochains. The components can be given in any
internal degree satisfying the index equation, avoiding casts along that equation. -/
def singletonLift (n : ℤ)
    (u : ∀ (p : ℕ) (q : ℤ), -(p : ℤ) + n = q → (M →ₗ[R] (X.obj ⦋p⦌).X q)) :
    M →ₗ[R] ((T).obj X).X n :=
  (singletonFamilyEquiv X n).symm.toLinearMap.comp
    (LinearMap.pi fun p : ℕ ↦ u p (n - p) (by omega))

@[simp] theorem singletonComponent_lift (n : ℤ)
    (u : ∀ (p : ℕ) (q : ℤ), -(p : ℤ) + n = q → (M →ₗ[R] (X.obj ⦋p⦌).X q))
    (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q) (x : M) :
    singletonComponent X n p q h (singletonLift X n u x) = u p q h x := by
  obtain rfl : q = n - p := by omega
  rw [singletonLift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    singletonComponent_family_symm]
  rfl

end Lift

variable {X}

/-- A natural transformation acts separately on each component. -/
theorem singletonComponent_map (f : X ⟶ Y) (n : ℤ) (p : ℕ) (q : ℤ)
    (h : -(p : ℤ) + n = q) (z : ((T).obj X).X n) :
    singletonComponent Y n p q h (((T).map f).f n z) =
      (f.app ⦋p⦌).f q (singletonComponent X n p q h z) := by
  rw [singletonComponent_apply, total_map_f_v, simplexChainsHomEquiv_comp]
  rfl

end Families

section Differential

/-- Evaluation in internal degree `q` takes the coface differential of complexes
to the alternating sum on the coefficient modules. -/
theorem alternatingCoface_d_apply (p : ℕ) (q : ℤ) (x : (X.obj ⦋p⦌).X q) :
    (AlternatingCofaceMapComplex.objD X p).f q x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • (X.map (SimplexCategory.δ i)).f q x := by
  have hd : (AlternatingCofaceMapComplex.objD X p).f q =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • (X.map (SimplexCategory.δ i)).f q := by
    rw [← HomologicalComplex.eval_map]
    simp only [AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl
  let f : Fin (p + 2) → ((X.obj ⦋p⦌).X q ⟶ (X.obj ⦋p + 1⦌).X q) :=
    fun i ↦ (-1 : ℤ) ^ i.val • (X.map (SimplexCategory.δ i)).f q
  exact (ConcreteCategory.congr_hom hd x).trans
    ((congrArg (fun g ↦ g x) (ModuleCat.hom_sum f Finset.univ)).trans
      (LinearMap.sum_apply _ _ _))

/-- In cosimplicial degree zero only the internal differential contributes. -/
theorem singletonComponent_d_zero (n m : ℤ) (hnm : n + 1 = m) (z : ((T).obj X).X n) :
    singletonComponent X m 0 m (by omega) (((T).obj X).d n m z) =
      (X.obj ⦋0⦌).d n m (singletonComponent X n 0 n (by omega) z) := by
  rw [singletonComponent_apply, total_obj_d_apply,
    δ_v n m hnm z _ _ _ n 1 (by omega) (by omega)]
  have hz := (simplexChains R).isZero_of_isStrictlyLE 0 1
  rw [hz.eq_of_tgt ((simplexChains R).d _ 1) 0, Limits.zero_comp, smul_zero, add_zero,
    simplexChainsHomEquiv_comp]
  rfl

/-- At `p+1` the internal differential and the signed coface differential add.
The equation on the indices permits any convenient expression for each degree. -/
theorem singletonComponent_d_succ (n m : ℤ) (hnm : n + 1 = m) (p : ℕ)
    (i j : ℤ) (h : -((p + 1 : ℕ) : ℤ) + n = i) (hij : i + 1 = j)
    (z : ((T).obj X).X n) :
    singletonComponent X m (p + 1) j (by omega) (((T).obj X).d n m z) =
      (X.obj ⦋p + 1⦌).d i j (singletonComponent X n (p + 1) i h z) +
        m.negOnePow • (AlternatingCofaceMapComplex.objD X p).f j
          (singletonComponent X n p j (by omega) z) := by
  rw [singletonComponent_apply, total_obj_d_apply,
    δ_v n m hnm z _ _ _ i (-(p : ℤ)) (by omega) (by omega),
    map_add, simplexChainsHomEquiv_comp, Units.smul_def, map_zsmul,
    simplexChainsHomEquiv_d, alternatingCoface_d_apply]
  rfl

end Differential

section Homotopy

variable {X} {f g : X ⟶ Y}
variable (H : Homotopy ((alternatingCofaceMapComplex _).map f)
  ((alternatingCofaceMapComplex _).map g))

/-- A homotopy of alternating coface complexes lowers the cosimplicial degree
and acts by cochain maps on the internal complexes. -/
@[expose] def alternatingHomotopyComponent (p : ℕ) : X.obj ⦋p + 1⦌ ⟶ Y.obj ⦋p⦌ :=
  H.hom (p + 1) p

/-- The signed degree-lowering map on the singleton total. -/
def singletonHomotopyMap (n m : ℤ) (hmn : m + 1 = n) :
    ((T).obj X).X n ⟶ ((T).obj Y).X m :=
  ModuleCat.ofHom (singletonLift Y m fun p q h ↦
    (n.negOnePow : ℤ) • (((alternatingHomotopyComponent H p).f q).hom.comp
      (singletonComponent X n (p + 1) q (by omega))))

theorem singletonComponent_homotopyMap (n m : ℤ) (hmn : m + 1 = n)
    (p : ℕ) (q : ℤ) (h : -(p : ℤ) + m = q) (z : ((T).obj X).X n) :
    singletonComponent Y m p q h (singletonHomotopyMap H n m hmn z) =
      n.negOnePow • (alternatingHomotopyComponent H p).f q
        (singletonComponent X n (p + 1) q (by omega) z) := by
  rw [singletonHomotopyMap, ModuleCat.ofHom_apply, singletonComponent_lift]
  rfl

section Identity

private def cofacePrev (p : ℕ) : X.obj ⦋p⦌ ⟶ Y.obj ⦋p⦌ :=
  prevD p H.hom

private theorem cofacePrev_zero : cofacePrev H 0 = 0 :=
  Homotopy.prevD_zero_cochainComplex H.hom

private theorem cofacePrev_succ (p : ℕ) :
    cofacePrev H (p + 1) =
      alternatingHomotopyComponent H p ≫ AlternatingCofaceMapComplex.objD Y p := by
  unfold cofacePrev
  rw [Homotopy.prevD_succ_cochainComplex]
  simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj, CochainComplex.of_d]
  rfl

private theorem coface_comm (p : ℕ) :
    f.app ⦋p⦌ =
      AlternatingCofaceMapComplex.objD X p ≫ alternatingHomotopyComponent H p +
        cofacePrev H p + g.app ⦋p⦌ := by
  have h := H.comm p
  rw [Homotopy.dNext_cochainComplex] at h
  simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
    CochainComplex.of_d] at h
  exact h

private theorem map_sign {M N : ModuleCat.{0} R} (u : M ⟶ N) (s : ℤˣ) (x : M) :
    u (s • x) = s • u x :=
  map_zsmul u.hom (s : ℤ) x

private theorem sign_sign {M : Type} [AddCommGroup M] (s : ℤˣ) (x : M) :
    s • s • x = x := by
  rw [smul_smul, Int.units_mul_self, one_smul]

/-- The internal differential term occurs with opposite signs in the two composites. -/
private def mixedTerm (n : ℤ) (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q)
    (z : ((T).obj X).X n) : (Y.obj ⦋p⦌).X q :=
  n.negOnePow • (Y.obj ⦋p⦌).d (q - 1) q
    ((alternatingHomotopyComponent H p).f (q - 1)
      (singletonComponent X n (p + 1) (q - 1) (by omega) z))

private theorem singleton_dNext (n : ℤ) (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q)
    (z : ((T).obj X).X n) :
    singletonComponent Y n p q h
        (singletonHomotopyMap H (n + 1) n rfl (((T).obj X).d n (n + 1) z)) =
      -mixedTerm H n p q h z +
        (AlternatingCofaceMapComplex.objD X p ≫ alternatingHomotopyComponent H p).f q
          (singletonComponent X n p q h z) := by
  rw [singletonComponent_homotopyMap,
    singletonComponent_d_succ X n (n + 1) rfl p (q - 1) q (by omega) (by omega),
    map_add, smul_add, map_sign, sign_sign, Int.negOnePow_succ, Units.neg_smul,
    ← ModuleCat.comp_apply, ← (alternatingHomotopyComponent H p).comm]
  rfl

private theorem singleton_prevD (n : ℤ) (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q)
    (z : ((T).obj X).X n) :
    singletonComponent Y n p q h
        (((T).obj Y).d (n - 1) n (singletonHomotopyMap H n (n - 1) (by omega) z)) =
      mixedTerm H n p q h z +
        (cofacePrev H p).f q (singletonComponent X n p q h z) := by
  cases p with
  | zero =>
    obtain rfl : n = q := by omega
    rw [singletonComponent_d_zero Y (n - 1) n (by omega),
      singletonComponent_homotopyMap, map_sign, cofacePrev_zero,
      HomologicalComplex.zero_f_apply]
    exact (add_zero (mixedTerm H n 0 n h z)).symm
  | succ p =>
    rw [singletonComponent_d_succ Y (n - 1) n (by omega) p (q - 1) q (by omega) (by omega),
      singletonComponent_homotopyMap, singletonComponent_homotopyMap, map_sign,
      map_sign, sign_sign, cofacePrev_succ]
    rfl

private theorem singletonHomotopyMap_comm (n : ℤ) :
    ((T).map f).f n =
      ((T).obj X).d n (n + 1) ≫ singletonHomotopyMap H (n + 1) n rfl +
        singletonHomotopyMap H n (n - 1) (by omega) ≫ ((T).obj Y).d (n - 1) n +
          ((T).map g).f n := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z ↦ singleton_ext Y fun p ↦ ?_
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    map_add]
  rw [singletonComponent_map, singletonComponent_map, singleton_dNext, singleton_prevD,
    add_add_add_comm, neg_add_cancel, zero_add, coface_comm H]
  rfl

end Identity

/-- Transfer a homotopy in the alternating coface direction to the weighted
total of the simplex resolution. The internal complexes can be unbounded. -/
def singletonHomotopy :
    Homotopy ((T).map f) ((T).map g) where
  hom n m := if h : m + 1 = n then singletonHomotopyMap H n m h else 0
  zero _ _ h := dite_eq_right h
  comm n := by
    have h₁ : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    have h₂ : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
    rw [dNext_eq _ h₁, prevD_eq _ h₂, dite_eq_left rfl, dite_eq_left (sub_add_cancel n 1)]
    exact singletonHomotopyMap_comm H n

theorem singletonHomotopy_hom (n m : ℤ) (hmn : m + 1 = n) :
    (singletonHomotopy H).hom n m = singletonHomotopyMap H n m hmn := by
  unfold singletonHomotopy
  dsimp only
  rw [dite_eq_left hmn]

/-- The transferred homotopy takes coordinate `p+1` to coordinate `p` with
sign `(-1)^n` in source degree `n`. -/
theorem singletonComponent_homotopy (n m : ℤ) (hmn : m + 1 = n)
    (p : ℕ) (q : ℤ) (h : -(p : ℤ) + m = q) (z : ((T).obj X).X n) :
    singletonComponent Y m p q h ((singletonHomotopy H).hom n m z) =
      n.negOnePow • (H.hom (p + 1) p).f q
        (singletonComponent X n (p + 1) q (by omega) z) := by
  rw [singletonHomotopy_hom H n m hmn]
  exact singletonComponent_homotopyMap H n m hmn p q h z

end Homotopy

section Equivalence

variable {X} (f : X ⟶ Y) (g : Y ⟶ X)

local notation "Alt" => alternatingCofaceMapComplex

variable (hfg : Homotopy ((Alt _).map f ≫ (Alt _).map g) (𝟙 _))
variable (hgf : Homotopy ((Alt _).map g ≫ (Alt _).map f) (𝟙 _))

section Composite

private def singletonHomotopyCompId : Homotopy ((T).map f ≫ (T).map g) (𝟙 _) := by
  rw [← (T).map_comp, ← (T).map_id]
  apply singletonHomotopy
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  exact hfg

end Composite

/-- A pair of strict diagram maps which are inverse up to alternating
coface homotopies induces a homotopy equivalence of singleton totals. -/
def singletonHomotopyEquiv : HomotopyEquiv ((T).obj X) ((T).obj Y) where
  hom := (T).map f
  inv := (T).map g
  homotopyHomInvId := singletonHomotopyCompId f g hfg
  homotopyInvHomId := singletonHomotopyCompId g f hgf

@[simp] theorem singletonHomotopyEquiv_hom :
    (singletonHomotopyEquiv f g hfg hgf).hom = (T).map f := by rfl

@[simp] theorem singletonHomotopyEquiv_inv :
    (singletonHomotopyEquiv f g hfg hgf).inv = (T).map g := by rfl

include g hfg hgf in
/-- For the simplex weight, an inverse diagram map up to alternating
coface homotopies suffices for a quasi-isomorphism of totals. -/
theorem quasiIso_total_map_of_alternatingHomotopy :
    QuasiIso ((T).map f) :=
  (singletonHomotopyEquiv f g hfg hgf).quasiIso_hom

end Equivalence

end Masullo.ADII.Higher.Weighted
