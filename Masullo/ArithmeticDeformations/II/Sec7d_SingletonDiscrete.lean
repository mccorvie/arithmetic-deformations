module

public import Masullo.ArithmeticDeformations.II.Sec7d_WeightedHom
public import Masullo.ArithmeticDeformations.II.Sec7d_SimplexChains

/-!
# The simplex-weighted total of discrete modules

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
For the usual resolution of the constant diagram on Δ, evaluation on the identity
simplex identifies each term of the weighted total with the corresponding term
of the unnormalized cochains. The Hom differential contributes a sign, corrected
by multiplying in degree `n` by `(-1)^(n*(n+1)/2)`.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open CochainComplex.HomComplex
open scoped Simplicial

variable {R : Type} [CommRing R]
local notation "S₀" => single (ModuleCat R) (ComplexShape.up ℤ) 0
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R)
local notation "T" => total (simplexChains R)
local notation "ι" => ComplexShape.embeddingUpNat

variable (X : SimplexCategory ⥤ ModuleCat.{0} R)

section Component

variable (K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ)

/-- In a discrete diagram each component landing outside degree zero vanishes. -/
theorem singleton_v_eq_zero {n : ℤ} (z : ((total K).obj (X ⋙ S₀)).X n)
    (p q : ℤ) (hpq : p + n = q) (hq : q ≠ 0) :
    Cochain.v z p q hpq = 0 :=
  (Functor.isZero (((transpose R).obj (X ⋙ S₀)).X q) fun a =>
    isZero_single_obj_X (.up ℤ) 0 (X.obj a) q hq).eq_of_tgt _ _

/-- For any weight, the degree `n` Hom cochain into a discrete diagram is
determined freely by its component from degree `-n`. -/
@[expose] def singletonComponentEquiv (n : ℤ) :
    ((total K).obj (X ⋙ S₀)).X n ≃ₗ[R] (K.X (-n) ⟶ X) where
  toFun z := Cochain.v z (-n) 0 (neg_add_cancel n)
  invFun f := Cochain.single (K := K) (L := (transpose R).obj (X ⋙ S₀)) (p := -n) (q := 0) f n
  left_inv z := by
    apply Cochain.ext
    intro p q hpq
    by_cases hq : q = 0
    · subst hq
      obtain rfl : p = -n := by omega
      exact Cochain.single_v (K := K) (L := (transpose R).obj (X ⋙ S₀)) (p := -n) (q := 0)
        (Cochain.v z (-n) 0 (neg_add_cancel n)) n (neg_add_cancel n)
    · rw [Cochain.single_v_eq_zero' _ _ _ _ _ hq, singleton_v_eq_zero X K z p q hpq hq]
  right_inv f := Cochain.single_v (K := K) (L := (transpose R).obj (X ⋙ S₀)) (p := -n)
    (q := 0) f n (neg_add_cancel n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem singletonComponentEquiv_apply (n : ℤ) (z : ((total K).obj (X ⋙ S₀)).X n) :
    singletonComponentEquiv X K n z = Cochain.v z (-n) 0 (neg_add_cancel n) := rfl

/-- Only signed precomposition survives in the differential. -/
theorem singletonComponentEquiv_d (n m : ℤ) (hnm : n + 1 = m)
    (z : ((total K).obj (X ⋙ S₀)).X n) :
    singletonComponentEquiv X K m (((total K).obj (X ⋙ S₀)).d n m z) =
      m.negOnePow • (K.d (-m) (-n) ≫ singletonComponentEquiv X K n z) := by
  subst m
  apply NatTrans.ext
  funext a
  have h := projection_d K (X ⋙ S₀) n z (-(n + 1)) (-1) (by omega) a
  rw [show ((X ⋙ S₀).obj a).d (-1) (-1 + 1) = 0 from rfl, comp_zero, zero_add] at h
  have aux (k : ℤ) (hk : k + n = 0) :
      (K.d (-(n + 1)) k).app a ≫ projection K (X ⋙ S₀) n k 0 hk a z =
        (K.d (-(n + 1)) (-n) ≫ singletonComponentEquiv X K n z).app a := by
    obtain rfl : k = -n := by omega
    rfl
  exact h.trans (congrArg ((n + 1).negOnePow • ·) (aux (-(n + 1) + 1) (by omega)))

variable {X} {Y : SimplexCategory ⥤ ModuleCat.{0} R}

theorem singletonComponentEquiv_map (f : X ⟶ Y) (n : ℤ) (z : ((total K).obj (X ⋙ S₀)).X n) :
    singletonComponentEquiv Y K n (((total K).map (Functor.whiskerRight f S₀)).f n z) =
      singletonComponentEquiv X K n z ≫ f :=
  total_map_f_v K (Functor.whiskerRight f S₀) n z (-n) 0 (neg_add_cancel n)

end Component

/-- The discrete simplex total is zero in negative degrees. -/
theorem isZero_singletonTotal_X (i : ℤ) (hi : i < 0) :
    IsZero (((T).obj (X ⋙ S₀)).X i) := by
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y =>
    (singletonComponentEquiv X (simplexChains R) i).injective ?_⟩
  exact ((simplexChains R).isZero_of_isStrictlyLE 0 (-i) (by omega)).eq_of_src _ _

/-- Unsigned evaluation of a degree `n` cochain at the identity simplex. -/
@[expose] def singletonEval (n : ℕ) :
    ((T).obj (X ⋙ S₀)).X n ≃ₗ[R] X.obj ⦋n⦌ :=
  (singletonComponentEquiv X (simplexChains R) n).trans (simplexChainsHomEquiv n X)

theorem singletonEval_apply (n : ℕ) (z : ((T).obj (X ⋙ S₀)).X n) :
    singletonEval X n z =
      projection (simplexChains R) (X ⋙ S₀) n (-n) 0 (neg_add_cancel _) ⦋n⦌ z
        (simplexChainGen R (𝟙 ⦋n⦌)) := rfl

theorem singletonEval_map {Y : SimplexCategory ⥤ ModuleCat.{0} R} (f : X ⟶ Y)
    (n : ℕ) (z : ((T).obj (X ⋙ S₀)).X n) :
    singletonEval Y n (((T).map (Functor.whiskerRight f S₀)).f n z) =
      f.app ⦋n⦌ (singletonEval X n z) := by
  rw [singletonEval, LinearEquiv.trans_apply, singletonComponentEquiv_map]
  exact simplexChainsHomEquiv_comp _ _

section Differential

private theorem alt_d_apply (n : ℕ) (x : X.obj ⦋n⦌) :
    ((Alt).obj X).d n (n + 1) x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • X.map (SimplexCategory.δ i) x := by
  have hd : ((Alt).obj X).d n (n + 1) = AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d (fun i => X.obj ⦋i⦌) (AlternatingCofaceMapComplex.objD X) n
  rw [hd, AlternatingCofaceMapComplex.objD]
  exact (congrArg (fun g ↦ g x) (ModuleCat.hom_sum
    (fun i : Fin (n + 2) => (-1 : ℤ) ^ i.val • X.map (SimplexCategory.δ i)) Finset.univ)).trans
      (LinearMap.sum_apply _ _ _)

/-- Evaluation carries the differential to the alternating coface sum times
the precomposition sign. -/
theorem singletonEval_d (n : ℕ) (z : ((T).obj (X ⋙ S₀)).X n) :
    singletonEval X (n + 1) (((T).obj (X ⋙ S₀)).d n (↑(n + 1 : ℕ)) z) =
      (↑(n + 1 : ℕ) : ℤ).negOnePow • ((Alt).obj X).d n (n + 1) (singletonEval X n z) := by
  rw [singletonEval, LinearEquiv.trans_apply, singletonComponentEquiv_d _ _ _ _
    (Int.natCast_succ n).symm, Units.smul_def, map_zsmul, simplexChainsHomEquiv_d, alt_d_apply]
  rfl

end Differential

section Signs

private def sign (n : ℕ) : ℤˣ :=
  Int.negOnePow (↑(n * (n + 1) / 2 : ℕ))

private theorem sign_succ (n : ℕ) :
    sign (n + 1) * (↑(n + 1 : ℕ) : ℤ).negOnePow = sign n := by
  have h : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
    rw [Nat.succ_mul, Nat.mul_succ n (n + 1)]
    omega
  rw [sign, h, Int.natCast_add, Int.negOnePow_add, mul_assoc, Int.units_mul_self, mul_one]
  rfl

private def signIso (M : ModuleCat.{0} R) (u : ℤˣ) : M ≅ M where
  hom := u • 𝟙 M
  inv := u • 𝟙 M
  hom_inv_id := by
    rw [Linear.units_smul_comp, Category.id_comp, smul_smul, Int.units_mul_self, one_smul]
  inv_hom_id := by
    rw [Linear.units_smul_comp, Category.id_comp, smul_smul, Int.units_mul_self, one_smul]

private def signedEval (n : ℕ) : ((T).obj (X ⋙ S₀)).X n ≅ ((Alt).obj X).X n :=
  (singletonEval X n).toModuleIso ≪≫ signIso (X.obj ⦋n⦌) (sign n)

private theorem signedEval_apply (n : ℕ) (z : ((T).obj (X ⋙ S₀)).X n) :
    (signedEval X n).hom z = sign n • singletonEval X n z := rfl

private theorem signedEval_d (n : ℕ) :
    (signedEval X n).hom ≫ ((Alt).obj X).d n (n + 1) =
      ((T).obj (X ⋙ S₀)).d n (↑(n + 1 : ℕ)) ≫ (signedEval X (n + 1)).hom := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => ?_
  change ((Alt).obj X).d n (n + 1) ((signedEval X n).hom z) =
    (signedEval X (n + 1)).hom (((T).obj (X ⋙ S₀)).d n (↑(n + 1 : ℕ)) z)
  rw [signedEval_apply, signedEval_apply, singletonEval_d]
  erw [smul_smul, sign_succ]
  exact map_zsmul _ (sign n : ℤ) _

private theorem signedEval_map {Y : SimplexCategory ⥤ ModuleCat.{0} R} (f : X ⟶ Y)
    (n : ℕ) :
    ((T).map (Functor.whiskerRight f S₀)).f n ≫ (signedEval Y n).hom =
      (signedEval X n).hom ≫ ((Alt).map f).f n := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => ?_
  change (signedEval Y n).hom (((T).map (Functor.whiskerRight f S₀)).f n z) =
    f.app ⦋n⦌ ((signedEval X n).hom z)
  rw [signedEval_apply, signedEval_apply, singletonEval_map]
  exact (map_zsmul (f.app ⦋n⦌).hom (sign n : ℤ) _).symm

end Signs

section Comparison

private def degreeIso : ∀ i : ℤ,
    ((T).obj (X ⋙ S₀)).X i ≅ (((Alt).obj X).extend ι).X i
  | .ofNat n => signedEval X n ≪≫
      (((Alt).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f n)).symm
  | .negSucc n => (isZero_singletonTotal_X X _ (Int.negSucc_lt_zero n)).iso
      (((Alt).obj X).isZero_extend_X ι _ fun i => by
        rw [ComplexShape.embeddingUpNat_f]
        omega)

private theorem degreeIso_hom (n : ℕ) :
    (degreeIso X n).hom = (signedEval X n).hom ≫
      (((Alt).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f n)).inv := rfl

private theorem degreeIso_comm_nat (n : ℕ) :
    (degreeIso X n).hom ≫ (((Alt).obj X).extend ι).d n (↑(n + 1 : ℕ)) =
      ((T).obj (X ⋙ S₀)).d n (↑(n + 1 : ℕ)) ≫ (degreeIso X (↑(n + 1 : ℕ))).hom := by
  rw [degreeIso_hom, degreeIso_hom,
    extend_d_eq _ ι (ComplexShape.embeddingUpNat_f n) (ComplexShape.embeddingUpNat_f (n + 1)),
    Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, signedEval_d, Category.assoc]

private def comparison :
    (T).obj (X ⋙ S₀) ≅ ((Alt).obj X).extend ι := by
  refine Hom.isoOfComponents (degreeIso X) ?_
  intro i j hij
  change i + 1 = j at hij
  cases i with
  | ofNat n =>
    obtain rfl : j = (↑(n + 1 : ℕ) : ℤ) := hij.symm.trans (Int.natCast_succ n).symm
    exact degreeIso_comm_nat X n
  | negSucc n => exact (isZero_singletonTotal_X X _ (Int.negSucc_lt_zero n)).eq_of_src _ _

private theorem comparison_naturality {Y : SimplexCategory ⥤ ModuleCat.{0} R} (f : X ⟶ Y) :
    (T).map (Functor.whiskerRight f S₀) ≫ (comparison Y).hom =
      (comparison X).hom ≫ extendMap ((Alt).map f) ι := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, comp_f, comp_f, comparison, comparison,
      Hom.isoOfComponents_hom_f _ _, Hom.isoOfComponents_hom_f _ _, degreeIso_hom, degreeIso_hom,
      extendMap_f _ ι (ComplexShape.embeddingUpNat_f n), Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, signedEval_map, Category.assoc]
  | negSucc n => exact (isZero_singletonTotal_X X _ (Int.negSucc_lt_zero n)).eq_of_src _ _

end Comparison

/-- Paper: Theorem 7.2.1, p. 14. For discrete coefficients, unnormalized cochains
extended by zero are naturally isomorphic to the weighted total for the
simplex resolution of the constant diagram. -/
def singletonDiscreteIso (R : Type) [CommRing R] :
    alternatingCofaceMapComplex (ModuleCat.{0} R) ⋙
      ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R) ≅
    (Functor.whiskeringRight SimplexCategory _ _).obj
      (single (ModuleCat R) (ComplexShape.up ℤ) 0) ⋙ total (simplexChains R) :=
  (NatIso.ofComponents comparison (fun {X _} f => comparison_naturality X f)).symm

section Formulas

/-- The inverse reads off the identity simplex, including the triangular sign. -/
theorem singletonDiscreteIso_inv_f_apply (n : ℕ) (z : ((T).obj (X ⋙ S₀)).X n) :
    (((Alt).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom
        (((singletonDiscreteIso R).inv.app X).f n z) =
      (-1 : ℤ) ^ (n * (n + 1) / 2) •
        projection (simplexChains R) (X ⋙ S₀) n (-n) 0 (neg_add_cancel _) ⦋n⦌ z
          (simplexChainGen R (𝟙 ⦋n⦌)) := by
  let e := ((Alt).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f n)
  change e.hom (e.inv ((signedEval X n).hom z)) = _
  rw [Iso.inv_hom_id_apply, signedEval_apply, sign, Units.smul_def, Int.coe_negOnePow_natCast]
  rfl

/-- Evaluation of the forward comparison at the identity simplex in degree `-n`. -/
theorem singletonDiscreteIso_hom_f_apply (n : ℕ) (x : (((Alt).obj X).extend ι).X n) :
    projection (simplexChains R) (X ⋙ S₀) n (-n) 0 (neg_add_cancel _) ⦋n⦌
        (((singletonDiscreteIso R).hom.app X).f n x) (simplexChainGen R (𝟙 ⦋n⦌)) =
      (-1 : ℤ) ^ (n * (n + 1) / 2) •
        (((Alt).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom x := by
  let e := ((Alt).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f n)
  change singletonEval X n ((singletonEval X n).symm (sign n • e.hom x)) = _
  erw [LinearEquiv.apply_symm_apply, sign, Units.smul_def, Int.coe_negOnePow_natCast]

/-- At any simplex the value is transported along its indexing arrow. -/
theorem singletonDiscreteIso_hom_f_gen {n : ℕ} {b : SimplexCategory} (f : ⦋n⦌ ⟶ b)
    (x : (((Alt).obj X).extend ι).X n) :
    projection (simplexChains R) (X ⋙ S₀) n (-n) 0 (neg_add_cancel _) b
        (((singletonDiscreteIso R).hom.app X).f n x) (simplexChainGen R f) =
      X.map f ((-1 : ℤ) ^ (n * (n + 1) / 2) •
        (((Alt).obj X).extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom x) := by
  rw [← singletonDiscreteIso_hom_f_apply]
  exact simplexChainGen_app f
    (singletonComponentEquiv X (simplexChains R) n (((singletonDiscreteIso R).hom.app X).f n x))

end Formulas

end Masullo.ADII.Higher.Weighted
