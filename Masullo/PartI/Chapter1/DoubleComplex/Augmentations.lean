module

public import Masullo.PartI.Chapter1.DoubleComplex.NormalizedComplex
public import Masullo.GeneralBases.Sec4_Contraction
import Masullo.PartI.Chapter1.DoubleComplex.Augmentations_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, Theorem 6.1.1. The two augmentations of the normalized double complex. -/

public section
noncomputable section
namespace Masullo.ADII.ToricPresentation

open CategoryTheory SimplexCategory
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
attribute [local instance] affineTensorSigns

variable {e : ℕ} {R : Type*} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-- Paper: ADII Equation (6.1.1), p. 10. Including the old factors takes normalized
coefficients to normalized coefficients in the enlarged presentation. -/
theorem includeOld_mem (a : ℕ) (x : normalizedCoeff U.cech a) :
    U.blockMap Fin.castSucc x.val ∈ normalizedCoeff U.starred a := by
  cases a with
  | zero =>
    rw [normalizedCoeff]
    exact Set.mem_univ _
  | succ a =>
    apply (mem_normalizedCoeff U.starred a _).2
    intro i
    have hx := (mem_normalizedCoeff U.cech a _).1 x.property i
    let z : (U.blocks (a+1)).coeff := x.val
    change U.blockMap (keepStar (σ i).toOrderHom) (U.blockMap Fin.castSucc z) = 0
    change U.blockMap (σ i).toOrderHom z = 0 at hx
    have h : keepStar (σ i).toOrderHom ∘ Fin.castSucc =
        Fin.castSucc ∘ (σ i).toOrderHom := by
      funext j
      simp only [Function.comp_apply, keepStar, Fin.lastCases_castSucc]
    rw [← AlgHom.comp_apply, ← U.blockMap_comp, h, U.blockMap_comp, AlgHom.comp_apply,
      hx, map_zero]

section
open scoped TensorProduct
attribute [local instance] jacksonBase
variable {k : ℕ} (V : ToricPresentation k R)
local notation "DU" => completed (U.toAmbient.Bf U.J)
local notation "DV" => completed (V.toAmbient.Bf V.J)

private theorem polynomial_dense_linear (f : DU →ₗ[S] DV)
    (hf : ∀ b : P[e], f (algebraMap P[e] DU b) = 0) (x : DU) : f x = 0 := by
  apply (CompletionPair.localPolynomial V.toPresentation ⟨k, ⟨AlgEquiv.refl⟩⟩).rationalResidues_injective
  funext m
  let L := DU
  let K := DV
  let J := level (parameter L) m
  let I := level (parameter K) m
  have hmem (y : L) (hy : y ∈ J) : f y ∈ I := by
    change y ∈ level (algebraMap S L h) m at hy
    change f y ∈ level (algebraMap S K h) m
    rw [level, Ideal.span_singleton_pow, ← map_pow] at hy ⊢
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact Ideal.mem_span_singleton.mpr ⟨f z,
      by rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]⟩
  let fm : trunc L m →ₗ[ℤ] trunc K m :=
    (J.restrictScalars ℤ).mapQ (I.restrictScalars ℤ) f.toAddMonoidHom.toIntLinearMap hmem
  let F := TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) fm
  let q := (truncMap (T := CommAlgCat.of P[e] P[e]) (T' := L) (Algebra.ofId _ _) m).toRingHom
  have hsurj := (local_rational_trunc U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩ (m.val - 1)).surjective
  rw [Nat.sub_add_cancel m.pos] at hsurj
  have hF (r : ℚ ⊗[ℤ] trunc (CommAlgCat.of P[e] P[e]) m) : F (rationalMap q r) = 0 := by
    induction r using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul t b =>
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := level (parameter (CommAlgCat.of P[e] P[e])) m) b
      change t ⊗ₜ[ℤ] (reduction K m (f (algebraMap P[e] L b))) = 0
      rw [hf, map_zero, TensorProduct.tmul_zero]
  obtain ⟨r, hr⟩ := hsurj (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (reduction L m x))
  have hz := hF r
  change rationalMap q r = _ at hr
  rw [hr] at hz
  change (1 : ℚ) ⊗ₜ[ℤ] (reduction K m (f x)) = 0 at hz
  change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (reduction K m (f x)) =
    Algebra.TensorProduct.includeRight (reduction K m 0)
  rw [map_zero, map_zero]
  exact hz

private theorem renamed_polynomial_partial {j : Fin k} (g : Fin e → Fin k)
    (hj : ∀ i, g i ≠ j) (b : P[e]) : jacksonPolynomial j (MvPolynomial.rename g b) = 0 := by
  have hs : (jacksonShift j).comp (MvPolynomial.rename g (R := S)) = MvPolynomial.rename g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, jacksonShift, MvPolynomial.aeval_X,
      ite_eq_right (hj i)]
  have hd := jacksonPolynomial_difference j (MvPolynomial.rename g b)
  rw [show jacksonShift j (MvPolynomial.rename g b) = MvPolynomial.rename g b from
    DFunLike.congr_fun hs b, sub_self, mul_eq_zero] at hd
  exact hd.resolve_left (mul_ne_zero
    (MvPolynomial.C_ne_zero.mpr (sub_ne_zero.mpr (by simpa only [map_one] using Polynomial.X_ne_C (1 : ℤ))))
    (MvPolynomial.X_ne_zero _))

private theorem rename_completed_polynomial {k : ℕ} (V : ToricPresentation k R)
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (p : P[e]) :
    g.completedMap (algebraMap P[e] (completed (U.toAmbient.Bf U.J)) p) =
      algebraMap P[k] (completed (V.toAmbient.Bf V.J)) (g.toRingHom p) := by
  let l : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hp : algebraMap P[e] (completed (U.toAmbient.Bf U.J)) p = toCompletion _
      (U.toAmbient.includeFraction U.J l (algebraMap P[e] (U.toAmbient.Ef U.J l) p)) := by
    rw [AlgHom.commutes, AlgHom.commutes]
  have hl : (⟨g.localized l (algebraMap P[e] (U.toAmbient.Ef U.J l) p),
      g.maps_fraction l (algebraMap P[e] (U.toAmbient.Ef U.J l) p)⟩ : V.toAmbient.Ef V.J l) =
      algebraMap P[k] _ (g.toRingHom p) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := U.toAmbient.denoms l) (T := V.toAmbient.denoms l) (g.maps_denoms l) p
  rw [hp, g.completedMap_apply, hl, AlgHom.commutes, AlgHom.commutes]

private theorem rename_partial_zero (g : Fin e → Fin k) (j : Fin k) (hj : ∀ i, g i ≠ j)
    (hg : ∀ i, V.ε (MvPolynomial.X (g i)) = U.ε (MvPolynomial.X i)) (x : U.coeff) :
    V.partialOp j (U.rename V g hg x) = 0 := by
  let α := (exists_rename V g hg).choose
  have hα : α.toRingHom = (MvPolynomial.rename g (R := S)).toRingHom := (exists_rename V g hg).choose_spec
  have hcoeff (p : P[e]) : α.completedMap (algebraMap P[e] DU p) =
      algebraMap P[k] DV (MvPolynomial.rename g p) :=
    (rename_completed_polynomial U V α p).trans (congrArg (algebraMap P[k] DV) (RingHom.congr_fun hα p))
  let F : DU →ₐ[S] DV := { α.completedMap with
    commutes' := fun s => by
      change α.completedMap (algebraMap P[e] _ (algebraMap S P[e] s)) = _
      rw [hcoeff, AlgHom.commutes]
      rfl }
  let c := (CompletionPair.localPolynomial V.toPresentation ⟨k, ⟨AlgEquiv.refl⟩⟩)
  have hd (y : DU) : c.jacksonD V.toric j (α.completedMap y) = 0 :=
    polynomial_dense_linear U V ((c.jacksonD V.toric j).comp F.toLinearMap) (fun b => by
      change c.jacksonD V.toric j (α.completedMap _) = 0
      rw [hcoeff, CompletionPair.jacksonD_coeff, renamed_polynomial_partial g hj, map_zero]) y
  apply Subtype.ext
  funext r
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (3 * (r+1)))
  have hmap : (U.rename V g hg x).val (3 * (r+1)) = Ideal.Quotient.mk _ (α.completedMap y) := by
    change Ideal.quotientMap _ α.completedMap _ (x.val _) = _
    rw [← hy]
    rfl
  exact (c.exists_jacksonCcD V.toric j).exists.choose_spec _ r _ hmap |>.trans
    (congrArg (Ideal.Quotient.mk _) (hd y) |>.trans (map_zero _))

end

section

private def oldCoeff (a : ℕ) : normalizedCoeff U.cech a →ₗ[S] normalizedCoeff U.starred a :=
  (((U.blockMap Fin.castSucc).toLinearMap).comp (normalizedCoeff U.cech a).subtype).codRestrict
    (normalizedCoeff U.starred a) (U.includeOld_mem a)

private theorem oldCoeff_step (a : ℕ) (x : normalizedCoeff U.cech a) :
    normalizedStep U.starred a (oldCoeff U a x) = oldCoeff U (a+1) (normalizedStep U.cech a x) := by
  apply Subtype.ext
  let inc (n : ℕ) : U.cech.obj ⦋n⦌ →ₐ[S] U.starred.obj ⦋n⦌ := U.blockMap Fin.castSucc
  change cofaceSum U.starred a (inc a x.val) = inc (a+1) (cofaceSum U.cech a x.val)
  have hsum (A : SimplexCategory ⥤ CommAlgCat.{0} S) (y : A.obj ⦋a⦌) :
      cofaceSum A a y = ∑ i : Fin (a+2), ((-1 : ℤ)^i.val) • (A.map (δ i)).hom y := by
    simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  rw [hsum U.starred (inc a x.val), hsum U.cech x.val, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  apply congrArg (((-1 : ℤ) ^ i.val) • ·)
  let z : (U.blocks a).coeff := x.val
  change U.blockMap (keepStar (δ i).toOrderHom) (U.blockMap Fin.castSucc z) =
    U.blockMap Fin.castSucc (U.blockMap (δ i).toOrderHom z)
  rw [← AlgHom.comp_apply, ← U.blockMap_comp, ← AlgHom.comp_apply, ← U.blockMap_comp]
  have h : keepStar (δ i).toOrderHom ∘ Fin.castSucc = Fin.castSucc ∘ (δ i).toOrderHom := by
    funext j
    simp only [Function.comp_apply, keepStar, Fin.lastCases_castSucc]
  rw [h]

private theorem jackson_constant_zero {k : ℕ} {A : Type} [AddCommGroup A] [Module S A]
    (d : Fin k → A →ₗ[S] A) (x : A) (hx : ∀ i, d i x = 0) :
    jacksonDifferential d 0 (fun _ => x) = 0 := by
  funext I
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, hx, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

private theorem column_d (a b : ℕ) : (U.column a).d b (b+1) =
    ModuleCat.ofHom (jacksonDifferential (U.normalizedPartial a) b) := by
  simp only [column, jacksonComplex, CochainComplex.of_d]

private theorem normalized_eq_zero (a : ℕ) (i : Fin e) (z : normalizedCoeff U.starred a)
    (hz : U.starPartial a i z.val = 0) : U.normalizedPartial a i z = 0 := by
  have hp : (U.normalizedPartial a i z).val = U.starPartial a i z.val :=
    (U.exists_normalizedPartial a i).exists.choose_spec z
  let inc : (U.blocks (a+1)).coeff ⟶ U.starred.obj ⦋a⦌ := eqToHom rfl
  have hi : inc.hom (U.starPartial a i z.val) = inc.hom 0 := congrArg inc.hom hz
  apply Subtype.ext
  exact hp.trans (hi.trans (map_zero inc.hom))

private theorem oldCoeff_val (a : ℕ) (y : normalizedCoeff U.cech a) :
    (oldCoeff U a y).val = U.blockMap Fin.castSucc y.val := rfl

private theorem normalized_old_zero (a : ℕ) (i : Fin e) (y : normalizedCoeff U.cech a)
    (hz : ∀ x : (U.blocks a).coeff, U.starPartial a i (U.blockMap Fin.castSucc x) = 0) :
    U.normalizedPartial a i (oldCoeff U a y) = 0 := by
  apply normalized_eq_zero
  rw [oldCoeff_val]
  exact hz y.val

private theorem firstRowToTotal (B : HomologicalComplex₂ (ModuleCat.{0} S) (.up ℕ) (.up ℕ))
    {C : CochainComplex (ModuleCat.{0} S) ℕ}
    (i : ∀ a, C.X a ⟶ (B.X a).X 0)
    (h₁ : ∀ a, i a ≫ (B.d a (a+1)).f 0 = C.d a (a+1) ≫ i (a+1))
    (h₂ : ∀ a, i a ≫ (B.X a).d 0 1 = 0) :
    ∃ f : C ⟶ B.total (.up ℕ), ∀ a, f.f a = i a ≫ B.ιTotal (.up ℕ) a 0 a rfl := by
  refine ⟨{ f := fun a => i a ≫ B.ιTotal (.up ℕ) a 0 a rfl, comm' := ?_ }, fun _ => rfl⟩
  intro n m hnm
  obtain rfl : n+1 = m := hnm
  rw [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, Preadditive.comp_add,
    B.d₁_eq (.up ℕ) (show (ComplexShape.up ℕ).Rel n (n+1) from rfl) 0 (n+1) rfl,
    B.d₂_eq (.up ℕ) n (show (ComplexShape.up ℕ).Rel 0 1 from rfl) (n+1) rfl,
    Linear.comp_units_smul, Linear.comp_units_smul, ← Category.assoc (i n) ((B.d n (n+1)).f 0),
    h₁, ← Category.assoc (i n) ((B.X n).d 0 1), h₂, Limits.zero_comp, smul_zero, add_zero]
  rw [show ComplexShape.ε₁ (.up ℕ) (.up ℕ) (.up ℕ) (n,0) = 1 from rfl, one_smul, Category.assoc]

private theorem firstRowSequence_exists (X : ℕ → CochainComplex (ModuleCat.{0} S) ℕ)
    (d : ∀ a, X a ⟶ X (a+1)) (sq : ∀ a, d a ≫ d (a+1) = 0) {C : CochainComplex (ModuleCat.{0} S) ℕ}
    (i : ∀ a, C.X a ⟶ (X a).X 0) (h₁ : ∀ a, i a ≫ (d a).f 0 = C.d a (a+1) ≫ i (a+1))
    (h₂ : ∀ a, i a ≫ (X a).d 0 1 = 0)
    (v : ∀ a, C.X a → (X a).X 0) (hv : ∀ a x, i a x = v a x) :
    ∃! f : C ⟶ (ofColumns X d sq).total (.up ℕ), ∀ a (x : C.X a),
      f.f a x = (ofColumns X d sq).ιTotal (.up ℕ) a 0 a (Nat.add_zero a) (v a x) := by
  have hh (a : ℕ) : i a ≫ ((ofColumns X d sq).d a (a+1)).f 0 = C.d a (a+1) ≫ i (a+1) := by
    rw [show (ofColumns X d sq).d a (a+1) = d a from CochainComplex.of_d X d a]
    exact h₁ a
  obtain ⟨f, hf₀⟩ := firstRowToTotal (ofColumns X d sq) i hh h₂
  have hf (a : ℕ) (x : C.X a) : f.f a x = (ofColumns X d sq).ιTotal (.up ℕ) a 0 a rfl (v a x) := by
    rw [hf₀]
    exact congrArg (fun z : (X a).X 0 => (ofColumns X d sq).ιTotal (.up ℕ) a 0 a rfl z) (hv a x)
  refine ⟨f, hf, fun g hg => ?_⟩
  apply HomologicalComplex.Hom.ext
  funext a
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (hg a x).trans (hf a x).symm

end

section

private theorem starPartial_old (a : ℕ) (i : Fin e) (x : (U.blocks a).coeff) :
    U.starPartial a i (U.blockMap Fin.castSucc x) = 0 := by
  refine rename_partial_zero (U.blocks a) (U.blocks (a+1)) (blockIndex Fin.castSucc)
    (finProdFinEquiv (Fin.last (a+1), i)) ?_ (U.blockIndex_eval Fin.castSucc) x
  intro j he
  exact Fin.castSucc_ne_last _ (congrArg Prod.fst (finProdFinEquiv.injective he))

/-- The old-block maps, viewed as degree-zero forms, commute with the horizontal
cofaces and have zero vertical differential. -/
private theorem oldRow_maps :
    ∃ i : ∀ a, (normalizedCochains U.cech).X a ⟶ (U.column a).X 0,
      (∀ a (x : normalizedCoeff U.cech a), i a x = fun _ => oldCoeff U a x) ∧
      (∀ a, i a ≫ (U.columnStep a).f 0 = (normalizedCochains U.cech).d a (a+1) ≫ i (a+1)) ∧
      ∀ a, i a ≫ (U.column a).d 0 1 = 0 := by
  let i (a : ℕ) := ModuleCat.ofHom (R := S) (X := (normalizedCochains U.cech).X a) (Y := (U.column a).X 0)
    (LinearMap.pi fun _ => oldCoeff U a)
  refine ⟨i, fun _ _ => rfl, ?_, ?_⟩
  · intro a
    have hd : (normalizedCochains U.cech).d a (a+1) = ModuleCat.ofHom (normalizedStep U.cech a) := by
      simp only [normalizedCochains, CochainComplex.of_d]
    rw [hd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    exact ((U.exists_columnStep a).exists.choose_spec 0 (i a x) I).trans (oldCoeff_step U a x)
  · intro a
    rw [column_d U a 0]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact jackson_constant_zero (U.normalizedPartial a) (oldCoeff U a x)
      (fun j => normalized_old_zero U a j x (starPartial_old U a j))

end

/-- Paper: ADII Equation (6.1.1), p. 10. On N𝓓ₐ the first comparison includes the
old blocks in the summand (a,0), with empty exterior symbol. -/
theorem exists_iota :
    ∃! f : normalizedCochains U.cech ⟶ U.affineTotal,
      ∀ a (x : normalizedCoeff U.cech a),
        f.f a x = U.bicomplex.ιTotal (.up ℕ) a 0 a (Nat.add_zero a)
          (fun _ => ⟨U.blockMap Fin.castSucc x.val, U.includeOld_mem a x⟩) := by
  obtain ⟨i, hi, hh, hv⟩ := oldRow_maps U
  exact firstRowSequence_exists U.column U.columnStep U.columnStep_sq (C := normalizedCochains U.cech)
    i hh hv (fun a x _ => oldCoeff U a x) hi

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The comparison out of the normalized cosimplicial algebra. -/
def iota : normalizedCochains U.cech ⟶ U.affineTotal := U.exists_iota.exists.choose

/-- Paper: ADII Equation (6.1.1), p. 10. The component of ι at a normalized coefficient. -/
theorem iota_apply (a : ℕ) (x : normalizedCoeff U.cech a) :
    U.iota.f a x = U.bicomplex.ιTotal (.up ℕ) a 0 a (Nat.add_zero a)
      (fun _ => ⟨U.blockMap Fin.castSucc x.val, U.includeOld_mem a x⟩) := by
  exact U.exists_iota.exists.choose_spec a x

/-- Paper: ADII Equation (6.1.1), p. 10. The starred copy in column zero evaluates
each of its variables as in the original presentation. -/
theorem starIndex_eval (i : Fin e) :
    (U.blocks 1).ε (MvPolynomial.X (finProdFinEquiv (1, i))) = U.ε (MvPolynomial.X i) := by
  rw [U.blocks_eval]
  simp only [blockEval, MvPolynomial.aeval_X, Equiv.symm_apply_apply]

/-- Paper: ADII Equation (6.1.1), p. 10. Include the copy P_* in the last block of column zero. -/
@[expose] def includeStar : U.coeff →ₐ[S] (U.blocks 1).coeff :=
  U.rename (U.blocks 1) (fun i => finProdFinEquiv (1, i)) U.starIndex_eval

section

open Limits

private def firstColumnToTotal (B : HomologicalComplex₂ (ModuleCat.{0} S) (.up ℕ) (.up ℕ))
    {C : CochainComplex (ModuleCat.{0} S) ℕ} (i : C ⟶ B.X 0) (hz : i ≫ B.d 0 1 = 0) :
    C ⟶ B.total (.up ℕ) where
  f n := i.f n ≫ B.ιTotal (.up ℕ) 0 n n (Nat.zero_add n)
  comm' n m hnm := by
    obtain rfl : n+1 = m := hnm
    have hz' : i.f n ≫ (B.d 0 1).f n = 0 :=
      congrArg (fun f : C ⟶ B.X 1 => f.f n) hz
    rw [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, Preadditive.comp_add,
      B.d₁_eq (.up ℕ) (show (ComplexShape.up ℕ).Rel 0 1 from rfl) n (n+1)
        (Nat.one_add n),
      B.d₂_eq (.up ℕ) 0 (show (ComplexShape.up ℕ).Rel n (n+1) from rfl) (n+1)
        (Nat.zero_add _),
      Linear.comp_units_smul, ← Category.assoc, hz', zero_comp, smul_zero, zero_add]
    have hsign : ComplexShape.ε₂ (.up ℕ) (.up ℕ) (.up ℕ) (0, n) = 1 := rfl
    rw [hsign, one_smul, i.comm_assoc]

private theorem firstColumnSequence_exists
    (X : ℕ → CochainComplex (ModuleCat.{0} S) ℕ) (d : ∀ a, X a ⟶ X (a+1))
    (sq : ∀ a, d a ≫ d (a+1) = 0) {C : CochainComplex (ModuleCat.{0} S) ℕ}
    (i : C ⟶ X 0) (hz : i ≫ d 0 = 0)
    (v : ∀ b, C.X b → (X 0).X b) (hv : ∀ b x, i.f b x = v b x) :
    ∃! f : C ⟶ (ofColumns X d sq).total (.up ℕ), ∀ b (x : C.X b),
      f.f b x = (ofColumns X d sq).ιTotal (.up ℕ) 0 b b (Nat.zero_add b) (v b x) := by
  have he : (ofColumns X d sq).d 0 1 = d 0 := CochainComplex.of_d X d 0
  have hc : i ≫ (ofColumns X d sq).d 0 1 = 0 := by rw [he]; exact hz
  let f := firstColumnToTotal (ofColumns X d sq) i hc
  have hf (b : ℕ) (x : C.X b) : f.f b x =
      (ofColumns X d sq).ιTotal (.up ℕ) 0 b b (Nat.zero_add b) (v b x) := by
    exact congrArg (fun y : (X 0).X b => (ofColumns X d sq).ιTotal (.up ℕ) 0 b b
      (Nat.zero_add b) y) (hv b x)
  refine ⟨f, hf, fun g hg => ?_⟩
  apply HomologicalComplex.Hom.ext
  funext b
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (hg b x).trans (hf b x).symm

section

variable {e k l : ℕ} {R : Type*} [CommRing R] [Algebra S R]
  (U : ToricPresentation e R) (V : ToricPresentation k R) (W : ToricPresentation l R)

private theorem presentationMap_eq {f g : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (hfg : f.toRingHom = g.toRingHom) : f = g := by
  have hpre : f.toPreLambdaHom = g.toPreLambdaHom :=
    TauCeti.PreLambdaHom.ext fun x => DFunLike.congr_fun hfg x
  cases f
  cases g
  congr

private theorem rename_comp (f : Fin e → Fin k) (g : Fin k → Fin l)
    (hf : ∀ i, V.ε (MvPolynomial.X (f i)) = U.ε (MvPolynomial.X i))
    (hg : ∀ i, W.ε (MvPolynomial.X (g i)) = V.ε (MvPolynomial.X i))
    (x : U.coeff) :
    V.rename W g hg (U.rename V f hf x) =
      U.rename W (g ∘ f) (fun i => (hg (f i)).trans (hf i)) x := by
  let α := (exists_rename V f hf).choose
  let β := (exists_rename W g hg).choose
  let γ := (exists_rename W (g ∘ f) (fun i => (hg (f i)).trans (hf i))).choose
  have hc : γ = β.comp α := by
    apply presentationMap_eq U W
    have hα := (exists_rename V f hf).choose_spec
    have hβ := (exists_rename W g hg).choose_spec
    have hγ := (exists_rename W (g ∘ f) (fun i => (hg (f i)).trans (hf i))).choose_spec
    change α.toRingHom = _ at hα
    change β.toRingHom = _ at hβ
    change γ.toRingHom = _ at hγ
    have he : (β.comp α).toRingHom = β.toRingHom.comp α.toRingHom := by
      apply RingHom.ext
      intro z
      change (β.toPreLambdaHom.comp α.toPreLambdaHom).toRingHom z = _
      simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply,
        RingHom.comp_apply]
    rw [he, hα, hβ, hγ]
    exact congrArg AlgHom.toRingHom (MvPolynomial.rename_comp_rename f g).symm
  have hc' : γ.completedMap = β.completedMap.comp α.completedMap :=
    (congrArg PresentationMap.completedMap hc).trans (completedMap_comp β α)
  let D := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let E := OrderRing.localD V.toPresentation ⟨k, ⟨AlgEquiv.refl⟩⟩
  let F := OrderRing.localD W.toPresentation ⟨l, ⟨AlgEquiv.refl⟩⟩
  let z : D.HLimit := x
  apply Subtype.ext
  funext n
  let zn : completed (U.toAmbient.Bf U.J) ⧸ D.H n := z.val n
  have hαn : D.H n ≤ (E.H n).comap α.completedMap :=
    U.local_map_H V.toPresentation _ _ α n
  have hβn : E.H n ≤ (F.H n).comap β.completedMap :=
    V.local_map_H W.toPresentation _ _ β n
  have hγn : D.H n ≤ (F.H n).comap γ.completedMap :=
    U.local_map_H W.toPresentation _ _ γ n
  change Ideal.quotientMap (F.H n) β.completedMap hβn
    (Ideal.quotientMap (E.H n) α.completedMap hαn zn) =
      Ideal.quotientMap (F.H n) γ.completedMap hγn zn
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective zn
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    hc', RingHom.comp_apply]

end

section

variable {e : ℕ} {R : Type*} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

private theorem includeStar_derivative (i : Fin e) (z : U.coeff) :
    U.starPartial 0 i (U.includeStar z) = U.includeStar (U.partialOp i z) := by
  let f (j : Fin e) : Fin (2*e) := finProdFinEquiv (1, j)
  let V := U.blocks 1
  let α := (exists_rename V f (U.starIndex_eval)).choose
  have hα : α.toRingHom = (MvPolynomial.rename f (R := S)).toRingHom :=
    (exists_rename V f (U.starIndex_eval)).choose_spec
  have hX (j : Fin e) : α.toRingHom (MvPolynomial.X j) = MvPolynomial.X (f j) :=
    (DFunLike.congr_fun hα _).trans (MvPolynomial.rename_X _ _)
  have hind : ∀ j ≠ i, f i ∉ (α.toRingHom (MvPolynomial.X j)).vars := by
    intro j hj hmem
    rw [hX, MvPolynomial.vars_X, Finset.mem_singleton] at hmem
    exact hj (congrArg Prod.snd (finProdFinEquiv.injective hmem.symm))
  exact Presentation.jacksonCcD_natural U.toric V.toric α i (f i) (hX i) hind z

private theorem star_face_eq (z : U.coeff) :
    U.starred.map (δ (0 : Fin 2)) (U.includeStar z) =
      U.starred.map (δ (1 : Fin 2)) (U.includeStar z) := by
  let f (i : Fin e) : Fin (2*e) := finProdFinEquiv (1, i)
  let g (j : Fin 2) : Fin (2*e) → Fin (3*e) := blockIndex (keepStar (δ j).toOrderHom)
  let r (j : Fin 2) := U.blockIndex_eval (keepStar (δ j).toOrderHom)
  have hg : g 0 ∘ f = g 1 ∘ f := by
    funext i
    simp only [Function.comp_apply, g, f, blockIndex, Equiv.symm_apply_apply,
      keepStar, show (1 : Fin 2) = Fin.last 1 from rfl, Fin.lastCases_last]
  change (U.blocks 1).rename (U.blocks 2) (g 0) (r 0) (U.rename (U.blocks 1) f _ z) =
    (U.blocks 1).rename (U.blocks 2) (g 1) (r 1) (U.rename (U.blocks 1) f _ z)
  rw [rename_comp, rename_comp]
  have hr {u v : Fin e → Fin (3*e)} (huv : u = v)
      (hu : ∀ i, (U.blocks 2).ε (MvPolynomial.X (u i)) = U.ε (MvPolynomial.X i))
      (hv : ∀ i, (U.blocks 2).ε (MvPolynomial.X (v i)) = U.ε (MvPolynomial.X i)) :
      U.rename (U.blocks 2) u hu z = U.rename (U.blocks 2) v hv z := by
    subst v
    rfl
  exact hr hg _ _

private def etaLinear (b : ℕ) :
    ((Fin b ↪o Fin e) → U.coeff) →ₗ[S] ((Fin b ↪o Fin e) → normalizedCoeff U.starred 0) :=
  LinearMap.pi fun i : Fin b ↪o Fin e =>
    ((U.includeStar).toLinearMap.comp (LinearMap.proj i)).codRestrict
      (normalizedCoeff U.starred 0) (by
        intro x
        rw [normalizedCoeff]
        exact Set.mem_univ _)

private def etaCoeff (b : ℕ) : U.K.X b ⟶ (U.column 0).X b :=
  ModuleCat.ofHom (R := S) (X := U.K.X b) (Y := (U.column 0).X b) (etaLinear U b)

private theorem etaLinear_apply (b : ℕ) (x : (Fin b ↪o Fin e) → U.coeff) (I : Fin b ↪o Fin e) :
    ((etaLinear U b x) I).val = U.includeStar (x I) := by
  simp only [etaLinear, LinearMap.pi_apply]
  rfl

private theorem etaLinear_comm (b : ℕ) :
    (jacksonDifferential (U.normalizedPartial 0) b).comp (etaLinear U b) =
      (etaLinear U (b+1)).comp (jacksonDifferential U.partialOp b) := by
  apply LinearMap.ext
  intro x
  funext I
  apply Subtype.ext
  simp only [LinearMap.comp_apply, etaLinear_apply, jacksonDifferential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Submodule.coe_sum,
    map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => congrArg (((-1 : ℤ) ^ j.val) • ·) ?_
  have hp (i : Fin e) (y : normalizedCoeff U.starred 0) :
      (U.normalizedPartial 0 i y).val = U.starPartial 0 i y.val :=
    (U.exists_normalizedPartial 0 i).exists.choose_spec y
  rw [hp, etaLinear_apply, includeStar_derivative]

private theorem etaCoeff_comm (b : ℕ) :
    etaCoeff U b ≫ (U.column 0).d b (b+1) = U.K.d b (b+1) ≫ etaCoeff U (b+1) := by
  have hK : U.K.d b (b+1) = ModuleCat.ofHom (jacksonDifferential U.partialOp b) := by
    simp only [K, CompletionPair.jacksonComplexCcD, jacksonComplex, CochainComplex.of_d,
      RelEmbedding.refl_apply]
    rfl
  have hcol : (U.column 0).d b (b+1) =
      ModuleCat.ofHom (jacksonDifferential (U.normalizedPartial 0) b) := by
    simp only [column, jacksonComplex, CochainComplex.of_d]
  rw [hK, hcol]
  apply ModuleCat.hom_injective
  simp only [etaCoeff]
  exact etaLinear_comm U b

private def etaColumn : U.K ⟶ U.column 0 where
  f := etaCoeff U
  comm' b c hbc := by
    obtain rfl : b+1 = c := hbc
    exact etaCoeff_comm U b

private theorem normalizedStep_zero_of_agree (A : SimplexCategory ⥤ CommAlgCat.{0} S)
    (x : normalizedCoeff A 0) (h : A.map (δ (0 : Fin 2)) x.val = A.map (δ (1 : Fin 2)) x.val) :
    normalizedStep A 0 x = 0 := by
  apply Subtype.ext
  change cofaceSum A 0 x.val = 0
  simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  let a (d : Fin 2) : (A.obj ⦋1⦌) := ((-1 : ℤ) ^ d.val) • (A.map (δ d)).hom x.val
  change (∑ d : Fin 2, a d) = 0
  rw [Fin.sum_univ_two]
  simp only [a, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_zsmul]
  exact add_neg_eq_zero.mpr h

private theorem etaColumn_horizontal : etaColumn U ≫ U.columnStep 0 = 0 := by
  apply HomologicalComplex.Hom.ext
  funext b
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  simp only [etaColumn, etaCoeff, ModuleCat.hom_comp, ModuleCat.hom_zero,
    LinearMap.comp_apply, LinearMap.zero_apply]
  let y : (Fin b ↪o Fin e) → U.coeff := x
  let z := etaLinear U b y
  change (U.columnStep 0).f b z I = 0
  have hstep := (U.exists_columnStep 0).exists.choose_spec b z I
  change (U.columnStep 0).f b z I = normalizedStep U.starred 0 (z I) at hstep
  rw [hstep]
  apply normalizedStep_zero_of_agree
  let w : U.starred.obj ⦋0⦌ := U.includeStar (y I)
  have he : (z I).val = w := etaLinear_apply U b y I
  rw [he]
  exact star_face_eq U (y I)

end

end

/-- Paper: ADII Equation (6.1.1), p. 10. The other augmentation takes each starred
b-form to (0,b), by the coefficient inclusion and the identity on its ordered wedge. -/
theorem exists_eta :
    ∃! f : U.K ⟶ U.affineTotal, ∀ b (x : U.K.X b),
      f.f b x = U.bicomplex.ιTotal (.up ℕ) 0 b b (Nat.zero_add b)
        (fun I => ⟨U.includeStar (x I), Submodule.mem_top⟩) := by
  apply firstColumnSequence_exists U.column U.columnStep U.columnStep_sq
    (etaColumn U) (etaColumn_horizontal U)
  intro b x
  simp only [etaColumn, etaCoeff]
  exact funext fun I => Subtype.ext (etaLinear_apply U b x I)

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The comparison out of the full Jackson complex of P_*. -/
def eta : U.K ⟶ U.affineTotal := U.exists_eta.exists.choose

/-- Paper: ADII Equation (6.1.1), p. 10. The component of η on starred forms. -/
theorem eta_apply (b : ℕ) (x : U.K.X b) :
    U.eta.f b x = U.bicomplex.ιTotal (.up ℕ) 0 b b (Nat.zero_add b)
      (fun I => ⟨U.includeStar (x I), Submodule.mem_top⟩) := by
  exact U.exists_eta.exists.choose_spec b x

section

private theorem quasiIso_aug {D : ModuleCat.{0} S} {K : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : (CochainComplex.single₀ (ModuleCat.{0} S)).obj D ⟶ K)
    (hinj : Function.Injective (f.f 0))
    (hz : ∀ x, K.d 0 1 x = 0 → ∃ y, f.f 0 y = x)
    (hs : ∀ n x, K.d (n+1) (n+2) x = 0 → ∃ y, K.d n (n+1) y = x) : QuasiIso f := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · exact ⟨(ShortComplex.moduleCat_exact_iff _).2 hz, (ModuleCat.mono_iff_injective _).2 hinj⟩
    · rfl
    · rfl
    · exact K.shape _ _ (by decide)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)]
    exact (K.exactAt_iff' n (n+1) (n+2) (by simp) (by simp)).2 ((ShortComplex.moduleCat_exact_iff _).2 (hs n))

end

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section

private def extendSingleZeroIso (M : ModuleCat.{0} S) :
    DerivedCategory.Q.obj (((CochainComplex.single₀ (ModuleCat.{0} S)).obj M).extend
      ComplexShape.embeddingUpNat) ≅ (DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).obj M :=
  (DerivedCategory.Q.mapIso
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl)).trans
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} S) 0).symm.app M)

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Derived h-completeness of the underlying
S-complex, extended by zero to negative degrees and localized at quasi-isomorphisms. -/
@[expose] def derivedHComplete (C : CochainComplex (ModuleCat.{0} S) ℕ) : Prop :=
  IsDerivedComplete (Ideal.span {h}) (DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat))

section

open Limits
local notation "Ih" => Ideal.span (Set.singleton h)

section

attribute [local instance] jacksonBase

private theorem coeff_adicComplete : IsAdicComplete Ih U.coeff := by
  let V := U.toPresentation
  let poly : ∃ n, Nonempty (P[n] ≃ₐ[S] P[e]) := ⟨e, ⟨AlgEquiv.refl⟩⟩
  let X := OrderRing.localB V poly
  let Y := OrderRing.localD V poly
  let c : CompletionPair X Y := CompletionPair.localPolynomial V poly
  let J : Ideal X.HLimit := Ideal.span {parameter X.HLimit}
  let T := AdicCompletion J X.HLimit
  let φ : Y.HLimit ≃ₐ[P[e]] T := c.mixedEquiv.trans X.iteratedEquiv
  have ht : IsAdicComplete J T := AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have ht' := (IsAdicComplete.map_algebraMap_iff («S» := T) J T).2 ht
  have hφ : φ (algebraMap S Y.HLimit h) = algebraMap X.HLimit T (parameter X.HLimit) :=
    (φ.commutes (algebraMap S P[e] h)).trans
      ((IsScalarTower.algebraMap_apply P[e] X.HLimit T
        (algebraMap S P[e] h)).symm)
  have hmap : Ideal.map φ.toRingHom ((Ih).map (algebraMap S Y.HLimit)) =
      J.map (algebraMap X.HLimit T) := by
    change Ideal.map φ.toRingHom (Ideal.map (algebraMap S Y.HLimit) (Ideal.span {h})) =
      Ideal.map (algebraMap X.HLimit T) (Ideal.span {parameter X.HLimit})
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x : T => Ideal.span {x}) hφ
  let : IsScalarTower S P[e] Y.HLimit := IsScalarTower.of_algebraMap_eq' rfl
  apply (IsAdicComplete.map_algebraMap_iff (R := S) («S» := Y.HLimit) Ih Y.HLimit).1
  apply (IsAdicComplete.congr_ringEquiv _ φ.toRingEquiv).1
  change IsAdicComplete (Ideal.map φ.toRingHom ((Ih).map (algebraMap S Y.HLimit))) T
  exact hmap.symm ▸ ht'

end

private theorem complete_pi {ι : Type} [Finite ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)]
    (hm : ∀ i, IsAdicComplete Ih (M i)) : IsAdicComplete Ih (∀ i, M i) := by
  classical
  let := Fintype.ofFinite ι
  let E := AdicCompletion.piEquivOfFintype Ih M
  have he (x : ∀ i, M i) (i : ι) : E (AdicCompletion.of Ih (∀ i, M i) x) i =
      AdicCompletion.of Ih (M i) (x i) := by
    change AdicCompletion.piEquivOfFintype Ih M (AdicCompletion.of Ih (∀ i, M i) x) i = _
    rw [AdicCompletion.piEquivOfFintype_apply]
    let proj : (∀ i, M i) →ₗ[S] M i := LinearMap.proj i
    change AdicCompletion.map Ih proj (AdicCompletion.of Ih (∀ i, M i) x) = _
    exact AdicCompletion.map_of Ih proj x
  apply (AdicCompletion.of_bijective_iff (I := Ih) (M := ∀ i, M i)).1
  constructor
  · intro x y hxy
    funext i
    apply ((AdicCompletion.of_bijective_iff (I := Ih) (M := M i)).2 (hm i)).1
    rw [← he, ← he, hxy]
  · intro y
    choose x hx using fun i => ((AdicCompletion.of_bijective_iff (I := Ih) (M := M i)).2 (hm i)).2 (E y i)
    exact ⟨x, E.injective (funext fun i => (he x i).trans (hx i))⟩

example (n : ℕ) : IsAdicComplete Ih (U.K.X n) :=
  complete_pi (fun _ : Fin n ↪o Fin e => ((U.coeff : Type))) (fun _ => coeff_adicComplete U)

private theorem complete_intersection {ι M : Type} [AddCommGroup M] [Module S M]
    (N : Submodule S M) (A : ι → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module S (A i)]
    (f : ∀ i, M →ₗ[S] A i) (hN : ∀ x, x ∈ N ↔ ∀ i, f i x = 0)
    (hM : IsAdicComplete Ih M) (hA : ∀ i, IsAdicComplete Ih (A i)) :
    IsAdicComplete Ih N := by
  let E := AdicCompletion.ofLinearEquiv Ih M
  let g : AdicCompletion Ih N →ₗ[S] M := E.symm.toLinearMap.comp
    ((AdicCompletion.map Ih N.subtype).restrictScalars S)
  have hg (x : AdicCompletion Ih N) :
      AdicCompletion.of Ih M (g x) = AdicCompletion.map Ih N.subtype x :=
    E.apply_symm_apply _
  have hz (x : AdicCompletion Ih N) : g x ∈ N := by
    apply (hN _).2
    intro i
    let : IsAdicComplete Ih (A i) := hA i
    apply AdicCompletion.of_injective Ih (A i)
    rw [← AdicCompletion.map_of, hg, AdicCompletion.map_comp_apply, map_zero]
    have hf : (f i).comp N.subtype = 0 := LinearMap.ext fun z => (hN z.val).1 z.property i
    rw [hf, AdicCompletion.map_zero, LinearMap.zero_apply]
  let r := g.codRestrict N hz
  have hr : r.comp (AdicCompletion.of Ih N) = LinearMap.id := by
    ext z
    change E.symm (AdicCompletion.map Ih N.subtype (AdicCompletion.of Ih N z)) = z.val
    rw [AdicCompletion.map_of]
    exact E.symm_apply_apply _
  exact Stacks.Examples.isAdicComplete_of_retraction _ _ hr
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton h))

private theorem normalized_adicComplete (A : SimplexCategory ⥤ CommAlgCat.{0} S)
    (hc : ∀ a, IsAdicComplete Ih (A.obj ⦋a⦌)) (a : ℕ) :
    IsAdicComplete Ih (normalizedCoeff A a) := by
  cases a with
  | zero => exact Stacks.Examples.isAdicComplete_of_linearEquiv Submodule.topEquiv (hc 0)
  | succ a =>
    exact complete_intersection _ (fun _ : Fin (a+1) => ↑(A.obj ⦋a⦌))
      (fun i => (A.map (σ i)).hom.toLinearMap) (mem_normalizedCoeff A a)
      (hc (a+1)) (fun _ => hc a)

private theorem complete_coproduct {ι : Type} [Finite ι] (F : ι → ModuleCat.{0} S)
    (hF : ∀ i, IsAdicComplete Ih (F i)) : IsAdicComplete Ih ((∐ F) : ModuleCat.{0} S) := by
  let E := (biproduct.isoCoproduct F).symm.trans (ModuleCat.biproductIsoPi F)
  exact Stacks.Examples.isAdicComplete_of_linearEquiv E.toLinearEquiv
    (complete_pi (fun i => (F i : Type)) hF)

private theorem cech_obj_complete (a : ℕ) : IsAdicComplete Ih (U.cech.obj ⦋a⦌) := by
  have hobj : U.cech.obj ⦋a⦌ = (U.blocks a).coeff := rfl
  rw [hobj]
  exact coeff_adicComplete (U.blocks a)

private theorem starred_obj_complete (a : ℕ) : IsAdicComplete Ih (U.starred.obj ⦋a⦌) := by
  have hobj : U.starred.obj ⦋a⦌ = (U.blocks (a+1)).coeff := rfl
  rw [hobj]
  exact coeff_adicComplete (U.blocks (a+1))

private theorem column_obj_complete (a b : ℕ) : IsAdicComplete Ih ((U.column a).X b) :=
  complete_pi (fun _ : Fin b ↪o Fin e => (normalizedCoeff U.starred a : Type))
    (fun _ => normalized_adicComplete U.starred (starred_obj_complete U) a)

private theorem bicomplex_adicComplete
    (B : HomologicalComplex₂ (ModuleCat.{0} S) (.up ℕ) (.up ℕ))
    (hc : ∀ a b, IsAdicComplete Ih ((B.X a).X b)) (n : ℕ) :
    IsAdicComplete Ih ((B.total (.up ℕ)).X n) := by
  classical
  let π := ComplexShape.π (.up ℕ) (.up ℕ) (.up ℕ)
  let ι := π ⁻¹' ({n} : Set ℕ)
  have hsum (p : ι) : p.val.1 + p.val.2 = n := p.property
  let b : ι → Fin (n+1) := fun p => ⟨p.val.1, by have := hsum p; omega⟩
  have : Finite ι := Finite.of_injective b (by
    intro x y hxy
    have hfst := congrArg Fin.val hxy
    change x.val.1 = y.val.1 at hfst
    apply Subtype.ext
    apply Prod.ext hfst
    have hx := hsum x
    have hy := hsum y
    omega)
  let F : ι → ModuleCat.{0} S := B.toGradedObject.mapObjFun π n
  have hb (p : ι) : IsAdicComplete Ih (F p) := hc p.val.1 p.val.2
  have he : (B.total (.up ℕ)).X n = ∐ F := rfl
  rw [he]
  exact complete_coproduct F hb

private theorem total_adicComplete (n : ℕ) : IsAdicComplete Ih (U.affineTotal.X n) :=
  bicomplex_adicComplete U.bicomplex (column_obj_complete U) n

end

section

open Limits

section

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

private theorem adic_recurrence (I : Ideal A) [IsAdicComplete I M] {f : A} (hf : f ∈ I) :
    Function.Bijective (fun a : ℕ → M => fun n => a n - f • a (n+1)) := by
  have hpow (n : ℕ) (x : M) : f ^ n • x ∈ I ^ n • (⊤ : Submodule A M) :=
    Submodule.smul_mem_smul (Ideal.pow_mem_pow hf n) Submodule.mem_top
  constructor
  · intro a b hab
    have hrec (n : ℕ) : a n - b n = f • (a (n+1) - b (n+1)) := by
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp (congrFun hab n)
    have hn (n k : ℕ) : a n - b n = f ^ k • (a (n+k) - b (n+k)) := by
      induction k with
      | zero => simp only [pow_zero, one_smul, Nat.add_zero]
      | succ k ih => rw [ih, hrec (n+k), ← mul_smul, ← pow_succ, Nat.add_assoc]
    funext n
    apply sub_eq_zero.mp
    apply IsHausdorff.haus' (I := I)
    intro k
    rw [SModEq.sub_mem, sub_zero, hn n k]
    exact hpow k _
  · intro a
    let P (i n : ℕ) := ∑ k ∈ Finset.range n, f ^ k • a (i+k)
    have hc (i : ℕ) {j k : ℕ} (hjk : j ≤ k) :
        P i j ≡ P i k [SMOD I ^ j • (⊤ : Submodule A M)] := by
      dsimp only [P]
      rw [SModEq.sub_mem, ← Finset.sum_range_add_sum_Ico _ hjk, sub_add_cancel_left]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun l hl => Submodule.smul_mono_left
        (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hl).1) (hpow l _))
    choose x hx using fun i => IsPrecomplete.prec (inferInstance : IsPrecomplete I M) (hc i)
    refine ⟨x, funext fun i => (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n => ?_⟩
    have hs : P i (n+1) = a i + f • P (i+1) n := by
      dsimp only [P]
      rw [Finset.sum_range_succ', Finset.smul_sum, add_comm]
      simp only [pow_zero, one_smul, Nat.add_zero, pow_succ', mul_smul, Nat.add_assoc]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm k 1]
    have hl := (hx i (n+1)).mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n)))
    have hr := (hx (i+1) n).smul f
    rw [hs] at hl
    simpa only [add_sub_cancel_right] using hl.symm.sub hr.symm

end

section

variable {A : Type} [CommRing A] (I : Ideal A)
  {f : A}

private theorem module_shift_iso (hf : f ∈ I) (M : ModuleCat.{0} A) (hc : IsAdicComplete I M) :
    IsIso (oneSubSmulShift M f) := by
  let : IsAdicComplete I M := hc
  let E := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let d : ModuleCat.of A (ℕ → M) ⟶ ModuleCat.of A (ℕ → M) :=
    ModuleCat.ofHom (LinearMap.pi fun n => LinearMap.proj n - f • LinearMap.proj (n+1))
  have hd : IsIso d := (ConcreteCategory.isIso_iff_bijective d).2
    (adic_recurrence I hf)
  have he : E.inv ≫ oneSubSmulShift M f = d ≫ E.inv := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι, ModuleCat.piIsoPi_inv_kernel_ι]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  rw [← isIso_comp_left_iff E.inv, he]
  infer_instance

end

section

variable {A C D : Type*} [CommRing A] [Category C] [Preadditive C] [Linear A C]
  [Category D] [Preadditive D] [Linear A D] [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D]
  (G : C ⥤ D) [G.Additive] [G.Linear A] (X : C) (f : A)

private theorem compare_shift :
    G.map (oneSubSmulShift X f) ≫ piComparison G (fun _ : ℕ => X) =
      piComparison G (fun _ : ℕ => X) ≫ oneSubSmulShift (G.obj X) f := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, piComparison_comp_π, ← G.map_comp, oneSubSmulShift_π,
    Functor.map_sub, Functor.map_smul, Category.assoc, oneSubSmulShift_π,
    Preadditive.comp_sub, Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]

end

section

variable {A : Type} [CommRing A] (I : Ideal A)

private theorem derived_of_termwise (C : CochainComplex (ModuleCat.{0} A) ℤ)
    (hc : ∀ j, IsAdicComplete I (C.X j)) :
    IsDerivedComplete I (DerivedCategory.Q.obj C) := by
  intro f hf
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (I := ℕ) (A := ModuleCat.{0} A)
  apply isDerivedCompleteAt_map DerivedCategory.Q C f
  rw [isDerivedCompleteAt_iff_isIso]
  have hi (j : ℤ) : IsIso ((oneSubSmulShift C f).f j) := by
    let E := HomologicalComplex.eval (ModuleCat.{0} A) (.up ℤ) j
    have hl : E.Linear A := ⟨fun {_ _} _ _ => rfl⟩
    change IsIso (E.map (oneSubSmulShift C f))
    have hshift : IsIso (oneSubSmulShift (E.obj C) f) := module_shift_iso I hf (C.X j) (hc j)
    rw [← isIso_comp_right_iff _ (piComparison E (fun _ : ℕ => C)),
      compare_shift E C f]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem derived_of_termwise_nat (C : CochainComplex (ModuleCat.{0} A) ℕ)
    (hc : ∀ j, IsAdicComplete I (C.X j)) :
    IsDerivedComplete I (DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat)) := by
  apply derived_of_termwise I
  intro j
  by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    exact Stacks.Examples.isAdicComplete_of_linearEquiv
      (C.extendXIso ComplexShape.embeddingUpNat hn).toLinearEquiv (hc n)
  · have hz := HomologicalComplex.isZero_extend_X C ComplexShape.embeddingUpNat j
      (fun n hn => hj ⟨n, hn⟩)
    let M := (C.extend ComplexShape.embeddingUpNat).X j
    have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp hz
    have : IsHausdorff I M := ⟨fun x _ => Subsingleton.elim x 0⟩
    have : IsPrecomplete I M := ⟨fun _ _ => ⟨0, fun _ =>
      (Subsingleton.elim _ (0 : M)) ▸ SModEq.refl _⟩⟩
    exact ⟨⟩

end

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The normalized cochains of the completed
cosimplicial algebra are derived h-complete. -/
theorem cech_derivedComplete : derivedHComplete (normalizedCochains U.cech) := by
  exact derived_of_termwise_nat (Ideal.span {h}) (normalizedCochains U.cech)
    (normalized_adicComplete U.cech (cech_obj_complete U))

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The normalized total complex is derived h-complete. -/
theorem total_derivedComplete : derivedHComplete U.affineTotal := by
  exact derived_of_termwise_nat (Ideal.span {h}) U.affineTotal (total_adicComplete U)

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The starred Jackson complex is derived h-complete. -/
theorem jackson_derivedComplete : derivedHComplete U.K := by
  apply derived_of_termwise_nat (Ideal.span {h}) U.K
  intro n
  exact complete_pi (fun _ : Fin n ↪o Fin e => (U.coeff : Type))
    (fun _ => coeff_adicComplete U)

section

open Limits

private theorem complete_at_congr {X Y : DerivedCategory (ModuleCat.{0} S)} (E : X ≅ Y) (f : S) :
    IsDerivedCompleteAt X f ↔ IsDerivedCompleteAt Y f := by
  let g := Limits.Pi.map (fun _ : ℕ => E.hom)
  have hg : IsIso g := by
    dsimp only [g]
    infer_instance
  rw [isDerivedCompleteAt_iff_isIso, isDerivedCompleteAt_iff_isIso,
    ← isIso_comp_right_iff _ g]
  change IsIso (oneSubSmulShift X f ≫ Limits.Pi.map _) ↔ _
  rw [oneSubSmulShift_naturality, isIso_comp_left_iff]

private theorem not_complete_of_invertible {X : DerivedCategory (ModuleCat.{0} S)}
    (f : S) (hf : IsIso (f • 𝟙 X)) (hx : ¬ IsZero X) : ¬ IsDerivedCompleteAt X f := by
  intro hc
  let F : End X := End.of (inv (f • 𝟙 X))
  let a : X ⟶ ∏ᶜ fun _ : ℕ => X := Pi.lift (fun n => (F ^ n).asHom)
  have hap (n : ℕ) : a ≫ Pi.π (fun _ : ℕ => X) n = (F ^ n).asHom :=
    Pi.lift_comp_π _ _
  have ha : a ≫ oneSubSmulShift X f = 0 := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      hap, hap, zero_comp, sub_eq_zero]
    have hcomp : (F ^ (n+1)).asHom ≫ (f • 𝟙 X) = (F ^ n).asHom := by
      rw [pow_succ', End.mul_asHom, Category.assoc]
      change (F ^ n).asHom ≫ inv (f • 𝟙 X) ≫ (f • 𝟙 X) = _
      rw [IsIso.inv_hom_id, Category.comp_id]
    simpa only [Linear.comp_smul, Category.comp_id] using hcomp.symm
  have hc' : IsIso (oneSubSmulShift X f) := hc
  have hz := congrArg (· ≫ Pi.π (fun _ : ℕ => X) 0) (zero_of_comp_mono _ ha)
  apply hx
  exact (IsZero.iff_id_eq_zero X).2 (by simpa only [hap, pow_zero, End.one_asHom, zero_comp] using hz)

end

open Limits in
/-- Paper: Complete Theorem I.1.7.1.1, p. 47. In degree zero, S/(h) witnesses derived
h-completeness and the localization S[1/h] witnesses its failure. -/
theorem derivedHComplete_witness :
    derivedHComplete ((CochainComplex.single₀ (ModuleCat.{0} S)).obj
      (ModuleCat.of S (S ⧸ Ideal.span {h}))) ∧
    ¬ derivedHComplete ((CochainComplex.single₀ (ModuleCat.{0} S)).obj
      (ModuleCat.of S (Localization.Away h))) := by
  dsimp only [derivedHComplete]
  let G := DerivedCategory.singleFunctor (ModuleCat.{0} S) 0
  constructor
  · intro f hf
    apply (complete_at_congr (extendSingleZeroIso (ModuleCat.of S (S ⧸ (Ideal.span {h})))) f).2
    have hzero : f • 𝟙 (ModuleCat.of S (S ⧸ (Ideal.span {h}))) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change Ideal.Quotient.mk (Ideal.span {h}) f * x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hf, zero_mul]
    apply isDerivedCompleteAt_of_isNilpotent
    refine ⟨1, ?_⟩
    rw [pow_one]
    apply End.ext
    change f • 𝟙 (G.obj _) = 0
    rw [← G.map_id, ← Functor.map_smul, hzero, Functor.map_zero]
  · intro hc
    let L := Localization.Away h
    let M := ModuleCat.of S L
    have hunit : IsUnit (algebraMap S L h) := IsLocalization.Away.algebraMap_isUnit h
    have hM : IsIso (h • 𝟙 M) := by
      obtain ⟨u, hu⟩ := hunit
      let l := Algebra.lmul S L (u : L)
      let E : L ≃ₗ[S] L := LinearEquiv.ofBijective l (Units.mulLeft_bijective u)
      have he : h • 𝟙 M = E.toModuleIso.hom := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change h • x = (u : L) * x
        exact (Algebra.smul_def h x).trans (congrArg (· * x) hu.symm)
      rw [he]
      infer_instance
    have hG : IsIso (h • 𝟙 (G.obj M)) := by
      rw [← G.map_id, ← Functor.map_smul]
      infer_instance
    have hn : ¬ IsZero (G.obj M) := by
      intro hz
      have hmod : IsZero M :=
        ((DerivedCategory.homologyFunctor (ModuleCat.{0} S) 0).map_isZero hz).of_iso
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} S) 0).app M).symm
      have : Subsingleton L := ModuleCat.isZero_iff_subsingleton.mp hmod
      have hh : h ≠ 0 :=
        sub_ne_zero.mpr (by simpa only [map_one] using (Polynomial.X_ne_C (1 : ℤ)))
      have hinj : Function.Injective (algebraMap S L) :=
        IsLocalization.injective L (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hh))
      exact one_ne_zero (hinj ((map_one _).trans ((Subsingleton.elim (1 : L) 0).trans (map_zero _).symm)))
    exact not_complete_of_invertible h hG hn
      ((complete_at_congr (extendSingleZeroIso M) h).1 (hc h (Ideal.subset_span (Set.mem_singleton _))))

section CompletedBase

local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Degreewise h-adic completion carries the
canonical action of the completed base, and every S-linear map extends linearly over it. -/
@[expose] def hCompletion : ModuleCat.{0} S ⥤ ModuleCat.{0} Sh where
  obj M := ModuleCat.of Sh (AdicCompletion Ih M)
  map f := ModuleCat.ofHom (AdicCompletion.map Ih f.hom)
  map_id M := congrArg ModuleCat.ofHom (AdicCompletion.map_id Ih M)
  map_comp f g := congrArg ModuleCat.ofHom (AdicCompletion.map_comp Ih f.hom g.hom).symm

instance instHCompletionPreservesZeroSec6c : hCompletion.PreservesZeroMorphisms where
  map_zero X Y := congrArg ModuleCat.ofHom (map_zero (AdicCompletion.map Ih (M := X) (N := Y)))

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The free rank-one S-module has nonzero h-adic completion. -/
theorem hCompletion_witness : ¬ Limits.IsZero (hCompletion.obj (ModuleCat.of S S)) := by
  intro hz
  have : Subsingleton Sh := ModuleCat.isZero_iff_subsingleton.mp hz
  exact one_ne_zero ((map_one completedBaseAug).symm.trans
    ((congrArg completedBaseAug (Subsingleton.elim (1 : Sh) 0)).trans
      (map_zero completedBaseAug)))

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The map to termwise completion is bijective
in every degree on each of the three complexes in the zigzag. -/
theorem termwise_h_complete (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (which : C = normalizedCochains U.cech ∨ C = U.affineTotal ∨ C = U.K) (n : ℕ) :
    Function.Bijective (AdicCompletion.of Ih (C.X n)) := by
  apply (AdicCompletion.of_bijective_iff).2
  rcases which with rfl | rfl | rfl
  · exact normalized_adicComplete U.cech (cech_obj_complete U) n
  · exact total_adicComplete U n
  · exact complete_pi (fun _ : Fin n ↪o Fin e => (U.coeff : Type))
      (fun _ => coeff_adicComplete U)

section

local notation "restrictBase" => ModuleCat.restrictScalars (algebraMap S Sh)
local notation "baseComplex" => (Functor.mapHomologicalComplex hCompletion (ComplexShape.up ℕ))
local notation "restrictComplex" => (Functor.mapHomologicalComplex restrictBase (ComplexShape.up ℕ))

private def completionUnit (M : ModuleCat.{0} S) : M ⟶ (restrictBase).obj (hCompletion.obj M) :=
  ModuleCat.ofHom (X := M) (Y := (restrictBase).obj (hCompletion.obj M))
    { toFun := AdicCompletion.of Ih M
      map_add' := map_add _
      map_smul' := fun r x => by
        change AdicCompletion.of Ih M (r • x) =
          (algebraMap S Sh r) • AdicCompletion.of Ih M x
        rw [IsScalarTower.algebraMap_smul Sh, map_smul] }

private theorem completionUnit_comm {M N : ModuleCat.{0} S} (f : M ⟶ N) :
    completionUnit M ≫ (restrictBase).map (hCompletion.map f) = f ≫ completionUnit N := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact AdicCompletion.map_of Ih f.hom x

private def completionUnitComplex (C : CochainComplex (ModuleCat.{0} S) ℕ) :
    C ⟶ (restrictComplex).obj ((baseComplex).obj C) where
  f n := completionUnit (C.X n)
  comm' i j _ := completionUnit_comm (C.d i j)

private theorem completionUnitComplex_iso (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n))) :
    IsIso (completionUnitComplex C) := by
  have h (n : ℕ) : IsIso ((completionUnitComplex C).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (hC n)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem quasiIso_on_completion {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ D) (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n)))
    (hD : ∀ n, Function.Bijective (AdicCompletion.of Ih (D.X n))) [QuasiIso f] :
    QuasiIso ((baseComplex).map f) := by
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ restrictBase).1
  have h1 := completionUnitComplex_iso C hC
  have h2 := completionUnitComplex_iso D hD
  have hcomm : completionUnitComplex C ≫ (restrictComplex).map ((baseComplex).map f) =
      f ≫ completionUnitComplex D := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact completionUnit_comm (f.f n)
  rw [← quasiIso_iff_comp_left (completionUnitComplex C) _, hcomm]
  infer_instance

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Each endpoint and the middle complex with its
completed scalar action lies in the derived h-complete subcategory over the completed base. -/
theorem derivedComplete_completedBase (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (which : C = normalizedCochains U.cech ∨ C = U.affineTotal ∨ C = U.K) :
    IsDerivedComplete (Ideal.span {algebraMap S Sh h})
      (DerivedCategory.Q.obj (((hCompletion.mapHomologicalComplex (.up ℕ)).obj C).extend
        ComplexShape.embeddingUpNat)) := by
  apply derived_of_termwise_nat (Ideal.span {algebraMap S Sh h})
  intro n
  let M := AdicCompletion Ih (C.X n)
  have hc : IsAdicComplete Ih M :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton h)
  have hm := (IsAdicComplete.map_algebraMap_iff («S» := Sh) Ih M).2 hc
  change IsAdicComplete (Ideal.span {algebraMap S Sh h}) M
  have hI : Ideal.map (algebraMap S Sh) (Ideal.span {h}) =
      Ideal.span {algebraMap S Sh h} :=
    (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)
  exact hI ▸ hm

end CompletedBase

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The horizontal map with k old blocks and one
star is the alternating sum of insertions of a new old block. At k=0 it is the augmentation. -/
@[expose] def augmentedRowStep (k : ℕ) : (U.blocks k).coeff →ₗ[S] (U.blocks (k+1)).coeff :=
  ∑ i : Fin (k+1), ((-1 : ℤ) ^ i.val) • (U.blockMap i.castSucc.succAbove).toLinearMap

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Replace old block zero by the star, relabel the
remaining old blocks in order, and leave the last block fixed. Acts on each wedge coefficient. -/
@[expose] def rowContraction (k : ℕ) : (U.blocks (k+1)).coeff →ₐ[S] (U.blocks k).coeff :=
  U.blockMap (Fin.cases (Fin.last k) id)

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Contraction retracts the row augmentation. -/
theorem rowContraction_augmentation (x : (U.blocks 0).coeff) :
    U.rowContraction 0 (U.augmentedRowStep 0 x) = x := by
  have h : (Fin.cases (Fin.last 0) (id : Fin 1 → Fin 1)) ∘
      (0 : Fin 2).succAbove = id := by
    funext j
    rw [Fin.succAbove_zero]
    rfl
  have hs : U.augmentedRowStep 0 x = U.blockMap ((0 : Fin 2).succAbove) x := by
    rw [augmentedRowStep, LinearMap.sum_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, AlgHom.toLinearMap_apply]
    rfl
  rw [hs, rowContraction]
  exact (congrArg (fun f : (U.blocks 0).coeff →ₐ[S] (U.blocks 0).coeff => f x)
    ((U.blockMap_comp _ _).symm.trans ((congrArg U.blockMap h).trans (U.blockMap_id 0))))

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The coefficientwise contraction identity in each
augmented horizontal row, including the first old block. -/
theorem rowContraction_identity (k : ℕ) (x : (U.blocks (k+1)).coeff) :
    U.rowContraction (k+1) (U.augmentedRowStep (k+1) x) +
      U.augmentedRowStep k (U.rowContraction k x) = x := by
  let s (n : ℕ) : Fin (n+2) → Fin (n+1) := Fin.cases (Fin.last n) id
  have hzero : s (k+1) ∘ (0 : Fin (k+3)).succAbove = id := by
    funext j
    simp only [Function.comp_apply, Fin.zero_succAbove, s, Fin.cases_succ, id_eq]
  have hsucc (i : Fin (k+1)) :
      s (k+1) ∘ i.succ.castSucc.succAbove = i.castSucc.succAbove ∘ s k := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Function.comp_apply, Fin.castSucc_succ, Fin.succ_succAbove_zero, s,
        Fin.cases_zero, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]
    · simp only [Function.comp_apply, Fin.castSucc_succ, Fin.succ_succAbove_succ,
        s, Fin.cases_succ, id_eq]
  have hz : U.blockMap (s (k+1)) (U.blockMap ((0 : Fin (k+3)).succAbove) x) = x := by
    rw [← AlgHom.comp_apply, ← U.blockMap_comp, hzero, U.blockMap_id, AlgHom.id_apply]
  have hs (i : Fin (k+1)) :
      U.blockMap (s (k+1)) (U.blockMap i.succ.castSucc.succAbove x) =
        U.blockMap i.castSucc.succAbove (U.blockMap (s k) x) := by
    rw [← AlgHom.comp_apply, ← U.blockMap_comp, hsucc, U.blockMap_comp, AlgHom.comp_apply]
  change U.blockMap (s (k+1)) (U.augmentedRowStep (k+1) x) +
    U.augmentedRowStep k (U.blockMap (s k) x) = x
  simp only [augmentedRowStep, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.val_zero, pow_zero, one_smul, hz, hs, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, neg_add_cancel_right]

section

private def rowEquiv (a : ℕ) : U.starred.obj ⦋a⦌ ≃ₐ[S] (U.blocks (a+1)).coeff :=
  CommAlgCat.algEquivOfIso (A := U.starred.obj ⦋a⦌) (B := (U.blocks (a+1)).coeff) (eqToIso rfl)

private theorem row_degen (a : ℕ) (i : Fin (a+1)) (x : U.starred.obj ⦋a+1⦌) :
    rowEquiv U a (U.starred.map (σ i) x) =
      U.blockMap (keepStar (σ i).toOrderHom) (rowEquiv U (a+1) x) := rfl

private theorem keepStar_delta {a : ℕ} (i : Fin (a+2)) : keepStar (δ i).toOrderHom = i.castSucc.succAbove := by
  funext j
  refine Fin.lastCases ?_ (fun t => ?_) j
  · rw [keepStar, Fin.lastCases_last, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)]
  · rw [keepStar, Fin.lastCases_castSucc, Fin.castSucc_succAbove_castSucc]
    rfl

private theorem augmented_sum (a : ℕ) (z : (U.blocks (a+1)).coeff) : U.augmentedRowStep (a+1) z =
    ∑ i : Fin (a+2), ((-1 : ℤ)^i.val) • U.blockMap i.castSucc.succAbove z := by
  simp only [augmentedRowStep, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]

private theorem row_face (a : ℕ) (i : Fin (a+2)) (x : U.starred.obj ⦋a⦌) :
    rowEquiv U (a+1) ((U.starred.map (δ i)).hom x) =
      U.blockMap i.castSucc.succAbove (rowEquiv U a x) := by
  rw [← keepStar_delta i]
  rfl

private theorem row_normalized_step (a : ℕ) (x : normalizedCoeff U.starred a) :
    rowEquiv U (a+1) (normalizedStep U.starred a x).val = U.augmentedRowStep (a+1) (rowEquiv U a x.val) := by
  refine Eq.trans ?_ (augmented_sum U a _).symm
  change rowEquiv U (a+1) (cofaceSum U.starred a x.val) = _
  simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    map_sum, map_zsmul]
  simp only [row_face]

private def contractIndex (k : ℕ) : Fin (k+2) → Fin (k+1) := Fin.cases (Fin.last k) id

private theorem degeneracy_contract {n : ℕ} (i : Fin (n+1)) :
    keepStar (σ i).toOrderHom ∘ contractIndex (n+2) = contractIndex (n+1) ∘ keepStar (σ i.succ).toOrderHom := by
  funext j
  refine Fin.lastCases ?_ (fun t => ?_) j
  · have hlast (m : ℕ) : contractIndex m (Fin.last (m+1)) = Fin.last m := by
      change contractIndex m (Fin.last m).succ = _
      unfold contractIndex
      rw [Fin.cases_succ]; rfl
    simp only [Function.comp_apply, hlast, keepStar, Fin.lastCases_last]
  · refine Fin.cases ?_ (fun k => ?_) t
    · change keepStar (σ i).toOrderHom (Fin.last _) = _
      rw [keepStar, Fin.lastCases_last, Function.comp_apply, keepStar, Fin.lastCases_castSucc]
      rfl
    · change keepStar (σ i).toOrderHom k.castSucc =
          Fin.cases (Fin.last (n+1)) id (keepStar (σ i.succ).toOrderHom k.succ.castSucc)
      simp only [keepStar, Fin.lastCases_castSucc]
      change ((i.predAbove k).castSucc) = Fin.cases _ id ((i.succ.predAbove k.succ).castSucc)
      rw [Fin.succ_predAbove_succ, Fin.castSucc_succ, Fin.cases_succ]
      rfl

private theorem row_contraction_degen (n : ℕ) (i : Fin (n+1)) (z : (U.blocks (n+3)).coeff) :
    U.blockMap (keepStar (σ i).toOrderHom) (U.rowContraction (n+2) z) =
      U.rowContraction (n+1) (U.blockMap (keepStar (σ i.succ).toOrderHom) z) :=
  by
    unfold rowContraction
    have he := degeneracy_contract i
    unfold contractIndex at he
    rw [← AlgHom.comp_apply, ← U.blockMap_comp, he, U.blockMap_comp, AlgHom.comp_apply]

private theorem row_normalized_mem (a : ℕ) (x : normalizedCoeff U.starred (a+1)) :
    (rowEquiv U a).symm (U.rowContraction (a+1) (rowEquiv U (a+1) x.val)) ∈ normalizedCoeff U.starred a := by
  cases a with
  | zero => rw [normalizedCoeff]; exact Set.mem_univ _
  | succ n =>
    apply (mem_normalizedCoeff U.starred n _).2
    intro i
    have hx := (mem_normalizedCoeff U.starred (n+1) _).1 x.property i.succ
    apply (rowEquiv U n).injective
    rw [row_degen, map_zero, AlgEquiv.apply_symm_apply]
    have hzero := (row_degen U (n+1) i.succ x.val).symm.trans
      ((congrArg (rowEquiv U (n+1)) hx).trans (map_zero _))
    rw [row_contraction_degen, hzero, map_zero]

private theorem rename_self (z : U.coeff) : U.rename U id (fun _ => rfl) z = z := by
  let g := (exists_rename U (id : Fin e → _) (fun _ => rfl)).choose
  have hg : g = PresentationMap.id U.toAmbient U.J := by
    apply presentationMap_eq U U
    rw [(exists_rename U id (fun _ => rfl)).choose_spec, MvPolynomial.rename_id]
    apply RingHom.ext
    intro x
    change x = TauCeti.PreLambdaHom.id U.toAmbient.lambda x
    rw [TauCeti.PreLambdaHom.coe_id, id_eq]
  have hc := (congrArg PresentationMap.completedMap hg).trans (completedMap_id _ _)
  apply Subtype.ext
  funext r
  change Ideal.quotientMap _ g.completedMap _ (z.val r) = z.val r
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val r)
  rw [← hy]
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hc y)

private def collapseStar : (U.blocks 1).coeff →ₐ[S] U.coeff :=
  (U.blocks 1).rename U (fun t => (finProdFinEquiv.symm t).2) (fun t => by
    simp only [blocks_eval, blockEval, MvPolynomial.aeval_X])

private theorem rename_congr {k : ℕ} (V : ToricPresentation k R) {f g : Fin e → Fin k}
    (hef : ∀ i, V.ε (MvPolynomial.X (f i)) = U.ε (MvPolynomial.X i))
    (heg : ∀ i, V.ε (MvPolynomial.X (g i)) = U.ε (MvPolynomial.X i))
    (heq : f = g) (z : U.coeff) : U.rename V f hef z = U.rename V g heg z := by
  subst g
  rfl

private theorem collapseStar_include (z : U.coeff) : collapseStar U (U.includeStar z) = z := by
  change (U.blocks 1).rename U _ _ (U.rename (U.blocks 1) _ _ z) = z
  rw [rename_comp]
  refine (rename_congr U U _ _ ?_ z).trans (rename_self U z)
  funext i
  exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (_,i))

private theorem star_fold_index {d : ℕ} :
    (fun i : Fin d => finProdFinEquiv ((1 : Fin 2), i)) ∘ (fun t => (finProdFinEquiv.symm t).2) =
      blockIndex (e := d) (((0 : Fin 2).succAbove) ∘ (Fin.cases (Fin.last 0) id)) := by
  funext t
  apply congrArg finProdFinEquiv
  refine Prod.ext ?_ rfl
  change 1 = (0 : Fin 2).succAbove _
  have hs (u : Fin 1) : (0 : Fin 2).succAbove u = 1 := by fin_cases u; rfl
  exact (hs _).symm

private theorem augmented_zero (x : (U.blocks 0).coeff) :
    U.augmentedRowStep 0 x = U.blockMap ((0 : Fin 2).succAbove) x := by
  rw [augmentedRowStep, LinearMap.sum_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, AlgHom.toLinearMap_apply]
  rfl

private theorem include_collapseStar (z : (U.blocks 1).coeff) :
    U.includeStar (collapseStar U z) = U.augmentedRowStep 0 (U.rowContraction 0 z) := by
  let c (t : Fin (2*e)) := (finProdFinEquiv.symm t).2
  let v (i : Fin e) : Fin (2*e) := finProdFinEquiv ((1 : Fin 2), i)
  let k := (0 : Fin 2).succAbove ∘ contractIndex 0
  have hc (j) : U.ε (MvPolynomial.X (c j)) = (U.blocks 1).ε (MvPolynomial.X j) := by
    simp only [c, blocks_eval, blockEval, MvPolynomial.aeval_X]
  have hv (i) : (U.blocks 1).ε (MvPolynomial.X (v i)) = U.ε (MvPolynomial.X i) := U.starIndex_eval i
  have h1 := rename_comp (U.blocks 1) U (U.blocks 1) c v hc hv z
  have h2 := rename_congr (U.blocks 1) (U.blocks 1) (fun i => (hv _).trans (hc i))
    (U.blockIndex_eval k) (star_fold_index (d := e)) z
  have h3 : U.blockMap k z = U.blockMap (0 : Fin 2).succAbove (U.rowContraction 0 z) :=
    congrArg (fun m : (U.blocks 1).coeff →ₐ[S] (U.blocks 1).coeff => m z) (U.blockMap_comp (contractIndex 0) (0 : Fin 2).succAbove)
  exact h1.trans (h2.trans (h3.trans (augmented_zero U _).symm))

private theorem row_closed (a : ℕ) (x : normalizedCoeff U.starred a)
    (hx : normalizedStep U.starred a x = 0) :
    U.augmentedRowStep a (U.rowContraction a (rowEquiv U a x.val)) = rowEquiv U a x.val := by
  have h := U.rowContraction_identity a (rowEquiv U a x.val)
  have hz : U.augmentedRowStep (a+1) (rowEquiv U a x.val) = 0 :=
    (row_normalized_step U a x).symm.trans ((congrArg (fun z : normalizedCoeff U.starred (a+1) => rowEquiv U (a+1) z.val) hx).trans (map_zero _))
  rwa [hz, map_zero, zero_add] at h

private theorem row_zero_cycle (x : normalizedCoeff U.starred 0) (hx : normalizedStep U.starred 0 x = 0) :
    U.includeStar (collapseStar U (rowEquiv U 0 x.val)) = rowEquiv U 0 x.val :=
  (include_collapseStar U _).trans (row_closed U 0 x hx)

private theorem row_exact_zero (q : ℕ) (η : U.K ⟶ U.bicomplex.X 0)
    (hval : ∀ q (x : U.K.X q) (I : Fin q ↪o Fin e), rowEquiv U 0 (η.f q x I).val = U.includeStar (x I))
    (x : (Fin q ↪o Fin e) → normalizedCoeff U.starred 0)
    (hx : ∀ I, normalizedStep U.starred 0 (x I) = 0) :
    ∃ y : U.K.X q, η.f q y = x := by
  let y : U.K.X q := fun I => collapseStar U (rowEquiv U 0 (x I).val)
  refine ⟨y, funext fun I => Subtype.ext ((rowEquiv U 0).injective ?_)⟩
  exact (hval q y I).trans (row_zero_cycle U (x I) (hx I))

private theorem rowCriterion {E : ModuleCat.{0} S} {L : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : (CochainComplex.single₀ _).obj E ⟶ L) {ι : Type} (P : ℕ → ModuleCat.{0} S)
    (coord : ∀ n, L.X n ≃ₗ[S] (ι → P n)) (d : ∀ n, P n →ₗ[S] P (n+1))
    (hd : ∀ n x I, coord (n+1) (L.d n (n+1) x) I = d n (coord n x I))
    (hi : Function.Injective (f.f 0))
    (hz : ∀ x, (∀ I, d 0 (coord 0 x I) = 0) → ∃ y, f.f 0 y = x)
    (hs : ∀ n (z : P (n+1)), d (n+1) z = 0 → ∃ y, d n y = z) : QuasiIso f := by
  have hc (n : ℕ) (x : L.X n) (hx : L.d n (n+1) x = 0) (I : ι) : d n (coord n x I) = 0 := by
    rw [← hd, hx, map_zero, Pi.zero_apply]
  refine quasiIso_aug f hi (fun x hx => hz x (hc 0 x hx)) ?_
  intro n x hx
  choose y hy using fun I => hs n (coord (n+1) x I) (hc (n+1) x hx I)
  refine ⟨(coord n).symm y, (coord (n+1)).injective (funext fun I => ?_)⟩
  rw [hd, LinearEquiv.apply_symm_apply, hy]

private def rowCoord (q n : ℕ) :
    (((HomologicalComplex.eval (ModuleCat S) (.up ℕ) q).mapHomologicalComplex (.up ℕ)).obj U.bicomplex).X n
      ≃ₗ[S] ((Fin q ↪o Fin e) → normalizedCoeff U.starred n) :=
  CategoryTheory.Iso.toLinearEquiv (eqToIso (rfl :
    (((HomologicalComplex.eval (ModuleCat S) (.up ℕ) q).mapHomologicalComplex (.up ℕ)).obj U.bicomplex).X n =
    ModuleCat.of S ((Fin q ↪o Fin e) → normalizedCoeff U.starred n)))

private theorem row_exact_succ (n : ℕ) (x : normalizedCoeff U.starred (n+1)) (hx : normalizedStep U.starred (n+1) x = 0) :
    ∃ y, normalizedStep U.starred n y = x := by
  let y : normalizedCoeff U.starred n := ⟨_, row_normalized_mem U n x⟩
  refine ⟨y, Subtype.ext ((rowEquiv U (n+1)).injective ?_)⟩
  refine (row_normalized_step U n y).trans ?_
  change U.augmentedRowStep (n+1) (rowEquiv U n ((rowEquiv U n).symm _)) = _
  rw [AlgEquiv.apply_symm_apply]
  exact row_closed U (n+1) x hx

end

section

local notation "upN" => ComplexShape.up ℕ

/-- Extend each degree-zero coefficient map to a map from a single-object complex.
Compatibility in degree zero suffices for these maps to form a bicomplex morphism. -/
private theorem exists_edgeMap {C : CochainComplex (ModuleCat.{0} S) ℕ}
    (B : HomologicalComplex₂ (ModuleCat.{0} S) upN upN)
    (i : ∀ p, C.X p ⟶ (B.X p).X 0)
    (hcomm : ∀ p, i p ≫ (B.d p (p+1)).f 0 = C.d p (p+1) ≫ i (p+1))
    (hclosed : ∀ p, i p ≫ (B.X p).d 0 1 = 0) :
    ∃ f : ((CochainComplex.single₀ (ModuleCat S)).mapHomologicalComplex upN).obj C ⟶ B,
      ∀ p, (f.f p).f 0 = i p := by
  let g p := (CochainComplex.fromSingle₀Equiv (B.X p) (C.X p)).symm ⟨i p, hclosed p⟩
  have hg p : (g p).f 0 = i p := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  refine ⟨{ f := g, comm' := ?_ }, hg⟩
  rintro p _ rfl
  apply HomologicalComplex.from_single_hom_ext
  change (g p ≫ B.d p (p+1)).f 0 =
    ((CochainComplex.single₀ _).map (C.d p (p+1)) ≫ g (p+1)).f 0
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hg, hg,
    CochainComplex.single₀_map_f_zero, hcomm]

end

section

private theorem row_quasiIso (η : U.K ⟶ U.bicomplex.X 0)
    (hval : ∀ q (x : U.K.X q) (I : Fin q ↪o Fin e), rowEquiv U 0 (η.f q x I).val = U.includeStar (x I))
    (q : ℕ) (f : (CochainComplex.single₀ _).obj (U.K.X q) ⟶ U.bicomplex.flip.X q)
    (hf : f.f 0 = η.f q) : QuasiIso f := by
  let L := ((HomologicalComplex.eval (ModuleCat S) (.up ℕ) q).mapHomologicalComplex (.up ℕ)).obj U.bicomplex
  have hd (n : ℕ) (x : L.X n) (I : Fin q ↪o Fin e) :
      L.d n (n+1) x I = normalizedStep U.starred n (x I) := by
    have he : U.bicomplex.d n (n+1) = U.columnStep n := by
      simp only [bicomplex, ofColumns, CochainComplex.of_d]
    change (U.bicomplex.d n (n+1)).f q x I = _
    rw [he]
    exact (U.exists_columnStep n).exists.choose_spec q x I
  apply rowCriterion _ (fun n => ModuleCat.of S (normalizedCoeff U.starred n)) (rowCoord U q)
    (normalizedStep U.starred) hd
  · rw [hf]
    intro x y he
    funext I
    have h : U.includeStar (x I) = U.includeStar (y I) :=
      (hval q x I).symm.trans ((congrArg (fun t : normalizedCoeff U.starred 0 => rowEquiv U 0 t.val) (congrFun he I)).trans (hval q y I))
    exact (collapseStar_include U (x I)).symm.trans ((congrArg (collapseStar U) h).trans (collapseStar_include U (y I)))
  · rw [hf]
    exact row_exact_zero U q η hval
  · exact row_exact_succ U

end

section

private theorem ofColumns_closed (X : ℕ → CochainComplex (ModuleCat.{0} S) ℕ)
    (d : ∀ a, X a ⟶ X (a+1)) (sq : ∀ a, d a ≫ d (a+1) = 0)
    {C : CochainComplex (ModuleCat.{0} S) ℕ} (v : C ⟶ X 0) (hv : v ≫ d 0 = 0) :
    v ≫ (ofColumns X d sq).d 0 1 = 0 := by
  rw [show (ofColumns X d sq).d 0 1 = d 0 from CochainComplex.of_d X d 0]
  exact hv

private theorem eta_closed : etaColumn U ≫ U.bicomplex.d 0 1 = 0 :=
  ofColumns_closed U.column U.columnStep U.columnStep_sq (etaColumn U) (etaColumn_horizontal U)

private theorem eta_edge (q : ℕ) (x : U.K.X q) :
    U.eta.f q x = U.bicomplex.ιTotal (.up ℕ) 0 q q (Nat.zero_add q) ((etaColumn U).f q x) := by
  refine (U.eta_apply q x).trans ?_
  exact congrArg (fun z : (U.column 0).X q => U.bicomplex.ιTotal (.up ℕ) 0 q q (Nat.zero_add q) z)
    (funext fun I => Subtype.ext (etaLinear_apply U q x I).symm)

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The starred-block inclusion is a quasi-isomorphism. -/
theorem quasiIso_eta : QuasiIso U.eta := by
  let v := etaColumn U
  obtain ⟨f, hf⟩ := exists_edgeMap U.bicomplex.flip v.f
    (fun q => v.comm q (q+1))
    (fun q => congrArg (fun m : U.K ⟶ U.bicomplex.X 1 => m.f q) (eta_closed U))
  apply AffineCris.quasiIso_of_columnEdge U.K f (fun q => row_quasiIso U v (etaLinear_apply U) q _ (hf q))
  intro q
  rw [hf]
  exact ModuleCat.hom_ext (LinearMap.ext (eta_edge U q))

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The second comparison with the canonical
completed scalar actions is a quasi-isomorphism. -/
theorem quasiIso_eta_completedBase : QuasiIso ((hCompletion.mapHomologicalComplex (.up ℕ)).map U.eta) := by
  have := U.quasiIso_eta
  exact quasiIso_on_completion U.eta (U.termwise_h_complete _ (Or.inr (Or.inr rfl)))
    (U.termwise_h_complete _ (Or.inr (Or.inl rfl)))

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. In an unnormalized column the starred derivatives commute. -/
theorem starPartial_commute (a : ℕ) (i j : Fin e) :
    Function.Commute (U.starPartial a i) (U.starPartial a j) := by
  exact (CompletionPair.localPolynomial (U.blocks (a+1)).toPresentation
    ⟨(a+2)*e, ⟨AlgEquiv.refl⟩⟩).jacksonCcD_commute
      (U.blocks (a+1)).toric _ _

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Before normalization Mᵃ⁽·⁾ is the full
column of starred forms with coefficients in the enlarged completed algebra. -/
@[expose] def rawColumn (a : ℕ) := jacksonComplex (U.starPartial a) (U.starPartial_commute a)

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Derived reduction modulo h of an underlying
S-complex is the derived tensor with the module ℤ[0] on which q acts by one. -/
@[expose] def derivedFiber (C : CochainComplex (ModuleCat.{0} S) ℕ) :
    DerivedCategory (ModuleCat.{0} S) :=
  letI := (Polynomial.evalRingHom (1 : ℤ)).toAlgebra
  let Z := (DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).obj (ModuleCat.of S ℤ)
  let K := DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat)
  ((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor S).obj K).obj Z

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The derived reduction modulo h of S in degree zero
is nonzero in the derived category of S-modules. -/
theorem derivedFiber_witness :
    ¬ Limits.IsZero (derivedFiber ((CochainComplex.single₀ (ModuleCat.{0} S)).obj
      (ModuleCat.of S S))) := by
  let := (Polynomial.evalRingHom (1 : ℤ)).toAlgebra
  let M := ModuleCat.of S ℤ
  let Z := (DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).obj M
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor S
  let E := ((T.flip.obj Z).mapIso (extendSingleZeroIso (ModuleCat.of S S))).trans
    ((CochainComplex.DerivedTensor.derivedTensorProductCommIso _ Z).trans
      (CochainComplex.DerivedTensor.derivedTensorProductRightUnitorIso Z))
  intro hz
  have hZ : Limits.IsZero Z := hz.of_iso E.symm
  have hM : Limits.IsZero M :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} S) 0).map_isZero hZ).of_iso
      (((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} S) 0).app M).symm)
  have : Subsingleton ℤ := ModuleCat.isZero_iff_subsingleton.mp hM
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

section

open CategoryTheory.Limits
open scoped TensorProduct

local notation "Ih" => Ideal.span (Set.singleton h)
local notation "q" => Polynomial.evalRingHom (1 : ℤ)
local notation "red" => ModuleCat.extendScalars q
local notation "res" => ModuleCat.restrictScalars q
local notation "redC" => (Functor.mapHomologicalComplex red (ComplexShape.up ℕ))
local notation "resC" => (Functor.mapHomologicalComplex res (ComplexShape.up ℕ))

private def evalLinear : ModuleCat.of S S ⟶ (res).obj (ModuleCat.of ℤ ℤ) :=
  ModuleCat.ofHom (R := S) (X := ModuleCat.of S S) (Y := (res).obj (ModuleCat.of ℤ ℤ)) { toFun := q, map_add' := (q).map_add, map_smul' := (q).map_mul }

private theorem eval_exact :
    Function.Exact (h • (LinearMap.id : S →ₗ[S] S)) evalLinear.hom := by
  intro s
  change q s = 0 ↔ ∃ t : S, h * t = s
  rw [← RingHom.mem_ker, Polynomial.ker_evalRingHom, map_one, Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

private theorem scalar_reduction_exact (M : ModuleCat.{0} S) :
    Function.Exact (fun x : M => h • x) ((ModuleCat.extendRestrictScalarsAdj q).unit.app M) ∧
      Function.Surjective ((ModuleCat.extendRestrictScalarsAdj q).unit.app M) := by
  let μ := h • (LinearMap.id : S →ₗ[S] S)
  let := (q).toAlgebra
  let E := Algebra.linearMap S ℤ
  let l := TensorProduct.lid S M
  have he : Function.Exact (μ.rTensor M) (E.rTensor M) :=
    rTensor_exact M eval_exact (Polynomial.eval_surjective 1)
  have hs := LinearMap.rTensor_surjective M (g := E) (Polynomial.eval_surjective 1)
  have hμ (t : S ⊗[S] M) : l ((μ.rTensor M) t) = h • l t := by
    induction t using TensorProduct.inductionOn with
    | tmul s x =>
      simp only [l, μ, LinearMap.rTensor_tmul, LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.lid_tmul]
      exact mul_smul h s x
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  have hE (x : M) : (E.rTensor M) (l.symm x) = ((ModuleCat.extendRestrictScalarsAdj q).unit.app M) x := by
    change q 1 ⊗ₜ[S] x = 1 ⊗ₜ[S] x
    rw [map_one]
  constructor
  · intro x
    rw [← hE]
    change (E.rTensor M) (l.symm x) = (0 : ℤ ⊗[S] M) ↔ _
    rw [he]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨l t, (hμ t).symm.trans ((congrArg l ht).trans (l.apply_symm_apply x))⟩
    · rintro ⟨t, rfl⟩
      exact ⟨l.symm t, l.injective ((hμ _).trans (by rw [l.apply_symm_apply, l.apply_symm_apply]))⟩
  · intro y
    obtain ⟨t, ht⟩ := hs y
    exact ⟨l t, (hE _).symm.trans (by rw [l.symm_apply_apply]; exact ht)⟩

private theorem adic_exact (A B C : ModuleCat.{0} S) (f : A ⟶ B) (g : B ⟶ C)
    (hg : f ≫ g = 0) (hA : IsAdicComplete Ih A) (hB : IsAdicComplete Ih B)
    (hC : Function.Injective (fun x : C => h • x))
    (he : ∀ x, ((red).map g) x = 0 → ∃ y, ((red).map f) y = x) :
    ∀ x, g x = 0 → ∃ y, f y = x := by
  let unit := (ModuleCat.extendRestrictScalarsAdj q).unit
  have nat {X Y : ModuleCat.{0} S} (p : X ⟶ Y) (x : X) :
      unit.app Y (p x) = (red).map p (unit.app X x) :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (unit.naturality p)) x
  have step (x : LinearMap.ker g.hom) :
      ∃ (y : A) (z : LinearMap.ker g.hom), f y + h • z.val = x.val := by
    have hx : g x.val = 0 := x.property
    have hz : (red).map g (unit.app B x.val) = 0 := (nat g _).symm.trans (hx ▸ map_zero _)
    obtain ⟨y, hy⟩ := he _ hz
    obtain ⟨a, ha⟩ := (scalar_reduction_exact A).2 y
    have hk : unit.app B (x.val - f a) = 0 := by
      rw [map_sub, sub_eq_zero, nat, ha, hy]
    obtain ⟨z, hz⟩ := ((scalar_reduction_exact B).1 _).mp hk
    change h • z = x.val - f a at hz
    have hgz : g z = 0 := by
      apply hC
      change h • g z = h • (0 : C)
      rw [smul_zero, ← map_smul, hz, map_sub, hx]
      have hf : g (f a) = 0 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hg) a
      rw [hf, sub_zero]
    refine ⟨a, ⟨z, hgz⟩, ?_⟩
    change f a + h • z = x.val
    rw [hz, add_sub_cancel]
  choose coeff rest hstep using step
  intro x hx
  let X : ℕ → LinearMap.ker g.hom := Nat.rec ⟨x, hx⟩ (fun _ z => rest z)
  have hrec (n : ℕ) : (X n).val - h • (X (n+1)).val = f (coeff (X n)) :=
    sub_eq_iff_eq_add.mpr (hstep (X n)).symm
  have hh : h ∈ Ih := Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨y, hy⟩ := (adic_recurrence (M := A) Ih hh).surjective (fun n => coeff (X n))
  have hv : (fun n => f (y n)) = fun n => (X n).val := by
    apply (adic_recurrence (M := B) Ih hh).injective
    funext n
    change f (y n) - h • f (y (n+1)) = (X n).val - h • (X (n+1)).val
    rw [← map_smul, ← map_sub, hrec]
    exact congrArg f (congrFun hy n)
  exact ⟨y 0, congrFun hv 0⟩

private theorem reduced_cycles {D : ModuleCat.{0} S} {C : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : (CochainComplex.single₀ _).obj D ⟶ C) (hf : QuasiIso ((redC).map f)) :
    (∀ x, (red).map (C.d 0 1) x = 0 → ∃ y, (red).map (f.f 0) y = x) ∧
    (∀ n x, (red).map (C.d (n+1) (n+2)) x = 0 → ∃ y, (red).map (C.d n (n+1)) y = x) := by
  constructor
  · have hi := hf.quasiIsoAt 0
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros] at hi
    · exact (ShortComplex.moduleCat_exact_iff _).mp hi.1
    · exact ((redC).obj _).shape 0 0 (by decide)
    · exact (red).map_zero _ _
    · exact ((redC).obj _).shape 0 0 (by decide)
  · intro n
    have hs : ((redC).obj ((CochainComplex.single₀ _).obj D)).ExactAt (n+1) :=
      HomologicalComplex.ExactAt.of_isZero ((red).map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 D (n+1) (Nat.succ_ne_zero n)))
    have hi := (quasiIsoAt_iff_exactAt ((redC).map f) (n+1) hs).mp (hf.quasiIsoAt (n+1))
    exact (ShortComplex.moduleCat_exact_iff _).mp
      ((((redC).obj C).exactAt_iff' n (n+1) (n+2) (by simp) (by simp)).mp hi)

private def redUnit (C : CochainComplex (ModuleCat.{0} S) ℕ) : C ⟶ (resC).obj ((redC).obj C) where
  f n := (ModuleCat.extendRestrictScalarsAdj q).unit.app (C.X n)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj q).unit.naturality (C.d i j)).symm

private def reductionSequence (C : CochainComplex (ModuleCat.{0} S) ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{0} S) ℕ) :=
  ShortComplex.mk (h • 𝟙 C) (redUnit C) (by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((scalar_reduction_exact (C.X n)).1 _).2 ⟨x, rfl⟩)

private theorem reductionSequence_exact (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (hr : ∀ n, Function.Injective (fun x : C.X n => h • x)) :
    (reductionSequence C).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun n =>
    ModuleCat.shortComplex_shortExact _ (scalar_reduction_exact (C.X n)).1 (hr n)
      (scalar_reduction_exact (C.X n)).2)

private theorem extend_smul (C : CochainComplex (ModuleCat.{0} S) ℕ) :
    HomologicalComplex.extendMap (h • 𝟙 C) ComplexShape.embeddingUpNat = h • 𝟙 (C.extend ComplexShape.embeddingUpNat) := by
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, rfl⟩ := hj
    rw [HomologicalComplex.extendMap_f _ _ rfl, HomologicalComplex.smul_f_apply,
      HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, HomologicalComplex.id_f,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
  · exact (C.isZero_extend_X _ _ (fun n hn => hj ⟨n, hn⟩)).eq_of_src _ _

open CochainComplex.DerivedTensor MonoidalCategory

-- Compute scalar linearity on K-flat representatives as in StacksFrontier,
-- Stacks.DerivedTensor.map_smul_id_right.
private theorem tensor_smul (K L : DerivedCategory (ModuleCat.{0} S)) :
    ((canonicalDerivedTensorProductFunctor S).obj K).map (h • 𝟙 L) =
      h • 𝟙 (((canonicalDerivedTensorProductFunctor S).obj K).obj L) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative K
  obtain ⟨Q, hQ, ⟨eQ⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative L
  let T := canonicalDerivedTensorProduct S
  change (T.tensor.obj K).map (h • 𝟙 L) = h • 𝟙 ((T.tensor.obj K).obj L)
  have hpq := T.comparison_naturality (𝟙 P) (h • 𝟙 Q) hP hP hQ hQ
  simp only [Functor.map_smul, DerivedCategory.Q.map_id, T.tensor.map_id, NatTrans.id_app,
    Category.id_comp] at hpq
  have ht : HomologicalComplex.tensorHom (𝟙 P) (h • 𝟙 Q) = h • 𝟙 (tensorObj P Q) := by
    ext1 n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    simp only [curriedTensor_obj_obj, HomologicalComplex.ι_mapBifunctorMap,
      HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, HomologicalComplex.smul_f_apply,
      curriedTensor_obj_map, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    exact (Category.comp_id _).symm
  have h₁ : (T.tensor.obj (DerivedCategory.Q.obj P)).map (h • 𝟙 (DerivedCategory.Q.obj Q)) =
      h • 𝟙 ((T.tensor.obj (DerivedCategory.Q.obj P)).obj (DerivedCategory.Q.obj Q)) := by
    rw [← cancel_mono (T.comparison P Q hP hQ).hom, hpq, ht, Functor.map_smul, DerivedCategory.Q.map_id]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp]
  have h₂ : (T.tensor.obj (DerivedCategory.Q.obj P)).map (h • 𝟙 L) =
      h • 𝟙 ((T.tensor.obj (DerivedCategory.Q.obj P)).obj L) := by
    rw [← cancel_epi ((T.tensor.obj (DerivedCategory.Q.obj P)).map eQ.hom), ← Functor.map_comp]
    simp only [Linear.comp_smul, Category.comp_id]
    rw [show h • eQ.hom = (h • 𝟙 _) ≫ eQ.hom by simp, Functor.map_comp, h₁]
    simp
  change (T.tensor.obj K).map _ = _
  have hnat := (T.tensor.map eP.hom).naturality (h • 𝟙 L)
  rw [← cancel_epi ((T.tensor.mapIso eP).app L).hom]
  dsimp
  rw [← hnat, h₂]
  simp

private def evalSequence :
    ShortComplex (ModuleCat.{0} S) :=
  ShortComplex.mk (h • 𝟙 (ModuleCat.of S S)) evalLinear (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change q (h*s) = 0
    simp only [map_mul, h, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, zero_mul])

private theorem evalSequence_exact : evalSequence.ShortExact := by
  apply ModuleCat.shortComplex_shortExact _ eval_exact _ (Polynomial.eval_surjective (1 : ℤ))
  change Function.Injective (fun s : S => h * s)
  exact mul_right_injective₀ (sub_ne_zero.mpr (by simpa only [map_one] using Polynomial.X_ne_C (1 : ℤ)) : h ≠ 0)

private theorem extend_shortExact {T : ShortComplex (CochainComplex (ModuleCat.{0} S) ℕ)}
    (hT : T.ShortExact) :
    (T.map (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat S))).ShortExact := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    exact ShortComplex.shortExact_of_iso (T.mapNatIso (e.extendFunctorCompEvalIso (ModuleCat S) (i := i) rfl).symm)
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hT i)
  · have hz (K : CochainComplex (ModuleCat.{0} S) ℕ) : IsZero ((K.extend e).X j) :=
      K.isZero_extend_X e j (fun i hi => hj ⟨i, hi⟩)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz _))
      ⟨fun _ _ _ => (hz _).eq_of_tgt _ _⟩ ⟨fun _ _ _ => (hz _).eq_of_src _ _⟩

private theorem reduction_iso (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (hr : ∀ n, Function.Injective (fun x : C.X n => h • x)) :
    Nonempty (derivedFiber C ≅ DerivedCategory.Q.obj (((resC).obj ((redC).obj C)).extend ComplexShape.embeddingUpNat)) := by
  let K := DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat)
  let T := canonicalDerivedTensorProduct S
  let F := T.tensor.obj K
  let := T.commShift_right K
  let := T.exact_right K
  let A := evalSequence_exact.singleTriangle
  let hB := extend_shortExact (reductionSequence_exact C hr)
  let B := DerivedCategory.triangleOfSES hB
  have ha := F.map_distinguished A evalSequence_exact.singleTriangle_distinguished
  have hb := DerivedCategory.triangleOfSES_distinguished hB
  let E := derivedTensorProductRightUnitorIso K
  refine ⟨(Pretriangulated.Triangle.π₃ (C := DerivedCategory (ModuleCat.{0} S))).mapIso
    (Pretriangulated.isoTriangleOfIso₁₂ (F.mapTriangle.obj A) B ha hb E E ?_)⟩
  change F.map ((DerivedCategory.singleFunctor _ 0).map (h • 𝟙 (ModuleCat.of S S))) ≫ E.hom =
    E.hom ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap (h • 𝟙 C) _)
  rw [(DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).map_smul, CategoryTheory.Functor.map_id,
    extend_smul, DerivedCategory.Q.map_smul, DerivedCategory.Q.map_id]
  change F.map (h • 𝟙 _) ≫ E.hom = E.hom ≫ (h • 𝟙 K)
  exact (congrArg (· ≫ E.hom) (tensor_smul K _)).trans (by simp)

private theorem raw_regular {e : ℕ} {R : Type*} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (a b : ℕ) : Function.Injective (fun x : (U.rawColumn a).X b => h • x) := by
  let V := U.blocks (a+1)
  let Y := OrderRing.localD V.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  have hi : Function.Injective (fun z : V.coeff => h • z) := by
    intro z w hw
    apply Y.H_limit_regular
    exact (Algebra.smul_def h z).symm.trans (hw.trans (Algebra.smul_def h w))
  intro x y he
  funext I
  exact hi (congrFun he I)

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. In the enlarged column the ordinary
coefficient-by-coefficient specialization computes its derived reduction. -/
theorem column_derived_reduction (a : ℕ) :
    let q := Polynomial.evalRingHom (1 : ℤ)
    let C := U.rawColumn a
    let reduced := ((ModuleCat.extendScalars q).mapHomologicalComplex (.up ℕ)).obj C
    let underlying := ((ModuleCat.restrictScalars q).mapHomologicalComplex (.up ℕ)).obj reduced
    Nonempty (derivedFiber C ≅ DerivedCategory.Q.obj (underlying.extend ComplexShape.embeddingUpNat)) :=
  reduction_iso _ (raw_regular U a)

section
variable {A : Type} [CommRing A] (C : CochainComplex (ModuleCat.{0} A) ℕ)
local notation "Z(" n ")" => LinearMap.ker (ModuleCat.Hom.hom (HomologicalComplex.d C n (n+1)))

private def boundaryCycles (n : ℕ) : C.X n →ₗ[A] Z(n+1) :=
  (C.d n (n+1)).hom.codRestrict _ (fun x => LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (C.d_comp_d n (n+1) (n+2))) x)

private theorem homotopy_of_split_cycles (g : C ⟶ C)
    (hzero : ∀ z : Z(0), g.f 0 z.val = 0)
    (hs : ∀ n, ∃ t : Z(n+1) →ₗ[A] C.X n, ∀ z, C.d n (n+1) (t z) = z.val) :
    Nonempty (Homotopy g 0) := by
  choose t ht using hs
  let project (n : ℕ) : C.X n →ₗ[A] Z(n) :=
    (LinearMap.id - (t n).comp (boundaryCycles C n)).codRestrict (Z(n)) (fun x => by
      change C.d n (n+1) (x - t n (boundaryCycles C n x)) = 0
      rw [map_sub, ht]
      exact sub_self _)
  let H (n : ℕ) : C.X (n+1) ⟶ C.X n := ModuleCat.ofHom ((g.f n).hom.comp ((t n).comp (project (n+1))))
  have hd (n : ℕ) (x : C.X n) : H n (C.d n (n+1) x) = g.f n (t n (boundaryCycles C n x)) := by
    have hp : project (n+1) (C.d n (n+1) x) = boundaryCycles C n x := by
      apply Subtype.ext
      change C.d n (n+1) x - t (n+1) (boundaryCycles C (n+1) (C.d n (n+1) x)) = C.d n (n+1) x
      have hz : boundaryCycles C (n+1) (C.d n (n+1) x) = 0 :=
        Subtype.ext (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (C.d_comp_d n (n+1) (n+2))) x)
      rw [hz, map_zero, sub_zero]
    exact congrArg (fun z => g.f n (t n z)) hp
  have hh (n : ℕ) (x : C.X (n+1)) : C.d n (n+1) (H n x) = g.f (n+1) (project (n+1) x).val := by
    have hc := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (g.comm n (n+1))) (t n (project (n+1) x))
    exact hc.trans (congrArg (g.f (n+1)) (ht n _))
  let hom (i j : ℕ) : C.X i ⟶ C.X j :=
    if h : i = j+1 then eqToHom (congrArg C.X h) ≫ H j else 0
  have he (n : ℕ) : hom (n+1) n = H n := by simp only [hom, dite_eq_left rfl, eqToHom_refl, Category.id_comp]
  refine ⟨⟨hom, fun i j h => dite_eq_right (fun e => h e.symm), fun n => ?_⟩⟩
  cases n with
  | zero =>
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, he, add_zero,
      HomologicalComplex.zero_f, add_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h : g.f 0 (x - t 0 (boundaryCycles C 0 x)) = 0 := hzero (project 0 x)
    rw [map_sub, sub_eq_zero] at h
    exact h.trans (hd 0 x).symm
  | succ n =>
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex, he, he,
      HomologicalComplex.zero_f, add_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g.f (n+1) x = H (n+1) (C.d (n+1) (n+2) x) + C.d n (n+1) (H n x)
    rw [hd, hh, ← map_add]
    exact congrArg (g.f (n+1)) (add_sub_cancel _ _).symm
end

section

open Crystalline DividedPowers
open scoped Pointwise

private theorem special_lift (T : DividedPowerRing.{0}) (p : P[e] →+* T)
    (hh : p (MvPolynomial.C h) = 0) (hp : ∀ x ∈ U.J, p x ∈ T.ideal) :
    ∃ f : U.specialEnvelope.object ⟶ T, f.toRingHom.comp (algebraMap P[e] U.C) = p := by
  let A := trunc (CommAlgCat.of P[e] P[e]) 1
  have hker : level (parameter (CommAlgCat.of P[e] P[e])) 1 ≤ RingHom.ker p := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hh
  let b : A →+* T := Ideal.Quotient.lift _ p hker
  have hb : b.comp (algebraMap P[e] A) = p := Ideal.Quotient.lift_comp_mk _ _ _
  have hc : (U.J.map (algebraMap P[e] A)).map b ≤ T.ideal := by
    rw [Ideal.map_map, hb, Ideal.map_le_iff_le_comap]
    exact hp
  have hd : (botDPRing A).dividedPowers.IsDPMorphism T.dividedPowers b := by
    apply IsDPMorphism.on_span _ _ Ideal.span_empty.symm <;> intro <;> simp
  let t := DPMorphism.mk' hd
  let E := U.specialEnvelope
  let y : IdealPair.HomOver (IdealPair.Hom.ofRingHom (RingHom.id A)
      ((Ideal.map_bot (f := RingHom.id A)).le.trans (bot_le : ⊥ ≤ U.J.map (algebraMap P[e] A))))
      (IdealPair.Hom.ofDPMorphism t) :=
    ⟨IdealPair.Hom.ofRingHom b hc, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let f := ((E.homEquiv T t).symm y).val
  have hf : f.toRingHom.comp E.algebraMap.toRingHom = b := by
    have he := E.homEquiv_apply T t ((E.homEquiv T t).symm y)
    exact congrArg IdealPair.Hom.toRingHom (he.symm.trans
      (congrArg Subtype.val ((E.homEquiv T t).apply_symm_apply y)))
  exact ⟨f, (congrArg (fun u : A →+* T => u.comp (algebraMap P[e] A)) hf).trans hb⟩

private theorem special_ext (T : DividedPowerRing.{0}) (f g : U.specialEnvelope.object ⟶ T)
    (hfg : f.toRingHom.comp (algebraMap P[e] U.C) = g.toRingHom.comp (algebraMap P[e] U.C)) :
    f = g := by
  let E := U.specialEnvelope
  have he : f.toRingHom.comp E.algebraMap.toRingHom = g.toRingHom.comp E.algebraMap.toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact RingHom.congr_fun hfg p
  apply envelopeHom_ext E T f g _ he
  apply DPMorphism.ext
  funext x
  have h := RingHom.congr_fun E.algebraMap_comp x
  exact (congrArg f.toRingHom h.symm).trans ((RingHom.congr_fun he x).trans (congrArg g.toRingHom h))

private theorem special_parameter : algebraMap P[e] U.C (MvPolynomial.C h) = 0 := by
  let E := U.specialEnvelope
  change E.algebraMap.toRingHom (Ideal.Quotient.mk _ _) = 0
  apply (congrArg E.algebraMap.toRingHom _).trans (map_zero _)
  exact show (Ideal.Quotient.mk (level (parameter (CommAlgCat.of P[e] P[e])) 1) (MvPolynomial.C h)) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)

private theorem special_ideal (x : P[e]) (hx : x ∈ U.J) :
    algebraMap P[e] U.C x ∈ U.specialEnvelope.object.ideal :=
  U.specialEnvelope.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))

private theorem block_rename_eval {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) :
    (U.blocks b).ε.comp (MvPolynomial.rename (blockIndex (e := e) f)) = (U.blocks a).ε := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, U.blockIndex_eval]

private theorem classical_old_inclusion {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) :
    ∃ g : (U.blocks a).specialEnvelope.object ⟶ (U.blocks b).specialEnvelope.object,
      g.toRingHom.comp (algebraMap P[(a+1)*e] (U.blocks a).C) =
        (algebraMap P[(b+1)*e] (U.blocks b).C).comp (MvPolynomial.rename (blockIndex f)).toRingHom := by
  apply special_lift
  · change (algebraMap P[(b+1)*e] (U.blocks b).C) (MvPolynomial.rename (blockIndex (e := e) f) (MvPolynomial.C h)) = 0
    rw [MvPolynomial.rename_C]
    exact special_parameter (U.blocks b)
  · intro x hx
    apply special_ideal
    exact (DFunLike.congr_fun (block_rename_eval U f) x).trans hx

private theorem lift_shifted_variables {m : ℕ} (V : ToricPresentation m R)
    (T : DividedPowerRing.{0}) (base : P[m] →+* T)
    (hh : base (MvPolynomial.C h) = 0) (hb : ∀ x ∈ V.J, base x ∈ T.ideal)
    (v : Fin m → T.ideal) :
    ∃ f : V.specialEnvelope.object ⟶ T,
      (∀ s : S, f (algebraMap P[m] V.C (MvPolynomial.C s)) = base (MvPolynomial.C s)) ∧
      ∀ i, f (algebraMap P[m] V.C (MvPolynomial.X i)) = base (MvPolynomial.X i) + v i := by
  let p := MvPolynomial.eval₂Hom (base.comp MvPolynomial.C)
    (fun i => base (MvPolynomial.X i) + v i)
  let q := Ideal.Quotient.mk T.ideal
  have hp : q.comp p = q.comp base := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro s
      change q (p (MvPolynomial.C s)) = q (base (MvPolynomial.C s))
      rw [MvPolynomial.eval₂Hom_C]
      rfl
    · intro i
      change q (p (MvPolynomial.X i)) = q (base (MvPolynomial.X i))
      rw [MvPolynomial.eval₂Hom_X', map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (v i).property, add_zero]
  obtain ⟨f, hf⟩ := special_lift V T p (by rw [MvPolynomial.eval₂Hom_C]; exact hh) (fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun hp x).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hb x hx))))
  exact ⟨f, fun s => (RingHom.congr_fun hf _).trans (MvPolynomial.eval₂Hom_C _ _ s),
    fun i => (RingHom.congr_fun hf _).trans (MvPolynomial.eval₂Hom_X' _ _ i)⟩

private theorem joint_level_equiv {D T : DividedPowerRing.{0}} (φ : D ≃+* T)
    (hf : D.dividedPowers.IsDPMorphism T.dividedPowers φ.toRingHom)
    (hg : T.dividedPowers.IsDPMorphism D.dividedPowers φ.symm.toRingHom) (n : ℕ) :
    ((pdSystem D.dividedPowers).level n).map φ.toRingHom = (pdSystem T.dividedPowers).level n := by
  have hI : D.ideal.map φ.toRingHom = T.ideal := by
    apply le_antisymm hf.1
    intro y hy
    have hx := Ideal.map_le_iff_le_comap.mp hg.1 hy
    exact φ.apply_symm_apply y ▸ Ideal.mem_map_of_mem φ.toRingHom hx
  change ((n.factorial : D) • D.dividedPowers.pdFiltration n : Ideal D).map φ.toRingHom =
    (n.factorial : T) • T.dividedPowers.pdFiltration n
  rw [Ideal.map_pointwise_smul, map_natCast, hf.map_pdFiltration_eq hI]

private theorem old_star_equiv (a : ℕ) :
    let V := U.blocks a
    let W := U.blocks (a+1)
    let D := V.specialEnvelope.object
    let T := DividedPowerRing.of (PDPoly V.C e) (DividedPowers.dividedPowerPolynomialIdeal D.ideal (Fin e))
      (DividedPowers.dividedPowerPolynomialDividedPowers D (Fin e))
    let old := algebraMap P[(a+1)*e] V.C
    let inc := algebraMap P[(a+2)*e] W.C
    ∃ f : W.specialEnvelope.object ⟶ T, ∃ g : T ⟶ W.specialEnvelope.object,
      f.comp g = DPMorphism.id T.dividedPowers ∧ g.comp f = DPMorphism.id _ ∧
      (∀ (j : Fin (a+1)) (i : Fin e), f (inc (MvPolynomial.X (finProdFinEquiv (j.castSucc, i)))) =
        algebraMap V.C _ (old (MvPolynomial.X (finProdFinEquiv (j, i))))) ∧
      (∀ i : Fin e, f (inc (MvPolynomial.X (finProdFinEquiv (Fin.last (a+1), i))) -
        inc (MvPolynomial.X (finProdFinEquiv ((0 : Fin (a+2)), i)))) = PDPoly.X V.C e i) := by
  intro V W D T old inc
  let co : D ⟶ T := dividedPowerPolynomialCoefficientDPMorphism D (Fin e)
  let fold : Fin (a+2) → Fin (a+1) := Fin.lastCases 0 id
  let base := co.toRingHom.comp (old.comp (MvPolynomial.rename (blockIndex fold)).toRingHom)
  have hv (i : Fin e) : PDPoly.X V.C e i = dividedPowerPolynomialVariable D i :=
    ((PDPoly.gamma V.C e).dpow_one (PDPoly.X_mem_augIdeal V.C e i)).symm.trans (PDPoly.dpow_X V.C e 1 i)
  have hvm (i : Fin e) : PDPoly.X V.C e i ∈ T.ideal := hv i ▸ variable_mem_polynomialIdeal D i
  let v (t : Fin ((a+2)*e)) : T.ideal := if (finProdFinEquiv.symm t).1 = Fin.last (a+1) then
    ⟨PDPoly.X V.C e (finProdFinEquiv.symm t).2, hvm _⟩ else 0
  have hb (s : S) : base (MvPolynomial.C s) = co (old (MvPolynomial.C s)) :=
    congrArg (fun x => co (old x)) (MvPolynomial.rename_C _ _)
  have hx (j : Fin (a+2)) (i : Fin e) :
      base (MvPolynomial.X (finProdFinEquiv (j,i))) =
        co (old (MvPolynomial.X (finProdFinEquiv (fold j,i)))) := by
    change co (old (MvPolynomial.rename _ (MvPolynomial.X _))) = _
    rw [MvPolynomial.rename_X]
    simp only [blockIndex, Equiv.symm_apply_apply]
  obtain ⟨f, hfs, hfv⟩ := lift_shifted_variables W T base
    ((hb h).trans ((congrArg co.toRingHom (special_parameter V)).trans (map_zero _)))
    (fun x hx => co.ideal_comp (Ideal.mem_map_of_mem _ (special_ideal V _
      ((DFunLike.congr_fun (block_rename_eval U fold) x).trans hx)))) v
  let t (j : Fin (a+2)) (i : Fin e) := inc (MvPolynomial.X (finProdFinEquiv (j,i)))
  let u (j : Fin (a+1)) (i : Fin e) := old (MvPolynomial.X (finProdFinEquiv (j,i)))
  have hOld (j : Fin (a+1)) (i : Fin e) : f (t j.castSucc i) = co (u j i) := by
    rw [show f (t j.castSucc i) = _ from hfv (finProdFinEquiv (j.castSucc,i)), hx]
    simp only [v, fold, Equiv.symm_apply_apply, Fin.castSucc_ne_last, ite_false, Fin.lastCases_castSucc,
      Submodule.coe_zero, add_zero, id_eq, u]
  have hStar (i : Fin e) : f (t (Fin.last _) i) = co (u 0 i) + PDPoly.X V.C e i := by
    rw [show f (t (Fin.last _) i) = _ from hfv (finProdFinEquiv (Fin.last (a+1),i)), hx]
    simp only [v, fold, Equiv.symm_apply_apply, ite_true, Fin.lastCases_last, u]
  obtain ⟨incl, hincl⟩ := classical_old_inclusion U (a := a) Fin.castSucc
  have hIncl (j : Fin (a+1)) (i : Fin e) : incl (u j i) = t j.castSucc i := by
    have he := RingHom.congr_fun hincl (MvPolynomial.X (finProdFinEquiv (j,i)))
    change incl (u j i) = inc (MvPolynomial.rename _ (MvPolynomial.X _)) at he
    simpa only [MvPolynomial.rename_X, blockIndex, Equiv.symm_apply_apply, t] using he
  have hInclC (s : S) : incl (old (MvPolynomial.C s)) = inc (MvPolynomial.C s) :=
    (RingHom.congr_fun hincl _).trans (congrArg inc (MvPolynomial.rename_C _ _))
  let diff (i : Fin e) : W.specialEnvelope.object.ideal := ⟨t (Fin.last _) i - t 0 i, by
    rw [show t (Fin.last _) i - t 0 i = inc (MvPolynomial.X (finProdFinEquiv (Fin.last (a+1),i)) -
      MvPolynomial.X (finProdFinEquiv ((0 : Fin (a+2)),i))) from (map_sub _ _ _).symm]
    apply special_ideal
    change (U.blocks (a+1)).ε _ = 0
    rw [U.blocks_eval]
    simp only [blockEval, map_sub, MvPolynomial.aeval_X, Equiv.symm_apply_apply, sub_self]⟩
  let univ := existsUnique_dPMorphism_from_dividedPowerPolynomial D (Fin e) W.specialEnvelope.object incl diff
  obtain ⟨g, hgco, hgv⟩ := univ.exists
  have hg (z : V.C) : g (co z) = incl z := DFunLike.congr_fun (congrArg DPMorphism.toRingHom hgco) z
  have hfd (i : Fin e) : f (diff i) = PDPoly.X V.C e i := by
    calc
      _ = f (t (Fin.last _) i) - f (t (0 : Fin (a+1)).castSucc i) := f.toRingHom.map_sub _ _
      _ = _ := by rw [hStar, hOld, add_sub_cancel_left]
  have hfi : f.comp incl = co := by
    apply special_ext V
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro s
      exact (congrArg f.toRingHom (hInclC s)).trans ((hfs s).trans (hb s))
    · intro x
      obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective x
      exact (congrArg f.toRingHom (hIncl j i)).trans (hOld j i)
  refine ⟨f, g, ?_, ?_, hOld, hfd⟩
  · let xs (i : Fin e) : T.ideal := ⟨PDPoly.X V.C e i, hvm _⟩
    apply (existsUnique_dPMorphism_from_dividedPowerPolynomial D (Fin e) T co xs).unique
    · exact ⟨(congrArg f.comp hgco).trans hfi, fun i => (congrArg f.toRingHom (hgv i)).trans (hfd i)⟩
    · exact ⟨rfl, fun i => (hv i).symm⟩
  · apply special_ext W
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro s
      exact (congrArg g.toRingHom ((hfs s).trans (hb s))).trans ((hg _).trans (hInclC s))
    · intro x
      obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective x
      change g (f (t j i)) = t j i
      refine Fin.lastCases ?_ (fun j => ?_) j
      · have hgX : g (PDPoly.X V.C e i) = diff i := (congrArg g.toRingHom (hv i)).trans (hgv i)
        have he : g.toRingHom (co (u 0 i) + PDPoly.X V.C e i) =
            g (co (u 0 i)) + g (PDPoly.X V.C e i) := g.toRingHom.map_add _ _
        have he' : g (co (u 0 i)) + g (PDPoly.X V.C e i) =
            (t 0 i + (t (Fin.last _) i - t 0 i) : W.C) :=
          congrArg₂ (fun x y : W.C => x + y) ((hg _).trans (hIncl 0 i)) hgX
        exact (congrArg g.toRingHom (hStar i)).trans (he.trans (he'.trans (by abel)))
      · rw [hOld, hg, hIncl]

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. On the classical fibre the enlarged envelope is the
PD polynomial algebra on the starred-minus-first differences over the old envelope.
Its factorial levels use the joint powers on the old ideal and all the new variables. -/
theorem classical_column (a : ℕ) :
    let V := U.blocks a
    let W := U.blocks (a+1)
    let D := V.specialEnvelope.object
    let γ := DividedPowers.dividedPowerPolynomialDividedPowers D (Fin e)
    let old := algebraMap P[(a+1)*e] V.C
    let inc := algebraMap P[(a+2)*e] W.C
    ∃ φ : W.C ≃+* PDPoly V.C e,
      (∀ (j : Fin (a+1)) (i : Fin e),
        φ (inc (MvPolynomial.X (finProdFinEquiv (j.castSucc, i)))) =
          algebraMap V.C _ (old (MvPolynomial.X (finProdFinEquiv (j, i))))) ∧
      (∀ i : Fin e, φ (inc (MvPolynomial.X (finProdFinEquiv (Fin.last (a+1), i))) -
        inc (MvPolynomial.X (finProdFinEquiv ((0 : Fin (a+2)), i)))) = PDPoly.X V.C e i) ∧
      W.specialEnvelope.object.dividedPowers.IsDPMorphism γ φ.toRingHom ∧
      ∀ n, ((pdSystem (R := W.C) W.specialEnvelope.object.dividedPowers).level n).map φ.toRingHom =
        (pdSystem γ).level n := by
  intro V W D γ old inc
  let T := DividedPowerRing.of (PDPoly V.C e) (DividedPowers.dividedPowerPolynomialIdeal D.ideal (Fin e)) γ
  obtain ⟨f, g, hfg, hgf, ho, hv⟩ := old_star_equiv U a
  let φ : W.C ≃+* PDPoly V.C e := RingEquiv.ofRingHom f.toRingHom g.toRingHom
    (congrArg DividedPowers.DPMorphism.toRingHom hfg) (congrArg DividedPowers.DPMorphism.toRingHom hgf)
  exact ⟨φ, ho, hv, f.isDPMorphism, joint_level_equiv (D := W.specialEnvelope.object) (T := T)
    φ f.isDPMorphism g.isDPMorphism⟩

section ClassicalContraction

open PDPoly.DeRham Crystalline
open scoped Pointwise
variable (B : DividedPowerRing) (m : ℕ)
local notation "W" => PDPoly B m
local notation "Ω(" q ")" => dividedPowerDifferentialForms (A := B) (PDPoly.gamma B m) q
local notation "toBase(" q ")" => AddEquiv.symm (RestrictScalars.addEquiv B W (Ω(q)))

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The relative PD homotopy preserves each
factorial level for the joint PD ideal, including the old coefficient ideal.
Thus it acts at the same precision on the completed normal directions. -/
theorem homotopy_jointLevel (n q : ℕ) (x : Ω(q+1))
    (hx : x ∈ PDPoly.Mixed.jointLevel B m n • (⊤ : Submodule W (Ω(q+1)))) :
    RestrictScalars.addEquiv B W (Ω(q)) (homotopy B m q (toBase(q+1) x)) ∈
      PDPoly.Mixed.jointLevel B m n • (⊤ : Submodule W (Ω(q))) := by
  let F : Ω(q+1) →ₗ[B] Ω(q) :=
    { toFun := fun z => RestrictScalars.addEquiv B W (Ω(q)) (homotopy B m q (toBase(q+1) z))
      map_add' := fun y z => by simp only [map_add]
      map_smul' := fun b z => by
        change RestrictScalars.addEquiv B W (Ω(q))
          (homotopy B m q (toBase(q+1) (algebraMap B W b • z))) =
            algebraMap B W b • RestrictScalars.addEquiv B W (Ω(q))
              (homotopy B m q (toBase(q+1) z))
        rw [RestrictScalars.addEquiv_symm_map_algebraMap_smul, map_smul,
          RestrictScalars.addEquiv_map_smul] }
  let L (p : ℕ × ℕ) := ((B.dividedPowers.pdFiltration p.1).map (algebraMap B W)) *
    (PDPoly.gamma B m).pdFiltration p.2
  have hsplit (r : ℕ) :
      PDPoly.Mixed.jointLevel B m n • (⊤ : Submodule W (Ω(r))) =
        (n.factorial : W) • ((∑ p ∈ Finset.antidiagonal n, L p) •
          (⊤ : Submodule W (Ω(r)))) := by
    rw [PDPoly.Mixed.jointLevel_eq_sum, ← Finset.smul_sum,
      ← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Submodule.mul_smul,
      Submodule.ideal_span_singleton_smul]
  have hL (p : ℕ × ℕ) :
      ((L p • (⊤ : Submodule W (Ω(q+1)))).restrictScalars B).map F ≤
        (L p • (⊤ : Submodule W (Ω(q)))).restrictScalars B := by
    simp only [L, Submodule.mul_smul, Submodule.restrictScalars_map_smul_eq, Submodule.map_smul'']
    apply Submodule.smul_mono le_rfl
    rintro y ⟨z, hz, rfl⟩
    exact homotopy_mem_pdFiltration B m p.2 q z hz
  have hsum : (((∑ p ∈ Finset.antidiagonal n, L p) •
      (⊤ : Submodule W (Ω(q+1)))).restrictScalars B).map F ≤
        ((∑ p ∈ Finset.antidiagonal n, L p) • (⊤ : Submodule W (Ω(q)))).restrictScalars B := by
    simp only [Ideal.sum_eq_sup, Finset.sup_eq_iSup, Submodule.iSup_smul,
      Submodule.restrictScalars_iSup, Submodule.map_iSup]
    exact iSup₂_mono fun p _ => hL p
  rw [hsplit] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
    ⟨F y, hsum ⟨y, hy, rfl⟩, by
      change (n.factorial : W) • F y = F ((n.factorial : W) • y)
      simp only [Nat.cast_smul_eq_nsmul, map_nsmul]⟩

/-- Paper: ADII The classical column in one variable, p. 11. Integration sends
v^[j] dv to v^[j+1], and differentiation sends that primitive back for every j≥0. -/
theorem classical_line (A : Type*) [CommRing A] (j : ℕ) :
    let toA := fun q => (RestrictScalars.addEquiv A (PDPoly A 1)
      (dividedPowerDifferentialForms (A := A) (PDPoly.gamma A 1) q)).symm
    let ω := toA 1 (monomialForm A 1 (Finsupp.single 0 j) (fun _ : Fin 1 => 0))
    let v := toA 0 (monomialForm A 1 (Finsupp.single 0 (j+1)) (Fin.elim0 : Fin 0 → Fin 1))
    homotopy A 1 0 ω = v ∧ (complex A 1).differential 0 v = ω := by
  dsimp only
  let w : Fin 1 ↪o Fin 1 := OrderEmbedding.id _
  let s := Set.powersetCard.ofFinEmbEquiv w
  have he : Set.powersetCard.ofFinEmbEquiv.symm s = w := Equiv.symm_apply_apply _ _
  have hb := formBasis_apply A 1 1 (Finsupp.single 0 j) s
  rw [he] at hb
  have hw : (w : Fin 1 → Fin 1) = fun _ => 0 := funext fun i =>
    Subsingleton.elim _ _
  rw [hw] at hb
  have hz : Fin.cons (α := fun _ => Fin 1) 0 (Fin.elim0 : Fin 0 → Fin 1) =
      (fun _ => 0) := funext fun _ => Subsingleton.elim _ _
  constructor
  · rw [← hb, homotopy, Module.Basis.constr_basis]
    simp only [he, w, RelEmbedding.refl_apply, Fin.not_lt_zero, IsEmpty.forall_iff,
      implies_true, ite_true, ← Finsupp.single_add]
    congr 2
  · rw [differential_monomialForm]
    simp only [Finsupp.support_single _ (Nat.succ_ne_zero j), Finset.sum_singleton,
      ← Finsupp.single_tsub, Nat.add_sub_cancel, hz]

section

private theorem lineForm_double_ne_zero {q : ℕ} (a : Fin 1 →₀ ℕ) (v : Fin q → Fin 1)
    (hv : StrictMono v) : 2 • monomialForm (botDPRing ℤ) 1 a v ≠ 0 := by
  let D := botDPRing ℤ
  let e := OrderEmbedding.ofStrictMono v hv
  let s := Set.powersetCard.ofFinEmbEquiv e
  have he : Set.powersetCard.ofFinEmbEquiv.symm s = e := Equiv.symm_apply_apply _ _
  have hb := formBasis_apply D 1 q a s
  rw [he] at hb
  let E := (RestrictScalars.addEquiv D (PDPoly D 1)
    (dividedPowerDifferentialForms (A := D) (PDPoly.gamma D 1) q)).symm
  change formBasis D 1 q (a, s) = E (monomialForm D 1 a v) at hb
  intro hz
  have ht := congrArg E hz
  rw [map_nsmul, map_zero, ← hb] at ht
  have hc := congrArg (fun x => (formBasis D 1 q).repr x (a, s)) ht
  have hn : (↑(2 : ℕ) : D) = 0 := by
    simpa only [map_nsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      nsmul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] using hc
  exact (by decide : (↑(2 : ℕ) : ℤ) ≠ 0) hn

end

/-- Paper: ADII The classical column in one variable, p. 11. Over the integers,
twice v^[2] dv is a nonzero form at factorial precision two. Its primitive
is twice v^[3], testing the index shift and the factorial coefficient together. -/
theorem classical_line_witness :
    let B := botDPRing ℤ
    let ω := monomialForm B 1 (Finsupp.single 0 2) (fun _ : Fin 1 => 0)
    let v := monomialForm B 1 (Finsupp.single 0 3) (Fin.elim0 : Fin 0 → Fin 1)
    let toZ := fun q => (RestrictScalars.addEquiv B (PDPoly B 1)
      (dividedPowerDifferentialForms (A := B) (PDPoly.gamma B 1) q)).symm
    (2 • ω ≠ 0 ∧ 2 • v ≠ 0) ∧
      2 • ω ∈ PDPoly.Mixed.jointLevel B 1 2 • (⊤ : Submodule (PDPoly B 1) _) ∧
      homotopy B 1 0 (toZ 1 (2 • ω)) = toZ 0 (2 • v) := by
  dsimp only
  let D := botDPRing ℤ
  let a : Fin 1 →₀ ℕ := Finsupp.single 0 2
  let ω := monomialForm D 1 a (fun _ : Fin 1 => 0)
  have hω : 2 • ω ≠ 0 :=
    lineForm_double_ne_zero a _ (fun i j hij => False.elim ((ne_of_lt hij) (Subsingleton.elim i j)))
  have hv : 2 • monomialForm D 1 (Finsupp.single 0 3) Fin.elim0 ≠ 0 :=
    lineForm_double_ne_zero _ Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨⟨hω, hv⟩, ?_, ?_⟩
  · let I := (PDPoly.gamma D 1).pdFiltration 2
    have ha : PDPoly.basis D 1 a ∈ I := by
      have hb : PDPoly.basis D 1 a ∈ I.restrictScalars D := by
        rw [PDPoly.pdFiltration_eq_span]
        exact Submodule.subset_span ⟨a, by simp only [Set.mem_ofPred_eq, a, Finsupp.degree_single, le_refl], rfl⟩
      exact hb
    have hlevel : (2 : PDPoly D 1) • I ≤ PDPoly.Mixed.jointLevel D 1 2 := by
      rw [PDPoly.Mixed.jointLevel_eq_sum, Ideal.sum_eq_sup]
      have hp : (0, 2) ∈ Finset.antidiagonal 2 := by decide
      have hj := Finset.le_sup (f := fun p : ℕ × ℕ =>
        ((Nat.factorial 2 : ℕ) : PDPoly D 1) •
          ((D.dividedPowers.pdFiltration p.1).map (algebraMap D (PDPoly D 1)) *
            (PDPoly.gamma D 1).pdFiltration p.2)) hp
      simpa only [DividedPowers.pdFiltration_zero, Ideal.map_top, Ideal.top_mul,
        show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat, I] using hj
    change 2 • ω ∈ _
    rw [← Nat.cast_smul_eq_nsmul (PDPoly D 1) 2 ω]
    dsimp only [ω, monomialForm]
    rw [smul_smul]
    exact Submodule.smul_mem_smul (hlevel (Submodule.smul_mem_pointwise_smul _ _ _ ha))
      Submodule.mem_top
  · simpa only [map_nsmul] using congrArg (2 • ·) (classical_line D 2).1

end ClassicalContraction

section
local notation "q" => Polynomial.evalRingHom (1 : ℤ)
local notation "red" => ModuleCat.extendScalars q
local notation "redC" => (Functor.mapHomologicalComplex red (ComplexShape.up ℕ))

private def fiberSystem : System U.C := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers

private def fiberEquiv : (U.coeff ⧸ Ideal.span {algebraMap S U.coeff h}) ≃+* (fiberSystem U).limit :=
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  letI := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  (OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩).specialFiberEquiv.toRingEquiv

private def coeffResidue : U.coeff →+* (fiberSystem U).limit :=
  (fiberEquiv U).toRingHom.comp (Ideal.Quotient.mk _)

private theorem residue_eq_zero (x : U.coeff) : coeffResidue U x = 0 ↔ ∃ y : U.coeff, h • y = x := by
  change fiberEquiv U (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (fiberEquiv U).injective, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact exists_congr fun y => by rw [Algebra.smul_def, eq_comm]

private theorem residue_surj : Function.Surjective (coeffResidue U) :=
  (fiberEquiv U).surjective.comp Ideal.Quotient.mk_surjective

-- Reduction modulo h on a tuple has the same kernel as taking the factorial residue of each entry.
private theorem residuePi {ι : Type} :
    let M := ModuleCat.of S (ι → U.coeff)
    let Q := (red).obj M
    let u := (ModuleCat.extendRestrictScalarsAdj q).unit.app M
    ∃ E : Q ≃ₗ[ℤ] (ι → (fiberSystem U).limit), ∀ x i, E (u x) i = coeffResidue U (x i) := by
  intro M Q u
  let v : M →ₗ[ℤ] (ι → (fiberSystem U).limit) := LinearMap.pi fun i =>
    (coeffResidue U).toAddMonoidHom.toIntLinearMap.comp (LinearMap.proj i)
  let w := u.hom.toAddMonoidHom.toIntLinearMap
  have he : LinearMap.ker v = LinearMap.ker w := by
    ext x
    change (v x = 0) ↔ u x = 0
    rw [(scalar_reduction_exact M).1]
    constructor
    · intro hx
      choose y hy using fun i => (residue_eq_zero U (x i)).mp (congrFun hx i)
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      exact funext fun i => (residue_eq_zero U _).mpr ⟨y i, rfl⟩
  have hv : Function.Surjective v := fun z =>
    ⟨fun i => (residue_surj U (z i)).choose, funext fun i => (residue_surj U (z i)).choose_spec⟩
  let E := (w.quotKerEquivOfSurjective (scalar_reduction_exact M).2).symm.trans
    ((Submodule.quotEquivOfEq _ _ he.symm).trans (v.quotKerEquivOfSurjective hv))
  refine ⟨E, fun x i => ?_⟩
  change E (w x) i = _
  exact congrFun (show E (w x) = v x by
    dsimp only [E, LinearEquiv.trans_apply]
    rw [w.quotKerEquivOfSurjective_symm_apply (scalar_reduction_exact M).2 x]
    rfl) i

private def starDerivation (a : ℕ) (i : Fin e) :
    Derivation ℤ (U.blocks (a+1)).C (U.blocks (a+1)).C :=
  let V := U.blocks (a+1)
  ((CompletionPair.localPolynomial V.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩).jackson_specialFiber
    V.toric (finProdFinEquiv (Fin.last (a+1), i))).choose

private def algebraicStep (a b : ℕ) (x : (Fin b ↪o Fin e) → (U.blocks (a+1)).C)
    (I : Fin (b+1) ↪o Fin e) : (U.blocks (a+1)).C :=
  ∑ j : Fin (b+1), ((-1 : ℤ) ^ j.val) • starDerivation U a (I j) (x (j.succAboveOrderEmb.trans I))

private theorem algebraicStep_zero (a : ℕ) (x : (Fin 0 ↪o Fin e) → (U.blocks (a+1)).C)
    (I : Fin 1 ↪o Fin e) : algebraicStep U a 0 x I =
      starDerivation U a (I 0) (x ((0 : Fin 1).succAboveOrderEmb.trans I)) := by
  change (∑ j : Fin 1, ((-1 : ℤ)^j.val) • starDerivation U a (I j) (x (j.succAboveOrderEmb.trans I))) = _
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]

private def reducedCoordinates (a b : ℕ) :
    ((redC).obj (U.rawColumn a)).X b ≃ₗ[ℤ] ((Fin b ↪o Fin e) → (fiberSystem (U.blocks (a+1))).limit) :=
  (residuePi (ι := Fin b ↪o Fin e) (U.blocks (a+1))).choose

private theorem jackson_apply {k b : ℕ} {A : Type} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (x : (Fin b ↪o Fin k) → A) (I : Fin (b+1) ↪o Fin k) :
    jacksonDifferential D b x I = ∑ j : Fin (b+1), ((-1 : ℤ)^j.val) • D (I j) (x (j.succAboveOrderEmb.trans I)) := by
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

-- A representative at level r+1 determines the differential at level r, coefficient by coefficient.
private theorem reducedCoordinates_step (a b r : ℕ) (x : ((redC).obj (U.rawColumn a)).X b)
    (y : (Fin b ↪o Fin e) → (U.blocks (a+1)).C)
    (hy : ∀ I, (reducedCoordinates U a b x I).val (r+1) = Ideal.Quotient.mk _ (y I))
    (I : Fin (b+1) ↪o Fin e) :
    (reducedCoordinates U a (b+1) (((redC).obj (U.rawColumn a)).d b (b+1) x) I).val r =
      Ideal.Quotient.mk _ (algebraicStep U a b y I) := by
  let V := U.blocks (a+1)
  let c := CompletionPair.localPolynomial V.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  let u := (ModuleCat.extendRestrictScalarsAdj q).unit
  let C := U.rawColumn a
  obtain ⟨z, rfl⟩ := (scalar_reduction_exact (C.X b)).2 x
  have he (k : ℕ) (t : C.X k) (J : Fin k ↪o Fin e) :
      reducedCoordinates U a k (u.app _ t) J = coeffResidue V (t J) :=
    (residuePi V).choose_spec t J
  have hn : ((redC).obj C).d b (b+1) (u.app _ z) = u.app _ (C.d b (b+1) z) :=
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (u.naturality (C.d b (b+1)))) z).symm
  rw [hn]
  refine (congrArg (fun t : (fiberSystem V).limit => t.val r) (he (b+1) (C.d b (b+1) z) I)).trans ?_
  have hd : C.d b (b+1) = ModuleCat.ofHom (jacksonDifferential (U.starPartial a) b) := by
    simp only [C, rawColumn, jacksonComplex, CochainComplex.of_d]
  rw [hd]
  let π := (Pi.evalRingHom (fun n => V.C ⧸ (fiberSystem V).level n) r).comp
    ((fiberSystem V).limit.subtype.comp (coeffResidue V))
  let z' : (Fin b ↪o Fin e) → V.coeff := z
  change π (jacksonDifferential (U.starPartial a) b z' I) = _
  rw [jackson_apply]
  simp only [algebraicStep, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (_ • ·)
  apply c.jackson_completedFiber V.toric (finProdFinEquiv (Fin.last (a+1), I j))
  exact (congrArg (fun t : (fiberSystem V).limit => t.val (r+1)) (he b z _)).symm.trans (hy _)

end

section
open scoped TensorProduct
private theorem integral_multiple {A : Type} [CommRing A] (x : ℚ ⊗[ℤ] A) :
    ∃ (n : ℕ), n ≠ 0 ∧ ∃ b : A, n • x = 1 ⊗ₜ[ℤ] b := by
  induction x using TensorProduct.inductionOn with
  | tmul t a =>
    refine ⟨t.den, t.den_nz, t.num • a, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm _ t, Rat.mul_den_eq_num]
  | add x y hx hy =>
    obtain ⟨n, hn, b, hb⟩ := hx
    obtain ⟨m, hm, c, hc⟩ := hy
    refine ⟨m*n, Nat.mul_ne_zero hm hn, m • b + n • c, ?_⟩
    rw [smul_add, mul_smul, hb, Nat.mul_comm m n, mul_smul, hc, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul]

private theorem fiber_multiple (x : U.C) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ p : P[e], n • x = algebraMap P[e] U.C p := by
  obtain ⟨ι, hi, hp⟩ := local_integral_fiber_embedding U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  obtain ⟨n, hn, b, hb⟩ := integral_multiple (ι x)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨n, hn, p, hi ((map_nsmul ι n x).trans (hb.trans (RingHom.congr_fun hp p).symm))⟩

private theorem fiber_torsionFree : IsAddTorsionFree U.C := by
  obtain ⟨ι, hi, _⟩ := local_integral_fiber_embedding U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  refine ⟨fun n hn x y _ hxy => hi ?_⟩
  apply (smul_right_injective _ (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0))
  simpa only [Nat.cast_smul_eq_nsmul, map_nsmul] using congrArg ι hxy

-- Clearing denominators in the rational polynomial fibre reduces this comparison to polynomials.
private theorem fiber_add_ext {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    (f g : U.C →+ M) (hfg : ∀ p : P[e], f (algebraMap P[e] U.C p) = g (algebraMap P[e] U.C p))
    (x : U.C) : f x = g x := by
  obtain ⟨n, hn, p, hp⟩ := fiber_multiple U x
  apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
  rw [← map_nsmul, ← map_nsmul, hp, hfg]

open Crystalline PDPoly.DeRham
private def pdPartial {B : Type} [CommRing B] (m : ℕ) (i : Fin m) :
    PDPoly B m →+ PDPoly B m :=
  ((exists_coordinateBasis B m).choose.coord i).toAddMonoidHom.comp
    (AddMonoidHom.mk' (dividedPowerDifferential (A := B) (PDPoly.gamma B m))
      (dividedPowerDifferential_add _))

private theorem pdPartial_mul {B : Type} [CommRing B] {m : ℕ} (i : Fin m) (x y : PDPoly B m) :
    pdPartial m i (x*y) = x * pdPartial m i y + y * pdPartial m i x := by
  simp only [pdPartial, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe,
    dividedPowerDifferential_mul, map_add, map_smul, smul_eq_mul]

private theorem pdPartial_base {B : Type} [CommRing B] {m : ℕ} (i : Fin m) (z : B) :
    pdPartial m i (algebraMap B (PDPoly B m) z) = 0 := by
  simp only [pdPartial, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
    dividedPowerDifferential, Derivation.map_algebraMap, map_zero]

private theorem pdPartial_var {B : Type} [CommRing B] {m : ℕ} (i j : Fin m) :
    pdPartial m i (PDPoly.X B m j) = if j = i then 1 else 0 := by
  change (exists_coordinateBasis B m).choose.coord i (dividedPowerDifferential (A := B) (PDPoly.gamma B m) (PDPoly.X B m j)) = _
  rw [← (exists_coordinateBasis B m).choose_spec j, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

private theorem special_scalar (p : S) :
    algebraMap P[e] U.C (MvPolynomial.C p) = (p.eval 1 : ℤ) := by
  let f := (algebraMap P[e] U.C).comp MvPolynomial.C
  have h0 : f h = 0 := special_parameter U
  obtain ⟨w, hw⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := (1 : ℤ))
  have he := congrArg f hw
  rw [map_sub, map_mul, show f (Polynomial.X - Polynomial.C 1) = 0 by simpa only [h, map_one] using h0,
    zero_mul, sub_eq_zero] at he
  exact he.trans (map_intCast (f.comp Polynomial.C) (p.eval 1))

-- In the normal coordinates the starred derivative is the coordinate of the universal PD differential.
private theorem star_gradient (a : ℕ) :
    let W := U.blocks (a+1)
    let φ := (U.classical_column a).choose
    ∀ i (x : W.C), φ (starDerivation U a i x) = pdPartial e i (φ x) := by
  intro W φ i x
  let V := U.blocks a
  have hspec := (U.classical_column a).choose_spec
  let idx := (@finProdFinEquiv (a+2) e) (Fin.last (a+1), i)
  let d := starDerivation U a i
  let p := algebraMap P[(a+2)*e] W.C
  let pol := φ.toRingHom.comp p
  let D := @pdPartial V.C _ e i
  have hd (b : P[(a+2)*e]) : d (p b) = p (MvPolynomial.pderiv idx b) :=
    ((CompletionPair.localPolynomial W.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩).jackson_specialFiber W.toric idx).choose_spec.2.1 b
  let old (j : Fin (a+1)) (k : Fin e) := algebraMap P[(a+1)*e] V.C (MvPolynomial.X (finProdFinEquiv (j,k)))
  have ho (j : Fin (a+1)) (k : Fin e) :
      pol (MvPolynomial.X (finProdFinEquiv (j.castSucc,k))) = algebraMap V.C _ (old j k) := hspec.1 j k
  have hs (k : Fin e) : pol (MvPolynomial.X (finProdFinEquiv (Fin.last (a+1),k))) =
      PDPoly.X V.C e k + algebraMap V.C _ (old 0 k) := by
    have hv := hspec.2.1 k
    rw [map_sub] at hv
    exact eq_add_of_sub_eq (by rw [← ho]; exact hv)
  have hx (j : Fin ((a+2)*e)) : φ (d (p (MvPolynomial.X j))) = D (pol (MvPolynomial.X j)) := by
    obtain ⟨⟨b,k⟩, rfl⟩ := finProdFinEquiv.surjective j
    refine Fin.lastCases ?_ (fun b => ?_) b
    · rw [hd, hs, map_add, pdPartial_base, add_zero, pdPartial_var]
      by_cases hk : k = i
      · subst k
        simp only [ite_true, idx, MvPolynomial.pderiv_X_self, map_one]
      · have hne : idx ≠ finProdFinEquiv (Fin.last (a+1),k) := fun ht => hk (congrArg Prod.snd (finProdFinEquiv.injective ht)).symm
        simp only [hk, ite_false, MvPolynomial.pderiv_X_of_ne hne.symm, map_zero]
    · have hne : idx ≠ finProdFinEquiv (b.castSucc,k) := fun ht => Fin.castSucc_ne_last b (congrArg Prod.fst (finProdFinEquiv.injective ht)).symm
      rw [hd, ho, pdPartial_base, MvPolynomial.pderiv_X_of_ne hne.symm, map_zero, map_zero]
  let : IsAddTorsionFree W.C := fiber_torsionFree W
  apply φ.symm.injective
  rw [φ.symm_apply_apply]
  apply fiber_add_ext W d.toLinearMap.toAddMonoidHom
    (φ.symm.toRingHom.toAddMonoidHom.comp (D.comp φ.toRingHom.toAddMonoidHom)) _ x
  intro b
  apply φ.injective
  change φ (d (p b)) = φ (φ.symm (D (pol b)))
  rw [φ.apply_symm_apply]
  induction b using MvPolynomial.induction_on with
  | C c =>
    rw [hd, MvPolynomial.pderiv_C, map_zero, map_zero]
    change 0 = D (φ (algebraMap _ _ (MvPolynomial.C c)))
    rw [special_scalar, map_intCast]
    simpa only [map_intCast] using (pdPartial_base (m := e) i ((c.eval 1 : ℤ) : V.C)).symm
  | add b c hb hc => rw [map_add, map_add, map_add, hb, hc, map_add, map_add]
  | mul_X b j hb =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hb, hx, map_mul pol, pdPartial_mul]
    rfl

end

section
open Crystalline PDPoly.DeRham
variable (B : Type) [CommRing B] (m : ℕ)
local notation "W" => PDPoly B m
local notation "γ" => PDPoly.gamma B m
local notation "Ω(" n ")" => dividedPowerDifferentialForms (A := B) (PDPoly.gamma B m) n
local notation "d₀" => dividedPowerDifferential (A := B) (PDPoly.gamma B m)

private def wedgeCoordinates (n : ℕ) : Ω(n) ≃ₗ[W] ((Fin n ↪o Fin m) → W) :=
  ((wedgeBasis B m n).reindex Set.powersetCard.ofFinEmbEquiv.symm).equivFun

private theorem wedgeCoordinates_multi (n : ℕ) (v : Fin n → dividedPowerDifferentials (A := B) γ)
    (I : Fin n ↪o Fin m) :
    wedgeCoordinates B m n (exteriorPower.ιMulti W n v) I =
      (Matrix.of fun j k => (exists_coordinateBasis B m).choose.coord (I k) (v j)).det := by
  simp only [wedgeCoordinates, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    wedgeBasis, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, Equiv.symm_symm,
    Equiv.symm_apply_apply]

private def coordMinor {n : ℕ} (v : Fin n → Fin m) (I : Fin n ↪o Fin m) : ℤ :=
  (Matrix.of fun j k => if v j = I k then (1 : ℤ) else 0).det

private theorem coordMinor_cast {n : ℕ} (v : Fin n → Fin m) (I : Fin n ↪o Fin m) :
    (coordMinor m v I : W) =
      (Matrix.of fun j k => (exists_coordinateBasis B m).choose.coord (I k) (d₀ (PDPoly.X B m (v j)))).det := by
  change (Int.castRingHom W) (Matrix.det _) = _
  rw [RingHom.map_det]
  congr 1
  ext j k
  change (Int.castRingHom W) (if v j = I k then 1 else 0) = pdPartial m (I k) (PDPoly.X B m (v j))
  rw [pdPartial_var]
  split <;> simp

private theorem coords_generator (n : ℕ) (f : W) (v : Fin n → Fin m) (I : Fin n ↪o Fin m) :
    wedgeCoordinates B m n (f • exteriorPower.ιMulti W n (fun j => d₀ (PDPoly.X B m (v j)))) I =
      (coordMinor m v I) • f := by
  rw [map_smul, Pi.smul_apply, wedgeCoordinates_multi, ← coordMinor_cast, zsmul_eq_mul, smul_eq_mul, mul_comm]

-- Expanding the wedge determinant along its first row deletes the j-th column with sign (−1)^j.
private theorem coords_generator_d (n : ℕ) (f : W) (v : Fin n → Fin m) (I : Fin (n+1) ↪o Fin m) :
    let ω := f • exteriorPower.ιMulti W n (fun j => d₀ (PDPoly.X B m (v j)))
    wedgeCoordinates B m (n+1) (dividedPowerDeRham (A := B) γ n ω) I =
      ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
        pdPartial m (I j) (wedgeCoordinates B m n ω (j.succAboveOrderEmb.trans I)) := by
  dsimp only
  let t : Fin (n+1) → W := Fin.cons f (fun j => PDPoly.X B m (v j))
  have hd := dividedPowerDeRham_generator (A := B) γ n t
  simp only [t, Fin.cons_zero, Fin.cons_succ] at hd
  rw [hd, wedgeCoordinates_multi, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [coords_generator, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  change (-1 : W)^j.val * pdPartial m (I j) f * _ = _
  rw [mul_assoc, mul_comm (pdPartial m (I j) f), coordMinor_cast B m]
  rfl

private theorem coords_d (n : ℕ) (ω : Ω(n)) (I : Fin (n+1) ↪o Fin m) :
    wedgeCoordinates B m (n+1) (dividedPowerDeRham (A := B) γ n ω) I =
      ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
        pdPartial m (I j) (wedgeCoordinates B m n ω (j.succAboveOrderEmb.trans I)) := by
  classical
  let b := wedgeBasis B m n
  conv => lhs; rw [← b.sum_repr ω]
  conv => rhs; rw [← b.sum_repr ω]
  change wedgeCoordinates B m (n+1) (dividedPowerDeRhamHom (A := B) γ n _) I = _
  simp only [map_sum, Finset.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  let v := Set.powersetCard.ofFinEmbEquiv.symm s
  have hb : b s = exteriorPower.ιMulti W n (fun j => d₀ (PDPoly.X B m (v j))) := by
    change (wedgeBasis B m n) s = _
    rw [wedgeBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1
    funext j
    exact (exists_coordinateBasis B m).choose_spec _
  rw [hb]
  exact coords_generator_d B m n _ v I

end

section
variable {A ι κ : Type} [CommRing A] (F : System A)

-- Apply a filtration-preserving integral to representatives and assemble the resulting compatible residues.
private theorem extendIntegral (L : (ι → A) →ₗ[ℤ] (κ → A))
    (hL : ∀ n x, (∀ i, x i ∈ F.level n) → ∀ j, L x j ∈ F.level n) :
    ∃ H : (ι → F.limit) →ₗ[ℤ] (κ → F.limit),
      ∀ n x y, (∀ i, (x i).val n = Ideal.Quotient.mk _ (y i)) →
        ∀ j, (H x j).val n = Ideal.Quotient.mk _ (L y j) := by
  let rep (x : ι → F.limit) (n : ℕ) (i : ι) : A := (Ideal.Quotient.mk_surjective ((x i).val n)).choose
  have hr (x : ι → F.limit) (n i) : Ideal.Quotient.mk _ (rep x n i) = (x i).val n :=
    (Ideal.Quotient.mk_surjective _).choose_spec
  have hc (n : ℕ) (y z : ι → A) (hyz : ∀ i, Ideal.Quotient.mk (F.level n) (y i) = Ideal.Quotient.mk _ (z i))
      (j : κ) : Ideal.Quotient.mk (F.level n) (L y j) = Ideal.Quotient.mk _ (L z j) := by
    apply Ideal.Quotient.eq.mpr
    have h := hL n (y-z) (fun i => Ideal.Quotient.eq.mp (hyz i)) j
    simpa only [map_sub, Pi.sub_apply] using h
  let T (x : ι → F.limit) (j : κ) : F.limit :=
    ⟨fun n => Ideal.Quotient.mk _ (L (rep x n) j), by
      apply TauCeti.mem_ringTowerLimit.mpr
      intro n
      apply hc
      intro i
      exact (congrArg (Ideal.Quotient.factor (F.anti (Nat.le_succ n))) (hr x (n+1) i)).trans
        ((F.compat (x i) (Nat.le_succ n)).trans (hr x n i).symm)⟩
  have hT (n : ℕ) (x : ι → F.limit) (y : ι → A) (hy : ∀ i, (x i).val n = Ideal.Quotient.mk _ (y i))
      (j : κ) : (T x j).val n = Ideal.Quotient.mk _ (L y j) :=
    hc n _ _ (fun i => (hr x n i).trans (hy i)) j
  refine ⟨(AddMonoidHom.mk' T ?_).toIntLinearMap, hT⟩
  intro x y
  funext j
  apply Subtype.ext
  funext n
  have hs (i : ι) : ((x+y) i).val n = Ideal.Quotient.mk _ ((rep x n + rep y n) i) := by
    change (x i).val n + (y i).val n = Ideal.Quotient.mk _ (rep x n i + rep y n i)
    rw [map_add, hr, hr]
  exact (hT n _ _ hs j).trans (by simp only [map_add]; rfl)

end

section
open Crystalline PDPoly.DeRham
open scoped Pointwise
variable (a : ℕ)
local notation "V" => ToricPresentation.blocks U a
local notation "W" => ToricPresentation.blocks U (a+1)
private def normalBase := (U.blocks a).specialEnvelope.object

private def normalEquiv : (U.blocks (a+1)).C ≃+* PDPoly (normalBase U a) e :=
  (U.classical_column a).choose

local notation "B" => normalBase U a
local notation "P₀" => PDPoly B e
local notation "γ" => PDPoly.gamma B e
local notation "Ω(" n ")" => dividedPowerDifferentialForms (A := B) (PDPoly.gamma B e) n
local notation "φ" => normalEquiv U a
local notation "T(" n ")" => ((Fin n ↪o Fin e) → (Presentation.C (ToricPresentation.toPresentation W)))

private def formCoeffs (n : ℕ) : Ω(n) ≃+ T(n) :=
  (wedgeCoordinates B e n).toAddEquiv.trans (AddEquiv.piCongrRight fun _ => (φ).symm.toAddEquiv)

private theorem formCoeffs_d (n : ℕ) (ω : Ω(n)) :
    formCoeffs U a (n+1) (dividedPowerDeRham γ n ω) = algebraicStep U a n (formCoeffs U a n ω) := by
  funext I
  apply (φ).injective
  change φ ((φ).symm _) = φ _
  rw [(φ).apply_symm_apply]
  change wedgeCoordinates B e (n+1) _ I = _
  rw [coords_d B e n ω I, algebraicStep, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  have hg := star_gradient U a (I j) (formCoeffs U a n ω (j.succAboveOrderEmb.trans I))
  change φ _ = pdPartial e _ (φ _) at hg
  rw [hg]
  exact congrArg (_ • ·) (congrArg (pdPartial e (I j)) ((φ).apply_symm_apply _).symm)

private theorem coeffs_level (n r : ℕ) (ω : Ω(n)) :
    ω ∈ PDPoly.Mixed.jointLevel (normalBase U a) e r • (⊤ : Submodule P₀ (Ω(n))) ↔
      ∀ j, formCoeffs U a n ω j ∈ (fiberSystem W).level r := by
  let J := PDPoly.Mixed.jointLevel (normalBase U a) e r
  let K := (fiberSystem W).level r
  have hJ : K.map (φ).toRingHom = J := (U.classical_column a).choose_spec.2.2.2 r
  have he (z : P₀) : (φ).symm z ∈ K ↔ z ∈ J := by
    rw [← hJ, Ideal.mem_map_iff_of_surjective (φ).toRingHom (φ).surjective]
    exact ⟨fun hz => ⟨_, hz, (φ).apply_symm_apply z⟩, fun ⟨v, hv, h⟩ => by subst z; change (φ).symm (φ v) ∈ K; rwa [(φ).symm_apply_apply]⟩
  let b := (wedgeBasis B e n).reindex Set.powersetCard.ofFinEmbEquiv.symm
  change ω ∈ J • (⊤ : Submodule P₀ (Ω(n))) ↔ ∀ j, (φ).symm (b.equivFun ω j) ∈ K
  simp only [he, Module.Basis.equivFun_apply]
  constructor
  · intro hω j
    refine Submodule.smul_induction_on hω (fun r hr x _ => ?_) (fun x y hx hy => ?_)
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact J.mul_mem_right _ hr
    · rw [map_add, Finsupp.add_apply]
      exact J.add_mem hx hy
  · intro hω
    rw [← b.sum_repr ω]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hω j) Submodule.mem_top

private def algebraicIntegral (n : ℕ) : T(n+1) →ₗ[ℤ] T(n) :=
  let E (b : ℕ) := (RestrictScalars.addEquiv B P₀ (Ω(b))).trans (formCoeffs U a b)
  ((E n).toAddMonoidHom.comp ((homotopy B e n).toAddMonoidHom.comp (E (n+1)).symm.toAddMonoidHom)).toIntLinearMap

-- Both the old coefficient ideal and the normal variables contribute to the modulus.
private theorem algebraicIntegral_level (n r : ℕ) (x : T(n+1))
    (hx : ∀ i, x i ∈ (fiberSystem W).level r) :
    ∀ j, algebraicIntegral U a n x j ∈ (fiberSystem W).level r := by
  obtain ⟨ω, rfl⟩ := (formCoeffs U a (n+1)).surjective x
  have h := homotopy_jointLevel (normalBase U a) e r n ω ((coeffs_level U a _ _ _).2 hx)
  let A := RestrictScalars.addEquiv B P₀ (Ω(n+1))
  let C := formCoeffs U a (n+1)
  change ∀ j, formCoeffs U a n ((RestrictScalars.addEquiv B P₀ (Ω(n)))
    (homotopy B e n (A.symm (C.symm (C ω))))) j ∈ _
  rw [C.symm_apply_apply]
  exact (coeffs_level U a _ _ _).1 h

private theorem algebraicIntegral_identity (n : ℕ) (x : T(n+1)) :
    algebraicStep U a n (algebraicIntegral U a n x) +
      algebraicIntegral U a (n+1) (algebraicStep U a (n+1) x) = x := by
  let E (b : ℕ) := (RestrictScalars.addEquiv B P₀ (Ω(b))).trans (formCoeffs U a b)
  obtain ⟨ω, rfl⟩ := (E (n+1)).surjective x
  have hd (b : ℕ) (v) : algebraicStep U a b (E b v) = E (b+1) ((complex B e).differential b v) :=
    (formCoeffs_d U a b _).symm
  have hi (b : ℕ) (v) : algebraicIntegral U a b (E (b+1) v) = E b (homotopy B e b v) :=
    congrArg (fun t => E b (homotopy B e b t)) ((E (b+1)).symm_apply_apply v)
  rw [hi, hd, hd, hi, ← map_add, differential_homotopy_add_homotopy_differential]

end

section
open Crystalline PDPoly.DeRham
open scoped Pointwise
variable (a : ℕ)
local notation "V" => ToricPresentation.blocks U a
local notation "W" => ToricPresentation.blocks U (a+1)
local notation "B" => normalBase U a
local notation "P₀" => PDPoly B e
local notation "γ" => PDPoly.gamma B e
local notation "Ω(" n ")" => dividedPowerDifferentialForms (A := B) (PDPoly.gamma B e) n
local notation "φ" => normalEquiv U a

private theorem formCoeffs_zero (ω : Ω(0)) (I : Fin 0 ↪o Fin e) :
    formCoeffs U a 0 ω I = (φ).symm (exteriorPower.zeroEquiv P₀ (dividedPowerDifferentials (A := B) γ) ω) := by
  let E := exteriorPower.zeroEquiv P₀ (dividedPowerDifferentials (A := B) γ)
  let v : Fin 0 → dividedPowerDifferentials (A := B) γ := Fin.elim0
  have hw : E ω • exteriorPower.ιMulti P₀ 0 v = ω := E.injective (by
    rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one])
  change (φ).symm (wedgeCoordinates B e 0 ω I) = (φ).symm (E ω)
  conv => lhs; rw [← hw, map_smul, Pi.smul_apply, wedgeCoordinates_multi, Matrix.det_isEmpty, smul_eq_mul, mul_one]

-- Integrating the degree-zero differential recovers the input minus its constant term at this precision.
private theorem approximate_constant (r : ℕ) (x : (W).C)
    (hx : ∀ i, starDerivation U a i x ∈ (fiberSystem W).level r) :
    ∃ y : B, x - (φ).symm (algebraMap B P₀ y) ∈ (fiberSystem W).level r := by
  let E := exteriorPower.zeroEquiv P₀ (dividedPowerDifferentials (A := B) γ)
  let ω := E.symm (φ x)
  have he (I : Fin 0 ↪o Fin e) : formCoeffs U a 0 ω I = x :=
    (formCoeffs_zero U a ω I).trans ((congrArg (φ).symm (E.apply_symm_apply _)).trans ((φ).symm_apply_apply x))
  let dω := dividedPowerDeRham (A := B) γ 0 ω
  have hd : dω ∈ PDPoly.Mixed.jointLevel (normalBase U a) e r • (⊤ : Submodule P₀ (Ω(1))) := by
    apply (coeffs_level U a 1 r _).2
    intro J
    rw [show formCoeffs U a 1 dω = _ from formCoeffs_d U a 0 ω]
    rw [algebraicStep_zero, he]
    exact hx (J 0)
  let I : Fin 0 ↪o Fin e := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0)
  have hi := ((coeffs_level U a 0 r _).1 (homotopy_jointLevel (normalBase U a) e r 0 dω hd)) I
  rw [formCoeffs_zero] at hi
  have hh := homotopy_differential_zero B e (φ x)
  let y := (PDPoly.basis B e).repr (φ x) 0
  change E _ = φ x - algebraMap B P₀ y at hh
  refine ⟨y, ?_⟩
  change (φ).symm (E _) ∈ _ at hi
  have heq := congrArg (φ).symm hh
  rw [map_sub, (φ).symm_apply_apply] at heq
  exact heq ▸ hi

end

section
attribute [local instance] jacksonBase

private theorem toric_rho_polynomial (p : P[e]) :
    let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
    Y.rho (algebraMap P[e] (completed (U.toAmbient.Bf U.J)) p) = algebraMap P[e] U.C p := by
  intro Y
  obtain ⟨E, he⟩ := U.toPresentation.localRho_factors ⟨e, ⟨AlgEquiv.refl⟩⟩
  change U.toPresentation.localRho _ _ = _
  rw [he, RingHom.comp_apply]
  exact E.commutes p

private theorem residue_blockMap {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) :
    let V := U.blocks a
    let W := U.blocks b
    ∃ g : V.C →+* W.C,
      (∀ p : P[(a+1)*e], g (algebraMap _ V.C p) = algebraMap _ W.C (MvPolynomial.rename (blockIndex f) p)) ∧
      (∀ r, (fiberSystem V).level r ≤ ((fiberSystem W).level r).comap g) ∧
      ∀ r (z : V.coeff) (t : V.C), (coeffResidue V z).val r = Ideal.Quotient.mk _ t →
        (coeffResidue W (U.blockMap f z)).val r = Ideal.Quotient.mk _ (g t) := by
  intro V W
  let k := blockIndex (e := e) f
  let h := U.blockIndex_eval f
  let α := (exists_rename (U := V) W k h).choose
  have hα : α.toRingHom = (MvPolynomial.rename k (R := S)).toRingHom := (exists_rename W k h).choose_spec
  let c := CompletionPair.localPolynomial V.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  let c' := CompletionPair.localPolynomial W.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  let hg := V.local_map_H W.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ α
  obtain ⟨g, hcomp, hlevels, hmap⟩ := c.specialFiberEquiv_natural c' α.completedMap hg
    (PresentationMap.completedMap_parameter _ _ _)
  refine ⟨g, fun p => ?_, hlevels, fun r z t ht => ?_⟩
  · let wp := algebraMap P[(a+1)*e] (completed (V.toAmbient.Bf V.J)) p
    let ρ := (OrderRing.localD W.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩).rho
    calc
      g (algebraMap _ V.C p) = g ((OrderRing.localD V.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩).rho wp) :=
        congrArg g (toric_rho_polynomial V p).symm
      _ = ρ (α.completedMap wp) := RingHom.congr_fun hcomp wp
      _ = ρ (algebraMap _ _ (α.toRingHom p)) := congrArg ρ (rename_completed_polynomial V W α p)
      _ = algebraMap _ W.C (α.toRingHom p) := toric_rho_polynomial W _
      _ = _ := congrArg (algebraMap P[(b+1)*e] W.C) (RingHom.congr_fun hα p)
  · have hh := congrArg (fun t : (fiberSystem W).limit => t.val r) (hmap z).symm
    refine hh.trans ?_
    change Ideal.quotientMap _ g (hlevels r) ((coeffResidue V z).val r) = _
    rw [ht]
    rfl
end

section
variable (a : ℕ)
local notation "V" => ToricPresentation.blocks U a
local notation "W" => ToricPresentation.blocks U (a+1)
local notation "B" => normalBase U a
local notation "φ" => normalEquiv U a

private theorem fixes_old_coefficient (g : (W).C →+* (W).C)
    (hg : ∀ (j : Fin (a+1)) (i : Fin e), Function.IsFixedPt g (algebraMap P[(a+2)*e] (W).C
      (MvPolynomial.X (finProdFinEquiv (j.castSucc,i)))))
    (y : B) : g ((φ).symm (algebraMap B (PDPoly B e) y)) = (φ).symm (algebraMap B _ y) := by
  let inc : (V).C →+* (W).C := (φ).symm.toRingHom.comp (algebraMap B (PDPoly B e))
  let old := algebraMap P[(a+1)*e] (V).C
  have hx (j : Fin (a+1)) (i : Fin e) : inc (old (MvPolynomial.X (finProdFinEquiv (j,i)))) =
      algebraMap P[(a+2)*e] (W).C (MvPolynomial.X (finProdFinEquiv (j.castSucc,i))) :=
    (φ).symm_apply_eq.mpr ((U.classical_column a).choose_spec.1 j i).symm
  have hp : (g.comp inc).comp old = inc.comp old := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro s
      change g (inc (old (MvPolynomial.C s))) = inc (old (MvPolynomial.C s))
      rw [show old (MvPolynomial.C s) = (s.eval 1 : ℤ) from special_scalar V s, map_intCast, map_intCast]
    · intro t
      obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective t
      change g (inc (old _)) = inc (old _)
      rw [hx]
      exact hg j i
  let : IsAddTorsionFree (W).C := fiber_torsionFree W
  exact fiber_add_ext V (g.comp inc).toAddMonoidHom inc.toAddMonoidHom
    (RingHom.congr_fun hp) y

end

section

open CategoryTheory.Limits
local notation "redC" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars (Polynomial.evalRingHom (1 : ℤ))) (ComplexShape.up ℕ))
local notation "D(" a ")" => ModuleCat.of S (ToricPresentation.coeff (ToricPresentation.blocks U a))
local notation "old(" a ")" => Functor.obj (CochainComplex.single₀ (ModuleCat S)) (D(a))

private def foldColumn (a : ℕ) : U.rawColumn a ⟶ old(a) :=
  let I : Fin 0 ↪o Fin e := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0)
  let φ : (U.rawColumn a).X 0 ⟶ D(a) := ModuleCat.ofHom (R := S) (X := (U.rawColumn a).X 0) (Y := D(a))
    ((U.blockMap (Fin.lastCases 0 id : Fin (a+2) → Fin (a+1))).toLinearMap.comp (LinearMap.proj I))
  (CochainComplex.toSingle₀Equiv _ _).symm φ

private theorem foldColumn_left (a : ℕ) (f : old(a) ⟶ U.rawColumn a)
    (hf : ∀ (x : D(a)) (I : Fin 0 ↪o Fin e), f.f 0 x I = U.blockMap Fin.castSucc x) :
    f ≫ foldColumn U a = 𝟙 _ := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  unfold foldColumn
  rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let I : Fin 0 ↪o Fin e := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0)
  let r : Fin (a+2) → Fin (a+1) := Fin.lastCases 0 id
  have hr : r ∘ Fin.castSucc = id := by
    funext t
    simp only [r, Function.comp_apply, Fin.lastCases_castSucc]
  change U.blockMap r (f.f 0 x I) = x
  rw [hf, ← AlgHom.comp_apply, ← U.blockMap_comp, hr, U.blockMap_id, AlgHom.id_apply]

private theorem foldColumn_apply (a : ℕ) (z : (U.rawColumn a).X 0) (I : Fin 0 ↪o Fin e) :
    (foldColumn U a).f 0 z = U.blockMap (Fin.lastCases 0 id : Fin (a+2) → Fin (a+1)) (z I) := by
  unfold foldColumn
  rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
  let J : Fin 0 ↪o Fin e := OrderEmbedding.ofStrictMono Fin.elim0 (fun j => j.elim0)
  exact congrArg (fun K => U.blockMap (Fin.lastCases 0 id : Fin (a+2) → Fin (a+1)) (z K))
    (show J = I by ext j; exact j.elim0)

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. A closed degree-zero coefficient of the specialized
starred column is independent of the star. Evaluating it at old block zero and
including it again fixes it. -/
private theorem reduced_closed_constants (a : ℕ) (f : old(a) ⟶ U.rawColumn a)
    (hf : ∀ (x : D(a)) (I : Fin 0 ↪o Fin e), f.f 0 x I = U.blockMap Fin.castSucc x) :
    let C := (redC).obj (U.rawColumn a)
    ∀ x : C.X 0, C.d 0 1 x = 0 →
      ((redC).map (foldColumn U a ≫ f)).f 0 x = x := by
  intro C x hx
  let W := U.blocks (a+1)
  let F := fiberSystem W
  let E := reducedCoordinates U a
  let u := (ModuleCat.extendRestrictScalarsAdj (Polynomial.evalRingHom (1 : ℤ))).unit
  obtain ⟨z, rfl⟩ := (scalar_reduction_exact ((U.rawColumn a).X 0)).2 x
  let p := (foldColumn U a ≫ f).f 0
  let fold : Fin (a+2) → Fin (a+1) := Fin.lastCases 0 id
  let θ : Fin (a+2) → Fin (a+2) := Fin.castSucc ∘ fold
  have hp (I : Fin 0 ↪o Fin e) : p z I = U.blockMap θ (z I) :=
    (hf ((foldColumn U a).f 0 z) I).trans
      ((congrArg (U.blockMap (a := a) Fin.castSucc) (foldColumn_apply U a z I)).trans
        (DFunLike.congr_fun (U.blockMap_comp fold Fin.castSucc) (z I)).symm)
  obtain ⟨g, hpoly, hg, hm⟩ := residue_blockMap U θ
  have hfix (j : Fin (a+1)) (i : Fin e) : Function.IsFixedPt g (algebraMap P[(a+2)*e] W.C
        (MvPolynomial.X (finProdFinEquiv (j.castSucc,i)))) := by
    have h := hpoly (MvPolynomial.X (finProdFinEquiv (j.castSucc,i)))
    simpa only [Function.IsFixedPt, MvPolynomial.rename_X, blockIndex, Equiv.symm_apply_apply, θ, Function.comp_apply,
      fold, Fin.lastCases_castSucc, id_eq] using h
  have hnat : ((redC).map (foldColumn U a ≫ f)).f 0 (u.app _ z) = u.app _ (p z) :=
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (u.naturality p)) z).symm
  rw [hnat]
  apply (E 0).injective
  funext I
  have hE (t : (U.rawColumn a).X 0) : E 0 (u.app _ t) I = coeffResidue W (t I) :=
    (residuePi W).choose_spec t I
  refine (hE (p z)).trans ((congrArg (coeffResidue W) (hp I)).trans (Eq.trans ?_ (hE z).symm))
  apply Subtype.ext
  funext r
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective ((coeffResidue W (z I)).val (r+1))
  have hr : (coeffResidue W (z I)).val r = Ideal.Quotient.mk _ v :=
    (F.compat _ (Nat.le_succ r)).symm.trans (congrArg (Ideal.Quotient.factor (F.anti (Nat.le_succ r))) hv.symm)
  have closed (i : Fin e) : starDerivation U a i v ∈ F.level r := by
    let J := OrderEmbedding.ofStrictMono (fun _ : Fin 1 => i) (fun a b hab => False.elim (by omega))
    have hd := reducedCoordinates_step U a 0 r (u.app _ z) (fun _ => v) (fun J => by
      have he : E 0 (u.app _ z) J = coeffResidue W (z J) := (residuePi W).choose_spec z J
      exact (congrArg (fun t : F.limit => t.val (r+1)) he).trans
        ((congrArg (fun K => (coeffResidue W (z K)).val (r+1)) (show J = I by ext j; exact j.elim0)).trans hv.symm)) J
    change (E 1 (C.d 0 1 (u.app _ z)) J).val r = _ at hd
    rw [hx, map_zero] at hd
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [algebraicStep_zero] at hd
    exact hd.symm
  obtain ⟨y, hy⟩ := approximate_constant U a r v closed
  have hc := fixes_old_coefficient U a g hfix y
  have hq := Ideal.Quotient.eq.mpr hy
  rw [hm r _ v hr, hr]
  exact ((congrArg (Ideal.quotientMap (F.level r) g (hg r)) hq).trans
    ((congrArg (Ideal.Quotient.mk (F.level r)) hc).trans hq.symm))

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Integration in the normal divided-power
coordinates provides a linear primitive for every closed specialized form of
positive exterior degree, at each degree separately. -/
private theorem reduced_cycle_primitives (a : ℕ) (n : ℕ) :
    let C := (redC).obj (U.rawColumn a)
    ∃ t : LinearMap.ker (C.d (n+1) (n+2)).hom →ₗ[ℤ] C.X n,
      ∀ z, C.d n (n+1) (t z) = z.val := by
  intro C
  let F := fiberSystem (U.blocks (a+1))
  let E := reducedCoordinates U a
  let L := algebraicIntegral U a
  have extH (k : ℕ) := extendIntegral F (L k) (algebraicIntegral_level U a k)
  let H (k : ℕ) := (extH k).choose
  let t := ((E n).symm.toLinearMap.comp ((H n).comp (E (n+1)).toLinearMap)).comp (LinearMap.ker (C.d (n+1) (n+2)).hom).subtype
  refine ⟨t, fun z => (E (n+1)).injective (funext fun I => Subtype.ext (funext fun r => ?_))⟩
  choose y hy using fun j => Ideal.Quotient.mk_surjective ((E (n+1) z.val j).val (r+1))
  have he (j) : (E n (t z) j).val (r+1) = Ideal.Quotient.mk _ (L n y j) := by
    change ((E n) ((E n).symm _) j).val _ = _
    rw [LinearEquiv.apply_symm_apply]
    exact (extH n).choose_spec (r+1) _ y (fun i => (hy i).symm) j
  have hz : E (n+2) (C.d (n+1) (n+2) z.val) = 0 :=
    (congrArg (E (n+2)) z.property).trans (map_zero _)
  have hy' (j) := reducedCoordinates_step U a (n+1) r z.val y (fun i => (hy i).symm) j
  have hzero := (extH (n+1)).choose_spec r _ (algebraicStep U a (n+1) y) hy' I
  change (H (n+1) (E (n+2) (C.d (n+1) (n+2) z.val)) I).val r = _ at hzero
  rw [hz, map_zero] at hzero
  have hid := congrArg (Ideal.Quotient.mk (F.level r)) (congrFun (algebraicIntegral_identity U a n y) I)
  rw [Pi.add_apply, map_add, ← hzero, show ((0 : (Fin (n+1) ↪o Fin e) → F.limit) I).val r = 0 from rfl,
    add_zero] at hid
  exact (reducedCoordinates_step U a n r (t z) _ he I).trans
    (hid.trans ((congrArg (Ideal.Quotient.factor (F.anti (Nat.le_succ r))) (hy I)).trans (F.compat _ (Nat.le_succ r))))

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. After reduction modulo h the column inclusion
has a cochain retraction. On the completed column the reverse composite is
homotopic to the identity. -/
theorem column_reduced_contraction (a : ℕ) :
    let D := ModuleCat.of S (U.blocks a).coeff
    let old := (CochainComplex.single₀ (ModuleCat.{0} S)).obj D
    let red := (ModuleCat.extendScalars (Polynomial.evalRingHom (1 : ℤ))).mapHomologicalComplex (.up ℕ)
    ∀ f : old ⟶ U.rawColumn a,
      (∀ (x : D) (I : Fin 0 ↪o Fin e), f.f 0 x I = U.blockMap Fin.castSucc x) →
      ∃ p : red.obj (U.rawColumn a) ⟶ red.obj old,
        red.map f ≫ p = 𝟙 _ ∧ Nonempty (Homotopy (p ≫ red.map f) (𝟙 _)) := by
  intro D old red f hf
  let p : red.obj (U.rawColumn a) ⟶ red.obj old := red.map (foldColumn U a)
  have h := foldColumn_left U a f hf
  refine ⟨p, (Functor.map_comp _ _ _).symm.trans ((congrArg red.map h).trans (CategoryTheory.Functor.map_id _ _)), ?_⟩
  let C := red.obj (U.rawColumn a)
  let g : C ⟶ C := p ≫ red.map f - 𝟙 C
  have hz (z : LinearMap.ker (C.d 0 1).hom) : g.f 0 z.val = 0 := by
    change (p ≫ red.map f).f 0 z.val - z.val = 0
    rw [sub_eq_zero, ← red.map_comp]
    exact reduced_closed_constants U a f hf z z.property
  obtain ⟨H⟩ := homotopy_of_split_cycles C g hz (reduced_cycle_primitives U a)
  exact ⟨Homotopy.equivSubZero.symm H⟩

section

local notation "Ih" => Ideal.span (Set.singleton h)
local notation "q" => Polynomial.evalRingHom (1 : ℤ)
local notation "redC" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℕ))

private theorem raw_inclusion (a : ℕ)
    (hz : ∀ (i : Fin e) (x : (U.blocks a).coeff), U.starPartial a i (U.blockMap Fin.castSucc x) = 0) :
    let D := ModuleCat.of S (U.blocks a).coeff
    ∃ f : (CochainComplex.single₀ (ModuleCat.{0} S)).obj D ⟶ U.rawColumn a,
      ∀ (x : D) (I : Fin 0 ↪o Fin e), f.f 0 x I = U.blockMap Fin.castSucc x := by
  intro D
  let φ : D ⟶ (U.rawColumn a).X 0 :=
    ModuleCat.ofHom (R := S) (X := D) (Y := (U.rawColumn a).X 0)
      (LinearMap.pi fun _ => (U.blockMap Fin.castSucc).toLinearMap)
  have hφ : φ ≫ (U.rawColumn a).d 0 1 = 0 := by
    have hd : (U.rawColumn a).d 0 (0+1) = ModuleCat.ofHom (jacksonDifferential (U.starPartial a) 0) := by
      simp only [rawColumn, jacksonComplex, CochainComplex.of_d]
    rw [hd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact jackson_constant_zero (A := (U.blocks (a+1)).coeff) (U.starPartial a) _ (fun i => hz i x)
  let v := (CochainComplex.fromSingle₀Equiv (U.rawColumn a) D).symm ⟨φ, hφ⟩
  refine ⟨v, fun x I => ?_⟩
  rw [show v.f 0 = φ from CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _]
  rfl

private theorem raw_inclusion_injective (a : ℕ) :
    Function.Injective (U.blockMap (b := a+1) Fin.castSucc) := by
  let r : Fin (a+2) → Fin (a+1) := Fin.lastCases 0 id
  have hr : r ∘ Fin.castSucc = id := by
    funext x
    simp only [r, Function.comp_apply, Fin.lastCases_castSucc]
  have hl (x : (U.blocks a).coeff) : U.blockMap r (U.blockMap Fin.castSucc x) = x := by
    rw [← AlgHom.comp_apply, ← U.blockMap_comp, hr, U.blockMap_id, AlgHom.id_apply]
  exact Function.LeftInverse.injective (g := U.blockMap r) hl

private theorem comparison_of_retraction (a : ℕ)
    (hD : IsAdicComplete Ih (U.blocks a).coeff)
    (hA : ∀ n, IsAdicComplete Ih ((U.rawColumn a).X n))
    (hR : ∀ n, Function.Injective (fun x : (U.rawColumn a).X n => h • x))
    (hz : ∀ (i : Fin e) (x : (U.blocks a).coeff), U.starPartial a i (U.blockMap Fin.castSucc x) = 0) :
    let D := ModuleCat.of S (U.blocks a).coeff
    ∃ f : (CochainComplex.single₀ (ModuleCat.{0} S)).obj D ⟶ U.rawColumn a,
      (∀ (x : D) (I : Fin 0 ↪o Fin e), f.f 0 x I = U.blockMap Fin.castSucc x) ∧ QuasiIso f := by
  intro D
  obtain ⟨f, hf⟩ := raw_inclusion U a hz
  obtain ⟨p, hp, ⟨H⟩⟩ := U.column_reduced_contraction a f hf
  let E : HomotopyEquiv _ _ := ⟨(redC).map f, p, Homotopy.ofEq hp, H⟩
  obtain ⟨he₀, hpos⟩ := reduced_cycles f E.quasiIso_hom
  let C := U.rawColumn a
  refine ⟨f, hf, quasiIso_aug f ?_ ?_ ?_⟩
  · intro x y hxy
    let I : Fin 0 ↪o Fin e := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0)
    exact raw_inclusion_injective U a ((hf x I).symm.trans ((congrFun hxy I).trans (hf y I)))
  · apply adic_exact _ _ _ (f.f 0) (C.d 0 1) _ hD (hA 0) (hR 1) he₀
    exact (f.comm 0 1).trans Limits.zero_comp
  · intro n
    exact adic_exact _ _ _ _ _ (C.d_comp_d n (n+1) (n+2)) (hA n) (hA (n+1)) (hR (n+2)) (hpos n)


end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. In each column the inclusion of the old
blocks in exterior degree zero is a quasi-isomorphism. -/
theorem column_comparison (a : ℕ) :
    let D := ModuleCat.of S (U.blocks a).coeff
    ∃ f : (CochainComplex.single₀ (ModuleCat.{0} S)).obj D ⟶ U.rawColumn a,
      (∀ (x : D) (I : Fin 0 ↪o Fin e), f.f 0 x I = U.blockMap Fin.castSucc x) ∧ QuasiIso f := by
  apply comparison_of_retraction U a (coeff_adicComplete (U.blocks a)) _ (raw_regular U a) (starPartial_old U a)
  intro n
  exact complete_pi (fun _ : Fin n ↪o Fin e => (U.blocks (a+1)).coeff) (fun _ => coeff_adicComplete _)

section
variable (A : SimplexCategory ⥤ CommAlgCat.{0} S)

private theorem comp_eval {i j k : SimplexCategory} (f : i ⟶ j) (g : j ⟶ k) (v : A.obj i) :
    A.map g (A.map f v) = A.map (f ≫ g) v := by rw [A.map_comp]; rfl

private def killDeg {a : ℕ} (i : Fin (a+1)) :
    A.obj ⦋a+1⦌ →ₗ[S] A.obj ⦋a+1⦌ :=
  LinearMap.id - (A.map (σ i ≫ δ i.succ)).hom.toLinearMap

private lemma killDeg_apply {a : ℕ} (i : Fin (a+1)) (x : A.obj ⦋a+1⦌) :
    killDeg A i x = x - A.map (δ i.succ) (A.map (σ i) x) := by
  rw [comp_eval]; rfl

private theorem killDeg_self {a : ℕ} (i : Fin (a+1)) (x : A.obj ⦋a+1⦌) :
    A.map (σ i) (killDeg A i x) = 0 := by
  rw [killDeg_apply, map_sub, comp_eval, δ_comp_σ_succ, A.map_id]; exact sub_self _

private theorem killDeg_before {a : ℕ} (i j : Fin (a+1)) (hji : j < i)
    (x : A.obj ⦋a+1⦌) (hx : A.map (σ j) x = 0) : A.map (σ j) (killDeg A i x) = 0 := by
  cases a with
  | zero => omega
  | succ n =>
    let j' : Fin (n+1) := j.castLT (by have := i.isLt; omega)
    let i' : Fin (n+1) := i.pred (Fin.ne_zero_of_lt hji)
    have hj : j'.castSucc = j := rfl
    have hi : i'.succ = i := Fin.succ_pred _ _
    have hle : j' ≤ i' := by
      change j.val ≤ i'.val
      have hv := congrArg Fin.val hi
      simp only [Fin.val_succ] at hv
      omega
    have he : σ i ≫ δ i.succ ≫ σ j = σ j ≫ σ i' ≫ δ i := by
      rw [← hj, δ_comp_σ_of_gt (show j'.castSucc < i from hj ▸ hji), ← Category.assoc, ← Category.assoc,
        ← hi, ← σ_comp_σ hle]
    rw [killDeg_apply, map_sub, hx, comp_eval, comp_eval, he,
      ← comp_eval, hx, map_zero, sub_self]

private def partialProj (a : ℕ) : ℕ → A.obj ⦋a+1⦌ →ₗ[S] A.obj ⦋a+1⦌
  | 0 => LinearMap.id
  | k+1 => if hk : k < a+1 then (killDeg A ⟨k, hk⟩).comp (partialProj a k) else partialProj a k

private theorem partialProj_mem (a k : ℕ) (x : A.obj ⦋a+1⦌) :
    ∀ i : Fin (a+1), i.val < k → A.map (σ i) (partialProj A a k x) = 0 := by
  induction k with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ k ih =>
    intro i hi
    unfold partialProj
    split_ifs with hk
    · change A.map (σ i) (killDeg A ⟨k, hk⟩ (partialProj A a k x)) = 0
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
      · exact killDeg_before A _ i h _ (ih i h)
      · obtain rfl : i = ⟨k, hk⟩ := Fin.ext h
        exact killDeg_self A _ _
    · exact ih i (lt_of_lt_of_le i.isLt (Nat.le_of_not_gt hk))

private theorem partialProj_fixed (a k : ℕ) (x : normalizedCoeff A (a+1)) :
    partialProj A a k x.val = x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold partialProj
    split_ifs with hk
    · rw [LinearMap.comp_apply, ih, killDeg_apply, (mem_normalizedCoeff A a x.val).mp x.property,
        map_zero, sub_zero]
    · exact ih

private def normProj : (a : ℕ) → A.obj ⦋a⦌ →ₗ[S] normalizedCoeff A a
  | 0 => LinearMap.id.codRestrict _ (fun _ => Submodule.mem_top)
  | a+1 => (partialProj A a (a+1)).codRestrict _ (fun x => (mem_normalizedCoeff A a _).mpr
      (fun i => partialProj_mem A a (a+1) x i i.isLt))

private theorem normProj_fixed (a : ℕ) (x : normalizedCoeff A a) : normProj A a x.val = x := by
  apply Subtype.ext
  cases a with
  | zero => rfl
  | succ a => exact partialProj_fixed A a _ x

private theorem normProj_natural (B : SimplexCategory ⥤ CommAlgCat.{0} S) (a : ℕ)
    (g : A.obj ⦋a⦌ →ₗ[S] B.obj ⦋a⦌)
    (hg : ∀ (φ : ⦋a⦌ ⟶ ⦋a⦌) x, g (A.map φ x) = B.map φ (g x)) (x : A.obj ⦋a⦌) :
    (normProj B a (g x)).val = g (normProj A a x).val := by
  cases a with
  | zero => rfl
  | succ a =>
    suffices H : ∀ k, partialProj B a k (g x) = g (partialProj A a k x) by exact H _
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold partialProj
      split_ifs with hk
      · simp only [LinearMap.comp_apply, killDeg, LinearMap.sub_apply, LinearMap.id_apply,
          AlgHom.toLinearMap_apply, map_sub, ih, hg]
      · exact ih
end

section
variable {d : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    {u : Fin d → M →ₗ[S] M} {v : Fin d → N →ₗ[S] N}
    (hu : ∀ i j, Function.Commute (u i) (u j)) (hv : ∀ i j, Function.Commute (v i) (v j))
    (g : M →ₗ[S] N) (hg : ∀ i x, g (u i x) = v i (g x))

private def jacksonCoeffMap (n : ℕ) : ((Fin n ↪o Fin d) → M) →ₗ[S] ((Fin n ↪o Fin d) → N) :=
  LinearMap.pi fun I => g.comp (LinearMap.proj I)

private def jacksonMap (hg : ∀ i x, g (u i x) = v i (g x)) : jacksonComplex u hu ⟶ jacksonComplex v hv := CochainComplex.ofHom
  (fun n => ModuleCat.ofHom (jacksonCoeffMap (d := d) g n)) (fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    have hd (n : ℕ) : (jacksonComplex u hu).d n (n+1) = ModuleCat.ofHom (jacksonDifferential u n) := by simp only [jacksonComplex, CochainComplex.of_d]
    have he (n : ℕ) : (jacksonComplex v hv).d n (n+1) = ModuleCat.ofHom (jacksonDifferential v n) := by simp only [jacksonComplex, CochainComplex.of_d]
    rw [hd, he]
    let z : (Fin n ↪o Fin d) → M := x
    change g (jacksonDifferential u n z I) = jacksonDifferential v n (jacksonCoeffMap g n z) I
    simp only [LinearMap.comp_apply,
      jacksonCoeffMap, jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, map_sum, map_zsmul, hg])

end

section
variable {e : ℕ} {R : Type*} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

private def oldEquiv (a : ℕ) : U.cech.obj ⦋a⦌ ≃ₐ[S] (U.blocks a).coeff :=
  CommAlgCat.algEquivOfIso (A := U.cech.obj ⦋a⦌) (B := (U.blocks a).coeff) (eqToIso rfl)

private def oldToStar (a : ℕ) : U.cech.obj ⦋a⦌ →ₗ[S] U.starred.obj ⦋a⦌ :=
  (rowEquiv U a).symm.toLinearMap.comp ((U.blockMap Fin.castSucc).toLinearMap.comp (oldEquiv U a).toLinearMap)

private theorem old_block_natural (a : ℕ) (φ : ⦋a⦌ ⟶ ⦋a⦌) (z : (U.blocks a).coeff) :
    U.blockMap Fin.castSucc (U.blockMap φ.toOrderHom z) =
      U.blockMap (keepStar φ.toOrderHom) (U.blockMap Fin.castSucc z) := by
  have h : Fin.castSucc ∘ φ.toOrderHom = keepStar φ.toOrderHom ∘ Fin.castSucc := by
    funext j
    simp only [keepStar, Function.comp_apply, Fin.lastCases_castSucc]
  rw [← AlgHom.comp_apply, ← U.blockMap_comp, h, U.blockMap_comp, AlgHom.comp_apply]

private theorem oldToStar_apply (a : ℕ) (x : U.cech.obj ⦋a⦌) :
    rowEquiv U a (oldToStar U a x) = U.blockMap Fin.castSucc (oldEquiv U a x) := rfl

private theorem oldEquiv_map (a : ℕ) (φ : ⦋a⦌ ⟶ ⦋a⦌) (x : U.cech.obj ⦋a⦌) :
    oldEquiv U a (U.cech.map φ x) = U.blockMap φ.toOrderHom (oldEquiv U a x) := rfl

private theorem rowEquiv_map (a : ℕ) (φ : ⦋a⦌ ⟶ ⦋a⦌) (x : U.starred.obj ⦋a⦌) :
    rowEquiv U a (U.starred.map φ x) = U.blockMap (keepStar φ.toOrderHom) (rowEquiv U a x) := rfl

private theorem oldToStar_map (a : ℕ) (φ : ⦋a⦌ ⟶ ⦋a⦌) (x : U.cech.obj ⦋a⦌) :
    oldToStar U a (U.cech.map φ x) = U.starred.map φ (oldToStar U a x) := by
  apply (rowEquiv U a).injective
  rw [oldToStar_apply, oldEquiv_map, rowEquiv_map, oldToStar_apply, old_block_natural]

private def normIncl (a : ℕ) : normalizedCoeff U.starred a →ₗ[S] (U.blocks (a+1)).coeff :=
  (rowEquiv U a).toLinearMap.comp (normalizedCoeff U.starred a).subtype

private def normRetr (a : ℕ) : (U.blocks (a+1)).coeff →ₗ[S] normalizedCoeff U.starred a :=
  (normProj U.starred a).comp (rowEquiv U a).symm.toLinearMap

private theorem normIncl_deriv (a : ℕ) (i : Fin e) (x : normalizedCoeff U.starred a) :
    normIncl U a (U.normalizedPartial a i x) = U.starPartial a i (normIncl U a x) :=
  congrArg (rowEquiv U a) ((U.exists_normalizedPartial a i).exists.choose_spec x)

private theorem normRetr_deriv (a : ℕ) (i : Fin e) (x : (U.blocks (a+1)).coeff) :
    normRetr U a (U.starPartial a i x) = U.normalizedPartial a i (normRetr U a x) := by
  let g : U.starred.obj ⦋a⦌ →ₗ[S] U.starred.obj ⦋a⦌ :=
    (rowEquiv U a).symm.toLinearMap.comp ((U.starPartial a i).comp (rowEquiv U a).toLinearMap)
  have hn (φ : ⦋a⦌ ⟶ ⦋a⦌) (z : U.starred.obj ⦋a⦌) : g (U.starred.map φ z) = U.starred.map φ (g z) :=
    U.starPartial_map φ i z
  apply Subtype.ext
  exact (normProj_natural U.starred U.starred a g hn ((rowEquiv U a).symm x)).trans
    ((U.exists_normalizedPartial a i).exists.choose_spec (normRetr U a x)).symm

private theorem incl_retr_id (a : ℕ) (x : normalizedCoeff U.starred a) :
    normRetr U a (normIncl U a x) = x := normProj_fixed U.starred a x

private theorem normRetr_old (a : ℕ) (x : (U.blocks a).coeff) :
    (normRetr U a (U.blockMap Fin.castSucc x)).val =
      oldToStar U a (normProj U.cech a ((oldEquiv U a).symm x)).val := by
  exact normProj_natural U.cech U.starred a (oldToStar U a) (oldToStar_map U a) ((oldEquiv U a).symm x)

private theorem normColumn_quasi (a : ℕ)
    (f : (CochainComplex.single₀ _).obj (ModuleCat.of S (normalizedCoeff U.cech a)) ⟶ U.column a)
    (hf : ∀ (x : normalizedCoeff U.cech a) (I : Fin 0 ↪o Fin e), (f.f 0 x I).val = oldToStar U a x.val) :
    QuasiIso f := by
  obtain ⟨v, hv, hvq⟩ := U.column_comparison a
  let single := CochainComplex.single₀ (ModuleCat.{0} S)
  let inc := ModuleCat.ofHom (R := S) (X := ModuleCat.of S (normalizedCoeff U.cech a))
    (Y := ModuleCat.of S (U.blocks a).coeff) ((oldEquiv U a).toLinearMap.comp (normalizedCoeff U.cech a).subtype)
  let pr := ModuleCat.ofHom (R := S) (X := ModuleCat.of S (U.blocks a).coeff)
    (Y := ModuleCat.of S (normalizedCoeff U.cech a)) ((normProj U.cech a).comp (oldEquiv U a).symm.toLinearMap)
  let j := jacksonMap (U.normalizedPartial_commute a) (U.starPartial_commute a) (normIncl U a) (normIncl_deriv U a)
  let p := jacksonMap (U.starPartial_commute a) (U.normalizedPartial_commute a) (normRetr U a) (normRetr_deriv U a)
  have hi : single.map inc ≫ v = f ≫ j := by
    apply HomologicalComplex.from_single_hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    exact (hv (inc x) I).trans (congrArg (rowEquiv U a) (hf x I)).symm
  have hp : single.map pr ≫ f = v ≫ p := by
    apply HomologicalComplex.from_single_hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    apply Subtype.ext
    refine (hf (pr x) I).trans ?_
    refine (normRetr_old U a x).symm.trans ?_
    exact congrArg (fun z => (normRetr U a z).val) (hv x I).symm
  apply quasiIso_of_retractArrow (f' := v)
  refine ⟨Arrow.homMk (single.map inc) j hi, Arrow.homMk (single.map pr) p hp, ?_⟩
  apply Arrow.hom_ext
  · change single.map inc ≫ single.map pr = 𝟙 _
    rw [← single.map_comp, ← single.map_id]
    apply congrArg single.map
    apply ModuleCat.hom_ext
    exact LinearMap.ext (normProj_fixed U.cech a)
  · apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact funext fun I => incl_retr_id U a (x I)
end


section
variable {C : CochainComplex (ModuleCat.{0} S) ℕ} (B : HomologicalComplex₂ (ModuleCat.{0} S) (.up ℕ) (.up ℕ))
private theorem firstRow_quasi (i : ∀ a, C.X a ⟶ (B.X a).X 0)
    (h₁ : ∀ a, i a ≫ (B.d a (a+1)).f 0 = C.d a (a+1) ≫ i (a+1))
    (h₂ : ∀ a, i a ≫ (B.X a).d 0 1 = 0)
    (hrows : ∀ a (f : (CochainComplex.single₀ (ModuleCat S)).obj (C.X a) ⟶ B.X a), f.f 0 = i a → QuasiIso f)
    (t : C ⟶ B.total (.up ℕ)) (ht : ∀ a, t.f a = i a ≫ B.ιTotal (.up ℕ) a 0 a rfl) : QuasiIso t := by
  obtain ⟨f, hf⟩ := exists_edgeMap B i h₁ h₂
  apply AffineCris.quasiIso_of_rowEdge C f (fun a => hrows a _ (hf a))
  intro a
  rw [hf, ht]
end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The old-block inclusion is a quasi-isomorphism. -/
theorem quasiIso_iota : QuasiIso U.iota := by
  obtain ⟨i, hi, hh, hv⟩ := oldRow_maps U
  apply firstRow_quasi U.bicomplex i
  · intro a
    simp only [bicomplex, ofColumns, CochainComplex.of_d]
    exact hh a
  · exact hv
  · intro a f hf
    apply normColumn_quasi U a f
    intro x I
    rw [hf]
    exact congrArg (fun y : (U.column a).X 0 => (y I).val) (hi a x)
  · intro a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (U.iota_apply a x).trans (congrArg (fun y : (U.column a).X 0 =>
      U.bicomplex.ιTotal (.up ℕ) a 0 a rfl y) (hi a x).symm)

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The first comparison with the canonical
completed scalar actions is a quasi-isomorphism. -/
theorem quasiIso_iota_completedBase : QuasiIso ((hCompletion.mapHomologicalComplex (.up ℕ)).map U.iota) := by
  have := U.quasiIso_iota
  exact quasiIso_on_completion U.iota (U.termwise_h_complete _ (Or.inl rfl))
    (U.termwise_h_complete _ (Or.inr (Or.inl rfl)))


/-- Paper: Complete Theorem I.1.7.1.1, p. 47. In the first augmented row the old variable
and the image of the star differ, but the row contraction sends both to the same nonzero coordinate. -/
theorem row_witness :
    let U : ToricPresentation 2 S := ⟨jackson_plane_setup.choose.toPresentation, jackson_plane_setup.choose_spec.1⟩
    let x := (U.blocks 1).polynomial (MvPolynomial.X (finProdFinEquiv (0, (0 : Fin 2))))
    let t := (U.blocks 0).polynomial (MvPolynomial.X (finProdFinEquiv (0, (0 : Fin 2))))
    x ≠ U.augmentedRowStep 0 t ∧ U.rowContraction 0 x = t ∧
      U.rowContraction 0 (U.augmentedRowStep 0 t) = t ∧ t ≠ 0 := by
  dsimp only
  let V : ToricPresentation 2 S :=
    ⟨jackson_plane_setup.choose.toPresentation, jackson_plane_setup.choose_spec.1⟩
  let t := (V.blocks 0).polynomial (MvPolynomial.X (finProdFinEquiv (0, (0 : Fin 2))))
  let x := (V.blocks 1).polynomial (MvPolynomial.X (finProdFinEquiv (0, (0 : Fin 2))))
  have hs : V.augmentedRowStep 0 t = V.blockMap (Fin.succ : Fin 1 → Fin 2) t := by
    rw [augmentedRowStep, LinearMap.sum_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, AlgHom.toLinearMap_apply]
    rfl
  have hx : V.blockMap (Fin.castSucc : Fin 1 → Fin 2) t = x :=
    V.blockMap_X Fin.castSucc 0 0
  have hd : V.blockMap (Fin.succ : Fin 1 → Fin 2) t - V.blockMap Fin.castSucc t ≠ 0 :=
    block_witness.1
  change x ≠ V.augmentedRowStep 0 t ∧ V.rowContraction 0 x = t ∧
    V.rowContraction 0 (V.augmentedRowStep 0 t) = t ∧ t ≠ 0
  refine ⟨?_, ?_, V.rowContraction_augmentation t, ?_⟩
  · intro he
    exact hd (sub_eq_zero.mpr ((hs.symm.trans he.symm).trans hx.symm))
  · have he := V.blockMap_X (Fin.cases (Fin.last 0) (id : Fin 1 → Fin 1))
      (0 : Fin 2) (0 : Fin 2)
    have hf : Fin.last 0 = (0 : Fin 1) := rfl
    rw [Fin.cases_zero, hf] at he
    exact he
  · intro ht
    rw [ht, map_zero, map_zero, sub_zero] at hd
    exact hd rfl

section

open Limits

private def totalZeroProjection (B : HomologicalComplex₂ (ModuleCat.{0} S) (.up ℕ) (.up ℕ)) :
    (B.total (.up ℕ)).X 0 ⟶ (B.X 0).X 0 := by
  refine B.totalDesc (fun a b hab => ?_)
  obtain ⟨ha, hb⟩ := Nat.add_eq_zero_iff.mp (show a+b=0 from hab)
  subst a
  subst b
  exact 𝟙 _

private theorem totalZero_injective (B : HomologicalComplex₂ (ModuleCat.{0} S) (.up ℕ) (.up ℕ)) :
    Function.Injective (B.ιTotal (.up ℕ) 0 0 0 rfl) := by
  have hi : B.ιTotal (.up ℕ) 0 0 0 rfl ≫ totalZeroProjection B = 𝟙 _ := by
    simp only [totalZeroProjection, B.ι_totalDesc]
  intro x y hxy
  have he := congrArg (fun z => totalZeroProjection B z) hxy
  simpa only [← ModuleCat.comp_apply, hi, ModuleCat.id_apply] using he

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. For the plane over the origin both comparison
maps take the unit in degree zero to the same nonzero total cochain. -/
theorem comparison_witness :
    let U : ToricPresentation 2 S := ⟨jackson_plane_setup.choose.toPresentation, jackson_plane_setup.choose_spec.1⟩
    let x : normalizedCoeff U.cech 0 := ⟨1, Submodule.mem_top⟩
    let y : U.K.X 0 := fun _ => 1
    U.iota.f 0 x = U.eta.f 0 y ∧ U.iota.f 0 x ≠ 0 ∧
      QuasiIso U.iota ∧ QuasiIso U.eta ∧ derivedHComplete U.affineTotal := by
  dsimp only
  let V : ToricPresentation 2 S := ⟨jackson_plane_setup.choose.toPresentation, jackson_plane_setup.choose_spec.1⟩
  let x : normalizedCoeff V.cech 0 := ⟨1, Submodule.mem_top⟩
  let y : V.K.X 0 := fun _ => 1
  let w : (V.column 0).X 0 := fun _ => ⟨1, Submodule.mem_top⟩
  let incl : (V.column 0).X 0 ⟶ V.affineTotal.X 0 := V.bicomplex.ιTotal (.up ℕ) 0 0 0 rfl
  change V.iota.f 0 x = V.eta.f 0 y ∧ V.iota.f 0 x ≠ 0 ∧
    QuasiIso V.iota ∧ QuasiIso V.eta ∧ derivedHComplete V.affineTotal
  have hi : V.iota.f 0 x = incl w := (V.iota_apply 0 x).trans
    (congrArg (fun z : (V.column 0).X 0 => incl z)
      (funext fun _ => Subtype.ext (map_one _)))
  have he : V.eta.f 0 y = incl w := (V.eta_apply 0 y).trans
    (congrArg (fun z : (V.column 0).X 0 => incl z)
      (funext fun _ => Subtype.ext (map_one _)))
  refine ⟨hi.trans he.symm, ?_, V.quasiIso_iota, V.quasiIso_eta, V.total_derivedComplete⟩
  rw [hi]
  intro hz
  have hw : w = 0 := totalZero_injective V.bicomplex (hz.trans incl.hom.map_zero.symm)
  have hn : Nontrivial (V.blocks 1).coeff :=
    ⟨⟨_, _, row_witness.1⟩⟩
  let J : Fin 0 ↪o Fin 2 := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => Fin.elim0 i)
  have h0 : (1 : (V.blocks 1).coeff) = 0 :=
    congrArg (fun v : (V.column 0).X 0 => (v J).val) hw
  exact one_ne_zero h0

end Masullo.ADII.ToricPresentation
