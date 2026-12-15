module

public import Masullo.PartI.Chapter3.EtaleFrames.Comparison
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartI.Chapter1.TaylorModel.DeRham.Imports
import Masullo.PartI.Chapter1.TaylorModel.DeRham.Cochains
import Masullo.PartI.Chapter1.TaylorModel.DeRham.RowMaps
import Masullo.PartI.Chapter1.TaylorModel.DeRham.Total

/-! §I.1.6.4. The multiplication homotopy and the natural classical comparison.

These computations use the Taylor model over Ŝ. The affine comparison
works with ordinary derived categories. The Habiro comparison and the
higher compatibilities of the completed structure sheaf require separate
arguments. -/

public section
noncomputable section
namespace Masullo.ADII.Affine

open CategoryTheory Limits SimplexCategory
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory

/-- Paper: Example I.1.6.4.4, p. 46. The Alexander–Whitney formula on coefficients
uses the front i-simplex and the back j-simplex, sharing vertex i. -/
@[expose] def cup (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) {i j : ℕ}
    (a : D.obj ⦋i⦌) (b : D.obj ⦋j⦌) : D.obj ⦋i+j⦌ :=
  let front : Fin (i+1) →o Fin (i+j+1) := {
    toFun := fun x => ⟨x.val, by omega⟩
    monotone' := fun _ _ hxy => hxy }
  let back : Fin (j+1) →o Fin (i+j+1) := {
    toFun := fun x => ⟨i+x.val, by omega⟩
    monotone' := fun _ _ hxy => Nat.add_le_add_left hxy _ }
  D.map (SimplexCategory.Hom.mk front) a * D.map (SimplexCategory.Hom.mk back) b

section CupHelpers

variable (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)

/-- The front `i`-simplex inside `[i+j]`. -/
private def frontHom (i j : ℕ) : ⦋i⦌ ⟶ ⦋i+j⦌ :=
  let front : Fin (i+1) →o Fin (i+j+1) := {
    toFun := fun x => ⟨x.val, by omega⟩
    monotone' := fun _ _ hxy => hxy }
  SimplexCategory.Hom.mk front

/-- The back `j`-simplex inside `[i+j]`. -/
private def backHom (i j : ℕ) : ⦋j⦌ ⟶ ⦋i+j⦌ :=
  let back : Fin (j+1) →o Fin (i+j+1) := {
    toFun := fun x => ⟨i+x.val, by omega⟩
    monotone' := fun _ _ hxy => Nat.add_le_add_left hxy _ }
  SimplexCategory.Hom.mk back

private theorem cup_eq {i j : ℕ} (a : D.obj ⦋i⦌) (b : D.obj ⦋j⦌) :
    cup D a b = D.map (frontHom i j) a * D.map (backHom i j) b := rfl

private theorem map_cup {i j m : ℕ} (θ : ⦋i+j⦌ ⟶ ⦋m⦌) (a : D.obj ⦋i⦌) (b : D.obj ⦋j⦌) :
    D.map θ (cup D a b) = D.map (frontHom i j ≫ θ) a * D.map (backHom i j ≫ θ) b := by
  rw [cup_eq, map_mul, Functor.map_comp, Functor.map_comp]
  rfl

private theorem mem_normalizedTerm_succ {m : ℕ} (x : D.obj ⦋m+1⦌) :
    x ∈ normalizedTerm D (m+1) ↔ ∀ k : Fin (m+1), D.map (σ k) x = 0 := by
  simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]

private theorem map_eq_zero_of_not_injective {p : ℕ} {Δ' : SimplexCategory} (θ : ⦋p+1⦌ ⟶ Δ')
    (hθ : ¬ Function.Injective θ.toOrderHom) (x : D.obj ⦋p+1⦌)
    (hx : x ∈ normalizedTerm D (p+1)) : D.map θ x = 0 := by
  obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
  rw [Functor.map_comp, ConcreteCategory.comp_apply,
    (mem_normalizedTerm_succ D x).mp hx i, map_zero]

private theorem not_injective_comp_σ {p m : ℕ} (θ : ⦋p+1⦌ ⟶ ⦋m+1⦌) (k : Fin (m+1))
    (x y : Fin (p+2)) (hxy : x ≠ y) (hx : θ.toOrderHom x = k.castSucc)
    (hy : θ.toOrderHom y = k.succ) : ¬ Function.Injective (θ ≫ σ k).toOrderHom := by
  intro hinj
  apply hxy
  apply hinj
  rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    Function.comp_apply, hx, hy]
  exact (Fin.predAbove_castSucc_self k).trans (Fin.predAbove_succ_self k).symm

private theorem differential_val' (n : ℕ) (x : normalizedTerm D n) :
    (differential D n x).val = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • D.map (δ i) x.val := by
  simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]

private theorem differential_one_val (x : normalizedTerm D 1) :
    (differential D 1 x).val =
      D.map (δ 0) x.val - D.map (δ 1) x.val + D.map (δ 2) x.val := by
  rw [differential_val', Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    neg_one_sq, sub_eq_add_neg]

private theorem frontHom_one_one : frontHom 1 1 = δ 2 := by
  ext x : 3
  fin_cases x <;> rfl

private theorem backHom_one_one : backHom 1 1 = δ 0 := by
  ext x : 3
  fin_cases x <;> rfl

private theorem cup_homotopy_aux (a b : normalizedTerm D 1)
    (ha : differential D 1 a = 0) (hb : differential D 1 b = 0) :
    ∃ z : normalizedTerm D 1, z.val = a.val * b.val ∧
      (differential D 1 z).val = -(cup D a.val b.val + cup D b.val a.val) := by
  have hσ : ∀ x : normalizedTerm D 1, D.map (σ 0) x.val = 0 := fun x =>
    (mem_normalizedTerm_succ D (m := 0) x.val).mp x.property 0
  have hz : a.val * b.val ∈ normalizedTerm D 1 := by
    refine (mem_normalizedTerm_succ D (m := 0) _).mpr fun k => ?_
    fin_cases k
    rw [map_mul]
    exact (congrArg (· * _) (hσ a)).trans (zero_mul _)
  refine ⟨⟨a.val * b.val, hz⟩, rfl, ?_⟩
  have ha' := differential_one_val D a
  have hb' := differential_one_val D b
  rw [ha, Submodule.coe_zero] at ha'
  rw [hb, Submodule.coe_zero] at hb'
  rw [differential_one_val, cup_eq, cup_eq, frontHom_one_one, backHom_one_one]
  simp only [map_mul]
  linear_combination (-D.map (δ 1) b.val) * ha' - (D.map (δ 0) a.val + D.map (δ 2) a.val) * hb'

end CupHelpers

/-- Paper: Example I.1.6.4.4, p. 46. The front and back formula gives a normalized
cochain whenever both input cochains are normalized. -/
theorem cup_mem (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) {i j : ℕ}
    (a : normalizedTerm D i) (b : normalizedTerm D j) :
    cup D a.val b.val ∈ normalizedTerm D (i+j) := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  cases j with
  | zero =>
    cases i with
    | zero => exact Submodule.mem_top
    | succ p =>
      refine (mem_normalizedTerm_succ D (m := p) _).mpr fun k => ?_
      refine (map_cup D (i := p+1) (j := 0) (σ k) a b).trans ?_
      have h0 : D.map (frontHom (p+1) 0 ≫ σ k) a = 0 := by
        refine map_eq_zero_of_not_injective D _ ?_ a ha
        refine not_injective_comp_σ _ k ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩
          (fun h => by simpa using congrArg Fin.val h) ?_ ?_ <;> exact Fin.ext rfl
      rw [h0, zero_mul]
  | succ q =>
    refine (mem_normalizedTerm_succ D (m := i + q) _).mpr fun k => ?_
    refine (map_cup D (i := i) (j := q+1) (σ k) a b).trans ?_
    by_cases hk : k.val < i
    · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      have h0 : D.map (frontHom (p+1) (q+1) ≫ σ k) a = 0 := by
        refine map_eq_zero_of_not_injective D _ ?_ a ha
        refine not_injective_comp_σ _ k ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩
          (fun h => by simpa using congrArg Fin.val h) ?_ ?_ <;> exact Fin.ext rfl
      rw [h0, zero_mul]
    · have h0 : D.map (backHom i (q+1) ≫ σ k) b = 0 := by
        refine map_eq_zero_of_not_injective D _ ?_ b hb
        refine not_injective_comp_σ _ k ⟨k.val - i, by omega⟩ ⟨k.val - i + 1, by omega⟩
          (fun h => by simpa using congrArg Fin.val h) ?_ ?_ <;>
          exact Fin.ext (show i + _ = _ by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      rw [h0, mul_zero]

/-- Paper: Example I.1.6.4.4, p. 46. For normalized one-cocycles, pointwise
multiplication is normalized and its differential is the negative signed
commutator of the two Alexander–Whitney products. -/
theorem cup_homotopy (A : SmoothZ) (a b : normalizedTerm (common A) 1)
    (ha : differential (common A) 1 a = 0) (hb : differential (common A) 1 b = 0) :
    ∃ z : normalizedTerm (common A) 1, z.val = a.val * b.val ∧
      (differential (common A) 1 z).val =
        -(cup (common A) a.val b.val + cup (common A) b.val a.val) :=
  cup_homotopy_aux (common A) a b ha hb

/-- Paper: Example I.1.6.4.4, p. 46. Common-algebra pullback preserves the
pointwise primitive of the commutator. -/
theorem cup_primitive_natural {A B : SmoothZ} (f : A ⟶ B) (a b : normalizedTerm (common A) 1) :
    ((commonMap f).app ⦋1⦌) (a.val * b.val) =
      ((commonMap f).app ⦋1⦌) a.val * ((commonMap f).app ⦋1⦌) b.val :=
  map_mul _ _ _

section

open scoped Pointwise TensorProduct

private def evaluatedStages (A : SmoothZ) (n : ℕ) :=
  stages A ⋙ (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋n⦌

private def evaluatedStagesColimit (A : SmoothZ) (n : ℕ) :
    IsColimit (((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋n⦌).mapCocone
      (colimit.cocone (stages A))) :=
  isColimitOfPreserves _ (colimit.isColimit (stages A))

private theorem polynomial_toT_succ_eq_zero {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (n : ℕ) {x : MvPolynomial (Fin e) S}
    (hx : U.polynomial x = 0) : U.toT (n+1) x = 0 := by
  let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let D := completed (U.toAmbient.Bf U.J)
  have hq : Ideal.Quotient.mk (Y.HSystem.level (3 * (n+1))) (algebraMap _ D x) = 0 :=
    congrArg (fun z : U.coeff => z.val (3 * (n+1))) hx
  have hG := Y.H_three_le_G (n+1) (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hF : algebraMap _ D x ∈ Y.F (n+1) := Submodule.smul_le_self_of_tower _ _ hG
  have he : Y.tau n.succPNat (algebraMap _ D x) = 0 := RingHom.mem_ker.mp hF
  exact (Y.tau_coeff n.succPNat x).symm.trans he

private theorem coeff_two_eq_zero_of_stage_vanishes {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ψ : R →+* ℚ) (hψ : ψ (algebraMap S R h) = 0)
    (v : Fin e → Polynomial ℚ) (hv : ∀ i, Polynomial.eval 0 (v i) = ψ (U.ε (MvPolynomial.X i)))
    {x : MvPolynomial (Fin e) S} (hx : U.polynomial x = 0) :
    let : Algebra S (Polynomial ℚ) :=
      ((algebraMap ℚ (Polynomial ℚ)).comp (ψ.comp (algebraMap S R))).toAlgebra
    (MvPolynomial.aeval v x).coeff 2 = 0 := by
  let P := MvPolynomial (Fin e) S
  let B := Polynomial ℚ
  let K : Ideal B := Ideal.span {Polynomial.X}
  let : Algebra S B := ((algebraMap ℚ B).comp (ψ.comp (algebraMap S R))).toAlgebra
  let F : P →ₐ[S] B := MvPolynomial.aeval v
  have hcomp : (Polynomial.evalRingHom 0).comp F.toRingHom = ψ.comp U.ε.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro s
      show Polynomial.eval 0 (F (MvPolynomial.C s)) = ψ (U.ε (MvPolynomial.C s))
      rw [MvPolynomial.algHom_C, MvPolynomial.algHom_C]
      exact Polynomial.eval_C
    · intro i
      exact (congrArg (Polynomial.eval 0) (MvPolynomial.aeval_X v i)).trans (hv i)
  have heval (p : P) : Polynomial.eval 0 (F p) = ψ (U.ε p) := RingHom.congr_fun hcomp p
  have hJ : U.a ≤ K.comap F.toRingHom := by
    rw [Presentation.a]
    refine sup_le (fun p hp => ?_) (Ideal.span_le.mpr ?_)
    · show F p ∈ K
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, heval,
        show U.ε p = 0 from hp, map_zero]
    · rintro _ hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      show F (algebraMap S P h) ∈ K
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, heval,
        AlgHom.commutes, hψ]
  have hpow : U.a ^ 3 ≤ RingHom.ker ((Ideal.Quotient.mk (K ^ 3)).comp F.toRingHom) := by
    intro y hy
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hy' := Ideal.mem_map_of_mem F.toRingHom hy
    rw [Ideal.map_pow] at hy'
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hJ) 3 hy'
  let q := Ideal.Quotient.lift (U.a ^ 3) ((Ideal.Quotient.mk (K ^ 3)).comp F.toRingHom)
    (fun _ hp => hpow hp)
  let qZ : (P ⧸ U.a ^ 3) →ₐ[ℤ] (B ⧸ K ^ 3) :=
    { q with commutes' :=
        RingHom.congr_fun (RingHom.ext_int (q.comp (algebraMap ℤ _)) (algebraMap ℤ _)) }
  let G : U.toPresentation.T 3 →ₐ[ℚ] (B ⧸ K ^ 3) := AlgHom.liftEquiv ℤ ℚ _ _ qZ
  have hg : G (U.toT 3 x) = Ideal.Quotient.mk (K ^ 3) (F x) := by
    calc
      _ = (1 : ℚ) • qZ (Ideal.Quotient.mk _ x) := AlgHom.liftEquiv_tmul qZ 1 _
      _ = _ := one_smul _ _
  have hz : F x ∈ K ^ 3 := Ideal.Quotient.eq_zero_iff_mem.mp
    (hg.symm.trans ((congrArg G (polynomial_toT_succ_eq_zero U 2 hx)).trans (map_zero G)))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hz
  exact hz 2 (by decide)

private theorem stage_edge_product_ne_zero {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ψ : R →+* ℚ) (hψ : ψ (algebraMap S R h) = 0) (i : Fin e) :
    let W := U.blocks 2
    let x := fun j : Fin 3 => W.polynomial (MvPolynomial.X (finProdFinEquiv (j, i)))
    (x 1 - x 0) * (x 2 - x 1) ≠ 0 := by
  intro W x hx
  let p := fun j : Fin 3 => (MvPolynomial.X (finProdFinEquiv (j, i)) :
    MvPolynomial (Fin (3 * e)) S)
  have hp : W.polynomial ((p 1 - p 0) * (p 2 - p 1)) = 0 := by
    simpa only [map_mul, map_sub] using hx
  let v := fun t : Fin (3 * e) =>
    Polynomial.C (ψ (W.ε (MvPolynomial.X t))) +
      Polynomial.C ((finProdFinEquiv.symm t).1.val : ℚ) * Polynomial.X
  have hv (t : Fin (3 * e)) : Polynomial.eval 0 (v t) = ψ (W.ε (MvPolynomial.X t)) := by
    simp only [v, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, add_zero]
  have he := coeff_two_eq_zero_of_stage_vanishes W ψ hψ v hv hp
  simp only [p, map_mul, map_sub, MvPolynomial.aeval_X, v, Equiv.symm_apply_apply,
    W, ToricPresentation.blocks_eval, ToricPresentation.blockEval] at he
  norm_num [Fin.val_one, Fin.val_zero] at he

end

section

private theorem cup_coboundary_val (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)
    (z : normalizedTerm D 0) (y : Fin 3 → D.obj ⦋2⦌) (w : Fin 2 → D.obj ⦋1⦌)
    (h₀ : D.map (δ (n := 0) 0) z.val = w 1) (h₁ : D.map (δ (n := 0) 1) z.val = w 0)
    (hfront : ∀ k, D.map (δ (n := 1) 2) (w k) = y k.castSucc)
    (hback : ∀ k, D.map (δ (n := 1) 0) (w k) = y k.succ) :
    let a := differential D 0 z
    cup D a.val a.val = (y 1 - y 0) * (y 2 - y 1) := by
  dsimp only
  rw [cup_eq, frontHom_one_one, backHom_one_one, differential_val', Fin.sum_univ_two]
  norm_num only [Fin.val_zero, Fin.val_one, pow_zero, one_zsmul, pow_one, neg_one_zsmul,
    ← sub_eq_add_neg]
  rw [h₀, h₁, map_sub, map_sub, hfront, hfront, hback, hback]
  rfl

open scoped TensorProduct

private def integralLine : SmoothZ :=
  let hS : Algebra.Smooth ℤ S := ⟨inferInstance, inferInstance⟩
  ⟨CommRingCat.of S, hS⟩

private theorem rationalLinePoint (A : SmoothZ) (e : A.obj ≃+* Polynomial ℤ) :
    ∃ ψ : (S ⊗[ℤ] A.obj) →+* ℚ, ψ (algebraMap S (S ⊗[ℤ] A.obj) h) = 0 := by
  let ev := Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1
  let : Algebra S ℚ := ev.toAlgebra
  let evA := ((Polynomial.eval₂RingHom (Int.castRingHom ℚ) 0).comp e.toRingHom).toIntAlgHom
  let ψ := AlgHom.liftEquiv ℤ S A.obj ℚ evA
  refine ⟨ψ.toRingHom, ?_⟩
  show ψ (algebraMap S _ h) = 0
  rw [AlgHom.commutes]
  simp only [RingHom.algebraMap_toAlgebra, ev, h, map_sub, map_one,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, sub_self]

private theorem common_edge_product_ne_zero (A : SmoothZ) (e : A.obj ≃+* Polynomial ℤ)
    (V : generatingSets A.obj) (i : Fin V.val.card) :
    let x (j : Fin 3) : (finiteCech (stage A V)).obj ⦋2⦌ :=
      ((stage A V).blocks 2).polynomial (MvPolynomial.X (finProdFinEquiv (j, i)))
    ((colimit.ι (stages A) V).app ⦋2⦌) ((x 1 - x 0) * (x 2 - x 1)) ≠ 0 := by
  intro x hzero
  let := generatingSets_filtered A
  let F := evaluatedStages A 2
  let c := ((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋2⦌).mapCocone
    (colimit.cocone (stages A))
  have hz : c.ι.app V ((x 1 - x 0) * (x 2 - x 1)) =
      c.ι.app V (0 : F.obj V) := hzero.trans (map_zero (c.ι.app V).hom).symm
  obtain ⟨W, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq F
    (evaluatedStagesColimit A 2) _ _ hz
  let hw : ∀ y ∈ V.val, (𝟙 A : A ⟶ A).hom.hom y ∈ W.val :=
    fun _ hx => leOfHom f hx
  let v := labelMap (𝟙 A) V W hw i
  let U' := stage A W
  let ρ : (finiteCech (stage A V)).obj ⦋2⦌ →ₐ[Sh] (finiteCech U').obj ⦋2⦌ := (F.map f).hom
  let γ : (finiteCech (stage A V)).obj ⦋2⦌ →ₐ[Sh] (finiteCech U').obj ⦋2⦌ := (F.map g).hom
  let x' (j : Fin 3) : (finiteCech U').obj ⦋2⦌ :=
    (U'.blocks 2).polynomial (MvPolynomial.X (finProdFinEquiv (j, v)))
  have hx (j : Fin 3) : ρ (x j) = x' j := substitution_X _ _ _ _ _ 2 j i
  have hfg' : ρ ((x 1 - x 0) * (x 2 - x 1)) = γ 0 := hfg
  have he : (x' 1 - x' 0) * (x' 2 - x' 1) = 0 := by
    simpa only [map_mul, map_sub, map_zero, hx] using hfg'
  obtain ⟨ψ, hψ⟩ := rationalLinePoint A e
  exact stage_edge_product_ne_zero U' ψ hψ v he

end

section

private theorem cup_witness_of_coordinates {E D : SimplexCategory ⥤ CommAlgCat.{0} Sh}
    (ι : E ⟶ D) (x : ∀ n, Fin (n+1) → E.obj ⦋n⦌)
    (hx : ∀ {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) j, E.map f (x n j) = x m (f.toOrderHom j))
    (h : ι.app ⦋2⦌ ((x 2 1 - x 2 0) * (x 2 2 - x 2 1)) ≠ 0) :
    ∃ z : normalizedTerm D 0,
      let a := differential D 0 z
      differential D 1 a = 0 ∧ cup D a.val a.val ≠ 0 := by
  let t (n : ℕ) (j : Fin (n+1)) : D.obj ⦋n⦌ := ι.app ⦋n⦌ (x n j)
  let z : normalizedTerm D 0 := ⟨t 0 0, Submodule.mem_top⟩
  have hmap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (j : Fin (n+1)) :
      D.map f (t n j) = t m (f.toOrderHom j) :=
    (ι.naturality_apply f (x n j)).symm.trans
      (congrArg (fun w : E.obj ⦋m⦌ => ι.app ⦋m⦌ w) (hx f j))
  refine ⟨z, DFunLike.congr_fun (differential_sq D 0) z, ?_⟩
  have eq := cup_coboundary_val D z (t 2) (t 1)
    (hmap (δ (n := 0) 0) 0) (hmap (δ (n := 0) 1) 0)
    (fun k => by cases k using Fin.cases with
      | zero => exact hmap (δ (n := 1) 2) 0
      | succ k => fin_cases k; exact hmap (δ (n := 1) 2) 1)
    (fun k => by cases k using Fin.cases with
      | zero => exact hmap (δ (n := 1) 0) 0
      | succ k => fin_cases k; exact hmap (δ (n := 1) 0) 1)
  intro hzero
  apply h
  have ht : ι.app ⦋2⦌ ((x 2 1 - x 2 0) * (x 2 2 - x 2 1)) =
      (t 2 1 - t 2 0) * (t 2 2 - t 2 1) := by
    exact (map_mul (ι.app ⦋2⦌).hom _ _).trans (congrArg₂ (· * ·)
      (map_sub (ι.app ⦋2⦌).hom _ _) (map_sub (ι.app ⦋2⦌).hom _ _))
  exact ht.trans (eq.symm.trans hzero)

end

/-- Paper: Example I.1.6.4.4, p. 46. On the line a normalized coboundary of a
coordinate gives a one-cocycle with nonzero product on consecutive edges. -/
theorem cup_line_witness :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ) (x : normalizedTerm (common A) 0),
      let a := differential (common A) 0 x
      differential (common A) 1 a = 0 ∧ cup (common A) a.val a.val ≠ 0 := by
  let A := integralLine
  let e : A.obj ≃+* Polynomial ℤ := RingEquiv.refl _
  let V₀ : Finset S := {Polynomial.X}
  have hV : Algebra.adjoin ℤ (V₀ : Set S) = ⊤ := by
    simpa only [V₀, Finset.coe_singleton] using (Polynomial.adjoin_X (R := ℤ))
  let V : generatingSets A.obj := ⟨V₀, hV⟩
  let i := V.val.equivFin ⟨(Polynomial.X : S), Finset.mem_singleton_self _⟩
  let U := stage A V
  let x (n : ℕ) (j : Fin (n+1)) : (finiteCech U).obj ⦋n⦌ :=
    (U.blocks n).polynomial (MvPolynomial.X (finProdFinEquiv (j, i)))
  have hx {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (j : Fin (n+1)) :
      (finiteCech U).map f (x n j) = x m (f.toOrderHom j) :=
    U.blockMap_X f.toOrderHom j i
  obtain ⟨z, hz⟩ := cup_witness_of_coordinates
    (D := common A) (E := finiteCech U) (colimit.ι (stages A) V) x hx
    (common_edge_product_ne_zero A e V i)
  exact ⟨A, e, z, hz⟩


attribute [local instance] HasDerivedCategory.standard

section DeRhamPullback

open KaehlerDifferential

variable {A' B' : Type} [CommRing A'] [CommRing B'] [Algebra A' B']

/-- Cross-ring exterior power of the Kähler map `Ω[A'/ℤ] → Ω[B'/ℤ]`. -/
private def drMapExt (n : ℕ) : ⋀[A']^n (Ω[A'⁄ℤ]) →ₗ[A'] ⋀[B']^n (Ω[B'⁄ℤ]) :=
  exteriorPower.alternatingMapLinearEquiv
    (({ (exteriorPower.ιMulti B' n (M := Ω[B'⁄ℤ])).toMultilinearMap.restrictScalars A' with
        map_eq_zero_of_eq' := fun v _ _ h hij =>
          (exteriorPower.ιMulti B' n).map_eq_zero_of_eq v h hij } :
      Ω[B'⁄ℤ] [⋀^Fin n]→ₗ[A'] ⋀[B']^n (Ω[B'⁄ℤ])).compLinearMap (map ℤ ℤ A' B'))

private theorem drMapExt_ιMulti (n : ℕ) (ω : Fin n → Ω[A'⁄ℤ]) :
    drMapExt n (exteriorPower.ιMulti A' n ω) =
      exteriorPower.ιMulti B' n (fun i => map ℤ ℤ A' B' (ω i)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

private theorem drMapExt_smul_ιMulti_D (n : ℕ) (b : A') (x : Fin n → A') :
    drMapExt n (b • exteriorPower.ιMulti A' n (fun i => D ℤ A' (x i))) =
      algebraMap A' B' b • exteriorPower.ιMulti B' n (fun i => D ℤ B' (algebraMap A' B' (x i))) := by
  rw [map_smul, drMapExt_ιMulti, algebraMap_smul]
  simp only [map_D]

omit [Algebra A' B'] in
private theorem drExt_smul_ιMulti_D {M : Type} [AddCommGroup M] {p : ℕ}
    {f g : ⋀[A']^p (Ω[A'⁄ℤ]) →ₗ[ℤ] M}
    (h : ∀ b : Fin (p + 1) → A',
      f (b 0 • exteriorPower.ιMulti A' p fun i => D ℤ A' (b i.succ)) =
        g (b 0 • exteriorPower.ιMulti A' p fun i => D ℤ A' (b i.succ))) : f = g :=
  LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ) (D ℤ A')
    (span_range_derivation ℤ A') p) (by rintro _ ⟨b, rfl⟩; exact h b)

private theorem drMapExt_d (p : ℕ) (ω : ⋀[A']^p (Ω[A'⁄ℤ])) :
    drMapExt (p + 1) (deRhamDifferential (A := ℤ) p ω) =
      deRhamDifferential (A := ℤ) (B := B') p (drMapExt p ω) := by
  have key : ((drMapExt (A' := A') (B' := B') (p + 1)).restrictScalars ℤ) ∘ₗ
      deRhamDifferential (A := ℤ) (B := A') p =
      deRhamDifferential (A := ℤ) (B := B') p ∘ₗ
        ((drMapExt (A' := A') (B' := B') p).restrictScalars ℤ) := by
    refine drExt_smul_ιMulti_D fun b => ?_
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply]
    rw [deRhamDifferential_smul_ιMulti_D p b, drMapExt_ιMulti, map_smul, drMapExt_ιMulti]
    simp only [map_D]
    simpa only [algebraMap_smul] using
      (deRhamDifferential_smul_ιMulti_D (A := ℤ) (B := B') p fun i => algebraMap A' B' (b i)).symm
  exact LinearMap.congr_fun key ω

variable (A' B') in
/-- The cochain map of integral de Rham complexes induced by `A' → B'`. -/
private def drComplexMap : deRhamComplex ℤ A' ⟶ deRhamComplex ℤ B' :=
  CochainComplex.ofHom (fun p => ModuleCat.ofHom ((drMapExt (A' := A') (B' := B') p).restrictScalars ℤ))
    fun p => by
      ext ω
      simp only [deRhamComplex_d]
      exact drMapExt_d p ω

end DeRhamPullback


/-- Paper: Proposition I.1.7.2.1, p. 50. On standard generators, ordinary
de Rham pullback applies the algebra map to the coefficient and every argument
of a differential. This characterizes the map in all form degrees. -/
theorem exists_deRhamMap {A B : SmoothZ} (f : A ⟶ B) :
    ∃! g : KaehlerDifferential.deRhamComplex ℤ A.obj ⟶ KaehlerDifferential.deRhamComplex ℤ B.obj,
      ∀ n (b : A.obj) (x : Fin n → A.obj),
        g.f n (b • exteriorPower.ιMulti A.obj n (fun i => KaehlerDifferential.D ℤ A.obj (x i))) =
          f.hom.hom b • exteriorPower.ιMulti B.obj n (fun i => KaehlerDifferential.D ℤ B.obj (f.hom.hom (x i))) := by
  let _ : Algebra A.obj B.obj := f.hom.hom.toAlgebra
  refine ⟨drComplexMap A.obj B.obj, fun n b x => drMapExt_smul_ιMulti_D n b x, ?_⟩
  intro g hg
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine drExt_smul_ιMulti_D fun b => ?_
  exact (hg n (b 0) (fun i => b i.succ)).trans
    (drMapExt_smul_ιMulti_D n (b 0) (fun i => b i.succ)).symm

/-- Paper: Proposition I.1.7.2.1, p. 50. Integral de Rham pullback as a cochain map. -/
def deRhamMap {A B : SmoothZ} (f : A ⟶ B) := (exists_deRhamMap f).exists.choose

section

private theorem deRhamMap_spec {A B : SmoothZ} (f : A ⟶ B) (n : ℕ) (b : A.obj) (x : Fin n → A.obj) :
    (deRhamMap f).f n (b • exteriorPower.ιMulti A.obj n (fun i => KaehlerDifferential.D ℤ A.obj (x i))) =
      f.hom.hom b • exteriorPower.ιMulti B.obj n
        (fun i => KaehlerDifferential.D ℤ B.obj (f.hom.hom (x i))) :=
  (exists_deRhamMap f).exists.choose_spec n b x

end

/-- Paper: Proposition I.1.7.2.1, p. 50. On forms generated by differentials,
the chosen map acts on both the coefficient and the arguments. -/
theorem deRhamMap_smul_ιMulti_D {A B : SmoothZ} (f : A ⟶ B) (n : ℕ) (b : A.obj) (x : Fin n → A.obj) :
    (deRhamMap f).f n (b • exteriorPower.ιMulti A.obj n (fun i => KaehlerDifferential.D ℤ A.obj (x i))) =
      f.hom.hom b • exteriorPower.ιMulti B.obj n
        (fun i => KaehlerDifferential.D ℤ B.obj (f.hom.hom (x i))) :=
  deRhamMap_spec f n b x

/-- Paper: Proposition I.1.7.2.1, p. 50. The identity fixes every form. -/
theorem deRhamMap_id (A : SmoothZ) : deRhamMap (𝟙 A) = 𝟙 _ := by
  refine (exists_deRhamMap (𝟙 A)).unique (deRhamMap_spec (𝟙 A)) ?_
  intro n b x
  rfl

/-- Paper: Proposition I.1.7.2.1, p. 50. De Rham pullback composes on the cochain level. -/
theorem deRhamMap_comp {A B C : SmoothZ} (f : A ⟶ B) (g : B ⟶ C) :
    deRhamMap (f ≫ g) = deRhamMap f ≫ deRhamMap g := by
  refine (exists_deRhamMap (f ≫ g)).unique (deRhamMap_spec (f ≫ g)) ?_
  intro n b x
  exact (congrArg (fun y => (deRhamMap g).f n y) (deRhamMap_spec f n b x)).trans
    (deRhamMap_spec g n (f.hom.hom b) (fun i => f.hom.hom (x i)))

/-- Paper: Proposition I.1.7.2.1, p. 50. The integral classical comparison functor. -/
@[expose] def deRham : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ where
  obj A := KaehlerDifferential.deRhamComplex ℤ A.obj
  map := deRhamMap
  map_id := deRhamMap_id
  map_comp := deRhamMap_comp

/-- Paper: Proposition I.1.7.2.1, p. 50. Reduction of the common complex term by term. -/
@[expose] def reduced := cochains ⋙ (ModuleCat.extendScalars completedBaseAug).mapHomologicalComplex (.up ℕ)

section

private theorem completedBaseMap_parameter {P R : Type} [CommRing P] [Algebra S P]
    [CommRing R] [Algebra S R] {U : Presentation P R} {B : CommAlgCat.{0} P}
    (Y : OrderRing U (completed B)) :
    Y.completedBaseMap (algebraMap S Sh h) = parameter Y.HLimit := by
  have hc : AdicCompletion.mapₐ (I := Ideal.span {h}) (I' := Ideal.span {parameter B})
      ((algebraMap P B).comp (algebraMap S P)).toIntAlgHom
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _))))
      (AdicCompletion.of (Ideal.span {h}) S h) = toCompletion B (parameter B) :=
    AdicCompletion.mapₐ_of _ _ h
  have hp : toCompletion B (parameter B) = parameter (completed B) :=
    (toCompletion B).commutes (algebraMap S P h)
  exact congrArg Y.HSystem.of (hc.trans hp)

private theorem coefficient_h_regular {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) :
    Function.Injective ((algebraMap S Sh h) • · : coefficient U → coefficient U) := by
  let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  have hmap := completedBaseMap_parameter Y
  intro x y hxy
  let a : Y.HLimit := x
  let b : Y.HLimit := y
  have hs : Y.completedBaseMap (algebraMap S Sh h) * a =
      Y.completedBaseMap (algebraMap S Sh h) * b := by
    dsimp only at hxy
    rw [Algebra.smul_def, Algebra.smul_def] at hxy
    exact hxy
  exact Y.H_limit_regular ((congrArg (· * a) hmap).symm.trans (hs.trans (congrArg (· * b) hmap)))

end

/-- Paper: Proposition I.1.7.2.1, p. 50. The terms of the common cosimplicial
algebra are h-torsion-free, including after the filtered colimit. -/
theorem common_h_regular (A : SmoothZ) (n : ℕ) :
    Function.Injective ((algebraMap S Sh h) • · : (common A).obj ⦋n⦌ → (common A).obj ⦋n⦌) := by
  let := generatingSets_filtered A
  let F := evaluatedStages A n
  let c : Cocone F := ((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋n⦌).mapCocone
    (colimit.cocone (stages A))
  let hc : IsColimit c := evaluatedStagesColimit A n
  let t := algebraMap S Sh h
  intro x y hxy
  obtain ⟨V, u, rfl⟩ := Concrete.isColimit_exists_rep F hc x
  obtain ⟨W, v, rfl⟩ := Concrete.isColimit_exists_rep F hc y
  have hs : c.ι.app V (t • u) = c.ι.app W (t • v) :=
    ((c.ι.app V).hom.toLinearMap.map_smul t u).trans (hxy.trans ((c.ι.app W).hom.toLinearMap.map_smul t v).symm)
  obtain ⟨Z, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq F hc _ _ hs
  have hscaled : t • (F.map f).hom u = t • (F.map g).hom v :=
    ((F.map f).hom.toLinearMap.map_smul t u).symm.trans (hfg.trans ((F.map g).hom.toLinearMap.map_smul t v))
  exact Concrete.isColimit_rep_eq_of_exists F u v
    ⟨Z, f, g, coefficient_h_regular ((stage A Z).blocks n) hscaled⟩


section

open scoped Pointwise TensorProduct
open HomologicalComplex CochainComplex.DerivedExtensionScalars

private theorem completedBaseAug_fiber :
    Function.Surjective completedBaseAug ∧
      RingHom.ker completedBaseAug = Ideal.span {algebraMap S Sh h} := by
  let I : Ideal S := Ideal.span {h}
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have hker : RingHom.ker ev = I := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact Polynomial.dvd_iff_isRoot.symm
  let L : (S ⧸ I) →+* ℤ := Ideal.Quotient.lift I ev
    (fun p hp => RingHom.mem_ker.mp (hker.symm ▸ hp))
  have hL : Function.Injective L := by
    apply (RingHom.injective_iff_ker_eq_bot L).2
    ext u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    show ev p = 0 ↔ p ∈ I
    exact Iff.of_eq (congrArg (fun J : Ideal S => p ∈ J) hker)
  have haug : completedBaseAug = L.comp (AdicCompletion.evalOneₐ I).toRingHom := rfl
  rw [haug]
  constructor
  · refine fun z => ⟨algebraMap S Sh (Polynomial.C z), ?_⟩
    exact ((congrArg L ((AdicCompletion.evalOneₐ I).commutes (Polynomial.C z))).trans
      (Polynomial.eval_C (x := (1 : ℤ))))
  · rw [RingHom.ker_comp_of_injective _ hL,
      AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton h),
      Ideal.map_span, Set.image_singleton]
    rfl

private theorem completed_parameter_regular : IsRegular (algebraMap S Sh h) := by
  have hh : IsRegular (h : S) := (Polynomial.monic_X_sub_C 1).isRegular
  let : Module.Flat S Sh := AdicCompletion.flat_of_isNoetherian _
  have hm : IsSMulRegular Sh h := Module.Flat.isSMulRegular_of_isRegular hh
  have hm' : Function.Injective (algebraMap S Sh h * ·) := by
    simpa only [IsSMulRegular, Algebra.smul_def] using hm
  exact ⟨hm', fun x y hxy => hm' ((mul_comm _ x).trans (hxy.trans (mul_comm y _)))⟩

private def quotientKerScalarsEquiv {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) :
    (ModuleCat.restrictScalars f).obj (ModuleCat.of T T) ≃ₗ[R] R ⧸ RingHom.ker f :=
  let e := (RingHom.quotientKerEquivOfSurjective hf).symm
  { e.toAddEquiv with
    map_smul' := fun r x => by
      let y : T := x
      show e (f r * y) = r • e y
      rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
      rfl }

private def scalarReductionEquiv {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) (M : ModuleCat.{0} R) :
    (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) ≃ₗ[R]
      M ⧸ (RingHom.ker f • (⊤ : Submodule R M)) :=
  (TensorProduct.congr (quotientKerScalarsEquiv f hf) (LinearEquiv.refl R M)).trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f))

private theorem scalarReductionEquiv_unit {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) (M : ModuleCat.{0} R) (m : M) :
    scalarReductionEquiv f hf M ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m) =
      Submodule.Quotient.mk m := by
  let X := (ModuleCat.restrictScalars f).obj (ModuleCat.of T T)
  let one : X := (1 : T)
  let e : X ≃ₗ[R] R ⧸ RingHom.ker f := quotientKerScalarsEquiv f hf
  have h₁ : e one = 1 := map_one (RingHom.quotientKerEquivOfSurjective hf).symm
  have he := TensorProduct.congr_tmul e (LinearEquiv.refl R M) one m
  rw [h₁, LinearEquiv.refl_apply] at he
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  show (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f))
    (TensorProduct.congr e (LinearEquiv.refl R M) (one ⊗ₜ[R] m)) = _
  exact (congrArg (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f)) he).trans
    (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker f) m)

private def scalarReductionSequence {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (r : R) (hf : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {r}) (P : CochainComplex (ModuleCat.{0} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  let unit := (ModuleCat.extendRestrictScalarsAdj f).unit
  let π : P ⟶ (((ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f).mapHomologicalComplex
      (ComplexShape.up ℤ))).obj P :=
    { f := fun n => unit.app (P.X n)
      comm' := fun i j _ => (unit.naturality (P.d i j)).symm }
  ShortComplex.mk (r • 𝟙 P) π (by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (scalarReductionEquiv f hf (P.X n)).injective
    show scalarReductionEquiv f hf (P.X n) (unit.app (P.X n) (r • x)) =
      scalarReductionEquiv f hf (P.X n) 0
    rw [map_zero, scalarReductionEquiv_unit, Submodule.Quotient.mk_eq_zero,
      hk, Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mem_pointwise_smul x r ⊤ trivial)

private theorem scalarReductionSequence_exact {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (r : R) (hf : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {r}) (P : CochainComplex (ModuleCat.{0} R) ℤ)
    (hP : ∀ n, IsSMulRegular (P.X n) r) : (scalarReductionSequence f r hf hk P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let M := P.X n
  let unit := (ModuleCat.extendRestrictScalarsAdj f).unit.app M
  let e := scalarReductionEquiv f hf M
  let s := (scalarReductionSequence f r hf hk P).map (HomologicalComplex.eval _ _ n)
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hunit : unit x = 0 := hx
    have hx' : (x : M) ∈ RingHom.ker f • (⊤ : Submodule R M) :=
      (Submodule.Quotient.mk_eq_zero _).mp
        ((scalarReductionEquiv_unit f hf M x).symm.trans ((congrArg e hunit).trans (map_zero e)))
    rw [hk, Submodule.ideal_span_singleton_smul] at hx'
    obtain ⟨y, -, hy⟩ := hx'
    exact ⟨y, hy⟩
  · exact (ModuleCat.mono_iff_injective s.f).2 (hP n)
  · refine (ModuleCat.epi_iff_surjective s.g).2 fun y => ?_
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
    exact ⟨x, e.injective ((scalarReductionEquiv_unit f hf M x).trans hx)⟩

private theorem extendScalars_quasiIso_of_regular {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (r : R) (hf : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {r}) {P Q : CochainComplex (ModuleCat.{0} R) ℤ}
    (q : P ⟶ Q) [QuasiIso q] (hP : ∀ n, IsSMulRegular (P.X n) r)
    (hQ : ∀ n, IsSMulRegular (Q.X n) r) :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map q) := by
  let P' := scalarReductionSequence f r hf hk P
  let Q' := scalarReductionSequence f r hf hk Q
  let E := (ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let φ : P' ⟶ Q' :=
    { τ₁ := q
      τ₂ := q
      τ₃ := E.map q
      comm₁₂ := by
        show q ≫ (r • 𝟙 Q) = (r • 𝟙 P) ≫ q
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext n : 1
        exact ((ModuleCat.extendRestrictScalarsAdj f).unit.naturality (q.f n)).symm }
  let hp := scalarReductionSequence_exact f r hf hk P hP
  let hq := scalarReductionSequence_exact f r hf hk Q hQ
  have hι : IsIso (DerivedCategory.Q.map q) := inferInstance
  have he : QuasiIso (E.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map hp hq φ)
      (DerivedCategory.triangleOfSES_distinguished hp)
      (DerivedCategory.triangleOfSES_distinguished hq) hι hι)
  let b := Functor.mapHomologicalComplexCompIso
    (Iso.refl (ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f)) (ComplexShape.up ℤ)
  let H := (ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
  let B := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
  have hconj : QuasiIso (b.hom.app P ≫ E.map q) := inferInstance
  rw [← b.hom.naturality] at hconj
  have hmap : QuasiIso (H.map (B.map q)) := (quasiIso_iff_comp_right _ _).mp hconj
  exact (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars f)).mp hmap

private theorem comparison_app_isIso_of_regular
    (Q : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (hQ : ∀ n, IsSMulRegular (Q.X n) (algebraMap S Sh h)) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} completedBaseAug).comparison.app Q) := by
  let D := totalDerivedExtensionScalars.{0,0,0} completedBaseAug
  let t := algebraMap S Sh h
  obtain ⟨P, q, hK, hflat, hq, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution Q
  have hP (n : ℤ) : IsSMulRegular (P.X n) t :=
    let := hflat n
    Module.Flat.isSMulRegular_of_isRegular completed_parameter_regular
  let := hq
  let := D.comparison_isIso_of_kFlat P hK
  have hbase := completedBaseAug_fiber
  have hred := extendScalars_quasiIso_of_regular completedBaseAug t hbase.1 hbase.2 q hP hQ
  have hmap : IsIso ((extensionOfScalarsComplexGeneral completedBaseAug).map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hred
  have hQmap : IsIso ((DerivedCategory.Q ⋙ D.functor).map q) :=
    D.functor.map_isIso (DerivedCategory.Q.map q)
  have hcomp : IsIso ((DerivedCategory.Q ⋙ D.functor).map q ≫ D.comparison.app Q) := by
    rw [D.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map q) _

private theorem cochains_extend_regular (A : SmoothZ) (n : ℤ) :
    IsSMulRegular (((cochains.obj A).extend ComplexShape.embeddingUpNat).X n) (algebraMap S Sh h) := by
  by_cases hn : ∃ k : ℕ, ComplexShape.embeddingUpNat.f k = n
  · obtain ⟨k, hk⟩ := hn
    let e := ((cochains.obj A).extendXIso ComplexShape.embeddingUpNat hk).toLinearEquiv
    have hinj : IsSMulRegular ((cochains.obj A).X k) (algebraMap S Sh h) := by
      intro x y hxy
      exact Subtype.ext (common_h_regular A k (congrArg Subtype.val hxy))
    intro x y hxy
    apply e.injective
    apply hinj
    simpa only [map_smul] using congrArg e hxy
  · have hzero := (cochains.obj A).isZero_extend_X ComplexShape.embeddingUpNat n
      (fun k hk => hn ⟨k, hk⟩)
    have := ModuleCat.isZero_iff_subsingleton.mp hzero
    exact fun _ _ _ => Subsingleton.elim _ _

end

/-- Paper: Proposition I.1.7.2.1, p. 50. Degreewise reduction represents derived
extension of scalars to ℤ naturally on all smooth algebras, in D(ℤ). -/
theorem derived_reduction :
    let Qh := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙ DerivedCategory.Q
    let Qz := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ) ⋙ DerivedCategory.Q
    let tensorZ := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
      completedBaseAug).functor
    Nonempty (cochains ⋙ Qh ⋙ tensorZ ≅ reduced ⋙ Qz) := by
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
    completedBaseAug
  let e := ComplexShape.embeddingUpNat
  let H := e.extendFunctor (ModuleCat.{0} Sh)
  let E := ModuleCat.extendScalars completedBaseAug
  let α := Functor.whiskerLeft (cochains ⋙ H) D.comparison
  let : ∀ A : SmoothZ, IsIso (α.app A) := fun A =>
    comparison_app_isIso_of_regular _ (cochains_extend_regular A)
  let : IsIso α := NatIso.isIso_of_isIso_app α
  let β : H ⋙ E.mapHomologicalComplex (.up ℤ) ≅
      (E.mapHomologicalComplex (.up ℕ)) ⋙ e.extendFunctor (ModuleCat.{0} ℤ) :=
    NatIso.ofComponents (fun K => (HomologicalComplex.mapHomologicalComplexExtendIso E K e).symm)
      (fun f => HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality E _ f e)
  exact ⟨asIso α ≪≫ Functor.isoWhiskerLeft cochains (Functor.isoWhiskerRight β DerivedCategory.Q)⟩


section

open HomologicalComplex

local notation "baseChange" => Functor.mapHomologicalComplex (ModuleCat.extendScalars completedBaseAug)
  (ComplexShape.up ℕ)

private theorem finite_extend_regular {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (n : ℤ) :
    IsSMulRegular (((normalize (finiteCech U)).extend ComplexShape.embeddingUpNat).X n)
      (algebraMap S Sh h) := by
  let K := normalize (finiteCech U)
  by_cases hn : ∃ k : ℕ, ComplexShape.embeddingUpNat.f k = n
  · obtain ⟨k, hk⟩ := hn
    let e := (K.extendXIso ComplexShape.embeddingUpNat hk).toLinearEquiv
    have hinj : IsSMulRegular (K.X k) (algebraMap S Sh h) := by
      intro x y hxy
      exact Subtype.ext (coefficient_h_regular (U.blocks k) (congrArg Subtype.val hxy))
    intro x y hxy
    apply e.injective
    apply hinj
    simpa only [map_smul] using congrArg e hxy
  · have hzero := K.isZero_extend_X ComplexShape.embeddingUpNat n (fun k hk => hn ⟨k, hk⟩)
    have := ModuleCat.isZero_iff_subsingleton.mp hzero
    exact fun _ _ _ => Subsingleton.elim _ _

/-- Paper: Proposition I.1.7.2.1, p. 50. A quasi-isomorphic stage inclusion
remains a quasi-isomorphism after ordinary reduction by the parameter. -/
theorem quasiIso_reducedStage (A : SmoothZ) (V : generatingSets A.obj)
    (hι : QuasiIso (normalizeMap (colimit.ι (stages A) V))) :
    QuasiIso ((baseChange).map (normalizeMap (colimit.ι (stages A) V))) := by
  let e := ComplexShape.embeddingUpNat
  let q := normalizeMap (colimit.ι (stages A) V)
  let F := ModuleCat.extendScalars.{0,0,0} completedBaseAug
  have : QuasiIso (extendMap q e) := (quasiIso_extendMap_iff q e).mpr hι
  have hq := extendScalars_quasiIso_of_regular completedBaseAug (algebraMap S Sh h)
    completedBaseAug_fiber.1 completedBaseAug_fiber.2 (extendMap q e)
    (finite_extend_regular (stage A V)) (cochains_extend_regular A)
  apply (quasiIso_extendMap_iff _ e).mp
  exact (quasiIso_iff_of_arrow_mk_iso ((F.mapHomologicalComplex (.up ℤ)).map (extendMap q e))
    (extendMap ((baseChange).map q) e) (Arrow.isoMk
    (mapHomologicalComplexExtendIso F _ e).symm (mapHomologicalComplexExtendIso F _ e).symm
      (mapHomologicalComplexExtendIso_inv_naturality F _ q e).symm)).mp hq

end


section

open scoped Pointwise TensorProduct

private theorem coefficient_scalar_ne_one {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ψ : R →+* ℚ) (hψ : ψ (algebraMap S R h) = 0)
    (x : coefficient U) : (algebraMap S Sh h) • x ≠ 1 := by
  let P := MvPolynomial (Fin e) S
  let B := U.toAmbient.Bf U.J
  let D := completed B
  let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  have ha : U.a ^ 1 ≤ RingHom.ker (ψ.comp U.ε.toRingHom) := by
    rw [pow_one, Presentation.a]
    apply sup_le
    · intro p hp
      show ψ (U.ε p) = 0
      rw [show U.ε p = 0 from hp, map_zero]
    · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      show ψ (U.ε (algebraMap S P h)) = 0
      rw [AlgHom.commutes, hψ]
  let eval := Ideal.Quotient.lift (U.a ^ 1) (ψ.comp U.ε.toRingHom)
    (fun p hp => RingHom.mem_ker.mp (ha hp))
  let χ : U.toPresentation.T 1 →ₐ[ℚ] ℚ := AlgHom.liftEquiv ℤ ℚ _ ℚ eval.toIntAlgHom
  let p₃ : Y.HLimit →+* D ⧸ Y.HSystem.level 3 :=
    (Pi.evalRingHom (fun n => D ⧸ Y.HSystem.level n) 3).comp Y.HSystem.limit.subtype
  let pτ := Ideal.Quotient.lift (Y.HSystem.level 3) (Y.tau 1) (fun a ha => by
    have hg : a ∈ Y.G 1 := Y.H_three_le_G 1 ha
    have hF : a ∈ Y.F 1 := Submodule.smul_le_self_of_tower _ _ hg
    exact hF)
  have hparam : pτ (p₃ (parameter Y.HLimit)) = 0 := by
    show Y.tau 1 (algebraMap P D (algebraMap S P h)) = 0
    rw [Y.tau_coeff]
    have hh : Ideal.Quotient.mk (U.a ^ 1) (algebraMap S P h) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Presentation.a]
      exact (show Ideal.span {algebraMap S P h} ≤ U.J ⊔ _ from le_sup_right)
        (Ideal.mem_span_singleton_self _)
    let inc : (P ⧸ U.a ^ 1) →+* U.toPresentation.T 1 :=
      Algebra.TensorProduct.includeRight.toRingHom
    exact (congrArg inc hh).trans (map_zero inc)
  let q := pτ.comp p₃
  intro hx
  let x' : Y.HLimit := x
  have hx' : Y.completedBaseMap (algebraMap S Sh h) * x' = 1 := by
    rw [Algebra.smul_def] at hx
    exact hx
  have hq := congrArg q hx'
  rw [completedBaseMap_parameter Y, map_mul, map_one] at hq
  have hzero : q (parameter Y.HLimit) = 0 := hparam
  rw [hzero, zero_mul] at hq
  exact zero_ne_one ((map_zero χ).symm.trans ((congrArg χ hq).trans (map_one χ)))

private theorem common_scalar_ne_one (A : SmoothZ) (e : A.obj ≃+* Polynomial ℤ)
    (z : (common A).obj ⦋0⦌) : (algebraMap S Sh h) • z ≠ 1 := by
  let := generatingSets_filtered A
  let F := evaluatedStages A 0
  let c : Cocone F := ((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋0⦌).mapCocone
    (colimit.cocone (stages A))
  let hc : IsColimit c := evaluatedStagesColimit A 0
  let t := algebraMap S Sh h
  obtain ⟨V, x, rfl⟩ := Concrete.isColimit_exists_rep F hc z
  intro hz
  have hrep : c.ι.app V (t • x) = c.ι.app V (1 : F.obj V) :=
    ((c.ι.app V).hom.toLinearMap.map_smul t x).trans (hz.trans (map_one (c.ι.app V).hom).symm)
  obtain ⟨W, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq F hc _ _ hrep
  have he : t • (F.map f).hom x = 1 :=
    ((F.map f).hom.toLinearMap.map_smul t x).symm.trans (hfg.trans (map_one (F.map g).hom))
  obtain ⟨ψ, hψ⟩ := rationalLinePoint A e
  exact coefficient_scalar_ne_one ((stage A W).blocks 0) ψ hψ _ he

private theorem homology_zero_nonzero_of_cycle (K : CochainComplex (ModuleCat.{0} ℤ) ℕ)
    (x : K.X 0) (hx : x ≠ 0) (hcycle : K.d 0 1 x = 0) : ¬ IsZero (K.homology 0) := by
  let a := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (K.X 0) x)
  have ha : a ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simpa only [a, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero, LinearMap.zero_apply] using hcycle
  have hnext : (ComplexShape.up ℕ).next 0 = 1 := by simp
  let z := K.liftCycles a 1 hnext ha
  intro hz
  have hz' : IsZero (K.cycles 0) := hz.of_iso (asIso (K.homologyπ 0))
  have hza : z ≫ K.iCycles 0 = a := K.liftCycles_i a 1 hnext ha
  have h0 : z = 0 := hz'.eq_of_tgt _ _
  rw [h0, zero_comp] at hza
  have ha₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hza.symm) (1 : ℤ)
  exact hx (by
    simpa only [a, ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.toSpanSingleton_apply_one,
      LinearMap.zero_apply] using ha₁)

private theorem reduced_line_homology_nonzero (A : SmoothZ) (e : A.obj ≃+* Polynomial ℤ) :
    ¬ IsZero ((reduced.obj A).homology 0) := by
  let K := cochains.obj A
  let u : K.X 0 := ⟨1, Submodule.mem_top⟩
  let α := (ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit
  let xu : (reduced.obj A).X 0 := α.app (K.X 0) u
  have hx : xu ≠ 0 := by
    intro hz
    let q := scalarReductionEquiv completedBaseAug completedBaseAug_fiber.1 (K.X 0)
    have hzero : q (α.app (K.X 0) u) = 0 :=
      (congrArg q (show α.app (K.X 0) u = 0 from hz)).trans (map_zero q)
    have hu : u ∈ RingHom.ker completedBaseAug • (⊤ : Submodule Sh (K.X 0)) :=
      (Submodule.Quotient.mk_eq_zero _).mp
        ((scalarReductionEquiv_unit completedBaseAug completedBaseAug_fiber.1 _ u).symm.trans hzero)
    rw [completedBaseAug_fiber.2, Submodule.ideal_span_singleton_smul] at hu
    obtain ⟨v, -, hv⟩ := hu
    exact common_scalar_ne_one A e v.val (congrArg Subtype.val hv)
  have hu : K.d 0 1 u = 0 := by
    have hd := CochainComplex.of_d (fun n => ModuleCat.of Sh (normalizedTerm (common A) n))
      (fun n => ModuleCat.ofHom (differential (common A) n))
      0
    rw [show K.d 0 1 = _ from hd]
    apply Subtype.ext
    show (differential (common A) 0 u).val = (0 : (common A).obj ⦋1⦌)
    rw [differential_val' (common A) 0 u, Fin.sum_univ_two]
    norm_num only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul, u]
    exact (congrArg₂ (fun a b => a + -b) (map_one ((common A).map (δ (n := 0) 0)).hom)
      (map_one ((common A).map (δ (n := 0) 1)).hom)).trans (add_neg_cancel 1)
  have hxu : (reduced.obj A).d 0 1 xu = 0 := by
    have eα := ConcreteCategory.congr_hom (α.naturality (K.d 0 1)) u
    exact eα.symm.trans ((congrArg (fun w => α.app (K.X 1) w) hu).trans
      (map_zero (α.app (K.X 1)).hom))
  exact homology_zero_nonzero_of_cycle _ xu hx hxu

end

/-- Paper: Proposition I.1.7.2.1, p. 50. On the integral line, differentiation
of the coordinate is nonzero in the classical comparison diagram. -/
theorem reduction_line_witness :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ) (x : (deRham.obj A).X 0),
      (deRham.obj A).d 0 1 x ≠ 0 ∧ (deRham.map (𝟙 A)).f 0 x = x ∧
      ¬ IsZero ((reduced.obj A).homology 0) := by
  let A := integralLine
  let x : (deRham.obj A).X 0 :=
    (Polynomial.X : S) • exteriorPower.ιMulti S 0 (fun _ => KaehlerDifferential.D ℤ S Polynomial.X)
  refine ⟨A, RingEquiv.refl _, x, ?_, ?_, reduced_line_homology_nonzero A (RingEquiv.refl _)⟩
  · have hx := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := ℤ) (B := S) 0
      (fun _ => Polynomial.X)
    intro hzero
    have hg : exteriorPower.ιMulti S 1 (fun _ => KaehlerDifferential.D ℤ S Polynomial.X) = 0 :=
      hx.symm.trans hzero
    have hD := congrArg (exteriorPower.oneEquiv S (KaehlerDifferential ℤ S)) hg
    rw [exteriorPower.oneEquiv_ιMulti, map_zero] at hD
    have hp := congrArg (Polynomial.derivative' (R := ℤ)).liftKaehlerDifferential hD
    have hderiv : (Polynomial.derivative' (R := ℤ)) Polynomial.X = 1 := Polynomial.derivative_X
    exact one_ne_zero (by simpa only [Derivation.liftKaehlerDifferential_comp_D,
      hderiv, map_zero] using hp)
  · exact ConcreteCategory.congr_hom (congrArg (fun f => f.f 0) (deRhamMap_id A)) x


end Masullo.ADII.Affine
