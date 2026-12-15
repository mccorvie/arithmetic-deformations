module

public import Masullo.PartII.Chapter3.Crystals.Parameters
public import Masullo.GeneralBases.Sec3
import Masullo.PartII.Chapter3.Relative.MixedDiagonal_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2. The two independent sets of diagonal positions in (4.2.1). -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y : Scheme.{u}}
local notation "A₀" => A ⧸ G.I
variable (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (f : X ⟶ Y) (N : Normalization G)

namespace RelativeDiagonal

attribute [local instance] HasDerivedCategory.standard

section Totalization
variable {B J : Type u} [CommRing B] [Category.{u} J]

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The simplicial replacement for the derived
limit of a diagram of coefficient rings. In degree n a cochain assigns a value
at the last vertex of every composable n-string. Its differential omits one
vertex at a time, using the final arrow for the last face. -/
structure LimitCochains (D : J ⥤ CommAlgCat.{u} B) where
  complex : CochainComplex (ModuleCat.{u} B) ℤ
  negative (j : ℤ) : j < 0 → IsZero (complex.X j)
  evaluate (n : ℕ) : complex.X (n : ℤ) ≃ₗ[B]
    (∀ σ : Fin (n+1) ⥤ J, D.obj (σ.obj (Fin.last n)))
  differential (n : ℕ) (x : complex.X (n : ℤ)) (σ : Fin (n+2) ⥤ J) :
    evaluate (n+1) ((complex.d _ _) x) σ = ∑ j : Fin (n+2),
      let θ := (SimplexCategory.δ (n := n) j).toOrderHom
      (-1 : ℤ) ^ j.val • D.map (σ.map (homOfLE (Fin.le_last (θ (Fin.last n)))))
        (evaluate n x (θ.monotone.functor ⋙ σ))

  computes :
    let V := D ⋙ forget₂ _ (AlgCat B) ⋙ forget₂ _ (ModuleCat.{u} B)
    ∃ I : InjectiveResolution V, Nonempty (DerivedCategory.Q.obj complex ≅
      DerivedCategory.Q.obj (((lim (J := J) (C := ModuleCat.{u} B)).mapHomologicalComplex _).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat)))

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The product cochains exist for each small
index diagram. -/
theorem limitCochains_exists (D : J ⥤ CommAlgCat.{u} B) : Nonempty (LimitCochains D) := by
  let V := D ⋙ forget₂ _ (AlgCat B) ⋙ forget₂ _ (ModuleCat.{u} B)
  let e := ComplexShape.embeddingUpNat
  let K := Roos.complexFunctor.obj V
  let cast : ∀ n : ℕ, Roos.Cochains V n ≃ₗ[B] (∀ σ : Fin (n+1) ⥤ J, D.obj (σ.obj (Fin.last n))) :=
    fun n =>
      { toFun x := x
        invFun x := x
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        left_inv _ := rfl
        right_inv _ := rfl }
  let ev : ∀ n : ℕ, (K.extend e).X (n : ℤ) ≃ₗ[B]
      (∀ σ : Fin (n+1) ⥤ J, D.obj (σ.obj (Fin.last n))) :=
    fun n => (K.extendXIso e (rfl : e.f n = (n : ℤ))).toLinearEquiv ≪≫ₗ cast n
  refine ⟨{ complex := K.extend e
            negative := fun j hj => Roos.isZero_extend_X_neg K j hj
            evaluate := ev
            differential := fun n x σ => ?_
            computes := Roos.exists_injectiveResolution_roos_iso V }⟩
  have hd := K.extend_d_eq e (i' := (n : ℤ)) (j' := ((n + 1 : ℕ) : ℤ)) (i := n) (j := n + 1)
    rfl rfl
  have key : ev (n + 1) (((K.extend e).d (n : ℤ) ((n + 1 : ℕ) : ℤ)).hom x) =
      Roos.dₗ V n ((K.extendXIso e (rfl : e.f n = (n : ℤ))).hom.hom x) := by
    rw [hd]
    change (K.extendXIso e _).hom.hom ((K.extendXIso e _).inv.hom
      ((K.d n (n + 1)).hom ((K.extendXIso e _).hom.hom x))) = _
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  refine ((congrFun key σ).trans (Roos.dₗ_apply V n _ σ)).trans ?_
  exact Finset.sum_congr rfl fun j _ => rfl

end Totalization

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Use all affine source charts contained in
the inverse image of the chosen base open, with the refinements of §3. -/
@[expose] def above (C : DiagonalChart g) : ObjectProperty (DiagonalChart (f ≫ g)) :=
  fun W => W.U ≤ f ⁻¹ᵁ C.U

variable {g f}
local notation:max "Tests " C:arg => (ObjectProperty.FullSubcategory (above g f C)) × SimplexCategory
variable (C : DiagonalChart g) (a : SimplexCategory)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Base variables are indexed by [a] × V
and fibre variables by [b] × Q. Disjoint union keeps coincident sections in
different blocks as independent polynomial variables. -/
@[expose] def Variables (i : Tests C) : Type u :=
  (Fin (a.len + 1) × C.V) ⊕ (Fin (i.2.len + 1) × i.1.obj.V)

local notation "Poly" i => MvPolynomial (Variables C a i) A

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Evaluate base variables by pullback and
restriction, and fibre variables by evaluation on the source chart. -/
def evalVariable (i : Tests C) : Variables C a i → Γ(X, i.1.obj.U) :=
  Sum.elim (fun v => f.appLE C.U i.1.obj.U i.1.property v.2.val) (fun w => w.2.val)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The kernel of the joint evaluation into
the residue ring is the ideal defining the mixed immersion. -/
@[expose] def mixedKernel (i : Tests C) : Ideal (Poly i) :=
  RingHom.ker (MvPolynomial.eval₂Hom
    ((openScalars (f ≫ g) i.1.obj.U).comp (Ideal.Quotient.mk G.I)) (evalVariable C a i))

section
open TauCeti

private def pullLambda {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (L : PreLambdaStructure S) : PreLambdaStructure R where
  lambda n x := e.symm (L.lambda n (e x))
  lambda_zero x := by rw [L.lambda_zero, map_one]
  lambda_one x := by rw [L.lambda_one, e.symm_apply_apply]
  lambda_add n x y := by rw [map_add, L.lambda_add, map_sum]; simp only [map_mul]

private def pullLambdaHom {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (L : PreLambdaStructure S) : PreLambdaHom (pullLambda e L) L where
  toRingHom := e.toRingHom
  map_lambda' _ _ := e.apply_symm_apply _

private def pullLambdaAlgebra {P Q : Type*} [CommRing P] [CommRing Q]
    [Algebra A P] [Algebra A Q] (e : P ≃ₐ[A] Q) (L : LambdaAlgebra G Q) :
    LambdaAlgebra G P where
  lambda := pullLambda e.toRingEquiv L.lambda
  special := L.special.of_injective (pullLambdaHom e.toRingEquiv L.lambda) e.injective
  map_lambda n x := by
    apply e.injective
    change e (e.symm (L.lambda.lambda n (e (algebraMap A P x)))) =
      e (algebraMap A P (G.lambda.lambda n x))
    rw [e.apply_symm_apply, e.commutes, L.map_lambda, e.commutes]

private theorem pullLambdaAlgebra_rename {σ τ : Type*} (e : σ ≃ τ)
    (L : LambdaAlgebra G (MvPolynomial τ A))
    (hL : ∀ (k : ℕ+) (j : τ), L.lambda.adams k.val (MvPolynomial.X j) =
      MvPolynomial.X j ^ k.val)
    (k : ℕ+) (j : σ) :
    (pullLambdaAlgebra (MvPolynomial.renameEquiv A e) L).lambda.adams k.val (MvPolynomial.X j) =
      MvPolynomial.X j ^ k.val := by
  let E := MvPolynomial.renameEquiv A e
  apply E.injective
  calc
    _ = L.lambda.adams k.val (E (MvPolynomial.X j)) :=
      (pullLambdaHom E.toRingEquiv L.lambda).map_adams _ _
    _ = _ := by
      simp only [E, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hL, map_pow]

private theorem polynomialToric_exists {σ : Type*} [Fintype σ] (N : Normalization G) :
    ∃! L : LambdaAlgebra G (MvPolynomial σ A), ∀ (k : ℕ+) (j : σ),
      L.lambda.adams k.val (MvPolynomial.X j) = MvPolynomial.X j ^ k.val := by
  classical
  by_cases h : Nonempty σ
  · let := h
    let r : ℕ+ := ⟨Fintype.card σ, Fintype.card_pos⟩
    let e : σ ≃ Fin r.val := Fintype.equivFin σ
    obtain ⟨L, hL, hu⟩ := Toric.lambdaAlgebra_exists r N
    have hL' (k : ℕ+) (j : Fin r.val) := hL k.val k.ne_zero j
    refine ⟨pullLambdaAlgebra (MvPolynomial.renameEquiv A e) L,
      pullLambdaAlgebra_rename e L hL', fun M hM => ?_⟩
    have he : pullLambdaAlgebra (MvPolynomial.renameEquiv A e.symm) M = L :=
      hu _ fun k hk j => pullLambdaAlgebra_rename e.symm M hM ⟨k, Nat.pos_of_ne_zero hk⟩ j
    rw [← he]
    apply (LambdaAlgebra.eq_iff _ _ _).mpr
    apply PreLambdaStructure.ext
    funext n x
    change M.lambda.lambda n x =
      (MvPolynomial.renameEquiv A e).symm
        ((MvPolynomial.renameEquiv A e.symm).symm
          (M.lambda.lambda n ((MvPolynomial.renameEquiv A e.symm) ((MvPolynomial.renameEquiv A e) x))))
    rw [← MvPolynomial.renameEquiv_symm, AlgEquiv.symm_apply_apply, AlgEquiv.symm_symm,
      AlgEquiv.symm_apply_apply]
  · let : IsEmpty σ := not_nonempty_iff.mp h
    let L : LambdaAlgebra G A := ⟨G.lambda, G.special, fun _ _ => rfl⟩
    let E := MvPolynomial.isEmptyAlgEquiv (R := A) (σ := σ)
    refine ⟨pullLambdaAlgebra E L, fun _ j => isEmptyElim j, fun M _ => ?_⟩
    apply (LambdaAlgebra.eq_iff _ _ _).mpr
    apply PreLambdaStructure.ext
    funext n x
    obtain ⟨y, rfl⟩ := E.symm.surjective x
    have hy : E.symm y = algebraMap A (MvPolynomial σ A) y :=
      MvPolynomial.isEmptyAlgEquiv_symm_apply A y
    rw [hy, M.map_lambda, (pullLambdaAlgebra E L).map_lambda]

end

/-- Paper: Complete Definition II.3.5.2.1, p. 187. All the mixed polynomial variables have
toric Adams operations over the given lambda base. -/
theorem toricLambda_exists (i : Tests C) (_N : Normalization G) :
    ∃! L : LambdaAlgebra G (Poly i), ∀ (k : ℕ+) (v : Variables C a i),
      L.lambda.adams k.val (MvPolynomial.X v) = MvPolynomial.X v ^ k.val := by
  classical
  let : Fintype (Variables C a i) :=
    inferInstanceAs (Fintype ((Fin (a.len + 1) × C.V) ⊕ (Fin (i.2.len + 1) × i.1.obj.V)))
  exact polynomialToric_exists _N

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The I-adically completed fraction algebra
on the kernel of the joint presentation, with its polynomial structure map. -/
def mixedEnvelope (i : Tests C) : CommAlgCat.{u} (Poly i) :=
  N.envelope (toricLambda_exists C a i N).exists.choose (mixedKernel C a i)

local notation "Env" i => mixedEnvelope N C a i

section

private theorem adicEval_ker {R : Type*} [CommRing R] {J : Ideal R} (hJ : J.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ J n).toRingHom =
      (J ^ n).map (algebraMap R (AdicCompletion J R)) := by
  ext x
  have he : AdicCompletion.evalₐ J n x = 0 ↔ AdicCompletion.eval J R n x = 0 := by
    change (Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (J ^ n)))
      (AdicCompletion.eval J R n x) = 0 ↔ _
    exact map_eq_zero_iff _ (AlgEquiv.injective _)
  rw [RingHom.mem_ker]
  change AdicCompletion.evalₐ J n x = 0 ↔ _
  rw [he, ← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hJ,
    Ideal.smul_top_eq_map]
  rfl

private theorem fractionHom_ext {B R : Type*} [CommRing B] [CommRing R]
    {S : Submonoid B} {F : Subalgebra B (Localization S)} {s t : F →+* R}
    (h : s.comp (algebraMap B F) = t.comp (algebraMap B F))
    (hreg : ∀ b : S, IsLeftRegular (t (algebraMap B F b.val))) : s = t := by
  ext x
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj S (x : Localization S)
  have hx : x * algebraMap B F b.val = algebraMap B F a := Subtype.ext hab
  apply hreg b
  calc
    _ = s (x * algebraMap B F b.val) := by
      have hb : s (algebraMap B F b.val) = t (algebraMap B F b.val) :=
        RingHom.congr_fun h b.val
      rw [map_mul, hb, mul_comm]
    _ = t (x * algebraMap B F b.val) := by rw [hx]; exact RingHom.congr_fun h a
    _ = _ := by rw [map_mul, mul_comm]

private theorem adicHom_ext {R T : Type*} [CommRing R] [CommRing T]
    {J : Ideal R} (hJ : J.FG) (n : ℕ) {s t : AdicCompletion J R →+* T}
    (hs : (J ^ n).map (algebraMap R (AdicCompletion J R)) ≤ RingHom.ker s)
    (ht : (J ^ n).map (algebraMap R (AdicCompletion J R)) ≤ RingHom.ker t)
    (h : s.comp (algebraMap R _) = t.comp (algebraMap R _)) : s = t := by
  ext x
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)
  have hm : x - AdicCompletion.of J R b ∈ RingHom.ker (AdicCompletion.evalₐ J n).toRingHom := by
    rw [RingHom.mem_ker]
    change AdicCompletion.evalₐ J n (x - AdicCompletion.of J R b) = 0
    rw [map_sub, AdicCompletion.evalₐ_of, hb, sub_self]
  rw [adicEval_ker hJ n] at hm
  have hzero (v : AdicCompletion J R →+* T)
      (hv : (J ^ n).map (algebraMap R (AdicCompletion J R)) ≤ RingHom.ker v) :
      v x = v (AdicCompletion.of J R b) := by
    have hv' := RingHom.mem_ker.mp (hv hm)
    rw [map_sub, sub_eq_zero] at hv'
    exact hv'
  exact (hzero s hs).trans ((RingHom.congr_fun h b).trans (hzero t ht).symm)

private theorem jetExtension {P R : Type*} [CommRing P] [CommRing R] [Algebra A P]
    (L : LambdaAlgebra G P) (K : Ideal P) (q : P →+* R) (r : ℕ)
    (hq : (G.I.map (algebraMap A P)) ^ r ≤ RingHom.ker q)
    (hu : ∀ s : N.allDenoms P, IsUnit (q s.val)) :
    ∃! t : N.envelope L K →+* R, t.comp (algebraMap P (N.envelope L K)) = q := by
  let F := N.fractions L K
  let J := N.fractionIdeal L K
  change ∃! t : AdicCompletion J F →+* R, t.comp (algebraMap P (AdicCompletion J F)) = q
  let j : F →+* AdicCompletion J F := algebraMap F _
  let b : F →+* R := (IsLocalization.lift (M := N.allDenoms P) hu).comp F.val.toRingHom
  have hb : b.comp (algebraMap P F) = q := RingHom.ext (IsLocalization.lift_eq hu)
  have hj : j.comp (algebraMap P F) = algebraMap P (AdicCompletion J F) :=
    (IsScalarTower.algebraMap_eq P F (AdicCompletion J F)).symm
  have hann (g : F →+* R) (hg : g.comp (algebraMap P F) = q) : J ^ r ≤ RingHom.ker g := by
    rw [show J = (G.I.map (algebraMap A P)).map (algebraMap P F) from rfl, ← Ideal.map_pow,
      Ideal.map_le_iff_le_comap, RingHom.comap_ker, hg]
    exact hq
  have hb0 : ∀ x ∈ J ^ r, b x = 0 := fun _ hx => RingHom.mem_ker.mp (hann b hb hx)
  let t : AdicCompletion J F →+* R :=
    (Ideal.Quotient.lift (J ^ r) b hb0).comp (AdicCompletion.evalₐ J r).toRingHom
  have ht : t.comp j = b := by
    ext x
    change Ideal.Quotient.lift (J ^ r) b hb0 (AdicCompletion.evalₐ J r (j x)) = b x
    rw [show AdicCompletion.evalₐ J r (j x) = Ideal.Quotient.mk (J ^ r) x from
      AdicCompletion.evalₐ_of J r x, Ideal.Quotient.lift_mk]
  have htP : t.comp (algebraMap P (AdicCompletion J F)) = q := by
    rw [← hj, ← RingHom.comp_assoc, ht, hb]
  refine ⟨t, htP, fun s hs => ?_⟩
  have hsF : (s.comp j).comp (algebraMap P F) = q := by rw [RingHom.comp_assoc, hj, hs]
  have hst : s.comp j = t.comp j := by
    rw [ht]
    exact fractionHom_ext (hsF.trans hb.symm) fun z =>
      (RingHom.congr_fun hb z.val).symm ▸ (hu z).isRegular.left
  have hJ : J.FG := (G.locallyPrincipal.fg.map _).map _
  apply adicHom_ext hJ r _ _ hst
  · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    exact hann _ hsF
  · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, ht]
    exact hann _ hb

private theorem rationalJet_units {P : Type*} [CommRing P] [Algebra A P]
    {K : Ideal P} (hK : G.I.map (algebraMap A P) ≤ K) (r : ℕ) (s : N.allDenoms P) :
    IsUnit ((Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom
      (Ideal.Quotient.mk (K ^ r) s.val)) := by
  let R := ℚ ⊗[ℤ] (P ⧸ K ^ r)
  let q : P →+* R := Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _)
  let b := q.comp (algebraMap A P)
  have hz : (G.I.map (algebraMap A P)) ^ r ≤ RingHom.ker q := fun x hx => by
    change q x = 0
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_right_mono hK r hx),
      map_zero]
  have hi (k : ℤ) (hk : k ≠ 0) : IsUnit (k : R) := by
    rw [← map_intCast (algebraMap ℚ R)]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)).map _
  have hu : N.denoms ≤ (IsUnit.submonoid R).comap b.toMonoidHom := by
    rw [Normalization.denoms]
    refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
    · rintro _ ⟨k, hk, rfl⟩
      change IsUnit (b (k : A))
      rw [map_intCast]
      exact hi k (mem_nonZeroDivisors_iff_ne_zero.mp hk)
    · rintro _ ⟨⟨p, j⟩, rfl⟩
      have he : N.denom p j - (p.val : A) ∈ G.I := by
        rw [Normalization.denom]
        induction j with
        | zero =>
          exact Ideal.Quotient.eq.mp ((N.residue p).trans (map_natCast _ _).symm)
        | succ j ih =>
          rw [Function.iterate_succ_apply', ← map_natCast (G.phi p), ← map_sub]
          exact Ideal.map_le_iff_le_comap.mp (N.adams_I p.val p.property.ne_zero) ih
      have hn : IsNilpotent (b (N.denom p j - (p.val : A))) := by
        refine ⟨r, ?_⟩
        rw [← map_pow, RingHom.comp_apply, map_pow]
        exact hz (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ he) _)
      have hp : IsUnit (p.val : R) := by
        simpa only [Int.cast_natCast] using hi (p.val : ℤ)
          (Int.ofNat_ne_zero.mpr p.property.ne_zero)
      have hunit := hn.isUnit_add_left_of_commute hp (Commute.all _ _)
      rw [map_sub, map_natCast, add_sub_cancel] at hunit
      exact hunit
  obtain ⟨x, hx, h⟩ := s.property
  change IsUnit (q s.val)
  rw [← h]
  exact hu hx

end

/-- Paper: Complete Definition II.3.5.2.1, p. 187. At factorial order r the fraction algebra
maps to the rational r-jet of the full mixed immersion. -/
theorem mixedJet_exists (i : Tests C) (r : ℕ+) :
    let P := Poly i
    let E := Env i
    let K := mixedKernel C a i
    ∃! t : E →+* ℚ ⊗[ℤ] (P ⧸ K ^ r.val), t.comp (algebraMap P E) =
      Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _) := by
  dsimp only
  have hK : G.I.map (algebraMap A (Poly i)) ≤ mixedKernel C a i := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mixedKernel, RingHom.mem_ker, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  apply jetExtension N _ _ _ r.val ?_ (rationalJet_units N hK r.val)
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_right_mono hK _ hx), map_zero]

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The (m,r) quotient kills I^m and the
rational order kernel multiplied by the deformed factorial ideal. -/
def mixedPrecision (i : Tests C) (m r : ℕ+) : Ideal (Env i) :=
  let φ := (algebraMap (Poly i) (Env i)).comp (algebraMap A (Poly i))
  (G.I ^ m.val).map φ ⊔ (factorialIdeal G r.val).map φ *
    RingHom.ker (mixedJet_exists N C a i r).exists.choose

/-- Interface for the mixed precision ideal. Its two summands control
base reduction and the weighted kernel of the rational jet, respectively. -/
theorem mixedPrecision_def (i : Tests C) (m r : ℕ+) :
    mixedPrecision N C a i m r =
      let φ := (algebraMap (Poly i) (Env i)).comp (algebraMap A (Poly i))
      (G.I ^ m.val).map φ ⊔ (factorialIdeal G r.val).map φ *
        RingHom.ker (mixedJet_exists N C a i r).exists.choose := by
  rfl

section

private def polynomialJetMap {P Q : Type*} [CommRing P] [CommRing Q]
    {K : Ideal P} {H : Ideal Q} (s : P →+* Q) (hs : K ≤ H.comap s) :
    ℚ ⊗[ℤ] (P ⧸ K) →+* ℚ ⊗[ℤ] (Q ⧸ H) :=
  (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ)
    (Ideal.quotientMapₐ H s.toIntAlgHom hs)).toRingHom

private theorem polynomialJetMap_comp {P Q : Type*} [CommRing P] [CommRing Q]
    {K : Ideal P} {H : Ideal Q} (s : P →+* Q) (hs : K ≤ H.comap s) :
    (polynomialJetMap s hs).comp (Algebra.TensorProduct.includeRight.toRingHom.comp
      (Ideal.Quotient.mk K)) =
    (Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk H)).comp s := by
  ext x
  simp only [polynomialJetMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]
  rfl

end

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Increasing either precision shrinks the
mixed coefficient ideal. -/
theorem mixedPrecision_le (i : Tests C) {m m' r r' : ℕ+} (hm : m ≤ m') (hr : r ≤ r') :
    mixedPrecision N C a i m' r' ≤ mixedPrecision N C a i m r := by
  let K := mixedKernel C a i
  let q := polynomialJetMap (RingHom.id (Poly i))
    (show K ^ r'.val ≤ (K ^ r.val).comap (RingHom.id _) from Ideal.pow_le_pow_right hr)
  let j (n : ℕ+) := (mixedJet_exists N C a i n).exists.choose
  have hj (n : ℕ+) : (j n).comp (algebraMap (Poly i) (Env i)) =
      Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (K ^ n.val)) :=
    (mixedJet_exists N C a i n).exists.choose_spec
  have hq : q.comp (j r') = j r := by
    apply (mixedJet_exists N C a i r).unique _ (hj r)
    rw [RingHom.comp_assoc, hj]
    exact (polynomialJetMap_comp _ _).trans (RingHom.comp_id _)
  have hker : RingHom.ker (j r') ≤ RingHom.ker (j r) := by
    intro x hx
    rw [← hq, RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  exact sup_le_sup (Ideal.map_mono (Ideal.pow_le_pow_right hm))
    (mul_le_mul' (Ideal.map_mono (factorialIdeal_antitone N hr)) hker)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The cofinal positive diagonal of the
two precision indices, taken separately at each pair of simplicial degrees. -/
@[expose] def mixedSystem (i : Tests C) : System (Env i) where
  level k := mixedPrecision N C a i k.succPNat k.succPNat
  anti := fun _ _ h => mixedPrecision_le N C a i (Nat.succPNat_mono h) (Nat.succPNat_mono h)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The factorially completed mixed chart ring. -/
def MixedRing (i : Tests C) : Type u := (mixedSystem N C a i).limit

instance instMixedRingSec4b (i : Tests C) : CommRing (MixedRing N C a i) :=
  inferInstanceAs (CommRing (mixedSystem N C a i).limit)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. A completed coefficient is a compatible
family in the quotients by the mixed precision ideals. -/
def mixedResidues (i : Tests C) : MixedRing N C a i ≃+* (mixedSystem N C a i).limit :=
  RingEquiv.refl _

section Substitutions
variable {P Q E E' : Type u} [CommRing P] [CommRing Q] [CommRing E] [CommRing E']

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map of completions is induced at
each precision by a map of fraction envelopes extending the specified
polynomial substitution. -/
@[expose] def ExtendsSubstitution (s : P →+* Q) (p : P →+* E) (q : Q →+* E')
    (F : System E) (H : System E') (φ : F.limit →+* H.limit) : Prop :=
  ∃ t : E →+* E', t.comp p = q.comp s ∧
    ∃ h : ∀ n, F.level n ≤ (H.level n).comap t, φ = F.map H t id monotone_id h

end Substitutions

section
open TauCeti

variable {P Q : Type u} [CommRing P] [CommRing Q] [Algebra A P] [Algebra A Q]
variable {L : LambdaAlgebra G P} {M : LambdaAlgebra G Q} {K : Ideal P} {H : Ideal Q}
variable (s : P →ₐ[A] Q)

private theorem allDenoms_le_comap : N.allDenoms P ≤ (N.allDenoms Q).comap s.toRingHom := by
  rintro _ ⟨d, hd, rfl⟩
  show s (algebraMap A P d) ∈ N.allDenoms Q
  rw [s.commutes]
  exact ⟨d, hd, rfl⟩

private theorem primeDenoms_le_comap (p : Nat.Primes) :
    N.primeDenoms P p ≤ (N.primeDenoms Q p).comap s.toRingHom := by
  rw [Normalization.primeDenoms]
  refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_natCast]
    exact (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms Q p) (Submonoid.mem_powers _)
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      s.commutes]
    exact (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms Q p)
      (Submonoid.subset_closure ⟨j, rfl⟩)

private def localizationMap : Localization (N.allDenoms P) →+* Localization (N.allDenoms Q) :=
  IsLocalization.map _ s.toRingHom (allDenoms_le_comap N s)

private def primeLocalizationMap (p : Nat.Primes) :
    Localization (N.primeDenoms P p) →+* Localization (N.primeDenoms Q p) :=
  IsLocalization.map _ s.toRingHom (primeDenoms_le_comap N s p)

private theorem primeLocalizationMap_delta (p : Nat.Primes)
    (had : ∀ x, s (L.lambda.adams p.val x) = M.lambda.adams p.val (s x))
    (z : Localization (N.primeDenoms P p)) :
    primeLocalizationMap N s p ((N.localizedDelta L p).delta z) =
      (N.localizedDelta M p).delta (primeLocalizationMap N s p z) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let _ := N.localizedDelta L p
  let _ := N.localizedDelta M p
  have hp : IsUnit (p.val : Localization (N.primeDenoms Q p)) := by
    rw [← map_natCast (algebraMap Q (Localization (N.primeDenoms Q p)))]
    exact IsLocalization.map_units (M := N.primeDenoms Q p) _
      ⟨_, (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms Q p) (Submonoid.mem_powers _)⟩
  apply ((DeltaRing.isDeltaMap_iff_comp_frobenius hp.isRegular
    (primeLocalizationMap N s p)).mpr ?_).map_delta
  apply IsLocalization.ringHom_ext (N.primeDenoms P p)
  refine RingHom.ext fun x => ?_
  have hL (x : P) :
      @DeltaRing.frobenius p.val (Localization (N.primeDenoms P p)) _ _
        (N.localizedDelta L p) (algebraMap P _ x) =
      algebraMap P (Localization (N.primeDenoms P p)) (L.lambda.adams p.val x) :=
    by rw [DeltaRing.frobenius_apply]
       exact ((N.existsUnique_localizedDelta L p).exists.choose_spec x).symm
  have hM (x : Q) :
      @DeltaRing.frobenius p.val (Localization (N.primeDenoms Q p)) _ _
        (N.localizedDelta M p) (algebraMap Q _ x) =
      algebraMap Q (Localization (N.primeDenoms Q p)) (M.lambda.adams p.val x) :=
    by rw [DeltaRing.frobenius_apply]
       exact ((N.existsUnique_localizedDelta M p).exists.choose_spec x).symm
  simp only [RingHom.comp_apply, primeLocalizationMap]
  rw [hL, IsLocalization.map_eq (primeDenoms_le_comap N s p),
    IsLocalization.map_eq (primeDenoms_le_comap N s p), hM]
  exact congrArg (algebraMap Q _) (had x)

private theorem primeLocalizationMap_fraction (p : Nat.Primes)
    (had : ∀ x, s (L.lambda.adams p.val x) = M.lambda.adams p.val (s x)) (x : P) :
    primeLocalizationMap N s p (N.fraction L p x) = N.fraction M p (s x) := by
  let d (R : Type u) [CommRing R] [Algebra A R] : N.primeDenoms R p :=
    ⟨algebraMap A R (N.d p), (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms R p)
      (Submonoid.subset_closure ⟨0, rfl⟩)⟩
  have h (R : Type u) [CommRing R] [Algebra A R] (T : LambdaAlgebra G R) (y : R) :
      N.fraction T p y = IsLocalization.mk' (Localization (N.primeDenoms R p))
        (T.lambda.adams p.val y) (d R) := by rw [Normalization.fraction, Localization.mk_eq_mk']
  rw [h P L x, h Q M (s x), primeLocalizationMap, IsLocalization.map_mk']
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, had]
  congr 1
  apply Subtype.ext
  exact s.commutes _

private theorem primeLocalizationMap_mem (p : Nat.Primes)
    (had : ∀ x, s (L.lambda.adams p.val x) = M.lambda.adams p.val (s x))
    (hs : K ≤ H.comap s.toRingHom) {z} (hz : z ∈ N.primeFractions L K p) :
    primeLocalizationMap N s p z ∈ N.primeFractions M H p := by
  rw [Normalization.primeFractions] at hz ⊢
  rw [Algebra.mem_sInf]
  rintro B ⟨hB, hδ⟩
  let v := primeLocalizationMap N s p
  let T : Subalgebra P (Localization (N.primeDenoms P p)) :=
    { B.toSubring.comap v with
      algebraMap_mem' := fun x => by
        show v (algebraMap P _ x) ∈ B
        rw [show v (algebraMap P _ x) = algebraMap Q _ (s x) from
          IsLocalization.map_eq (primeDenoms_le_comap N s p) x]
        exact B.algebraMap_mem (s x) }
  have hT : T ∈ {B | (∀ x ∈ K, N.fraction L p x ∈ B) ∧
      ∀ z ∈ B, (N.localizedDelta L p).delta z ∈ B} := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · show v (N.fraction L p x) ∈ B
      rw [primeLocalizationMap_fraction N s p had x]
      exact hB (s x) (hs hx)
    · show v ((N.localizedDelta L p).delta y) ∈ B
      rw [primeLocalizationMap_delta N s p had y]
      exact hδ _ hy
  exact (sInf_le hT) hz

private theorem localizationMap_mem
    (had : ∀ (p : Nat.Primes) x, s (L.lambda.adams p.val x) = M.lambda.adams p.val (s x))
    (hs : K ≤ H.comap s.toRingHom) {z} (hz : z ∈ N.fractions L K) :
    localizationMap N s z ∈ N.fractions M H := by
  let T : Subalgebra P (Localization (N.allDenoms P)) :=
    { (N.fractions M H).toSubring.comap (localizationMap N s) with
      algebraMap_mem' := fun x => by
        show localizationMap N s (algebraMap P _ x) ∈ N.fractions M H
        rw [localizationMap, IsLocalization.map_eq (allDenoms_le_comap N s)]
        exact (N.fractions M H).algebraMap_mem (s x) }
  have hT : N.fractions L K ≤ T := by
    rw [Normalization.fractions]
    refine Algebra.adjoin_le ?_
    intro y hy
    obtain ⟨p, w, hw, rfl⟩ := Set.mem_iUnion.mp hy
    have hc : (localizationMap N s).comp (N.includeLocalization p) =
        (N.includeLocalization p).comp (primeLocalizationMap N s p) := by
      apply IsLocalization.ringHom_ext (N.primeDenoms P p)
      ext x
      simp only [RingHom.comp_apply, localizationMap, Normalization.includeLocalization,
        primeLocalizationMap]
      rw [IsLocalization.map_eq (g := RingHom.id P) (N.primeDenoms_le p),
        IsLocalization.map_eq (allDenoms_le_comap N s),
        IsLocalization.map_eq (primeDenoms_le_comap N s p),
        IsLocalization.map_eq (g := RingHom.id Q) (N.primeDenoms_le p)]
      rfl
    show localizationMap N s (N.includeLocalization p w) ∈ N.fractions M H
    rw [show localizationMap N s (N.includeLocalization p w) =
      N.includeLocalization p (primeLocalizationMap N s p w) from RingHom.congr_fun hc w]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨p, primeLocalizationMap N s p w, primeLocalizationMap_mem N s p (had p) hs hw, rfl⟩)
  exact hT hz

private def fractionMap
    (had : ∀ (p : Nat.Primes) x, s (L.lambda.adams p.val x) = M.lambda.adams p.val (s x))
    (hs : K ≤ H.comap s.toRingHom) : N.fractions L K →+* N.fractions M H where
  toFun z := ⟨localizationMap N s z.val, localizationMap_mem N s had hs z.property⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' x y := Subtype.ext (map_mul (localizationMap N s) x.val y.val)
  map_add' x y := Subtype.ext (map_add (localizationMap N s) x.val y.val)

private theorem fractionMap_polynomial
    (had : ∀ (p : Nat.Primes) x, s (L.lambda.adams p.val x) = M.lambda.adams p.val (s x))
    (hs : K ≤ H.comap s.toRingHom) (x : P) :
    fractionMap N s had hs (algebraMap P (N.fractions L K) x) =
      algebraMap Q (N.fractions M H) (s x) :=
  Subtype.ext (IsLocalization.map_eq (allDenoms_le_comap N s) x)

end

section

private theorem adic_factor {R : Type*} [CommRing R] (J : Ideal R) {m n : ℕ} (hmn : m ≤ n)
    (x : AdicCompletion J R) :
    Ideal.Quotient.factorPow J hmn (AdicCompletion.evalₐ J n x) = AdicCompletion.evalₐ J m x := by
  induction x using AdicCompletion.induction_on with
  | _ x =>
    simpa only [AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk] using
      AdicCompletion.Ideal.mk_eq_mk J hmn x

private theorem adicMap_pow {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    (s : R →+* T) (hs : J.map s ≤ H) (n : ℕ) : J ^ n ≤ (H ^ n).comap s := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono hs n

private theorem adicMap_compat {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    (s : R →+* T) (hs : J.map s ≤ H) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow H hmn).comp
      ((Ideal.quotientMap _ s (adicMap_pow s hs n)).comp (AdicCompletion.evalₐ J n).toRingHom) =
    (Ideal.quotientMap _ s (adicMap_pow s hs m)).comp (AdicCompletion.evalₐ J m).toRingHom := by
  ext x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)
  have hb := adic_factor J hmn x
  rw [← ha, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk] at hb
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← ha, ← hb,
    Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]

private def adicMap {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    (s : R →+* T) (hs : J.map s ≤ H) : AdicCompletion J R →+* AdicCompletion H T :=
  AdicCompletion.liftRingHom H
    (fun n => (Ideal.quotientMap _ s (adicMap_pow s hs n)).comp (AdicCompletion.evalₐ J n).toRingHom)
    (adicMap_compat s hs)

private theorem adicMap_eval {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    (s : R →+* T) (hs : J.map s ≤ H) (n : ℕ) (x : AdicCompletion J R) :
    AdicCompletion.evalₐ H n (adicMap s hs x) =
      Ideal.quotientMap (H ^ n) s (adicMap_pow s hs n) (AdicCompletion.evalₐ J n x) :=
  AdicCompletion.evalₐ_liftRingHom H _ (adicMap_compat s hs) n x

private theorem adicMap_of {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    (s : R →+* T) (hs : J.map s ≤ H) (x : R) :
    adicMap s hs (AdicCompletion.of J R x) = AdicCompletion.of H T (s x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [adicMap_eval, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]

private theorem adicMap_leftInverse {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    {s : R →+* T} {t : T →+* R} (hs : J.map s ≤ H) (ht : H.map t ≤ J)
    (h : Function.LeftInverse t s) : Function.LeftInverse (adicMap t ht) (adicMap s hs) := by
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [adicMap_eval, adicMap_eval]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, h a]

variable {P Q : Type u} [CommRing P] [CommRing Q] [Algebra A P] [Algebra A Q]
variable {L : LambdaAlgebra G P} {M : LambdaAlgebra G Q} {K : Ideal P} {H : Ideal Q}
variable (s : P →ₐ[A] Q)

private theorem fractionIdeal_map_le
    (had : ∀ (p : Nat.Primes) x, s (L.lambda.adams p.val x) = M.lambda.adams p.val (s x))
    (hs : K ≤ H.comap s.toRingHom) :
    (N.fractionIdeal L K).map (fractionMap N s had hs) ≤ N.fractionIdeal M H := by
  simp only [Normalization.fractionIdeal, Ideal.map_map]
  have hc : (fractionMap N s had hs).comp ((algebraMap P (N.fractions L K)).comp (algebraMap A P)) =
      (algebraMap Q (N.fractions M H)).comp (algebraMap A Q) := by
    ext x
    simp only [RingHom.comp_apply, fractionMap_polynomial, s.commutes]
  rw [hc]

private def envelopeSubstitution
    (had : ∀ (p : Nat.Primes) x, s (L.lambda.adams p.val x) = M.lambda.adams p.val (s x))
    (hs : K ≤ H.comap s.toRingHom) : N.envelope L K →+* N.envelope M H :=
  adicMap (fractionMap N s had hs) (fractionIdeal_map_le N s had hs)

private theorem envelopeSubstitution_polynomial
    (had : ∀ (p : Nat.Primes) x, s (L.lambda.adams p.val x) = M.lambda.adams p.val (s x))
    (hs : K ≤ H.comap s.toRingHom) :
    (envelopeSubstitution N s had hs).comp (algebraMap P (N.envelope L K)) =
      (algebraMap Q (N.envelope M H)).comp s.toRingHom := by
  ext x
  exact (adicMap_of _ (fractionIdeal_map_le N s had hs) (algebraMap P (N.fractions L K) x)).trans
    (congrArg (AdicCompletion.of _ _) (fractionMap_polynomial N s had hs x))

end

section
open TauCeti

variable {σ τ : Type u}
variable {L : LambdaAlgebra G (MvPolynomial σ A)} {M : LambdaAlgebra G (MvPolynomial τ A)}
variable {K : Ideal (MvPolynomial σ A)} {H : Ideal (MvPolynomial τ A)}

private theorem rename_adams (s : σ → τ)
    (hL : ∀ (r : ℕ+) x, L.lambda.adams r.val (MvPolynomial.X x) = MvPolynomial.X x ^ r.val)
    (hM : ∀ (r : ℕ+) x, M.lambda.adams r.val (MvPolynomial.X x) = MvPolynomial.X x ^ r.val)
    (p : Nat.Primes) (x : MvPolynomial σ A) :
    MvPolynomial.rename s (L.lambda.adams p.val x) = M.lambda.adams p.val (MvPolynomial.rename s x) := by
  let s' := MvPolynomial.rename (R := A) s
  let p' : ℕ+ := ⟨p.val, p.property.pos⟩
  let b {S : Type u} [CommRing S] [Algebra A S] (T : LambdaAlgebra G S) :
      PreLambdaHom G.lambda T.lambda :=
    ⟨algebraMap A S, fun n x => (T.map_lambda n x).symm⟩
  have h : s'.toRingHom.comp (L.special.adamsRingHom p.property.ne_zero) =
      (M.special.adamsRingHom p.property.ne_zero).comp s'.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have h₁ := (b L).map_adams p.val a
      have h₂ := (b M).map_adams p.val a
      change algebraMap A _ (G.lambda.adams p.val a) =
        L.lambda.adams p.val (algebraMap A _ a) at h₁
      change algebraMap A _ (G.lambda.adams p.val a) =
        M.lambda.adams p.val (algebraMap A _ a) at h₂
      simp only [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
        L.special.coe_adamsRingHom, M.special.coe_adamsRingHom, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, s'.commutes, ← h₁, ← h₂]
    · intro i
      simp only [RingHom.comp_apply, L.special.coe_adamsRingHom, M.special.coe_adamsRingHom,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, s', MvPolynomial.rename_X]
      change MvPolynomial.rename s (L.lambda.adams p'.val (MvPolynomial.X i)) =
        M.lambda.adams p'.val (MvPolynomial.X (s i))
      rw [hL, hM, map_pow, MvPolynomial.rename_X]
  simpa only [RingHom.comp_apply, L.special.coe_adamsRingHom, M.special.coe_adamsRingHom,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using RingHom.congr_fun h x


private def renameEnvelope (s : σ → τ)
    (hL : ∀ (r : ℕ+) x, L.lambda.adams r.val (MvPolynomial.X x) = MvPolynomial.X x ^ r.val)
    (hM : ∀ (r : ℕ+) x, M.lambda.adams r.val (MvPolynomial.X x) = MvPolynomial.X x ^ r.val)
    (hs : K ≤ H.comap (MvPolynomial.rename (R := A) s).toRingHom) :
    N.envelope L K →+* N.envelope M H :=
  envelopeSubstitution N (MvPolynomial.rename (R := A) s) (rename_adams s hL hM) hs

private theorem renameEnvelope_polynomial (s : σ → τ)
    (hL : ∀ (r : ℕ+) x, L.lambda.adams r.val (MvPolynomial.X x) = MvPolynomial.X x ^ r.val)
    (hM : ∀ (r : ℕ+) x, M.lambda.adams r.val (MvPolynomial.X x) = MvPolynomial.X x ^ r.val)
    (hs : K ≤ H.comap (MvPolynomial.rename (R := A) s).toRingHom) :
    (renameEnvelope N s hL hM hs).comp (algebraMap _ (N.envelope L K)) =
      (algebraMap _ (N.envelope M H)).comp (MvPolynomial.rename (R := A) s).toRingHom :=
  envelopeSubstitution_polynomial N _ _ _

private theorem renameEnvelope_leftInverse (s : σ → τ) (t : τ → σ)
    (hL : ∀ (r : ℕ+) x, L.lambda.adams r.val (MvPolynomial.X x) = MvPolynomial.X x ^ r.val)
    (hM : ∀ (r : ℕ+) x, M.lambda.adams r.val (MvPolynomial.X x) = MvPolynomial.X x ^ r.val)
    (hs : K ≤ H.comap (MvPolynomial.rename (R := A) s).toRingHom)
    (ht : H ≤ K.comap (MvPolynomial.rename (R := A) t).toRingHom) (hst : Function.LeftInverse t s) :
    Function.LeftInverse (renameEnvelope N t hM hL ht) (renameEnvelope N s hL hM hs) := by
  refine adicMap_leftInverse (fractionIdeal_map_le N _ _ hs) (fractionIdeal_map_le N _ _ ht) ?_
  intro x
  apply Subtype.ext
  let S := N.allDenoms (MvPolynomial σ A)
  have hc : (localizationMap N (MvPolynomial.rename (R := A) t)).comp
        (localizationMap N (MvPolynomial.rename (R := A) s)) = RingHom.id (Localization S) := by
    apply IsLocalization.ringHom_ext S
    refine RingHom.ext fun y => ?_
    simp only [RingHom.comp_apply, localizationMap]
    rw [IsLocalization.map_eq (allDenoms_le_comap N _), IsLocalization.map_eq (allDenoms_le_comap N _)]
    change algebraMap (MvPolynomial σ A) (Localization S)
      (MvPolynomial.rename t (MvPolynomial.rename s y)) = algebraMap (MvPolynomial σ A) (Localization S) y
    rw [MvPolynomial.rename_rename, show t ∘ s = id from funext hst, MvPolynomial.rename_id_apply]
  exact RingHom.congr_fun hc x.val

end

section

private theorem rename_le_kernel {B R S : Type*} [CommRing B] [CommRing R] [CommRing S]
    {σ τ : Type*} (s : σ → τ) (c : B →+* R) (d : B →+* S) (x : σ → R) (y : τ → S)
    (b : R →+* S) (hc : d = b.comp c) (hx : y ∘ s = b ∘ x) :
    RingHom.ker (MvPolynomial.eval₂Hom c x) ≤
      (RingHom.ker (MvPolynomial.eval₂Hom d y)).comap (MvPolynomial.rename s).toRingHom := by
  intro p hp
  change MvPolynomial.eval₂Hom d y (MvPolynomial.rename s p) = 0
  rw [MvPolynomial.eval₂Hom_rename, hc, hx]
  change MvPolynomial.eval₂Hom (b.comp c) (fun j => b (x j)) p = 0
  rw [← MvPolynomial.comp_eval₂Hom, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]

private theorem openScalars_pullback (i : Tests C) :
    openScalars (f ≫ g) i.1.obj.U = (f.appLE C.U i.1.obj.U i.1.property).hom.comp (openScalars g C.U) := by
  let A' := Spec (CommRingCat.of A₀)
  have hg : g.appLE (⊤ : A'.Opens) C.U le_top =
      g.appTop ≫ Y.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op := rfl
  have hfg : (f ≫ g).appLE (⊤ : A'.Opens) i.1.obj.U le_top =
      (f ≫ g).appTop ≫ X.presheaf.map (homOfLE (le_top : i.1.obj.U ≤ ⊤)).op := rfl
  have h := Scheme.Hom.appLE_comp_appLE f g (⊤ : A'.Opens) C.U i.1.obj.U le_top i.1.property
  rw [hg, hfg] at h
  have h' := congrArg (fun t => ((Scheme.ΓSpecIso (CommRingCat.of A₀)).inv ≫ t).hom) h
  simpa only [openScalars, Category.assoc, CommRingCat.hom_comp, RingHom.comp_assoc] using h'.symm

private theorem mixed_retract (i : Tests C) :
    ∃ (D : DiagonalChart (f ≫ g)) (b : ℕ)
      (s : Variables C a i → Fin (b + 1) × D.V) (t : Fin (b + 1) × D.V → Variables C a i),
      Function.LeftInverse t s ∧
      mixedKernel C a i ≤ (D.kernel b).comap (MvPolynomial.rename s).toRingHom ∧
      D.kernel b ≤ (mixedKernel C a i).comap (MvPolynomial.rename t).toRingHom := by
  classical
  let W := i.1.obj
  let σ := (Fin (a.len + 1) × C.V) ⊕ (Fin (i.2.len + 1) × W.V)
  let : Fintype σ := inferInstanceAs (Fintype
    ((Fin (a.len + 1) × C.V) ⊕ (Fin (i.2.len + 1) × W.V)))
  let ev : σ → Γ(X, W.U) := evalVariable C a i
  let V : Finset Γ(X, W.U) := Finset.univ.image ev
  let incl (z : W.V) : V := ⟨z.val, Finset.mem_image.mpr ⟨.inr (0, z), Finset.mem_univ _, rfl⟩⟩
  let D : DiagonalChart (f ≫ g) :=
    ⟨W.U, W.affine, V, fun x => by
      obtain ⟨p, hp⟩ := W.generates x
      refine ⟨MvPolynomial.rename incl p, ?_⟩
      rw [MvPolynomial.eval₂Hom_rename]
      exact hp⟩
  let b := Fintype.card σ
  let E : σ ≃ Fin b := Fintype.equivFin σ
  let s (x : σ) : Fin (b + 1) × D.V :=
    ((E x).castSucc, ⟨ev x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
  have hs : Function.Injective s := fun x y h => E.injective
    (Fin.ext (congrArg (fun p : Fin (b + 1) × D.V => p.1.val) h))
  have hsurj (z : D.V) : ∃ v, ev v = z.val := by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp z.property
    exact ⟨v, hv⟩
  let t (z : Fin (b + 1) × D.V) := if h : ∃ x, s x = z then h.choose else (hsurj z.2).choose
  have hst (x : σ) : t (s x) = x := by
    have h : ∃ y, s y = s x := ⟨x, rfl⟩
    exact (dite_eq_left h).trans (hs h.choose_spec)
  have ht (z : Fin (b + 1) × D.V) : ev (t z) = z.2.val := by
    by_cases h : ∃ x, s x = z
    · exact (congrArg ev (dite_eq_left h)).trans
        (congrArg (fun w : Fin (b + 1) × D.V => w.2.val) h.choose_spec)
    · exact (congrArg ev (dite_eq_right h)).trans (hsurj z.2).choose_spec
  let c := (openScalars (f ≫ g) W.U).comp (Ideal.Quotient.mk G.I)
  exact ⟨D, b, s, t, hst,
    rename_le_kernel s c c ev (fun z => z.2.val) (RingHom.id _) rfl rfl,
    rename_le_kernel t c c (fun z => z.2.val) ev (RingHom.id _) rfl (funext ht)⟩

end

section

private theorem adicHom_ext_over {R T : Type*} [CommRing R] [CommRing T]
    (b : A →+* R) (c : A →+* T) {J : Ideal R} {H : Ideal T}
    (hJ : J = G.I.map b) (hH : H = G.I.map c)
    {s t : AdicCompletion J R →+* AdicCompletion H T}
    (hs : (s.comp (algebraMap R _)).comp b = (algebraMap T _).comp c)
    (ht : (t.comp (algebraMap R _)).comp b = (algebraMap T _).comp c)
    (hst : s.comp (algebraMap R _) = t.comp (algebraMap R _)) : s = t := by
  let e (n : ℕ) := (AdicCompletion.evalₐ H n).toRingHom
  have hk (n : ℕ) (z : AdicCompletion J R →+* AdicCompletion H T)
      (hz : (z.comp (algebraMap R _)).comp b = (algebraMap T _).comp c) :
      (J ^ n).map (algebraMap R _) ≤ RingHom.ker ((e n).comp z) := by
    have hp : J ^ n = (G.I ^ n).map b := hJ ▸ (Ideal.map_pow _ _ n).symm
    have hp' : H ^ n = (G.I ^ n).map c := hH ▸ (Ideal.map_pow _ _ n).symm
    calc
      (J ^ n).map (algebraMap R _) = (G.I ^ n).map ((algebraMap R _).comp b) := by
        rw [← Ideal.map_map, ← hp]
      _ ≤ RingHom.ker ((e n).comp z) := by
        have hh : ((e n).comp z).comp ((algebraMap R _).comp b) =
            (e n).comp ((algebraMap T _).comp c) := by
          rw [← hz]
          simp only [RingHom.comp_assoc]
        rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hh,
          ← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap, ← Ideal.map_map, ← hp']
        exact le_of_eq (adicEval_ker (hH.symm ▸ G.locallyPrincipal.fg.map c) n).symm
  refine RingHom.ext fun x => AdicCompletion.ext_evalₐ (I := H) fun n => ?_
  have hh : (e n).comp s = (e n).comp t := by
    apply adicHom_ext (hJ.symm ▸ G.locallyPrincipal.fg.map b) n (hk n s hs) (hk n t ht)
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hst]
  exact RingHom.congr_fun hh x

private theorem envelopeHom_ext_of_regular {P Q : Type u} [CommRing P] [CommRing Q]
    [Algebra A P] [Algebra A Q] {L : LambdaAlgebra G P} {M : LambdaAlgebra G Q}
    {K : Ideal P} {H : Ideal Q} (v : P →ₐ[A] Q)
    {s t : N.envelope L K →+* N.envelope M H}
    (hs : s.comp (algebraMap P (N.envelope L K)) = (algebraMap Q (N.envelope M H)).comp v.toRingHom)
    (ht : t.comp (algebraMap P (N.envelope L K)) = (algebraMap Q (N.envelope M H)).comp v.toRingHom)
    (hreg : ∀ d ∈ N.denoms, IsLeftRegular (algebraMap Q (N.envelope M H) (algebraMap A Q d))) :
    s = t := by
  let F := N.fractions L K
  let T := N.fractions M H
  let J := N.fractionIdeal L K
  let H' := N.fractionIdeal M H
  let b := (algebraMap P F).comp (algebraMap A P)
  let c := (algebraMap Q T).comp (algebraMap A Q)
  let s' : AdicCompletion J F →+* AdicCompletion H' T := s
  let t' : AdicCompletion J F →+* AdicCompletion H' T := t
  let j : F →+* AdicCompletion J F := algebraMap F _
  let k : T →+* AdicCompletion H' T := algebraMap T _
  let p : P →+* AdicCompletion J F := algebraMap P (N.envelope L K)
  let q : Q →+* AdicCompletion H' T := algebraMap Q (N.envelope M H)
  have hp : j.comp (algebraMap P F) = p := (IsScalarTower.algebraMap_eq P F (AdicCompletion J F)).symm
  have hq : k.comp (algebraMap Q T) = q := (IsScalarTower.algebraMap_eq Q T (AdicCompletion H' T)).symm
  have hcoef (z : AdicCompletion J F →+* AdicCompletion H' T) (hz : z.comp p = q.comp v.toRingHom) :
      (z.comp j).comp b = k.comp c := by
    dsimp only [b, c]
    apply RingHom.ext
    intro d
    simp only [RingHom.comp_apply]
    have h₁ := RingHom.congr_fun hp (algebraMap A P d)
    have h₂ := RingHom.congr_fun hq (algebraMap A Q d)
    have h₃ := RingHom.congr_fun hz (algebraMap A P d)
    simp only [RingHom.comp_apply] at h₁ h₂ h₃
    rw [h₁, h₃, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, v.commutes, h₂]
  have ht' : t'.comp p = q.comp v.toRingHom := ht
  have hs' : s'.comp p = q.comp v.toRingHom := hs
  have hst : s'.comp j = t'.comp j := by
    apply fractionHom_ext
    · rw [RingHom.comp_assoc, RingHom.comp_assoc, hp, hs', ht']
    · rintro ⟨_, d, hd, rfl⟩
      have h := RingHom.congr_fun (hcoef t' ht') d
      have h' := RingHom.congr_fun hq (algebraMap A Q d)
      exact (h.trans h').symm ▸ hreg d hd
  exact adicHom_ext_over b c (Ideal.map_map _ _) (Ideal.map_map _ _)
    (hcoef s' hs') (hcoef t' ht') hst

private theorem denoms_regular : ∀ d ∈ N.denoms, IsLeftRegular d := by
  let : IsAddTorsionFree A₀ := N.torsionFree
  have hi (z : ℤ) (hz : z ≠ 0) : IsLeftRegular (z : A) := by
    have hd (x : A) (hx : (z : A) * x = 0) : x ∈ G.I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply (IsAddTorsionFree.zsmul_eq_zero_iff_right hz).mp
      rw [zsmul_eq_mul, ← map_intCast (Ideal.Quotient.mk G.I), ← map_mul, hx, map_zero]
    refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun x hx => ?_
    rcases N.principal with h | ⟨s, hs, h⟩
    · exact Ideal.mem_bot.mp (h ▸ hd x hx)
    apply N.complete.toIsHausdorff.haus x
    have hp (n : ℕ) : x ∈ G.I ^ n := by
      induction n with
      | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ n ih =>
        rw [h, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ih ⊢
        obtain ⟨y, rfl⟩ := ih
        have hy : (z : A) * y = 0 := (hs.pow n).mul_left_eq_zero_iff.mp
          (by rwa [mul_left_comm])
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp (h ▸ hd _ hy)
        exact ⟨w, by rw [pow_succ, mul_assoc]⟩
    intro n
    simpa only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] using hp n
  have h : N.denoms ≤ nonZeroDivisors A := by
    rw [Normalization.denoms]
    refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_nonZeroDivisors_iff_left.mpr
        (isLeftRegular_iff_right_eq_zero_of_mul.mp (hi z (mem_nonZeroDivisors_iff_ne_zero.mp hz)))
    · rintro _ ⟨⟨p, j⟩, rfl⟩
      exact mem_nonZeroDivisors_iff_left.mpr (isLeftRegular_iff_right_eq_zero_of_mul.mp
        (N.denom_regular p j))
  exact fun d hd => isLeftRegular_iff_right_eq_zero_of_mul.mpr
    (mem_nonZeroDivisors_iff_left.mp (h hd))

private theorem mixed_denoms_regular [Smooth g] [Smooth f] (i : Tests C) :
    ∀ d ∈ N.denoms, IsLeftRegular (algebraMap (Poly i) (Env i) (algebraMap A (Poly i) d)) := by
  obtain ⟨D, b, s, t, hst, hs, ht⟩ := mixed_retract C a i
  have hL := (toricLambda_exists C a i N).exists.choose_spec
  have hM := (D.lambda_exists b N).exists.choose_spec
  let e : (Env i) →+* D.envelope b N := renameEnvelope N s hL hM hs
  have he : Function.Injective e := (renameEnvelope_leftInverse N s t hL hM hs ht hst).injective
  have hcoeff (d : A) : e (algebraMap (Poly i) (Env i) (algebraMap A (Poly i) d)) =
      algebraMap A (D.envelope b N) d := by
    have hp := RingHom.congr_fun (renameEnvelope_polynomial N s hL hM hs) (algebraMap A _ d)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes] at hp
    exact hp
  have : Module.Flat A (D.envelope b N) := D.envelope_flat b N
  intro d hd
  have hreg : IsLeftRegular (algebraMap A (D.envelope b N) d) :=
    IsSMulRegular.of_flat (denoms_regular N d hd)
  intro x y hxy
  apply he
  apply hreg
  simpa only [map_mul, hcoeff] using congrArg e hxy

end

section

private theorem jetHom_ext_on_substitution {P Q : Type*} [CommRing P] [CommRing Q]
    [Algebra A P] [Algebra A Q] (L : LambdaAlgebra G P) (K : Ideal P) (H : Ideal Q)
    (hH : G.I.map (algebraMap A Q) ≤ H) (s : P →ₐ[A] Q) (r : ℕ)
    (t u : N.envelope L K →+* ℚ ⊗[ℤ] (Q ⧸ H ^ r))
    (htu : t.comp (algebraMap P (N.envelope L K)) = u.comp (algebraMap P (N.envelope L K)))
    (ht : t.comp (algebraMap P (N.envelope L K)) =
      (Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (H ^ r))).comp s.toRingHom) :
    t = u := by
  let j : Q →+* ℚ ⊗[ℤ] (Q ⧸ H ^ r) :=
    Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (H ^ r))
  have hA : s.toRingHom.comp (algebraMap A P) = algebraMap A Q := RingHom.ext fun x => s.commutes x
  have hzero : (G.I.map (algebraMap A P)) ^ r ≤ RingHom.ker (j.comp s.toRingHom) := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap, RingHom.comap_ker, RingHom.comp_assoc, hA,
      ← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    intro x hx
    change j x = 0
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_right_mono hH r hx), map_zero]
  have hunit (x : N.allDenoms P) : IsUnit ((j.comp s.toRingHom) x.val) := by
    obtain ⟨d, hd, h⟩ := x.property
    have hd' : algebraMap A Q d ∈ N.allDenoms Q := ⟨d, hd, rfl⟩
    rw [← h]
    change IsUnit (j (s (algebraMap A P d)))
    rw [s.commutes]
    exact rationalJet_units N hH r ⟨_, hd'⟩
  exact (jetExtension N L K _ r hzero hunit).unique ht (htu.symm.trans ht)

private theorem mixed_baseIdeal_le (i : Tests C) :
    G.I.map (algebraMap A (Poly i)) ≤ mixedKernel C a i := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, mixedKernel, RingHom.mem_ker, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

end

section

private theorem precision_substitution {P Q E F : Type*} [CommRing P] [CommRing Q]
    [CommRing E] [CommRing F] [Algebra A P] [Algebra A Q]
    {K : Ideal P} {H : Ideal Q} (s : P →ₐ[A] Q) (hK : K ≤ H.comap s.toRingHom)
    (p : P →+* E) (q : Q →+* F) (t : E →+* F) (ht : t.comp p = q.comp s.toRingHom)
    (r : ℕ)
    (hp : ∃! j : E →+* ℚ ⊗[ℤ] (P ⧸ K ^ r),
      j.comp p = Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _))
    (hq : ∃! j : F →+* ℚ ⊗[ℤ] (Q ⧸ H ^ r),
      j.comp q = Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _))
    (hu : ∀ f g : E →+* ℚ ⊗[ℤ] (Q ⧸ H ^ r),
      f.comp p = g.comp p →
      f.comp p = (Algebra.TensorProduct.includeRight.toRingHom.comp
        (Ideal.Quotient.mk (H ^ r))).comp s.toRingHom → f = g)
    (m : ℕ) :
    ((G.I ^ m).map (p.comp (algebraMap A P)) ⊔
      (factorialIdeal G r).map (p.comp (algebraMap A P)) * RingHom.ker hp.exists.choose).map t ≤
    (G.I ^ m).map (q.comp (algebraMap A Q)) ⊔
      (factorialIdeal G r).map (q.comp (algebraMap A Q)) * RingHom.ker hq.exists.choose := by
  have hc : t.comp (p.comp (algebraMap A P)) = q.comp (algebraMap A Q) := by
    rw [← RingHom.comp_assoc, ht, RingHom.comp_assoc]
    exact congrArg (q.comp ·) (RingHom.ext fun x => s.commutes x)
  have hr : K ^ r ≤ (H ^ r).comap s.toRingHom :=
    (Ideal.pow_right_mono hK r).trans (Ideal.le_comap_pow s.toRingHom r)
  let φ := polynomialJetMap s.toRingHom hr
  let j := hp.exists.choose
  let k := hq.exists.choose
  have hj := hp.exists.choose_spec
  have hk := hq.exists.choose_spec
  have he : k.comp t = φ.comp j := by
    -- Both maps have the same polynomial restriction into the target jet.
    have hp0 : (φ.comp j).comp p =
        (Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (H ^ r))).comp
          s.toRingHom := by
      rw [RingHom.comp_assoc, hj]
      exact polynomialJetMap_comp _ _
    have hq0 : (k.comp t).comp p =
        (Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (H ^ r))).comp
          s.toRingHom := by rw [RingHom.comp_assoc, ht, ← RingHom.comp_assoc, hk]
    exact hu _ _ (hq0.trans hp0.symm) hq0
  have hm : (RingHom.ker j).map t ≤ RingHom.ker k := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, he]
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  rw [Ideal.map_sup, Ideal.map_mul, Ideal.map_map, Ideal.map_map, hc]
  exact sup_le_sup le_rfl (mul_le_mul' le_rfl hm)

end

section

/-- Paper: Complete Definition II.3.5.1.1, p. 186. A renaming between diagonal presentations
on possibly different schemes that preserves the kernel extends uniquely to
the envelopes. The extension preserves both precision indices. -/
theorem diagonalRename {p : X ⟶ Spec (CommRingCat.of A₀)} [Smooth p]
    (D : DiagonalChart p) (b : SimplexCategory)
    (v : Fin (a.len + 1) × C.V → Fin (b.len + 1) × D.V)
    (hv : C.kernel a.len ≤ (D.kernel b.len).comap (MvPolynomial.rename v).toRingHom) :
    ∃ k : C.envelope a.len N →+* D.envelope b.len N,
      k.comp (C.polynomialMap a.len N) = (D.polynomialMap b.len N).comp
        (MvPolynomial.rename v).toRingHom ∧
      (∀ l : C.envelope a.len N →+* D.envelope b.len N,
        l.comp (C.polynomialMap a.len N) = (D.polynomialMap b.len N).comp
          (MvPolynomial.rename v).toRingHom → l = k) ∧
      ∀ m r, C.precisionIdeal a.len N m r ≤ (D.precisionIdeal b.len N m r).comap k := by
  let s := MvPolynomial.rename (R := A) v
  have hL := (C.lambda_exists a.len N).exists.choose_spec
  have hM := (D.lambda_exists b.len N).exists.choose_spec
  let k : C.envelope a.len N →+* D.envelope b.len N := renameEnvelope N v hL hM hv
  have hk : k.comp (C.polynomialMap a.len N) = (D.polynomialMap b.len N).comp s.toRingHom :=
    renameEnvelope_polynomial N v hL hM hv
  refine ⟨k, hk, ?_, ?_⟩
  · have : Module.Flat A (D.envelope b.len N) := D.envelope_flat b.len N
    intro l hl
    refine envelopeHom_ext_of_regular N s hl hk (fun d hd => ?_)
    have hreg : IsLeftRegular (algebraMap A (D.envelope b.len N) d) :=
      IsSMulRegular.of_flat (denoms_regular N d hd)
    exact hreg
  · have hI : G.I.map (algebraMap A (MvPolynomial (Fin (b.len + 1) × D.V) A)) ≤
        D.kernel b.len := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, DiagonalChart.kernel, RingHom.mem_ker, DiagonalChart.evaluation,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    intro m r
    apply Ideal.map_le_iff_le_comap.mp
    exact precision_substitution s hv _ _ k hk r.val
      (C.jet_exists a.len N r) (D.jet_exists b.len N r)
      (jetHom_ext_on_substitution N _ (C.kernel a.len) _ hI s r.val) m.val

end

section

private theorem baseKernel_le (i : Tests C) :
    C.kernel a.len ≤ (mixedKernel C a i).comap (MvPolynomial.rename Sum.inl).toRingHom := by
  let c₁ := (openScalars g C.U).comp (Ideal.Quotient.mk G.I)
  let c₂ := (openScalars (f ≫ g) i.1.obj.U).comp (Ideal.Quotient.mk G.I)
  let b := (f.appLE C.U i.1.obj.U i.1.property).hom
  let v : Fin (a.len + 1) × C.V → Γ(Y, C.U) := fun x => x.2.val
  have hc : c₂ = b.comp c₁ := by
    dsimp only [c₁, c₂]
    rw [openScalars_pullback C i, RingHom.comp_assoc]
  have h := rename_le_kernel (τ := Variables C a i) Sum.inl c₁ c₂ v (evalVariable C a i) b hc rfl
  exact h

end

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Inclusion of the base variables extends
to a map to the mixed coefficients at every precision. -/
theorem baseInclusion_exists [Smooth g] [Smooth f] (i : Tests C) :
    ∃! k : C.completedEnvelope a.len N →+* MixedRing N C a i,
      ExtendsSubstitution (MvPolynomial.rename Sum.inl).toRingHom
        (C.polynomialMap a.len N) (algebraMap (Poly i) (Env i))
        (C.precisionSystem a.len N) (mixedSystem N C a i)
        ((mixedResidues N C a i).toRingHom.comp k) := by
  let P := MvPolynomial (Fin (a.len + 1) × C.V) A
  let s : P →ₐ[A] Poly i := MvPolynomial.rename Sum.inl
  have hK : C.kernel a.len ≤ (mixedKernel C a i).comap s.toRingHom := baseKernel_le C a i
  have hL := (C.lambda_exists a.len N).exists.choose_spec
  have hM := (toricLambda_exists C a i N).exists.choose_spec
  let t : C.envelope a.len N →+* (Env i) := renameEnvelope N Sum.inl hL hM hK
  have ht : t.comp (C.polynomialMap a.len N) = (algebraMap (Poly i) (Env i)).comp s.toRingHom :=
    renameEnvelope_polynomial N Sum.inl hL hM hK
  let F := C.precisionSystem a.len N
  let H := mixedSystem N C a i
  have hlevel (n : ℕ) : F.level n ≤ (H.level n).comap t := by
    let r := n.succPNat
    apply Ideal.map_le_iff_le_comap.mp
    exact precision_substitution s hK (C.polynomialMap a.len N) (algebraMap (Poly i) (Env i)) t ht r.val
      (C.jet_exists a.len N r) (mixedJet_exists N C a i r)
      (jetHom_ext_on_substitution N (C.polynomialLambda a.len N) (C.kernel a.len) _
        (mixed_baseIdeal_le C a i) s r.val) r.val
  let k := (mixedResidues N C a i).symm.toRingHom.comp (F.map H t id monotone_id hlevel)
  have hk : (mixedResidues N C a i).toRingHom.comp k = F.map H t id monotone_id hlevel := by
    exact RingHom.ext fun x => (mixedResidues N C a i).apply_symm_apply _
  refine ⟨k, ⟨t, ht, hlevel, hk⟩, ?_⟩
  rintro k' ⟨t', ht', h', hk'⟩
  have h : t' = t := envelopeHom_ext_of_regular N s ht' ht (mixed_denoms_regular N C a i)
  subst t'
  apply RingHom.ext
  intro x
  apply (mixedResidues N C a i).injective
  exact (RingHom.congr_fun hk' x).trans (RingHom.congr_fun hk x).symm

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The scalar action of the completed
base chart on the mixed ring comes from the inclusion of its variables. -/
def baseInclusion [Smooth g] [Smooth f] (i : Tests C) :
    C.completedEnvelope a.len N →+* MixedRing N C a i :=
  (baseInclusion_exists N C a i).exists.choose

/-- Interface (not a paper item): the chosen base inclusion extends the inclusion of the
base variables at every precision. -/
theorem baseInclusion_spec [Smooth g] [Smooth f] (i : Tests C) :
    ExtendsSubstitution (MvPolynomial.rename Sum.inl).toRingHom
      (C.polynomialMap a.len N) (algebraMap (Poly i) (Env i))
      (C.precisionSystem a.len N) (mixedSystem N C a i)
      ((mixedResidues N C a i).toRingHom.comp (baseInclusion N C a i)) :=
  (baseInclusion_exists N C a i).exists.choose_spec

section FamilyDiagram
attribute [local instance] CrystalSpace.smooth SmoothFamily.smooth

/-- Paper: Complete Definition II.3.5.2.1, p. 187. A diagram over B_c with coordinates in
the actual mixed completions. Both the scalar action and every arrow are
fixed by the polynomial substitutions at all precisions. -/
@[expose] def IsMixedDiagram (F : SmoothFamily.{u}) (C : DiagonalChart F.base.toBase) (a : SimplexCategory)
    (diagram : (above F.base.toBase F.map C).FullSubcategory × SimplexCategory ⥤
    CommAlgCat.{u} (C.completedEnvelope a.len F.base.normalization)) : Prop :=
  ∃ coordinates : ∀ i, diagram.obj i ≃+* MixedRing F.base.normalization C a i,
    (∀ i, (coordinates i).toRingHom.comp (algebraMap _ _) = baseInclusion F.base.normalization C a i) ∧
    ∀ {i j : (above F.base.toBase F.map C).FullSubcategory × SimplexCategory} (t : i ⟶ j),
    let h : i.1.obj.Refines j.1.obj := leOfHom t.1.hom
    let σ : Variables C a i → Variables C a j := Sum.map id (fun z => (t.2.toOrderHom z.1,
      ⟨(F.source.presheaf.map (homOfLE h.subset).op) z.2.val, h.members _ z.2.property⟩))
    ExtendsSubstitution (MvPolynomial.rename (R := F.base.ring) σ).toRingHom
      (algebraMap _ (mixedEnvelope F.base.normalization C a i))
      (algebraMap _ (mixedEnvelope F.base.normalization C a j))
      (mixedSystem F.base.normalization C a i) (mixedSystem F.base.normalization C a j)
      (((mixedResidues F.base.normalization C a j).toRingHom.comp (coordinates j).toRingHom).comp
        ((diagram.map t).hom.toRingHom.comp
          ((coordinates i).symm.toRingHom.comp (mixedResidues F.base.normalization C a i).symm.toRingHom)))

end FamilyDiagram

section
variable {P Q R E F H : Type u} [CommRing P] [CommRing Q] [CommRing R]
  [CommRing E] [CommRing F] [CommRing H]

private theorem extendsSubstitution_comp {s : P →+* Q} {t : Q →+* R}
    {p : P →+* E} {q : Q →+* F} {r : R →+* H} {U : System E} {V : System F} {W : System H}
    {h : U.limit →+* V.limit} {k : V.limit →+* W.limit}
    (hh : ExtendsSubstitution s p q U V h) (hk : ExtendsSubstitution t q r V W k) :
    ExtendsSubstitution (t.comp s) p r U W (k.comp h) := by
  obtain ⟨ψ, hψ, a, rfl⟩ := hh
  obtain ⟨χ, hχ, b, rfl⟩ := hk
  have hc (n : ℕ) : U.level n ≤ (W.level n).comap (χ.comp ψ) := fun _ hx => b n (a n hx)
  refine ⟨χ.comp ψ, ?_, hc, ?_⟩
  · rw [RingHom.comp_assoc, hψ, ← RingHom.comp_assoc, hχ, RingHom.comp_assoc]
  · refine RingHom.ext fun x => Subtype.ext (funext fun n => ?_)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
    simp only [RingHom.comp_apply]
    change Ideal.quotientMap _ χ _ (Ideal.quotientMap _ ψ _ (x.val n)) =
      Ideal.quotientMap _ (χ.comp ψ) _ (x.val n)
    rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
    rfl

private theorem extendsSubstitution_id (p : P →+* E) (U : System E) :
    ExtendsSubstitution (RingHom.id P) p p U U (RingHom.id U.limit) := by
  have hc (n : ℕ) : U.level n ≤ (U.level n).comap (RingHom.id E) := fun _ h => h
  refine ⟨RingHom.id E, by rw [RingHom.id_comp, RingHom.comp_id], hc, ?_⟩
  refine RingHom.ext fun x => Subtype.ext (funext fun n => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change x.val n = Ideal.quotientMap _ (RingHom.id E) _ (x.val n)
  rw [← hy]
  rfl

end

section

private def mixedVarsMap {i j : Tests C} (t : i ⟶ j) : Variables C a i → Variables C a j :=
  let h : i.1.obj.Refines j.1.obj := leOfHom t.1.hom
  Sum.map id (fun z => (t.2.toOrderHom z.1,
    ⟨(X.presheaf.map (homOfLE h.subset).op) z.2.val, h.members _ z.2.property⟩))

private theorem mixedVarsMap_id (i : Tests C) : mixedVarsMap C a (𝟙 i) = id := by
  funext z
  cases z with
  | inl z => rfl
  | inr z =>
    change Sum.inr (_, _) = Sum.inr z
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    let r : i.1.obj.Refines i.1.obj := leOfHom (𝟙 i : i ⟶ i).1.hom
    have h : (homOfLE r.subset).op = 𝟙 (op i.1.obj.U) := rfl
    change X.presheaf.map (homOfLE r.subset).op z.2.val = z.2.val
    rw [h]
    exact congrArg (fun t : Γ(X, i.1.obj.U) ⟶ Γ(X, i.1.obj.U) => t z.2.val)
      (X.presheaf.map_id (op i.1.obj.U))

private theorem mixedVarsMap_comp {i j k : Tests C} (s : i ⟶ j) (t : j ⟶ k) :
    mixedVarsMap C a (s ≫ t) = mixedVarsMap C a t ∘ mixedVarsMap C a s := by
  funext z
  cases z with
  | inl z => rfl
  | inr z =>
    change Sum.inr (_, _) = Sum.inr (_, _)
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    let r₁ : i.1.obj.Refines j.1.obj := leOfHom s.1.hom
    let r₂ : j.1.obj.Refines k.1.obj := leOfHom t.1.hom
    let r : i.1.obj.Refines k.1.obj := leOfHom (s ≫ t).1.hom
    let e₁ := (homOfLE r₁.subset).op
    let e₂ := (homOfLE r₂.subset).op
    have h : (homOfLE r.subset).op = e₁ ≫ e₂ := rfl
    change X.presheaf.map (homOfLE r.subset).op z.2.val =
      X.presheaf.map e₂ (X.presheaf.map e₁ z.2.val)
    rw [h, Functor.map_comp]
    rfl

private theorem mixedKernel_map_le {i j : Tests C} (t : i ⟶ j) :
    mixedKernel C a i ≤
      (mixedKernel C a j).comap (MvPolynomial.rename (mixedVarsMap C a t)).toRingHom := by
  let h : i.1.obj.Refines j.1.obj := leOfHom t.1.hom
  let r := X.presheaf.map (homOfLE h.subset).op
  let c₁ := (openScalars (f ≫ g) i.1.obj.U).comp (Ideal.Quotient.mk G.I)
  let c₂ := (openScalars (f ≫ g) j.1.obj.U).comp (Ideal.Quotient.mk G.I)
  have hc : c₂ = r.hom.comp c₁ := by
    apply RingHom.ext
    intro x
    change _ = ((Scheme.ΓSpecIso _).inv ≫ (f ≫ g).appTop ≫
      X.presheaf.map (homOfLE (le_top : i.1.obj.U ≤ ⊤)).op ≫ r) (Ideal.Quotient.mk G.I x)
    rw [← Functor.map_comp]
    rfl
  have hv : evalVariable C a j ∘ mixedVarsMap C a t = r.hom ∘ evalVariable C a i := by
    funext z
    cases z with
    | inl z =>
      have e := Scheme.Hom.appLE_map f (U := C.U) i.1.property (homOfLE h.subset).op
      exact (congrArg (fun q : Γ(Y, C.U) ⟶ Γ(X, j.1.obj.U) => q z.2.val) e).symm
    | inr z => rfl
  exact rename_le_kernel _ c₁ c₂ _ _ r.hom hc hv

private theorem mixedSubstitution_exists {i j : Tests C} (t : i ⟶ j) :
    ∃ φ, ExtendsSubstitution (MvPolynomial.rename (mixedVarsMap C a t)).toRingHom
      (algebraMap (Poly i) (Env i)) (algebraMap (Poly j) (Env j))
      (mixedSystem N C a i) (mixedSystem N C a j) φ := by
  let s := MvPolynomial.rename (R := A) (mixedVarsMap C a t)
  have hK := mixedKernel_map_le C a t
  have hi := (toricLambda_exists C a i N).exists.choose_spec
  have hj := (toricLambda_exists C a j N).exists.choose_spec
  let k : (Env i) →+* (Env j) := renameEnvelope N (mixedVarsMap C a t) hi hj hK
  have hk : k.comp (algebraMap (Poly i) (Env i)) = (algebraMap (Poly j) (Env j)).comp s.toRingHom :=
    renameEnvelope_polynomial N _ hi hj hK
  let I := mixedSystem N C a i
  let J := mixedSystem N C a j
  have hlevel (n : ℕ) : I.level n ≤ (J.level n).comap k := by
    let r := n.succPNat
    apply Ideal.map_le_iff_le_comap.mp
    exact precision_substitution s hK _ _ k hk r.val
      (mixedJet_exists N C a i r) (mixedJet_exists N C a j r)
      (jetHom_ext_on_substitution N _ (mixedKernel C a i) _ (mixed_baseIdeal_le C a j) s r.val) r.val
  exact ⟨I.map J k id monotone_id hlevel, k, hk, hlevel, rfl⟩

private theorem mixedSubstitution_unique [Smooth g] [Smooth f] {σ : Type u}
    {L : LambdaAlgebra G (MvPolynomial σ A)} {K : Ideal (MvPolynomial σ A)}
    {i : Tests C} (s : MvPolynomial σ A →ₐ[A] Poly i)
    (I : System (N.envelope L K)) {φ ψ : I.limit →+* (mixedSystem N C a i).limit}
    (hφ : ExtendsSubstitution s.toRingHom (algebraMap (MvPolynomial σ A) (N.envelope L K))
      (algebraMap (Poly i) (Env i)) I (mixedSystem N C a i) φ)
    (hψ : ExtendsSubstitution s.toRingHom (algebraMap (MvPolynomial σ A) (N.envelope L K))
      (algebraMap (Poly i) (Env i)) I (mixedSystem N C a i) ψ) :
    φ = ψ := by
  obtain ⟨t, ht, _, rfl⟩ := hφ
  obtain ⟨u, hu, _, rfl⟩ := hψ
  obtain rfl := envelopeHom_ext_of_regular N s ht hu (mixed_denoms_regular N C a i)
  rfl

/-- Interface (not a paper item): a renaming of mixed variables between two base
positions that respects the mixed kernels extends uniquely to the factorially
completed mixed rings, at every precision. -/
theorem mixedRename_existsUnique [Smooth g] [Smooth f] {D : DiagonalChart g}
    {b : SimplexCategory} {i : Tests C} {j : Tests D} (s : Variables C a i → Variables D b j)
    (hK : mixedKernel C a i ≤
      (mixedKernel D b j).comap (MvPolynomial.rename (R := A) s).toRingHom) :
    ∃! φ, ExtendsSubstitution (MvPolynomial.rename (R := A) s).toRingHom
      (algebraMap (Poly i) (Env i))
      (algebraMap (MvPolynomial (Variables D b j) A) (mixedEnvelope N D b j))
      (mixedSystem N C a i) (mixedSystem N D b j) φ := by
  let s' := MvPolynomial.rename (R := A) s
  have hi := (toricLambda_exists C a i N).exists.choose_spec
  have hj := (toricLambda_exists D b j N).exists.choose_spec
  let k : (Env i) →+* mixedEnvelope N D b j := renameEnvelope N s hi hj hK
  have hk : k.comp (algebraMap (Poly i) (Env i)) =
      (algebraMap (MvPolynomial (Variables D b j) A) (mixedEnvelope N D b j)).comp s'.toRingHom :=
    renameEnvelope_polynomial N _ hi hj hK
  let I := mixedSystem N C a i
  let J := mixedSystem N D b j
  have hlevel (n : ℕ) : I.level n ≤ (J.level n).comap k := by
    let r := n.succPNat
    apply Ideal.map_le_iff_le_comap.mp
    exact precision_substitution s' hK _ _ k hk r.val
      (mixedJet_exists N C a i r) (mixedJet_exists N D b j r)
      (jetHom_ext_on_substitution N _ (mixedKernel C a i) _ (mixed_baseIdeal_le D b j) s' r.val)
      r.val
  refine ⟨I.map J k id monotone_id hlevel, ⟨k, hk, hlevel, rfl⟩, fun ψ hψ => ?_⟩
  exact mixedSubstitution_unique N D b s' I hψ ⟨k, hk, hlevel, rfl⟩

/-- Interface (not a paper item): a map between factorially completed mixed rings is
determined by the polynomial substitution it extends. -/
theorem mixedRename_unique [Smooth g] [Smooth f] {D : DiagonalChart g} {b : SimplexCategory}
    {i : Tests C} {j : Tests D} (s : (Poly i) →ₐ[A] MvPolynomial (Variables D b j) A)
    {φ ψ : (mixedSystem N C a i).limit →+* (mixedSystem N D b j).limit}
    (hφ : ExtendsSubstitution s.toRingHom (algebraMap (Poly i) (Env i))
      (algebraMap (MvPolynomial (Variables D b j) A) (mixedEnvelope N D b j))
      (mixedSystem N C a i) (mixedSystem N D b j) φ)
    (hψ : ExtendsSubstitution s.toRingHom (algebraMap (Poly i) (Env i))
      (algebraMap (MvPolynomial (Variables D b j) A) (mixedEnvelope N D b j))
      (mixedSystem N C a i) (mixedSystem N D b j) ψ) :
    φ = ψ :=
  mixedSubstitution_unique N D b s (mixedSystem N C a i) hφ hψ

/-- Interface (not a paper item): a map from the completed base chart into a factorially
completed mixed ring is determined by the polynomial substitution it extends. -/
theorem baseSubstitution_unique [Smooth g] [Smooth f] {D : DiagonalChart g}
    {b : SimplexCategory} {j : Tests D}
    (s : MvPolynomial (Fin (a.len + 1) × C.V) A →ₐ[A] MvPolynomial (Variables D b j) A)
    {φ ψ : (C.precisionSystem a.len N).limit →+* (mixedSystem N D b j).limit}
    (hφ : ExtendsSubstitution s.toRingHom (C.polynomialMap a.len N)
      (algebraMap (MvPolynomial (Variables D b j) A) (mixedEnvelope N D b j))
      (C.precisionSystem a.len N) (mixedSystem N D b j) φ)
    (hψ : ExtendsSubstitution s.toRingHom (C.polynomialMap a.len N)
      (algebraMap (MvPolynomial (Variables D b j) A) (mixedEnvelope N D b j))
      (C.precisionSystem a.len N) (mixedSystem N D b j) ψ) :
    φ = ψ :=
  mixedSubstitution_unique N D b (L := C.polynomialLambda a.len N) (K := C.kernel a.len) s
    (C.precisionSystem a.len N) hφ hψ

/-- Interface (not a paper item): substituting the base variables along a refinement of
base charts and a map of base positions, while keeping the fibre variables, carries the
mixed kernel of a fibre test over the smaller base open into that over the larger one. -/
theorem mixedKernel_le_baseRename {D : DiagonalChart g} {b : SimplexCategory}
    (h : C.Refines D) (θ : a ⟶ b) (j : Tests D) (hj : above g f C j.1.obj) :
    let σ : Variables C a (⟨⟨j.1.obj, hj⟩, j.2⟩ : Tests C) → Variables D b j :=
      Sum.map (fun x => (θ.toOrderHom x.1, ⟨(Y.presheaf.map (homOfLE h.subset).op) x.2.val,
        h.members _ x.2.property⟩)) id
    mixedKernel C a (⟨⟨j.1.obj, hj⟩, j.2⟩ : Tests C) ≤
      (mixedKernel D b j).comap (MvPolynomial.rename (R := A) σ).toRingHom := by
  intro σ
  have hv : evalVariable D b j ∘ σ = evalVariable C a (⟨⟨j.1.obj, hj⟩, j.2⟩ : Tests C) := by
    funext z
    cases z with
    | inl z =>
      have e := Scheme.Hom.map_appLE f (V := j.1.obj.U) j.1.property (homOfLE h.subset).op
      exact congrArg (fun q : Γ(Y, C.U) ⟶ Γ(X, j.1.obj.U) => q z.2.val) e
    | inr z => rfl
  exact rename_le_kernel σ _ _ _ _ (RingHom.id _) rfl hv

end

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The indicated substitutions give the
relative coefficient diagram, including every fibre degree. -/
theorem mixedDiagram_exists [Smooth g] [Smooth f] : ∃ D, IsMixedDiagram (N.family g f) C a D := by
  let S (i : Tests C) := mixedSystem N C a i
  let B := C.completedEnvelope a.len N
  let b (i : Tests C) : B →+* (S i).limit :=
    (mixedResidues N C a i).toRingHom.comp (baseInclusion N C a i)
  let φ {i j : Tests C} (t : i ⟶ j) := (mixedSubstitution_exists N C a t).choose
  have hφ {i j : Tests C} (t : i ⟶ j) := (mixedSubstitution_exists N C a t).choose_spec
  have hscalar {i j : Tests C} (t : i ⟶ j) : (φ t).comp (b i) = b j := by
    have hb (i : Tests C) := (baseInclusion_exists N C a i).exists.choose_spec
    have hc := extendsSubstitution_comp (hb i) (hφ t)
    have hrename : (MvPolynomial.rename (R := A) (mixedVarsMap C a t)).toRingHom.comp
        (MvPolynomial.rename Sum.inl).toRingHom = (MvPolynomial.rename Sum.inl).toRingHom := by
      apply RingHom.ext
      intro x
      exact MvPolynomial.rename_rename _ _ x
    rw [hrename] at hc
    exact mixedSubstitution_unique N C a (MvPolynomial.rename Sum.inl) _ hc (hb j)
  have hid (i : Tests C) : φ (𝟙 i) = RingHom.id (S i).limit := by
    apply mixedSubstitution_unique N C a (MvPolynomial.rename (mixedVarsMap C a (𝟙 i))) _
      (hφ (𝟙 i))
    rw [mixedVarsMap_id, MvPolynomial.rename_id]
    exact extendsSubstitution_id (algebraMap (Poly i) (Env i)) (S i)
  have hcomp {i j k : Tests C} (s : i ⟶ j) (t : j ⟶ k) :
      φ (s ≫ t) = (φ t).comp (φ s) := by
    apply mixedSubstitution_unique N C a (MvPolynomial.rename (mixedVarsMap C a (s ≫ t))) _
      (hφ (s ≫ t))
    rw [mixedVarsMap_comp]
    have h := extendsSubstitution_comp (hφ s) (hφ t)
    have hr : (MvPolynomial.rename (R := A) (mixedVarsMap C a t)).toRingHom.comp
        (MvPolynomial.rename (mixedVarsMap C a s)).toRingHom =
        (MvPolynomial.rename (mixedVarsMap C a t ∘ mixedVarsMap C a s)).toRingHom :=
      RingHom.ext (MvPolynomial.rename_rename _ _)
    rwa [← hr]
  let (i : Tests C) : Algebra B (S i).limit := (b i).toAlgebra
  let obj (i : Tests C) : CommAlgCat.{u} B := CommAlgCat.of B (S i).limit
  let arr {i j : Tests C} (t : i ⟶ j) : obj i ⟶ obj j :=
    CommAlgCat.ofHom { φ t with commutes' := fun z => RingHom.congr_fun (hscalar t) z }
  let D : Tests C ⥤ CommAlgCat.{u} B :=
    { obj := obj
      map := arr
      map_id := fun i => CommAlgCat.hom_ext (AlgHom.ext fun x => RingHom.congr_fun (hid i) x)
      map_comp := fun s t => CommAlgCat.hom_ext (AlgHom.ext fun x => RingHom.congr_fun (hcomp s t) x) }
  refine ⟨D, fun i => (mixedResidues N C a i).symm, ?_, ?_⟩
  · intro i
    exact RingHom.ext fun x => (mixedResidues N C a i).symm_apply_apply _
  · intro i j t
    exact hφ t

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The base PD ring D_n carries the powers induced
by D on the image of J. Here n starts at one. -/
@[expose] def factorialPDBase (n : ℕ+) : DividedPowerRing.{u} :=
  let D := (C.pdEnvelope a.len).object
  Cris.pdQuotient D (.mk' (truncationIdeal_isSubDPIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map from D to D_n preserves its prescribed
divided powers, including those on nonzero images of base equations. -/
theorem factorialPDBase_powers (n : ℕ+) :
    let D := (C.pdEnvelope a.len).object
    let k := truncationIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n
    D.dividedPowers.IsDPMorphism (factorialPDBase C a n).dividedPowers (Ideal.Quotient.mk k) := by
  let D := (C.pdEnvelope a.len).object
  have h := truncationIdeal_isSubDPIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n
  exact DividedPowers.Quotient.isDPMorphism D.dividedPowers
    ((inf_eq_left.mpr h.isSubideal).symm ▸ h)

section

private theorem pdEnvelopeHom_ext {B : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {b : B →+* P} {J : Ideal P} {hJ : B.ideal.map b ≤ J} (D : DividedPowerEnvelope B b J hJ)
    {T : DividedPowerRing.{u}} {s t : D.object →+* T}
    (hs : D.object.dividedPowers.IsDPMorphism T.dividedPowers s)
    (ht : D.object.dividedPowers.IsDPMorphism T.dividedPowers t)
    (h : s.comp D.algebraMap.toRingHom = t.comp D.algebraMap.toRingHom) : s = t := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext D T (.mk' hs) (.mk' ht) ?_ h)
  have h' : s.comp D.structureMap.toRingHom = t.comp D.structureMap.toRingHom := by
    rw [← D.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact RingHom.congr_fun h' x

private theorem pdAugmentation_of_quotient {B : DividedPowerRing.{u}}
    {P R : Type u} [CommRing P] [CommRing R]
    {b : B →+* P} (ε : P →+* R) (hsurj : Function.Surjective ε)
    (hJ : B.ideal.map b ≤ RingHom.ker ε) (D : DividedPowerEnvelope B b (RingHom.ker ε) hJ)
    (K : Ideal D.object) (hK : K ≤ D.object.ideal) :
    ∃! s : (D.object ⧸ K) →+* R,
      RingHom.ker s = D.object.ideal.map (Ideal.Quotient.mk K) ∧
      (s.comp (Ideal.Quotient.mk K)).comp D.algebraMap.toRingHom = ε := by
  obtain ⟨_, p, hp, _, _, hk, _⟩ := dividedPowerEnvelope_factorization B b (RingHom.ker ε) hJ D
  let e := ε.quotientKerEquivOfSurjective hsurj
  let q := Ideal.Quotient.mk K
  let v := e.toRingHom.comp p
  have hv : RingHom.ker v = D.object.ideal := (RingHom.ker_comp_of_injective p e.injective).trans hk
  have hvε : v.comp D.algebraMap.toRingHom = ε := by
    rw [RingHom.comp_assoc, hp]
    exact RingHom.ext (RingHom.quotientKerEquivOfSurjective_apply_mk hsurj)
  let s := Ideal.Quotient.lift K v (fun _ hx => RingHom.mem_ker.mp (hv.symm ▸ hK hx))
  have hs : s.comp q = v := Ideal.Quotient.lift_comp_mk _ _ _
  have hker : RingHom.ker s = D.object.ideal.map q := by
    rw [← hv, ← hs, ← RingHom.comap_ker, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  refine ⟨s, ⟨hker, by rw [hs, hvε]⟩, ?_⟩
  rintro t ⟨ht, htε⟩
  apply Ideal.Quotient.ringHom_ext
  let D' := botDPRing R
  have hvan (w : (D.object ⧸ K) →+* R) (hw : RingHom.ker w = D.object.ideal.map q)
      (x : D.object) (hx : x ∈ D.object.ideal) : (w.comp q) x = 0 :=
    RingHom.mem_ker.mp (show q x ∈ RingHom.ker w from hw.symm ▸ Ideal.mem_map_of_mem q hx)
  exact pdEnvelopeHom_ext D (T := D')
    (dpMorphismToBot _ _ (hvan t ht)).isDPMorphism
    (dpMorphismToBot _ _ (hvan s hker)).isDPMorphism
    (htε.trans ((congrArg (·.comp D.algebraMap.toRingHom) hs).trans hvε).symm)

end

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. D_n augments to R by killing J_n and
evaluating all copies of each named generator at that generator. -/
theorem pdAugmentation_exists (n : ℕ+) :
    let D := C.pdEnvelope a.len
    let k := truncationIdeal D.object ⟨n.val.factorial, Nat.factorial_pos _⟩ n
    ∃! t : factorialPDBase C a n →+* Γ(Y, C.U),
      RingHom.ker t = (factorialPDBase C a n).ideal ∧
      (t.comp (Ideal.Quotient.mk k)).comp D.algebraMap.toRingHom =
        MvPolynomial.eval₂Hom (openScalars g C.U) (fun v => v.2.val) := by
  let D := C.pdEnvelope a.len
  let m : ℕ+ := ⟨n.val.factorial, Nat.factorial_pos _⟩
  let k := truncationIdeal D.object m n
  let ε := MvPolynomial.eval₂Hom (openScalars g C.U)
    (fun (v : Fin (a.len + 1) × C.V) => v.2.val)
  have hsurj : Function.Surjective ε := by
    intro x
    obtain ⟨p, hp⟩ := C.generates x
    refine ⟨MvPolynomial.rename (fun v : C.V => ((0 : Fin (a.len + 1)), v)) p, ?_⟩
    dsimp only [ε]
    rw [MvPolynomial.eval₂Hom_rename]
    exact hp
  exact pdAugmentation_of_quotient ε hsurj _ D k (truncationIdeal_isSubDPIdeal D.object m n).isSubideal

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. With R and S the two residual section rings,
the finite-base fibre envelope is formed over (D_n,J_n,γ_n), with the
canonical scalar map to S and all copies of the fibre generators. -/
def finiteRelativeEnvelope (i : Tests C) (n : ℕ+) :=
  let B := factorialPDBase C a n
  let s := (f.appLE C.U i.1.obj.U i.1.property).hom.comp (pdAugmentation_exists C a n).exists.choose
  let Z := Fin (i.2.len+1) × i.1.obj.V
  let K := RingHom.ker (MvPolynomial.eval₂Hom s (fun z : Z => z.2.val))
  compatibleEnvelope B (MvPolynomial.C (σ := Z)) K

/-- The universal property of the chosen finite-base envelope, for constructing
substitutions without unfolding the envelope or its divided powers. -/
theorem finiteRelativeEnvelope_universal (i : Tests C) (n : ℕ+) :
    IsCompatibleEnvelope _ _ _ (finiteRelativeEnvelope C a i n) :=
  compatibleEnvelope_isCompatibleEnvelope _ _ _

section

private theorem pdMap_from_bot {R : Type u} [CommRing R] (D : DividedPowerRing.{u}) (f : R →+* D) :
    (botDPRing R).dividedPowers.IsDPMorphism D.dividedPowers f := by
  refine DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm ?_ ?_
  · intro _ h
    exact h.elim
  · intro _ _ h
    exact h.elim

private theorem pdQuotient_preserves {D : DividedPowerRing.{u}} {J : Ideal D}
    (hJ : D.dividedPowers.IsSubDPIdeal J) :
    D.dividedPowers.IsDPMorphism (Cris.pdQuotient D (.mk' hJ)).dividedPowers (Ideal.Quotient.mk J) :=
  DividedPowers.Quotient.isDPMorphism D.dividedPowers
    ((inf_eq_left.mpr hJ.isSubideal).symm ▸ hJ)

private theorem pdDescend {D T : DividedPowerRing.{u}} {J : Ideal D}
    (hJ : D.dividedPowers.IsSubDPIdeal J) (f : D →+* T)
    (hf : D.dividedPowers.IsDPMorphism T.dividedPowers f) (h : J ≤ RingHom.ker f) :
    ∃ s : Cris.pdQuotient D (.mk' hJ) →+* T,
      s.comp (Ideal.Quotient.mk J) = f ∧
      (Cris.pdQuotient D (.mk' hJ)).dividedPowers.IsDPMorphism T.dividedPowers s := by
  let s := Ideal.Quotient.lift J f (fun _ hx => RingHom.mem_ker.mp (h hx))
  have hs : s.comp (Ideal.Quotient.mk J) = f := Ideal.Quotient.lift_comp_mk _ _ _
  refine ⟨s, hs, DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ rfl (pdQuotient_preserves hJ) ?_⟩
  exact hs.symm ▸ hf

private theorem compatible_of_pdMap {B D : DividedPowerRing.{u}} (f : B →+* D)
    (hf : B.dividedPowers.IsDPMorphism D.dividedPowers f) : B.IsCompatible D f := by
  have h : D.ideal + B.ideal.map f = D.ideal :=
    Ideal.add_eq_sup.trans (sup_eq_left.mpr hf.ideal_comp)
  show ∃ δ : DividedPowers (D.ideal + B.ideal.map f), _
  rw [h]
  exact ⟨D.dividedPowers, hf, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

private theorem pdMap_of_compatible {B D : DividedPowerRing.{u}} (f : B →+* D)
    (hf : B.IsCompatible D f) (h : B.ideal.map f ≤ D.ideal) :
    B.dividedPowers.IsDPMorphism D.dividedPowers f := by
  obtain ⟨δ, hB, hD⟩ := hf
  refine ⟨h, fun x hx => ?_⟩
  exact (hD.dpow_comp (f x) (h (Ideal.mem_map_of_mem _ hx))).symm.trans (hB.dpow_comp x hx)

end


section
private theorem pdEnvelopeHom_exists {B : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {b : B →+* P} {J : Ideal P} {hJ : B.ideal.map b ≤ J} (D : DividedPowerEnvelope B b J hJ)
    (T : DividedPowerRing.{u}) (v : P →+* T) (hv : J.map v ≤ T.ideal)
    (hb : B.dividedPowers.IsDPMorphism T.dividedPowers (v.comp b)) :
    ∃ s : D.object →+* T, s.comp D.algebraMap.toRingHom = v ∧
      D.object.dividedPowers.IsDPMorphism T.dividedPowers s := by
  let a := DividedPowers.DPMorphism.mk' hb
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom b hJ) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom v hv, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (D.homEquiv T a).symm t
  refine ⟨q.val.toRingHom, ?_, q.val.isDPMorphism⟩
  have h := congrArg Subtype.val ((D.homEquiv T a).apply_symm_apply t)
  rw [D.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

end

section

private theorem relativePolynomialMap_eval {R₀ B S σ τ : Type u}
    [CommRing R₀] [CommRing B] [CommRing S]
    (d₀ : R₀ →+* B) (d : σ → B) (ε₀ : R₀ →+* S) (μ : B →+* S)
    (u : σ → S) (y : τ → S) (hc : μ.comp d₀ = ε₀) (hv : μ ∘ d = u) :
    let ρ := MvPolynomial.eval₂Hom ((MvPolynomial.C (σ := τ)).comp d₀)
      (Sum.elim (fun x => MvPolynomial.C (d x)) MvPolynomial.X)
    (MvPolynomial.eval₂Hom μ y).comp ρ = MvPolynomial.eval₂Hom ε₀ (Sum.elim u y) := by
  dsimp only
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    exact RingHom.congr_fun hc x
  · rintro (x | z)
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Sum.elim_inl, MvPolynomial.eval₂Hom_C]
      exact congrFun hv x
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Sum.elim_inr]

private theorem relativeEnvelopeIso
    {R₀ : DividedPowerRing.{u}} {R S σ τ : Type u} [CommRing R] [CommRing S]
    (c : R₀ →+* R) (b : R →+* S) (u : σ → R) (y : τ → S)
    (hbase : ∀ (E : DividedPowerRing.{u}) (p : R₀ →+* E),
      R₀.dividedPowers.IsDPMorphism E.dividedPowers p)
    {hD : R₀.ideal.map MvPolynomial.C ≤ RingHom.ker (MvPolynomial.eval₂Hom c u)}
    (D : DividedPowerEnvelope R₀ MvPolynomial.C (RingHom.ker (MvPolynomial.eval₂Hom c u)) hD)
    {hL : R₀.ideal.map MvPolynomial.C ≤
      RingHom.ker (MvPolynomial.eval₂Hom (b.comp c) (Sum.elim (b ∘ u) y))}
    (L : DividedPowerEnvelope R₀ MvPolynomial.C
      (RingHom.ker (MvPolynomial.eval₂Hom (b.comp c) (Sum.elim (b ∘ u) y))) hL)
    {k : Ideal D.object} (hk : D.object.dividedPowers.IsSubDPIdeal k)
    (aB : Cris.pdQuotient D.object (.mk' hk) →+* R)
    (haB : RingHom.ker aB = (Cris.pdQuotient D.object (.mk' hk)).ideal ∧
      (aB.comp (Ideal.Quotient.mk k)).comp D.algebraMap.toRingHom = MvPolynomial.eval₂Hom c u)
    (hε : Function.Surjective (MvPolynomial.eval₂Hom (b.comp c) (Sum.elim (b ∘ u) y))) :
    let B := Cris.pdQuotient D.object (.mk' hk)
    let T := compatibleEnvelope B MvPolynomial.C
      (RingHom.ker (MvPolynomial.eval₂Hom (b.comp aB) y))
    ∃ t : D.object ⟶ L.object,
      t.toRingHom.comp D.algebraMap.toRingHom =
        L.algebraMap.toRingHom.comp (MvPolynomial.rename Sum.inl).toRingHom ∧
      let q := Ideal.Quotient.mk (k.map t.toRingHom)
      ∃ e : (L.object ⧸ k.map t.toRingHom) ≃+* T.object,
        L.object.dividedPowers.IsDPMorphism T.object.dividedPowers (e.toRingHom.comp q) ∧
        L.object.ideal.map (e.toRingHom.comp q) = T.object.ideal ∧
        (∀ x : D.object, e (q (t.toRingHom x)) = T.map (MvPolynomial.C (Ideal.Quotient.mk k x))) ∧
        ∀ z : τ, e (q (L.algebraMap.toRingHom (MvPolynomial.X (Sum.inr z)))) = T.map (MvPolynomial.X z) := by
  dsimp only
  let P := MvPolynomial (σ ⊕ τ) R₀
  let ε : P →+* S := MvPolynomial.eval₂Hom (b.comp c) (Sum.elim (b ∘ u) y)
  let B := Cris.pdQuotient D.object (.mk' hk)
  let qB : D.object →+* B := Ideal.Quotient.mk k
  let μ := b.comp aB
  let εB := MvPolynomial.eval₂Hom μ y
  let T := compatibleEnvelope B MvPolynomial.C (RingHom.ker εB)
  let w : MvPolynomial σ R₀ →+* P := (MvPolynomial.rename Sum.inl).toRingHom
  have hK : (RingHom.ker (MvPolynomial.eval₂Hom c u)).map w ≤ RingHom.ker ε :=
    Ideal.map_le_iff_le_comap.mpr (rename_le_kernel Sum.inl _ _ _ _ b rfl rfl)
  have hLt : (RingHom.ker (MvPolynomial.eval₂Hom c u)).map (L.algebraMap.toRingHom.comp w) ≤
      L.object.ideal := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono hK).trans L.algebraMap.ideal_comp
  obtain ⟨t, ht, htp⟩ := pdEnvelopeHom_exists D L.object (L.algebraMap.toRingHom.comp w) hLt
    (hbase L.object _)
  refine ⟨DividedPowers.DPMorphism.mk' htp, ht, ?_⟩
  let kL := k.map t
  have hkL := DividedPowers.isSubDPIdeal_map_of_isSubDPIdeal htp
    hk
  let W := Cris.pdQuotient L.object (.mk' hkL)
  let qL : L.object →+* W := Ideal.Quotient.mk kL
  have hqBp : D.object.dividedPowers.IsDPMorphism B.dividedPowers qB := pdQuotient_preserves hk
  have hqLp : L.object.dividedPowers.IsDPMorphism W.dividedPowers qL := pdQuotient_preserves hkL
  obtain ⟨β, hβ0, hβp⟩ := pdDescend hk
    (qL.comp t) (hqLp.comp _ htp)
    (by
      rw [← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap]
      exact le_of_eq (show RingHom.ker qL = kL from Ideal.mk_ker).symm)
  have hβ (x : D.object) : β (qB x) = qL (t x) := RingHom.congr_fun hβ0 x
  let zL (z : τ) := L.algebraMap.toRingHom (MvPolynomial.X (.inr z))
  let v := MvPolynomial.eval₂Hom β (fun z : τ => qL (zL z))
  obtain ⟨ν, ⟨hν, hνε⟩, _⟩ := pdAugmentation_of_quotient ε hε _ L kL hkL.isSubideal
  have ha (x : B) (hx : x ∈ B.ideal) : aB x = 0 :=
    RingHom.mem_ker.mp (show x ∈ RingHom.ker aB from haB.1.symm ▸ hx)
  have hq (p : P) : ν (qL (L.algebraMap.toRingHom p)) = ε p := RingHom.congr_fun hνε p
  have hνzero (z : L.object) (hz : z ∈ L.object.ideal) : ν (qL z) = 0 :=
    RingHom.mem_ker.mp (show qL z ∈ RingHom.ker ν from hν.symm ▸ Ideal.mem_map_of_mem qL hz)
  have hνβ : ν.comp β = μ := by
    apply Ideal.Quotient.ringHom_ext
    let U := botDPRing S
    apply pdEnvelopeHom_ext D (T := U)
    · apply (dpMorphismToBot D.object.dividedPowers _ ?_).isDPMorphism
      intro x hx
      change ν (β (qB x)) = 0
      rw [hβ]
      exact hνzero _ (htp.ideal_comp (Ideal.mem_map_of_mem t hx))
    · apply (dpMorphismToBot D.object.dividedPowers _ ?_).isDPMorphism
      intro x hx
      change b (aB (qB x)) = 0
      rw [ha _ (Ideal.mem_map_of_mem qB hx), map_zero]
    · apply RingHom.ext
      intro x
      have ht' (x) : t (D.algebraMap.toRingHom x) = L.algebraMap.toRingHom (w x) :=
        RingHom.congr_fun ht x
      have hB' := RingHom.congr_fun haB.2 x
      simp only [RingHom.comp_apply] at hB'
      change ν (β (qB (D.algebraMap.toRingHom x))) = b (aB (qB (D.algebraMap.toRingHom x)))
      rw [hβ, ht', hq]
      have hz : aB (qB (D.algebraMap.toRingHom x)) = _ := hB'
      rw [hz]
      exact (MvPolynomial.eval₂Hom_rename _ _ _ _).trans
        (RingHom.congr_fun (MvPolynomial.comp_eval₂Hom c u b) x).symm
  have hvC (x : B) : v (MvPolynomial.C x) = β x := MvPolynomial.eval₂Hom_C _ _ _
  have hvX (z : τ) : v (MvPolynomial.X z) = qL (zL z) := MvPolynomial.eval₂Hom_X' _ _ _
  have hv : ν.comp v = εB := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change ν (v (MvPolynomial.C x)) = εB (MvPolynomial.C x)
      rw [hvC, show εB (MvPolynomial.C x) = μ x from MvPolynomial.eval₂Hom_C _ _ _]
      exact RingHom.congr_fun hνβ x
    · intro z
      change ν (v (MvPolynomial.X z)) = εB (MvPolynomial.X z)
      rw [hvX]
      have hz : ε (MvPolynomial.X (Sum.inr z)) = y z := MvPolynomial.eval₂Hom_X' _ _ _
      have hz' : εB (MvPolynomial.X z) = y z := MvPolynomial.eval₂Hom_X' _ _ _
      exact (hq (MvPolynomial.X (Sum.inr z))).trans (hz.trans hz'.symm)
  have hvK : (RingHom.ker εB).map v ≤ W.ideal := by
    let ν' : W →+* _ := ν
    have hν' : RingHom.ker ν' = W.ideal := hν
    have hv' : ν'.comp v = εB := hv
    rw [← hν', Ideal.map_le_iff_le_comap, RingHom.comap_ker, hv']
  have hvC' : v.comp (MvPolynomial.C (σ := τ)) = β := RingHom.ext hvC
  let U : CompatibleTarget B (MvPolynomial.C (σ := τ)) (RingHom.ker εB) :=
    ⟨W, v, hvK, hvC'.symm ▸ compatible_of_pdMap β hβp⟩
  obtain ⟨s, ⟨hs, hsp⟩, _⟩ := compatibleEnvelope_isCompatibleEnvelope B
    (MvPolynomial.C (σ := τ)) (RingHom.ker εB) U
  let γ : B →+* T.object := T.map.comp MvPolynomial.C
  have hγB : B.ideal.map MvPolynomial.C ≤ RingHom.ker εB := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    change b (aB x) = 0
    rw [ha x hx, map_zero]
  have hγp : B.dividedPowers.IsDPMorphism T.object.dividedPowers γ :=
    pdMap_of_compatible γ T.compat (by rw [← Ideal.map_map]; exact (Ideal.map_mono hγB).trans T.carries)
  let d₀ := D.structureMap.toRingHom
  let d (x : σ) := D.algebraMap.toRingHom (MvPolynomial.X x)
  let ρ : P →+* MvPolynomial τ B :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (qB.comp d₀))
      (Sum.elim (fun x => MvPolynomial.C (qB (d x))) MvPolynomial.X)
  have hρC (x : R₀) : ρ (MvPolynomial.C x) = MvPolynomial.C (qB (d₀ x)) :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hρL (x : σ) : ρ (MvPolynomial.X (Sum.inl x)) = MvPolynomial.C (qB (d x)) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hρR (z : τ) : ρ (MvPolynomial.X (Sum.inr z)) = MvPolynomial.X z :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hDcomp (x : R₀) : D.algebraMap.toRingHom (MvPolynomial.C x) = d₀ x :=
    RingHom.congr_fun D.algebraMap_comp x
  have hρw : ρ.comp w = MvPolynomial.C.comp (qB.comp D.algebraMap.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change ρ (MvPolynomial.rename Sum.inl (MvPolynomial.C x)) =
        MvPolynomial.C (qB (D.algebraMap.toRingHom (MvPolynomial.C x)))
      rw [MvPolynomial.rename_C, hρC, hDcomp]
    · intro x
      change ρ (MvPolynomial.rename Sum.inl (MvPolynomial.X x)) = MvPolynomial.C (qB (d x))
      rw [MvPolynomial.rename_X, hρL]
  have hea (x) : aB (qB (D.algebraMap.toRingHom x)) =
      MvPolynomial.eval₂Hom c u x := RingHom.congr_fun haB.2 x
  have hc₀ (x : R₀) : μ (qB (d₀ x)) = (b.comp c) x := by
    change b (aB (qB (d₀ x))) = b (c x)
    rw [← hDcomp, hea, MvPolynomial.eval₂Hom_C]
  have hv₀ (x : σ) : μ (qB (d x)) = (b ∘ u) x := by
    change b (aB (qB (D.algebraMap.toRingHom (MvPolynomial.X x)))) = b (u x)
    rw [hea, MvPolynomial.eval₂Hom_X']
  have hρε : εB.comp ρ = ε :=
    relativePolynomialMap_eval (qB.comp d₀) (qB ∘ d) (b.comp c) μ (b ∘ u) y
      (RingHom.ext hc₀) (funext hv₀)
  have hρK : (RingHom.ker ε).map (T.map.comp ρ) ≤ T.object.ideal := by
    rw [← Ideal.map_map]
    refine (Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr ?_)).trans T.carries
    rw [RingHom.comap_ker, hρε]
  obtain ⟨r, hr, hrp⟩ := pdEnvelopeHom_exists L T.object (T.map.comp ρ) hρK (hbase _ _)
  have hr' (x : P) : r (L.algebraMap.toRingHom x) = T.map (ρ x) := RingHom.congr_fun hr x
  have ht' (x) : t (D.algebraMap.toRingHom x) = L.algebraMap.toRingHom (w x) :=
    RingHom.congr_fun ht x
  have hrt : r.comp t = γ.comp qB := by
    apply pdEnvelopeHom_ext D (hrp.comp _ htp) (hγp.comp _ hqBp)
    apply RingHom.ext
    intro x
    change r (t (D.algebraMap.toRingHom x)) = T.map (MvPolynomial.C (qB (D.algebraMap.toRingHom x)))
    rw [ht', hr']
    exact congrArg T.map (RingHom.congr_fun hρw x)
  have hkill : kL ≤ RingHom.ker r := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hrt]
    intro x hx
    have h0 : qB x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    change γ (qB x) = 0
    rw [h0, map_zero]
  obtain ⟨e, he, hep⟩ := pdDescend hkL r hrp hkill
  have he' (x : L.object) : e (qL x) = r x := RingHom.congr_fun he x
  have heβ : e.comp β = γ := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    change e (β (qB x)) = γ (qB x)
    rw [hβ, he']
    exact RingHom.congr_fun hrt x
  have hez (z : τ) : e (qL (zL z)) = T.map (MvPolynomial.X z) := by
    rw [he']
    exact (hr' _).trans (congrArg T.map (hρR z))
  have hs' (x : MvPolynomial τ B) : s (T.map x) = v x := RingHom.congr_fun hs x
  have hes : e.comp s = RingHom.id T.object := by
    apply (compatibleEnvelope_isCompatibleEnvelope B (MvPolynomial.C (σ := τ)) (RingHom.ker εB) T).unique
    · refine ⟨?_, hep.comp _ hsp⟩
      apply MvPolynomial.ringHom_ext
      · intro x
        change e (s (T.map (MvPolynomial.C x))) = T.map (MvPolynomial.C x)
        rw [hs', hvC]
        exact RingHom.congr_fun heβ x
      · intro z
        change e (s (T.map (MvPolynomial.X z))) = T.map (MvPolynomial.X z)
        rw [hs', hvX, hez]
    · exact ⟨RingHom.id_comp _, (DividedPowers.DPMorphism.id _).isDPMorphism⟩
  have hse : s.comp e = RingHom.id W := by
    apply Ideal.Quotient.ringHom_ext
    change (s.comp e).comp qL = qL
    apply pdEnvelopeHom_ext L (T := W) ((hsp.comp _ hep).comp _ hqLp) hqLp
    apply MvPolynomial.ringHom_ext
    · intro x
      change s (e (qL (L.algebraMap.toRingHom (MvPolynomial.C x)))) = _
      rw [he', hr', hρC, hs', hvC, hβ, ← hDcomp, ht']
      change qL (L.algebraMap.toRingHom (MvPolynomial.rename Sum.inl (MvPolynomial.C x))) =
        qL (L.algebraMap.toRingHom (MvPolynomial.C x))
      rw [MvPolynomial.rename_C]
    · rintro (x | z)
      · change s (e (qL (L.algebraMap.toRingHom (MvPolynomial.X (Sum.inl x))))) = _
        rw [he', hr', hρL, hs', hvC, hβ]
        change qL (t (D.algebraMap.toRingHom (MvPolynomial.X x))) = _
        rw [ht']
        change qL (L.algebraMap.toRingHom (MvPolynomial.rename Sum.inl (MvPolynomial.X x))) =
          qL (L.algebraMap.toRingHom (MvPolynomial.X (Sum.inl x)))
        rw [MvPolynomial.rename_X]
      · change s (e (qL (zL z))) = qL (zL z)
        rw [hez, hs', hvX]
  refine ⟨RingEquiv.ofRingHom e s hes hse, hep.comp _ hqLp, ?_, ?_, hez⟩
  · change L.object.ideal.map (e.comp qL) = T.object.ideal
    rw [← Ideal.map_map]
    change W.ideal.map e = T.object.ideal
    refine le_antisymm hep.ideal_comp ?_
    have h := Ideal.map_mono (f := e) hsp.ideal_comp
    rwa [Ideal.map_map, hes, Ideal.map_id] at h
  · intro x
    exact (congrArg e (hβ x).symm).trans (RingHom.congr_fun heβ (qB x))

end

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The mixed envelope L reduced by the *base*
factorial ideal represents the relative PD envelope. The isomorphism respects
the induced powers, the D_n map, and each fibre variable. -/
theorem prescribed_base_envelope (i : Tests C) (n : ℕ+) :
    let D := C.pdEnvelope a.len
    let P := MvPolynomial (Variables C a i) A₀
    let K := RingHom.ker (MvPolynomial.eval₂Hom (openScalars (f ≫ g) i.1.obj.U) (evalVariable C a i))
    let L := ordinaryEnvelope (botDPRing A₀) (MvPolynomial.C : A₀ →+* P) K
      ((Ideal.map_bot (f := _)).le.trans bot_le)
    let k := truncationIdeal D.object ⟨n.val.factorial, Nat.factorial_pos _⟩ n
    let T := finiteRelativeEnvelope C a i n
    ∃ t : D.object ⟶ L.object,
      t.toRingHom.comp D.algebraMap.toRingHom =
        L.algebraMap.toRingHom.comp (MvPolynomial.rename Sum.inl).toRingHom ∧
      let q := Ideal.Quotient.mk (k.map t.toRingHom)
      ∃ e : (L.object ⧸ k.map t.toRingHom) ≃+* T.object,
        L.object.dividedPowers.IsDPMorphism T.object.dividedPowers (e.toRingHom.comp q) ∧
        L.object.ideal.map (e.toRingHom.comp q) = T.object.ideal ∧
        (∀ x : D.object, e (q (t.toRingHom x)) = T.map (MvPolynomial.C (Ideal.Quotient.mk k x))) ∧
        ∀ z : Fin (i.2.len+1) × i.1.obj.V,
          e (q (L.algebraMap.toRingHom (MvPolynomial.X (Sum.inr z)))) = T.map (MvPolynomial.X z) := by
  dsimp only
  rw [openScalars_pullback C i]
  let R₀ := botDPRing A₀
  let c : R₀ →+* Γ(Y, C.U) := openScalars g C.U
  let b := (f.appLE C.U i.1.obj.U i.1.property).hom
  let v (j : Fin (a.len + 1) × C.V) := j.2.val
  let y (z : Fin (i.2.len + 1) × i.1.obj.V) := z.2.val
  let ε := MvPolynomial.eval₂Hom (b.comp c) (Sum.elim (b ∘ v) y)
  have hε : Function.Surjective ε := by
    intro x
    obtain ⟨p, hp⟩ := i.1.obj.generates x
    refine ⟨MvPolynomial.rename (fun z : i.1.obj.V => Sum.inr (0, z)) p, ?_⟩
    refine (MvPolynomial.eval₂Hom_rename _ _ _ _).trans ?_
    change MvPolynomial.eval₂Hom (b.comp c) Subtype.val p = x
    have he : b.comp c = openScalars (f ≫ g) i.1.obj.U := (openScalars_pullback C i).symm
    exact (congrArg (fun q => MvPolynomial.eval₂Hom q Subtype.val p) he).trans hp
  let L := ordinaryEnvelope R₀ (MvPolynomial.C (σ := Variables C a i))
    (RingHom.ker ε) ((Ideal.map_bot (f := _)).le.trans bot_le)
  exact relativeEnvelopeIso c b v y (fun T t => pdMap_from_bot T t) (C.pdEnvelope a.len) L
    (truncationIdeal_isSubDPIdeal (C.pdEnvelope a.len).object ⟨n.val.factorial, Nat.factorial_pos _⟩ n)
    (pdAugmentation_exists C a n).exists.choose (pdAugmentation_exists C a n).exists.choose_spec hε

section
open scoped Pointwise

private theorem truncated_variable_pow_ne_zero {n k : ℕ} (h : k < n) :
    Ideal.Quotient.mk ((Ideal.span {(Polynomial.X : Polynomial ℚ)}) ^ n) (Polynomial.X ^ k) ≠ 0 := by
  intro h0
  have hx : (Polynomial.X : Polynomial ℚ) ^ k ∈ (Ideal.span {(Polynomial.X : Polynomial ℚ)}) ^ n :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  have hzero := (Polynomial.X_pow_dvd_iff.mp hx) k h
  rw [Polynomial.coeff_X_pow, ite_eq_left rfl] at hzero
  exact one_ne_zero hzero

private theorem rational_polynomial_pdFiltration_le (I : Ideal (Polynomial ℚ))
    (hI : I = Ideal.span {Polynomial.X}) (γ : DividedPowers I) (n : ℕ) :
    γ.pdFiltration n ≤ I ^ n := by
  have hX : Polynomial.X ∈ I := hI.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  rw [γ.pdFiltration_le_iff_of_eq_span_singleton hI]
  intro m hm
  rw [DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul I γ hX, Algebra.smul_def]
  exact (I ^ n).mul_mem_left _ (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hX m))

private theorem factorialQuotient_detection {D : DividedPowerRing.{u}}
    (I : Ideal (Polynomial ℚ)) (hI : I = Ideal.span {Polynomial.X}) (γ : DividedPowers I)
    (r : D →+* Polynomial ℚ) (hr : D.dividedPowers.IsDPMorphism γ r) (n : ℕ+) :
    let k := truncationIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n
    ∃ e : (D ⧸ k) →+* (Polynomial ℚ ⧸ I ^ n.val),
      e.comp (Ideal.Quotient.mk k) = (Ideal.Quotient.mk (I ^ n.val)).comp r := by
  dsimp only
  have hk : (truncationIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n).map r ≤ I ^ n.val := by
    change (((n.val.factorial : ℕ) : D) • D.dividedPowers.pdFiltration n.val).map r ≤ _
    rw [Ideal.map_pointwise_smul]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [smul_eq_mul]
    exact (I ^ n.val).mul_mem_left _ (rational_polynomial_pdFiltration_le I hI γ n.val
      (hr.map_pdFiltration_le n.val hz))
  let e := Ideal.quotientMap (I ^ n.val) r (Ideal.map_le_iff_le_comap.mp hk)
  refine ⟨e, RingHom.ext fun x => ?_⟩
  change e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (r x)
  exact Ideal.quotientMap_mk

private theorem compatibleEnvelope_base_injective {B : DividedPowerRing.{u}}
    {R S Z : Type u} [CommRing R] [CommRing S] (aB : B →+* R) (b : R →+* S)
    (happ : Function.Injective b) (hker : RingHom.ker aB = B.ideal)
    (y : Z → S) (z : Z → B) (hz : ∀ w, b (aB (z w)) = y w) :
    let K := RingHom.ker (MvPolynomial.eval₂Hom (b.comp aB) y)
    let T := compatibleEnvelope B (MvPolynomial.C (σ := Z)) K
    Function.Injective (fun x : B => T.map (MvPolynomial.C x)) := by
  dsimp only
  let ε := MvPolynomial.eval₂Hom (b.comp aB) y
  let v := MvPolynomial.eval₂Hom (RingHom.id B) z
  let T := compatibleEnvelope B (MvPolynomial.C (σ := Z)) (RingHom.ker ε)
  have hv₀ : v.comp MvPolynomial.C = RingHom.id B :=
    RingHom.ext fun _ => MvPolynomial.eval₂Hom_C _ _ _
  have hv₁ : (b.comp aB).comp v = ε := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change b (aB (v (MvPolynomial.C x))) = ε (MvPolynomial.C x)
      rw [show v (MvPolynomial.C x) = x from MvPolynomial.eval₂Hom_C _ _ _]
      exact (MvPolynomial.eval₂Hom_C (b.comp aB) y x).symm
    · intro w
      change b (aB (v (MvPolynomial.X w))) = ε (MvPolynomial.X w)
      rw [show v (MvPolynomial.X w) = z w from MvPolynomial.eval₂Hom_X' _ _ _]
      exact (hz w).trans (MvPolynomial.eval₂Hom_X' (b.comp aB) y w).symm
  have hv : (RingHom.ker ε).map v ≤ B.ideal := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    apply Ideal.mem_comap.mpr
    have hp₀ : b (aB (v p)) = 0 := (RingHom.congr_fun hv₁ p).trans (RingHom.mem_ker.mp hp)
    have hz₀ : aB (v p) = 0 := happ (hp₀.trans (map_zero b).symm)
    exact hker ▸ (RingHom.mem_ker.mpr hz₀ : v p ∈ RingHom.ker aB)
  let U : CompatibleTarget B MvPolynomial.C (RingHom.ker ε) :=
    ⟨B, v, hv, hv₀.symm ▸ compatible_of_pdMap (RingHom.id B)
      (DividedPowers.DPMorphism.id _).isDPMorphism⟩
  obtain ⟨l, hl, _⟩ := compatibleEnvelope_isCompatibleEnvelope B MvPolynomial.C (RingHom.ker ε) U
  have hleft (x : B) : l (T.map (MvPolynomial.C x)) = x :=
    (RingHom.congr_fun hl.1 (MvPolynomial.C x)).trans (RingHom.congr_fun hv₀ x)
  exact (show Function.LeftInverse l _ from hleft).injective

private theorem finiteRelative_base_injective (i : Tests C) (n : ℕ+)
    (happ : Function.Injective (f.appLE C.U i.1.obj.U i.1.property).hom)
    (z : Fin (i.2.len + 1) × i.1.obj.V → factorialPDBase C a n)
    (hz : ∀ w, (f.appLE C.U i.1.obj.U i.1.property)
      ((pdAugmentation_exists C a n).exists.choose (z w)) = w.2.val) :
    Function.Injective (fun x : factorialPDBase C a n =>
      (finiteRelativeEnvelope C a i n).map (MvPolynomial.C x)) := by
  let B := factorialPDBase C a n
  let aB : B →+* Γ(Y, C.U) := (pdAugmentation_exists C a n).exists.choose
  let b : Γ(Y, C.U) →+* Γ(X, i.1.obj.U) := (f.appLE C.U i.1.obj.U i.1.property).hom
  let Z := Fin (i.2.len + 1) × i.1.obj.V
  let y : Z → Γ(X, i.1.obj.U) := fun w => w.2.val
  let K := RingHom.ker (MvPolynomial.eval₂Hom (b.comp aB) y)
  let T := compatibleEnvelope B (MvPolynomial.C (σ := Z)) K
  have hker : RingHom.ker aB = B.ideal := (pdAugmentation_exists C a n).exists.choose_spec.1
  change Function.Injective (fun x : B => T.map (MvPolynomial.C x))
  exact compatibleEnvelope_base_injective aB b happ hker y z hz

end


section
variable {Gq : GlobalPrism ℚ} (e : (ℚ ⧸ Gq.I) ≃+* ℚ)

private def rationalLineMap :=
  Spec.map (CommRingCat.ofHom ((Polynomial.C : ℚ →+* Polynomial ℚ).comp e.toRingHom))

private def rationalLineSections :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).commRingCatIsoToRingEquiv

private theorem rationalLineScalars (x : ℚ ⧸ Gq.I) :
    openScalars (rationalLineMap e) ⊤ x = rationalLineSections.symm (Polynomial.C (e x)) := by
  dsimp only [openScalars, rationalLineMap]
  have ht : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of (Polynomial ℚ))).Opens) ≤ ⊤)).op =
      𝟙 (op ⊤) := rfl
  rw [ht, CategoryTheory.Functor.map_id, Category.comp_id, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

private def rationalLineChart : DiagonalChart (rationalLineMap e) := by
  classical
  let E := rationalLineSections
  let V : Finset Γ(Spec (CommRingCat.of (Polynomial ℚ)), ⊤) := {E.symm Polynomial.X}
  let w : V := ⟨_, Finset.mem_singleton_self _⟩
  let c := openScalars (rationalLineMap e) ⊤
  let k := MvPolynomial.eval₂Hom c (Subtype.val : V → Γ(Spec (CommRingCat.of (Polynomial ℚ)), ⊤))
  let r := Polynomial.eval₂RingHom ((MvPolynomial.C (σ := V)).comp e.symm.toRingHom) (MvPolynomial.X w)
  have hr : k.comp r = E.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro x
      change k (r (Polynomial.C x)) = E.symm (Polynomial.C x)
      have h₁ : r (Polynomial.C x) = MvPolynomial.C (e.symm x) := Polynomial.eval₂_C _ _
      have h₂ : k (MvPolynomial.C (e.symm x)) = c (e.symm x) := MvPolynomial.eval₂Hom_C _ _ _
      rw [h₁, h₂]
      exact (rationalLineScalars e _).trans (congrArg (E.symm ∘ Polynomial.C) (e.apply_symm_apply x))
    · change k (r Polynomial.X) = E.symm Polynomial.X
      have h : r Polynomial.X = MvPolynomial.X w := Polynomial.eval₂_X _ _
      rw [h]
      exact MvPolynomial.eval₂Hom_X' _ _ _
  exact ⟨⊤, isAffineOpen_top _, V, fun x => ⟨r (E x),
    (RingHom.congr_fun hr (E x)).trans (E.symm_apply_apply x)⟩⟩

private theorem rationalLineSmooth : Smooth (rationalLineMap e) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  apply (RingHom.Smooth.of_bijective e.bijective).comp
  change (algebraMap ℚ (Polynomial ℚ)).Smooth
  rw [RingHom.smooth_algebraMap]
  exact Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℚ Unit)

end

section

private theorem base_difference_detected {Gq : GlobalPrism ℚ} {Y : Scheme.{0}}
    {g : Y ⟶ Spec (CommRingCat.of (ℚ ⧸ Gq.I))} (C : DiagonalChart g) (v : C.V)
    (ev : Γ(Y, C.U) →+* ℚ) :
    let D := (C.pdEnvelope 1).object
    ∃ d ∈ D.ideal, ∀ n : ℕ+,
      let k := truncationIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n
      ∃ r : factorialPDBase C (SimplexCategory.mk 1) n →+*
          Polynomial ℚ ⧸ (Ideal.span {(Polynomial.X : Polynomial ℚ)}) ^ n.val,
        r (Ideal.Quotient.mk k d) = Ideal.Quotient.mk _ Polynomial.X := by
  classical
  let R := ℚ ⧸ Gq.I
  let D := C.pdEnvelope 1
  let I : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
  let γ := DividedPowers.RatAlgebra.dividedPowers I
  let T := DividedPowerRing.of (Polynomial ℚ) I γ
  let p := MvPolynomial.eval₂Hom (openScalars g C.U) (fun (w : Fin 2 × C.V) => w.2.val)
  let z (w : Fin 2 × C.V) := Polynomial.C (ev w.2.val) + if w.1 = 0 then 0 else Polynomial.X
  let c := Polynomial.C.comp (ev.comp (openScalars g C.U))
  let q : MvPolynomial (Fin 2 × C.V) R →+* T := MvPolynomial.eval₂Hom c z
  let ζ := Polynomial.evalRingHom (0 : ℚ)
  have hζ : ζ.comp q = ev.comp p := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change ζ (q (MvPolynomial.C x)) = ev (p (MvPolynomial.C x))
      rw [show q (MvPolynomial.C x) = c x from MvPolynomial.eval₂Hom_C _ _ _,
        show p (MvPolynomial.C x) = openScalars g C.U x from MvPolynomial.eval₂Hom_C _ _ _]
      exact Polynomial.eval_C
    · intro w
      change ζ (q (MvPolynomial.X w)) = ev (p (MvPolynomial.X w))
      rw [show q (MvPolynomial.X w) = z w from MvPolynomial.eval₂Hom_X' _ _ _,
        show p (MvPolynomial.X w) = w.2.val from MvPolynomial.eval₂Hom_X' _ _ _]
      change (z w).eval 0 = ev w.2.val
      by_cases hw : w.1 = 0
      · simp only [z, ite_eq_left hw, add_zero, Polynomial.eval_C]
      · simp only [z, ite_eq_right hw, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero]
  have hI : (RingHom.ker p).map q ≤ T.ideal := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have h := RingHom.congr_fun hζ x
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero] at h
    change q x ∈ I
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact h
  obtain ⟨r, hr, hrp⟩ := pdEnvelopeHom_exists D T q hI (pdMap_from_bot _ _)
  let x := MvPolynomial.X (R := R) ((1 : Fin 2), v) - MvPolynomial.X (0, v)
  have hx : x ∈ RingHom.ker p := by
    rw [RingHom.mem_ker]
    simp only [x, p, map_sub, MvPolynomial.eval₂Hom_X', sub_self]
  let d := D.algebraMap.toRingHom x
  have hd := D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)
  have hrd : r d = Polynomial.X := by
    have h : r d = q x := RingHom.congr_fun hr x
    have hq (w : Fin 2 × C.V) : q (MvPolynomial.X w) = z w := MvPolynomial.eval₂Hom_X' _ _ _
    rw [h]
    change q (MvPolynomial.X ((1 : Fin 2), v) - MvPolynomial.X ((0 : Fin 2), v)) = _
    rw [map_sub, hq, hq]
    simp only [z, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_true, add_zero,
      add_sub_cancel_left]
  refine ⟨d, hd, fun n => ?_⟩
  obtain ⟨w, hw⟩ := factorialQuotient_detection I rfl γ r hrp n
  exact ⟨w, (RingHom.congr_fun hw d).trans (congrArg (Ideal.Quotient.mk _) hrd)⟩

end


/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Over the rational affine line with identity
morphism one can take the same generating set on base and fibre. The double
base diagonal has a nonzero ideal at order two and a surviving second
divided power at order three. The two mixed
blocks are independent variables even when their evaluations coincide. -/
theorem mixed_line_witness :
    ∃ (G : GlobalPrism ℚ) (N : Normalization G) (e : (ℚ ⧸ G.I) ≃+* ℚ),
      G.I = ⊥ ∧ G.IsICrystalline ∧
      let g := Spec.map (CommRingCat.ofHom ((Polynomial.C : ℚ →+* Polynomial ℚ).comp e.toRingHom))
      let f := 𝟙 (Spec (CommRingCat.of (Polynomial ℚ)))
      ∃ hs : Smooth g, letI := hs
        ∃ (C : DiagonalChart g) (i : (above g f C).FullSubcategory × SimplexCategory),
          C.U = ⊤ ∧ i.1.obj.U = ⊤ ∧ i.2.len = 2 ∧
          let a := SimplexCategory.mk 1
          (∃ D, IsMixedDiagram (N.family g f) C a D) ∧
          (∃ y ∈ (factorialPDBase C a 3).ideal,
            (finiteRelativeEnvelope C a i 3).map (MvPolynomial.C ((factorialPDBase C a 3).dividedPowers.dpow 2 y)) ≠ 0) ∧
          ∃ x ∈ (factorialPDBase C a 2).ideal, x ≠ 0 ∧
            (finiteRelativeEnvelope C a i 2).map (MvPolynomial.C x) ≠ 0 ∧
            ∃ (v : Fin 2 × C.V) (w : Fin (i.2.len+1) × i.1.obj.V),
              evalVariable C a i (.inl v) = evalVariable C a i (.inr w) ∧
              MvPolynomial.X (.inl v : Variables C a i) ≠ (MvPolynomial.X (.inr w) : MvPolynomial _ ℚ) := by
  classical
  obtain ⟨Gq, Nq, hI, hc, _⟩ := proper_point_witness
  let e := (Ideal.quotEquivOfEq hI).trans (RingEquiv.quotientBot ℚ)
  let Y := Spec (CommRingCat.of (Polynomial ℚ))
  let g := rationalLineMap e
  let f : Y ⟶ Y := 𝟙 _
  have hg : Smooth g := rationalLineSmooth e
  let : Smooth g := hg
  let : Smooth f := inferInstanceAs (Smooth (𝟙 Y))
  let C := rationalLineChart e
  let a := SimplexCategory.mk 1
  let W : DiagonalChart (f ≫ g) :=
    ⟨⊤, isAffineOpen_top _, C.V, by
      have h : f ≫ g = g := Category.id_comp _
      rw [h]
      exact C.generates⟩
  let i : (above g f C).FullSubcategory × SimplexCategory :=
    (⟨W, le_rfl⟩, SimplexCategory.mk 2)
  let ev : Γ(Y, C.U) →+* ℚ := (Polynomial.evalRingHom 0).comp rationalLineSections.toRingHom
  let v : C.V := ⟨rationalLineSections.symm Polynomial.X, Finset.mem_singleton_self _⟩
  have happ : f.appLE C.U i.1.obj.U i.1.property = 𝟙 (Γ(Y, C.U)) := by
    change Scheme.Hom.app (𝟙 Y : Y ⟶ Y) ⊤ ≫ Y.presheaf.map (𝟙 (op ⊤)) = 𝟙 _
    rw [Scheme.Hom.id_app]
    change (𝟙 (Γ(Y, ⊤))) ≫ Y.presheaf.map (𝟙 (op (⊤ : Y.Opens))) = 𝟙 (Γ(Y, ⊤))
    rw [Y.presheaf.map_id, Category.id_comp]
  have hbase (n : ℕ+) : Function.Injective (fun x : factorialPDBase C a n =>
      (finiteRelativeEnvelope C a i n).map (MvPolynomial.C x)) := by
    let D := C.pdEnvelope a.len
    let q : D.object →+* factorialPDBase C a n :=
      Ideal.Quotient.mk (truncationIdeal D.object ⟨n.val.factorial, Nat.factorial_pos _⟩ n)
    let z (w : Fin (i.2.len+1) × i.1.obj.V) :=
      q (D.algebraMap.toRingHom (MvPolynomial.X ((0 : Fin 2), (w.2 : C.V))))
    have hφ : Function.Injective (f.appLE C.U i.1.obj.U i.1.property).hom := by
      rw [happ]
      exact fun _ _ h => h
    apply finiteRelative_base_injective C a i n hφ z
    intro w
    have h := RingHom.congr_fun (pdAugmentation_exists C a n).exists.choose_spec.2
      (MvPolynomial.X ((0 : Fin 2), (w.2 : C.V)))
    rw [happ]
    change (pdAugmentation_exists C a n).exists.choose (z w) = w.2.val
    exact h.trans (MvPolynomial.eval₂Hom_X' _ _ _)
  obtain ⟨d, hd, hD⟩ := base_difference_detected C v ev
  let D := C.pdEnvelope a.len
  let q (n : ℕ+) : D.object →+* factorialPDBase C a n :=
    Ideal.Quotient.mk (truncationIdeal D.object ⟨n.val.factorial, Nat.factorial_pos _⟩ n)
  have hmem (n : ℕ+) : q n d ∈ (factorialPDBase C a n).ideal := Ideal.mem_map_of_mem (q n) hd
  obtain ⟨s, hs⟩ := hD 2
  have hs' : s (q 2 d) = Ideal.Quotient.mk ((Ideal.span {(Polynomial.X : Polynomial ℚ)}) ^ 2) Polynomial.X := hs
  have hx : q 2 d ≠ 0 := by
    intro h
    rw [h, map_zero] at hs'
    have hz : Ideal.Quotient.mk ((Ideal.span {(Polynomial.X : Polynomial ℚ)}) ^ 2)
        (Polynomial.X ^ 1) = 0 :=
      (congrArg (Ideal.Quotient.mk _) (pow_one _)).trans hs'.symm
    exact truncated_variable_pow_ne_zero (n := 2) (k := 1) (by decide) hz
  obtain ⟨r, hr⟩ := hD 3
  have hr' : r (q 3 d) = Ideal.Quotient.mk ((Ideal.span {(Polynomial.X : Polynomial ℚ)}) ^ 3) Polynomial.X := hr
  let B := factorialPDBase C a 3
  have hy : B.dividedPowers.dpow 2 (q 3 d) ≠ 0 := by
    intro h
    have hp := B.dividedPowers.factorial_mul_dpow_eq_pow (n := 2) (hmem 3)
    rw [h, mul_zero] at hp
    have hzero := congrArg r hp.symm
    rw [map_pow, hr', map_zero] at hzero
    exact truncated_variable_pow_ne_zero (n := 3) (k := 2) (by decide)
      ((map_pow (Ideal.Quotient.mk _) _ _).trans hzero)
  have hy' : (finiteRelativeEnvelope C a i 3).map (MvPolynomial.C (B.dividedPowers.dpow 2 (q 3 d))) ≠ 0 := by
    simpa only [map_zero] using (hbase 3).ne hy
  have hx' : (finiteRelativeEnvelope C a i 2).map (MvPolynomial.C (q 2 d)) ≠ 0 := by
    simpa only [map_zero] using (hbase 2).ne hx
  let w : i.1.obj.V := v
  have hvw : evalVariable C a i (Sum.inl (0, v)) = evalVariable C a i (Sum.inr (0, w)) := by
    dsimp only [evalVariable, Sum.elim_inl, Sum.elim_inr]
    exact congrArg (fun k : Γ(Y, C.U) ⟶ Γ(Y, i.1.obj.U) => k v.val) happ
  have hX : MvPolynomial.X (R := ℚ) (Sum.inl (0, v) : Variables C a i) ≠
      MvPolynomial.X (Sum.inr (0, w)) := by
    intro h
    have he : (Sum.inl (0, v) : Variables C a i) = Sum.inr (0, w) := MvPolynomial.X_injective h
    have he' : (Sum.inl (0, v) : (Fin 2 × C.V) ⊕ (Fin 3 × i.1.obj.V)) = Sum.inr (0, w) := he
    exact Sum.inl_ne_inr he'
  exact ⟨Gq, Nq, e, hI, hc, hg, C, i, rfl, rfl, rfl, mixedDiagram_exists Nq C a,
    ⟨q 3 d, hmem 3, hy'⟩, q 2 d, hmem 2, hx, hx', (0, v), (0, w), hvw, hX⟩

section Sections
attribute [local instance] CrystalSpace.smooth SmoothFamily.smooth
variable (g f)

/-- Paper: Complete Corollary II.3.5.2.3, p. 191. The total index over an open of Y consists
of a base chart in that open and a fibre chart above it, with independent
simplex indices and all simultaneous refinements. -/
@[expose] def sectionsIndex (U : Y.Opens) :
    ObjectProperty ((DiagonalChart g × SimplexCategory) × (DiagonalChart (f ≫ g) × SimplexCategory)) :=
  fun i => i.1.1.U ≤ U ∧ above g f i.1.1 i.2.1

variable {g f}
/-- Paper: Complete Corollary II.3.5.2.3, p. 191. The fibre index of a term of the total diagram. -/
@[expose] def sectionsFibre {U : Y.Opens} (i : (sectionsIndex g f U).FullSubcategory) :
    (above g f i.obj.1.1).FullSubcategory × SimplexCategory :=
  (⟨i.obj.2.1, i.property.2⟩, i.obj.2.2)

/-- Paper: Complete Corollary II.3.5.2.3, p. 191. The single mixed diagram for the iterated
sections calculation. Its transition maps simultaneously substitute and
restrict the variables from the base and the fibre. -/
def IsSectionsDiagram (F : SmoothFamily.{u}) (U : F.base.scheme.Opens)
    (diagram : (sectionsIndex F.base.toBase F.map U).FullSubcategory ⥤ CommAlgCat.{u} F.base.ring) : Prop :=
  ∃ e : ∀ i, diagram.obj i ≃+* MixedRing F.base.normalization i.obj.1.1 i.obj.1.2 (sectionsFibre i),
    (∀ i (x : F.base.ring), e i (algebraMap F.base.ring _ x) =
      baseInclusion F.base.normalization i.obj.1.1 i.obj.1.2 (sectionsFibre i) (algebraMap F.base.ring _ x)) ∧
    ∀ {i j : (sectionsIndex F.base.toBase F.map U).FullSubcategory} (t : i ⟶ j),
      let h : i.obj.1.1.Refines j.obj.1.1 := leOfHom t.hom.1.1
      let k : i.obj.2.1.Refines j.obj.2.1 := leOfHom t.hom.2.1
      let σ : Variables i.obj.1.1 i.obj.1.2 (sectionsFibre i) → Variables j.obj.1.1 j.obj.1.2 (sectionsFibre j) :=
        Sum.map (fun v => (t.hom.1.2.toOrderHom v.1,
          ⟨(F.base.scheme.presheaf.map (homOfLE h.subset).op) v.2.val, h.members _ v.2.property⟩))
          (fun z => (t.hom.2.2.toOrderHom z.1,
            ⟨(F.source.presheaf.map (homOfLE k.subset).op) z.2.val, k.members _ z.2.property⟩))
      let filtration := fun i : (sectionsIndex F.base.toBase F.map U).FullSubcategory =>
        mixedSystem F.base.normalization i.obj.1.1 i.obj.1.2 (sectionsFibre i)
      let coord := fun i => (e i).trans (mixedResidues F.base.normalization i.obj.1.1 i.obj.1.2 (sectionsFibre i))
      ExtendsSubstitution (MvPolynomial.rename σ (R := F.base.ring)).toRingHom
        (algebraMap _ (mixedEnvelope F.base.normalization i.obj.1.1 i.obj.1.2 (sectionsFibre i)))
        (algebraMap _ (mixedEnvelope F.base.normalization j.obj.1.1 j.obj.1.2 (sectionsFibre j))) (filtration i) (filtration j)
        ((coord j).toRingHom.comp ((diagram.map t).hom.toRingHom.comp (coord i).symm.toRingHom))

end Sections

end RelativeDiagonal
end Masullo.ADIV
