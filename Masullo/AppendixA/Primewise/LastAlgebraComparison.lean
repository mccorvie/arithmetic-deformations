module

public import Masullo.AppendixA.Primewise.GraphComplex
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Masullo.AppendixA.Primewise.LastAlgebraComparison_Imports

/-! Complete, Appendix A.

ADI v1, §4.1.2, pp. 42–45: Lemma 4.1.9 and Proposition 4.1.10.

The sections at the last algebra into the completed Aomoto–Jackson complex of a polynomial
graph, their invertibility after `(p, h)`-completion in `D(A_p)`, and the comparison of the
integral pullback of (3.4.13) with the primewise graph maps.

Derived `(p, h)`-completions and the derived limits `R lim` are modeled by termwise
`(p, h)`-adic completion, following `Masullo.ADI.overHat` for `D(Ŝ)`: the terms are flat over
the base and the towers are termwise surjective, as the proof of Lemma 4.1.9 notes. -/

public section
noncomputable section
namespace Masullo.ADI.Primewise

open CategoryTheory
open Masullo.ADII (h qInt)
open TauCeti
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

local instance instPrimeFactSec4e (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-! ### Private helpers: the `(p, h)`-adic completion of `S` as a tower limit -/

section ApAdicHelpers

variable (p : Nat.Primes)

private theorem s4e_rect_le_pow (n : ℕ) : rectIdeal p S n n ≤ phIdeal p S ^ n := by
  rw [rectIdeal, Ideal.span_le]
  rintro x (rfl | rfl)
  · exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n
  · exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) n

private theorem s4e_pow_le_rect (n : ℕ) : phIdeal p S ^ (2 * n) ≤ rectIdeal p S n n := by
  have hJ : phIdeal p S = Ideal.span {(p.val : S)} ⊔ Ideal.span {algebraMap S S h} := by
    rw [phIdeal, Ideal.span_insert]
  have hR : rectIdeal p S n n =
      Ideal.span {(p.val : S)} ^ n ⊔ Ideal.span {algebraMap S S h} ^ n := by
    rw [rectIdeal, Ideal.span_insert, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  rw [hJ, hR, two_mul]
  exact Ideal.sup_pow_add_le_pow_sup_pow

private theorem s4e_level_le_pow (n : ℕ) : (diagSystem p S).level n ≤ phIdeal p S ^ n :=
  s4e_rect_le_pow p n

private theorem s4e_pow_le_level (n : ℕ) : phIdeal p S ^ (2 * n) ≤ (diagSystem p S).level n :=
  s4e_pow_le_rect p n

/-- Evaluation of a compatible family at level `n`. -/
private noncomputable def s4eEval (n : ℕ) : (diagSystem p S).limit →+* S ⧸ (diagSystem p S).level n :=
  (Pi.evalRingHom _ n).comp (diagSystem p S).limit.subtype

private theorem s4eEval_apply (n : ℕ) (x : (diagSystem p S).limit) : s4eEval p n x = x.val n := rfl

private theorem s4eToAdic_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (phIdeal p S) hle).comp
        ((Ideal.Quotient.factor (s4e_level_le_pow p n)).comp (s4eEval p n)) =
      (Ideal.Quotient.factor (s4e_level_le_pow p m)).comp (s4eEval p m) := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have hm : x.val m = Ideal.Quotient.mk _ a := by
    rw [← System.compat _ x hle, ← ha]
    rfl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, s4eEval_apply, s4eEval_apply,
    ← ha, hm, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
  rfl

/-- The tower limit to Mathlib's adic completion. -/
private noncomputable def s4eToAdic : (diagSystem p S).limit →+* AdicCompletion (phIdeal p S) S :=
  AdicCompletion.liftRingHom (phIdeal p S)
    (fun n ↦ (Ideal.Quotient.factor (s4e_level_le_pow p n)).comp (s4eEval p n))
    (fun hle ↦ s4eToAdic_compat p hle)

private theorem s4eToAdic_evalₐ (x : (diagSystem p S).limit) (n : ℕ) (a : S)
    (ha : x.val n = Ideal.Quotient.mk ((diagSystem p S).level n) a) :
    AdicCompletion.evalₐ (phIdeal p S) n (s4eToAdic p x) = Ideal.Quotient.mk _ a := by
  rw [s4eToAdic, AdicCompletion.evalₐ_liftRingHom _ _ (fun hle ↦ s4eToAdic_compat p hle), RingHom.comp_apply, s4eEval_apply, ha,
    Ideal.Quotient.factor_mk]

/-- Mathlib's adic completion to the tower limit, reading level `n` at level `2n`. -/
private noncomputable def s4eOfAdic (y : AdicCompletion (phIdeal p S) S) : (diagSystem p S).limit :=
  ⟨fun n ↦ Ideal.Quotient.factor (s4e_pow_le_level p n) (AdicCompletion.evalₐ _ (2 * n) y), by
    rw [System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ y
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, System.step, Ideal.Quotient.factor_mk,
      Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    have := AdicCompletion.Ideal.mk_eq_mk (phIdeal p S) (show 2 * n ≤ 2 * (n + 1) by omega) c
    rw [Ideal.Quotient.eq] at this
    exact s4e_pow_le_level p n this⟩

private theorem s4eOfAdic_val (y : AdicCompletion (phIdeal p S) S) (n : ℕ) :
    (s4eOfAdic p y).val n =
      Ideal.Quotient.factor (s4e_pow_le_level p n) (AdicCompletion.evalₐ _ (2 * n) y) := rfl

private theorem s4e_evalₐ_compat (y : AdicCompletion (phIdeal p S) S) {m n : ℕ} (hmn : m ≤ n)
    (a : S) (ha : AdicCompletion.evalₐ _ n y = Ideal.Quotient.mk _ a) :
    AdicCompletion.evalₐ _ m y = Ideal.Quotient.mk _ a := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ y
  rw [AdicCompletion.evalₐ_mk] at ha ⊢
  rw [← AdicCompletion.Ideal.mk_eq_mk (phIdeal p S) hmn c, Ideal.Quotient.eq]
  rw [Ideal.Quotient.eq] at ha
  exact Ideal.pow_le_pow_right hmn ha

private theorem s4e_ofAdic_toAdic (x : (diagSystem p S).limit) :
    s4eOfAdic p (s4eToAdic p x) = x := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (2 * n))
  have hn : x.val n = Ideal.Quotient.mk _ a := by
    rw [← System.compat _ x (show n ≤ 2 * n by omega), ← ha]
    rfl
  rw [s4eOfAdic_val, s4eToAdic_evalₐ p x (2 * n) a ha.symm, Ideal.Quotient.factor_mk, hn]

private theorem s4e_toAdic_ofAdic (y : AdicCompletion (phIdeal p S) S) :
    s4eToAdic p (s4eOfAdic p y) = y := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (2 * n) y)
  have hv : (s4eOfAdic p y).val n = Ideal.Quotient.mk _ a := by
    rw [s4eOfAdic_val, ← ha, Ideal.Quotient.factor_mk]
  rw [s4eToAdic_evalₐ p _ n a hv, s4e_evalₐ_compat p y (show n ≤ 2 * n by omega) a ha.symm]

private theorem s4eToAdic_of (s : S) :
    s4eToAdic p ((diagSystem p S).of s) = algebraMap S (AdicCompletion (phIdeal p S) S) s := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [s4eToAdic_evalₐ p _ n s rfl, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
    AdicCompletion.evalₐ_of]

end ApAdicHelpers

/-! ### Private helpers: non-vacuity in `D(A_p)` -/

section WitnessHelpers

variable (p : Nat.Primes)

/-- The character `S → ℤ/n`, `q ↦ 1`, killing `h` (and `(p, h)` for `n = p`). -/
private noncomputable def s4eChi (n : ℕ) : S →+* ZMod n :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod n)) 1

private theorem s4eChi_h (n : ℕ) : s4eChi n h = 0 := by
  rw [s4eChi, h, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_one, sub_self]

private theorem s4eChi_ph (r : S) (hr : r ∈ phIdeal p S) : s4eChi p.val r = 0 := by
  have : phIdeal p S ≤ RingHom.ker (s4eChi p.val) := by
    rw [phIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, Algebra.algebraMap_self_apply, s4eChi_h]
  exact this hr

private theorem s4e_adic_nontrivial {M : Type} [AddCommGroup M] [Module S M]
    (π : M →+ ZMod p.val) (hπ : ∀ (r : S) (x : M), π (r • x) = s4eChi p.val r * π x)
    (x₀ : M) (hx₀ : π x₀ ≠ 0) : ¬ Subsingleton (AdicCompletion (phIdeal p S) M) := by
  intro hsub
  apply hx₀
  have h0 : AdicCompletion.of (phIdeal p S) M x₀ = 0 := Subsingleton.elim _ _
  have h1 := congrArg (AdicCompletion.eval (phIdeal p S) M 1) h0
  rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  refine Submodule.smul_induction_on h1 (fun r hr y _ ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [hπ, s4eChi_ph p r (by rwa [pow_one] at hr), zero_mul]
  · rw [map_add, ha, hb, add_zero]

private noncomputable def s4eChiBar (n : ℕ) : S ⧸ (Ideal.span {h ^ 1} : Ideal S) →+* ZMod n :=
  Ideal.Quotient.lift _ (s4eChi n) fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, pow_one, s4eChi_h, mul_zero]

/-- The residue map `S → S/(h)` as an `S`-linear map into the restricted module. -/
private noncomputable def s4eResHom : ModuleCat.of S S ⟶
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S))).obj
      (ModuleCat.of (S ⧸ (Ideal.span {h ^ 1} : Ideal S)) (S ⧸ (Ideal.span {h ^ 1} : Ideal S))) :=
  ModuleCat.ofHom
    { toFun := fun s ↦ Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S) s
      map_add' := map_add _
      map_smul' := fun r s ↦ by
        rw [smul_eq_mul, map_mul]
        rfl }

/-- Its adjoint `(S/h) ⊗_S S → S/h`. -/
private noncomputable def s4eResAdj :
    (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S))).obj
      (ModuleCat.of S S) ⟶
    ModuleCat.of (S ⧸ (Ideal.span {h ^ 1} : Ideal S)) (S ⧸ (Ideal.span {h ^ 1} : Ideal S)) :=
  ((ModuleCat.extendRestrictScalarsAdj
    (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S))).homEquiv _ _).symm s4eResHom

private theorem s4eResAdj_one_tmul :
    s4eResAdj ((1 : S ⧸ (Ideal.span {h ^ 1} : Ideal S)) ⊗ₜ[S, Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S)] (1 : S)) = 1 := by
  have := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (φ := s4eResAdj) (m := (1 : S))
  rw [s4eResAdj, Equiv.apply_symm_apply] at this
  exact this.symm.trans (map_one (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S)))

private theorem s4e_not_isZero_Q_single {A : Type} [CommRing A]
    (F : ModuleCat.{0} S ⥤ ModuleCat.{0} A) [F.PreservesZeroMorphisms] (X : ModuleCat.{0} S)
    (hX : ¬ Limits.IsZero (F.obj X)) :
    ¬ Limits.IsZero ((F.mapHomologicalComplex (.up ℕ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q).obj
        ((HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).obj X)) := by
  intro hZ
  apply hX
  let K := (F.mapHomologicalComplex (.up ℕ)).obj
    ((HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).obj X)
  have h1 : Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) 0).obj
      (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat))) :=
    Functor.map_isZero _ hZ
  have h2 : Limits.IsZero ((K.extend ComplexShape.embeddingUpNat).homology 0) :=
    h1.of_iso (((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} A) 0).app _).symm)
  have h3 : Limits.IsZero (K.homology 0) :=
    h2.of_iso (K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).symm
  have h4 : Limits.IsZero (((HomologicalComplex.single (ModuleCat.{0} A) (.up ℕ) 0).obj
      (F.obj X)).homology 0) :=
    h3.of_iso ((HomologicalComplex.homologyFunctor _ _ 0).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).app X)).symm
  exact h4.of_iso (HomologicalComplex.singleObjHomologySelfIso _ _ _).symm

end WitnessHelpers

/-! ### Completion into `D(A_p)` -/

section DerivedBase

variable (p : Nat.Primes)

/-- Paper: Complete Lemma A.4.1.10, p. 509. Degreewise `(p, h)`-adic completion, with the canonical action of
`A_p` in its `(p, h)`-adic model `lim S/(p, h)ⁿ`. -/
@[expose] def phCompletion : ModuleCat.{0} S ⥤ ModuleCat.{0} (AdicCompletion (phIdeal p S) S) where
  obj M := ModuleCat.of _ (AdicCompletion (phIdeal p S) M)
  map f := ModuleCat.ofHom (AdicCompletion.map (phIdeal p S) f.hom)
  map_id M := congrArg ModuleCat.ofHom (AdicCompletion.map_id (phIdeal p S) M)
  map_comp f g := congrArg ModuleCat.ofHom (AdicCompletion.map_comp (phIdeal p S) f.hom g.hom).symm

instance instPhCompletionPreservesZeroSec4e : (phCompletion p).PreservesZeroMorphisms where
  map_zero X Y := congrArg ModuleCat.ofHom (map_zero (AdicCompletion.map (phIdeal p S) (M := X) (N := Y)))

/-- Paper: Complete Definition A.4.1.1, p. 506. The `(p, h)`-adic completion of `S`, which carries the action
on `phCompletion`, is `A_p = ℤ_p[[h]]` compatibly with `q ↦ 1 + h`. -/
theorem exists_apEquiv_adic : ∃ e : AdicCompletion (phIdeal p S) S ≃+* PowerSeries (PadicInt p.val),
    ∀ s : S, e (algebraMap S _ s) = toAp p s := by
  obtain ⟨e₀, he₀⟩ := exists_apEquiv p
  let ψ : (diagSystem p S).limit ≃+* AdicCompletion (phIdeal p S) S :=
    RingEquiv.ofBijective (s4eToAdic p)
      ⟨Function.LeftInverse.injective (s4e_ofAdic_toAdic p),
        Function.RightInverse.surjective (s4e_toAdic_ofAdic p)⟩
  refine ⟨ψ.symm.trans e₀, fun s ↦ ?_⟩
  have : ψ.symm (algebraMap S _ s) = (diagSystem p S).of s := by
    rw [RingEquiv.symm_apply_eq]
    exact (s4eToAdic_of p s).symm
  rw [RingEquiv.trans_apply, this, he₀]

/-- Paper: Complete Lemma A.4.1.10, p. 509. Reduction `M ↦ M/hᵐM` of an `S`-module, as an `S`-module. -/
@[expose] def hReduction (m : ℕ) : ModuleCat.{0} S ⥤ ModuleCat.{0} S :=
  ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {h ^ m})) ⋙
    ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {h ^ m}))

instance instHReductionPreservesZeroSec4e (m : ℕ) : (hReduction m).PreservesZeroMorphisms :=
  inferInstanceAs ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {h ^ m})) ⋙
    ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {h ^ m}))).PreservesZeroMorphisms)

/-- Paper: Complete Lemma A.4.1.10, p. 509, display (A.4.1.14). `L ↦ L_p`, the `(p, h)`-completion of a complex
of `S`-modules, placed in `D(A_p)`.
Deviation: `R lim_m R lim_a` is computed termwise, as the proof of Lemma 4.1.9 justifies for the
complexes used here; on complexes with `(p, h)`-complete terms this is the identity on terms. -/
@[expose] def overAp :
    CochainComplex (ModuleCat.{0} S) ℕ ⥤ DerivedCategory (ModuleCat.{0} (AdicCompletion (phIdeal p S) S)) :=
  ((phCompletion p).mapHomologicalComplex (.up ℕ)) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- Paper: Complete Lemma A.4.1.10, p. 509, display (A.4.1.14). `L ↦ L_{p,m} = R lim_a (L/hᵐL)/pᵃ` in `D(A_p)`.
Deviation: computed termwise, as for `overAp`. -/
@[expose] def overApMod (m : ℕ) :
    CochainComplex (ModuleCat.{0} S) ℕ ⥤ DerivedCategory (ModuleCat.{0} (AdicCompletion (phIdeal p S) S)) :=
  ((hReduction m ⋙ phCompletion p).mapHomologicalComplex (.up ℕ)) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- Paper: Complete Lemma A.4.1.10, p. 509. Non-vacuity: the completed rank-one module is nonzero, also in
`D(A_p)` after reduction modulo `h`. -/
theorem overAp_witness :
    ¬ Limits.IsZero ((phCompletion p).obj (ModuleCat.of S S)) ∧
      ¬ Limits.IsZero ((overAp p).obj ((HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).obj (ModuleCat.of S S))) ∧
      ¬ Limits.IsZero ((overApMod p 1).obj ((HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).obj (ModuleCat.of S S))) := by
  have h1 : ¬ Limits.IsZero ((phCompletion p).obj (ModuleCat.of S S)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    refine s4e_adic_nontrivial p (s4eChi p.val).toAddMonoidHom
      (fun r x ↦ map_mul (s4eChi p.val) r x) (1 : S) ?_
    have key : s4eChi p.val 1 ≠ 0 := by
      rw [map_one]
      exact one_ne_zero
    exact key
  have h3 : ¬ Limits.IsZero ((hReduction 1 ⋙ phCompletion p).obj (ModuleCat.of S S)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    let π : ((hReduction 1).obj (ModuleCat.of S S) : Type) →+ ZMod p.val :=
      (s4eChiBar p.val).toAddMonoidHom.comp s4eResAdj.hom.toAddMonoidHom
    refine s4e_adic_nontrivial p π (fun r x ↦ ?_)
      ((1 : S ⧸ (Ideal.span {h ^ 1} : Ideal S)) ⊗ₜ[S, Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S)] (1 : S)) ?_
    · have key : ∀ x' : ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S))).obj
          (ModuleCat.of S S) : Type),
          s4eChiBar p.val (s4eResAdj.hom (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S) r • x')) =
            s4eChi p.val r * s4eChiBar p.val (s4eResAdj.hom x') := fun x' ↦ by
        rw [map_smul, smul_eq_mul, map_mul, s4eChiBar, Ideal.Quotient.lift_mk]
      exact key x
    · have key : s4eChiBar p.val (s4eResAdj
          ((1 : S ⧸ (Ideal.span {h ^ 1} : Ideal S)) ⊗ₜ[S, Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S)] (1 : S))) ≠ 0 := by
        rw [s4eResAdj_one_tmul, map_one]
        exact one_ne_zero
      exact key
  exact ⟨h1, s4e_not_isZero_Q_single (phCompletion p) (ModuleCat.of S S) h1,
    s4e_not_isZero_Q_single (hReduction 1 ⋙ phCompletion p) (ModuleCat.of S S) h3⟩

end DerivedBase

/-! ### Private helpers: relabelling maps of Jackson complexes -/

section RelabelHelpers

variable {A B : Type} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
  {e e' : ℕ} (ι : Fin e ↪o Fin e')

private theorem s4e_exists_of_range {r : ℕ} (K : Fin r ↪o Fin e')
    (hK : ∀ k, K k ∈ Set.range ι) : ∃ J : Fin r ↪o Fin e, K = J.trans ι := by
  choose g hg using hK
  refine ⟨OrderEmbedding.ofStrictMono g fun ⦃a b⦄ hab ↦ ?_, ?_⟩
  · have : ι (g a) < ι (g b) := by rw [hg, hg]; exact K.lt_iff_lt.mpr hab
    exact ι.lt_iff_lt.mp this
  · ext k
    exact congrArg Fin.val (hg k).symm

private theorem s4e_trans_injective {r : ℕ} :
    Function.Injective fun J : Fin r ↪o Fin e ↦ J.trans ι := by
  intro J J' hJ
  ext k
  have := congrArg (fun K : Fin r ↪o Fin e' ↦ K k) hJ
  simp only [RelEmbedding.trans_apply] at this
  exact congrArg Fin.val (ι.injective this)

/-- Relabel the wedges along `ι`, applying `φ` to the coefficients, and kill off-range wedges. -/
private noncomputable def s4eRelabel (φ : A →ₗ[S] B) (r : ℕ) :
    ((Fin r ↪o Fin e) → A) →ₗ[S] ((Fin r ↪o Fin e') → B) := by
  classical
  exact LinearMap.pi fun K ↦
    if hK : ∃ J : Fin r ↪o Fin e, K = J.trans ι then φ ∘ₗ LinearMap.proj hK.choose else 0

private theorem s4eRelabel_trans (φ : A →ₗ[S] B) (r : ℕ) (x : (Fin r ↪o Fin e) → A)
    (J : Fin r ↪o Fin e) : s4eRelabel ι φ r x (J.trans ι) = φ (x J) := by
  have hK : ∃ J' : Fin r ↪o Fin e, J.trans ι = J'.trans ι := ⟨J, rfl⟩
  simp only [s4eRelabel, LinearMap.pi_apply, dite_eq_left hK, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [← s4e_trans_injective ι hK.choose_spec]

private theorem s4eRelabel_off (φ : A →ₗ[S] B) (r : ℕ) (x : (Fin r ↪o Fin e) → A)
    (K : Fin r ↪o Fin e') (hK : ∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) :
    s4eRelabel ι φ r x K = 0 := by
  have hK' : ¬ ∃ J : Fin r ↪o Fin e, K = J.trans ι := fun ⟨J, hJ⟩ ↦ hK J hJ
  simp only [s4eRelabel, LinearMap.pi_apply, dite_eq_right hK', LinearMap.zero_apply]

private theorem s4eRelabel_comm (D : Fin e → A →ₗ[S] A) (D' : Fin e' → B →ₗ[S] B)
    (φ : A →ₗ[S] B) (hφ : ∀ i a, φ (D i a) = D' (ι i) (φ a))
    (hnew : ∀ j, j ∉ Set.range ι → ∀ a, D' j (φ a) = 0) (r : ℕ) (x : (Fin r ↪o Fin e) → A) :
    ADII.jacksonDifferential D' r (s4eRelabel ι φ r x) =
      s4eRelabel ι φ (r + 1) (ADII.jacksonDifferential D r x) := by
  funext K
  by_cases hK : ∃ J : Fin (r + 1) ↪o Fin e, K = J.trans ι
  · obtain ⟨J, rfl⟩ := hK
    rw [s4eRelabel_trans]
    simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : j.succAboveOrderEmb.trans (J.trans ι) = (j.succAboveOrderEmb.trans J).trans ι := rfl
    rw [this, s4eRelabel_trans, RelEmbedding.trans_apply, hφ]
  · rw [s4eRelabel_off ι φ _ _ K fun J hJ ↦ hK ⟨J, hJ⟩]
    simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hJ : ∃ J : Fin r ↪o Fin e, j.succAboveOrderEmb.trans K = J.trans ι
    · obtain ⟨J, hJ⟩ := hJ
      have hj : K j ∉ Set.range ι := by
        rintro hKj
        refine hK (s4e_exists_of_range ι K fun k ↦ ?_)
        rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k', rfl⟩
        · exact hKj
        · refine ⟨J k', ?_⟩
          have := congrArg (fun L : Fin r ↪o Fin e' ↦ L k') hJ
          simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply] at this
          exact this.symm
      rw [hJ, s4eRelabel_trans, hnew _ hj, smul_zero]
    · rw [s4eRelabel_off ι φ _ _ _ fun J' hJ' ↦ hJ ⟨J', hJ'⟩, map_zero, smul_zero]

private theorem s4e_jacksonComplex_d (D : Fin e → A →ₗ[S] A)
    (comm : ∀ i j, Function.Commute (D i) (D j)) (r : ℕ) :
    (ADII.jacksonComplex D comm).d r (r + 1) = ModuleCat.ofHom (ADII.jacksonDifferential D r) :=
  CochainComplex.of_d (V := ModuleCat S) (α := ℕ)
    (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin e) → A))
    (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential D b)) r

private theorem s4e_exists_relabelHom (D : Fin e → A →ₗ[S] A)
    (comm : ∀ i j, Function.Commute (D i) (D j)) (D' : Fin e' → B →ₗ[S] B)
    (comm' : ∀ i j, Function.Commute (D' i) (D' j))
    (φ : A →ₗ[S] B) (hφ : ∀ i a, φ (D i a) = D' (ι i) (φ a))
    (hnew : ∀ j, j ∉ Set.range ι → ∀ a, D' j (φ a) = 0) :
    ∃ F : ADII.jacksonComplex D comm ⟶ ADII.jacksonComplex D' comm',
      (∀ r x (J : Fin r ↪o Fin e), F.f r x (J.trans ι) = φ (x J)) ∧
      ∀ r x (K : Fin r ↪o Fin e'), (∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) → F.f r x K = 0 := by
  refine ⟨CochainComplex.ofHom (fun r ↦ ModuleCat.ofHom (s4eRelabel ι φ r)) fun r ↦ ?_,
    fun r x J ↦ s4eRelabel_trans ι φ r x J, fun r x K hK ↦ s4eRelabel_off ι φ r x K hK⟩
  rw [s4e_jacksonComplex_d, s4e_jacksonComplex_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (s4eRelabel_comm ι D D' φ hφ hnew r y).symm)

end RelabelHelpers

section LinearHelpers

private theorem s4e_algebraMap_of_h {A B : Type*} [CommRing A] [CommRing B] [Algebra S A]
    [Algebra S B] (f : A →+* B) (hf : f (algebraMap S A h) = algebraMap S B h) (s : S) :
    f (algebraMap S A s) = algebraMap S B s := by
  have key : f.comp (algebraMap S A) = algebraMap S B := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((f.comp (algebraMap S A)).comp Polynomial.C)
        ((algebraMap S B).comp Polynomial.C)) a
    · have hX : (Polynomial.X : S) = h + 1 := by rw [h, sub_add_cancel]
      rw [RingHom.comp_apply, hX, map_add, map_one, map_add, map_one, hf, map_add, map_one]
  exact RingHom.congr_fun key s

/-- A ring map of `S`-algebras preserving `h` as an `S`-linear map. -/
private noncomputable def s4eLin {A B : Type*} [CommRing A] [CommRing B] [Algebra S A]
    [Algebra S B] (f : A →+* B) (hf : f (algebraMap S A h) = algebraMap S B h) : A →ₗ[S] B where
  toFun := f
  map_add' := map_add f
  map_smul' s x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, s4e_algebraMap_of_h f hf, RingHom.id_apply]

private theorem s4eLin_apply {A B : Type*} [CommRing A] [CommRing B] [Algebra S A]
    [Algebra S B] (f : A →+* B) (hf : f (algebraMap S A h) = algebraMap S B h) (x : A) :
    s4eLin f hf x = f x := rfl

end LinearHelpers

section EnvelopeHelpers

variable (p : Nat.Primes)
variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))
  {e' : ℕ} (ι : Fin e ↪ Fin e') (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
  (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))

private theorem s4e_completeToHPrec_h (m : ℕ) :
    completeToHPrec p I m (algebraMap S (envelopeComplete p I) h) =
      algebraMap S (envelopeHPrec p I m) h := rfl

private theorem s4e_envelopeCompleteMap_val (x : envelopeComplete p I) (n : ℕ) (y : envelopeAlg p I)
    (hy : x.val n = Ideal.Quotient.mk _ y) :
    (envelopeCompleteMap p I ι I' hI x).val n = Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
  change Ideal.quotientMap _ _ _ (x.val n) = _
  rw [hy]
  rfl

private theorem s4e_envelopeHPrecMap_val (m : ℕ) (x : envelopeHPrec p I m) (a : ℕ) (y : envelopeAlg p I)
    (hy : x.val a = Ideal.Quotient.mk _ y) :
    (envelopeHPrecMap p I ι I' hI m x).val a = Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
  change Ideal.quotientMap _ _ _ (x.val a) = _
  rw [hy]
  rfl

private theorem s4e_envelopeCompleteMap_h :
    envelopeCompleteMap p I ι I' hI (algebraMap S (envelopeComplete p I) h) =
      algebraMap S (envelopeComplete p I') h := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [s4e_envelopeCompleteMap_val p I ι I' hI _ n (algebraMap S _ h) rfl, envelopeAlgMap_h]
  rfl

private theorem s4e_envelopeHPrecMap_h (m : ℕ) :
    envelopeHPrecMap p I ι I' hI m (algebraMap S (envelopeHPrec p I m) h) =
      algebraMap S (envelopeHPrec p I' m) h := by
  refine Subtype.ext (funext fun a ↦ ?_)
  rw [s4e_envelopeHPrecMap_val p I ι I' hI m _ a (algebraMap S _ h) rfl, envelopeAlgMap_h]
  rfl

private theorem s4e_envelopeCompleteMap_jackson (i : Fin e) (x : envelopeComplete p I) :
    envelopeCompleteMap p I ι I' hI (jacksonComplete p I i x) =
      jacksonComplete p I' (ι i) (envelopeCompleteMap p I ι I' hI x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [s4e_envelopeCompleteMap_val p I ι I' hI _ n _ (jacksonComplete_spec p I i x n y hy.symm),
    jacksonComplete_spec p I' (ι i) _ n _ (s4e_envelopeCompleteMap_val p I ι I' hI x n y hy.symm),
    envelopeAlgMap_jackson]

private theorem s4e_envelopeCompleteMap_jackson_new (j : Fin e') (hj : j ∉ Set.range ι)
    (x : envelopeComplete p I) :
    jacksonComplete p I' j (envelopeCompleteMap p I ι I' hI x) = 0 := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [jacksonComplete_spec p I' j _ n _ (s4e_envelopeCompleteMap_val p I ι I' hI x n y hy.symm),
    envelopeAlgMap_jackson_new p I ι I' hI j hj, map_zero]
  rfl

private theorem s4e_envelopeHPrecMap_jackson (m : ℕ) (i : Fin e) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I ι I' hI m (jacksonHPrec p I m i x) =
      jacksonHPrec p I' m (ι i) (envelopeHPrecMap p I ι I' hI m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [s4e_envelopeHPrecMap_val p I ι I' hI m _ a _ (jacksonHPrec_spec p I m i x a y hy.symm),
    jacksonHPrec_spec p I' m (ι i) _ a _ (s4e_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_jackson]

private theorem s4e_envelopeHPrecMap_jackson_new (m : ℕ) (j : Fin e') (hj : j ∉ Set.range ι)
    (x : envelopeHPrec p I m) :
    jacksonHPrec p I' m j (envelopeHPrecMap p I ι I' hI m x) = 0 := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [jacksonHPrec_spec p I' m j _ a _ (s4e_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_jackson_new p I ι I' hI j hj, map_zero]
  rfl

end EnvelopeHelpers

/-! ### Maps of complexes from Lemma 4.1.8 -/

section ComplexMaps

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

/-- Paper: Complete Lemma A.4.1.9, p. 509. The projection `E_p → E_{p,m}` is `S`-linear. -/
theorem completeToHPrec_algebraMap (m : ℕ) (s : S) :
    completeToHPrec p I m (algebraMap S (envelopeComplete p I) s) =
      algebraMap S (envelopeHPrec p I m) s := rfl

/-- Paper: Complete Definition A.4.1.7, p. 508. The projection `J_p(P, I) → J_{p,m}(P, I)` acts on the
coefficient of every wedge. -/
theorem exists_toHPrecComplex (m : ℕ) : ∃ F : completeComplex p I ⟶ hPrecComplex p I m,
    ∀ r x J, F.f r x J = completeToHPrec p I m (x J) := by
  obtain ⟨F, hF, -⟩ := s4e_exists_relabelHom (RelEmbedding.refl (α := Fin e) (· ≤ ·))
    (jacksonComplete p I) (jacksonComplete_commute p I) (jacksonHPrec p I m)
    (jacksonHPrec_commute p I m)
    (s4eLin (completeToHPrec p I m) (s4e_completeToHPrec_h p I m))
    (fun i a ↦ completeToHPrec_jackson p I m i a) (fun j hj ↦ (hj ⟨j, rfl⟩).elim)
  exact ⟨F, fun r x J ↦ hF r x J⟩

/-- Paper: Complete Definition A.4.1.7, p. 508. The projection `J_p(P, I) → J_{p,m}(P, I)`. -/
def toHPrecComplex (m : ℕ) : completeComplex p I ⟶ hPrecComplex p I m :=
  (exists_toHPrecComplex p I m).choose

/-- Paper: Complete Definition A.4.1.7, p. 508. `toHPrecComplex` acts coefficientwise by `completeToHPrec`. -/
theorem toHPrecComplex_apply (m : ℕ) (r : ℕ) (x : (completeComplex p I).X r) (J : Fin r ↪o Fin e) :
    (toHPrecComplex p I m).f r x J = completeToHPrec p I m (x J) :=
  (exists_toHPrecComplex p I m).choose_spec r x J

variable {e' : ℕ} (ι : Fin e ↪o Fin e') (I' : Ideal (MvPolynomial (Fin e') (Sp p)))

/-- Paper: Complete Lemma A.4.1.9, p. 509. The exterior map of a polynomial factor inclusion is a strict map
`J_p(P, I) → J_p(P', I')`: it keeps each wedge, relabelled along the order-preserving inclusion
of variables, and applies the induced map of Lemma 4.1.5 to its coefficient. -/
theorem exists_faceComplete
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    ∃ F : completeComplex p I ⟶ completeComplex p I',
      (∀ r x (J : Fin r ↪o Fin e),
        F.f r x (J.trans ι) = envelopeCompleteMap p I ι.toEmbedding I' hI (x J)) ∧
      ∀ r x (K : Fin r ↪o Fin e'), (∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) → F.f r x K = 0 :=
  s4e_exists_relabelHom ι (jacksonComplete p I) (jacksonComplete_commute p I)
    (jacksonComplete p I') (jacksonComplete_commute p I')
    (s4eLin (envelopeCompleteMap p I ι.toEmbedding I' hI)
      (s4e_envelopeCompleteMap_h p I ι.toEmbedding I' hI))
    (fun i a ↦ s4e_envelopeCompleteMap_jackson p I ι.toEmbedding I' hI i a)
    (fun j hj a ↦ s4e_envelopeCompleteMap_jackson_new p I ι.toEmbedding I' hI j hj a)

/-- Paper: Complete Lemma A.4.1.9, p. 509. The exterior map of a polynomial factor inclusion on `J_p`. -/
def faceComplete (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    completeComplex p I ⟶ completeComplex p I' :=
  (exists_faceComplete p I ι I' hI).choose

/-- Paper: Complete Lemma A.4.1.9, p. 509. `faceComplete` relabels wedges along `ι` and kills off-range
wedges. -/
theorem faceComplete_spec (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    (∀ r x (J : Fin r ↪o Fin e),
      (faceComplete p I ι I' hI).f r x (J.trans ι) =
        envelopeCompleteMap p I ι.toEmbedding I' hI (x J)) ∧
    ∀ r x (K : Fin r ↪o Fin e'), (∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) →
      (faceComplete p I ι I' hI).f r x K = 0 :=
  (exists_faceComplete p I ι I' hI).choose_spec

/-- Paper: Complete Lemma A.4.1.9, p. 509. The exterior map of a polynomial factor inclusion is a strict map
`J_{p,m}(P, I) → J_{p,m}(P', I')`. -/
theorem exists_faceHPrec (m : ℕ)
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    ∃ F : hPrecComplex p I m ⟶ hPrecComplex p I' m,
      (∀ r x (J : Fin r ↪o Fin e),
        F.f r x (J.trans ι) = envelopeHPrecMap p I ι.toEmbedding I' hI m (x J)) ∧
      ∀ r x (K : Fin r ↪o Fin e'), (∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) → F.f r x K = 0 :=
  s4e_exists_relabelHom ι (jacksonHPrec p I m) (jacksonHPrec_commute p I m)
    (jacksonHPrec p I' m) (jacksonHPrec_commute p I' m)
    (s4eLin (envelopeHPrecMap p I ι.toEmbedding I' hI m)
      (s4e_envelopeHPrecMap_h p I ι.toEmbedding I' hI m))
    (fun i a ↦ s4e_envelopeHPrecMap_jackson p I ι.toEmbedding I' hI m i a)
    (fun j hj a ↦ s4e_envelopeHPrecMap_jackson_new p I ι.toEmbedding I' hI m j hj a)

/-- Paper: Complete Lemma A.4.1.9, p. 509. The exterior map of a polynomial factor inclusion on `J_{p,m}`. -/
def faceHPrec (m : ℕ) (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    hPrecComplex p I m ⟶ hPrecComplex p I' m :=
  (exists_faceHPrec p I ι I' m hI).choose

/-- Paper: Complete Lemma A.4.1.9, p. 509. `faceHPrec` relabels wedges along `ι` and kills off-range
wedges. -/
theorem faceHPrec_spec (m : ℕ)
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    (∀ r x (J : Fin r ↪o Fin e),
      (faceHPrec p I ι I' m hI).f r x (J.trans ι) =
        envelopeHPrecMap p I ι.toEmbedding I' hI m (x J)) ∧
    ∀ r x (K : Fin r ↪o Fin e'), (∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) →
      (faceHPrec p I ι I' m hI).f r x K = 0 :=
  (exists_faceHPrec p I ι I' m hI).choose_spec

end ComplexMaps

section EpsAtHelper

variable (p : Nat.Primes)

private theorem s4e_epsAt_toSp {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
    (b : P[T.vars]) : epsAt p T (toSp p _ b) = (1 : Sp p) ⊗ₜ[S] T.data.ε b := by
  have key : ((epsAt p T).restrictScalars S).comp (toSp p T.vars) =
      (Algebra.TensorProduct.includeRight (R := S) (A := Sp p) (B := R)).comp T.data.ε := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toSp, MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_X, AlgHom.restrictScalars_apply, epsAt, MvPolynomial.aeval_X,
      Algebra.TensorProduct.includeRight_apply]
  exact congrArg (fun F ↦ F b) key

variable {R₁ R₂ : Type} [CommRing R₁] [Algebra S R₁] [CommRing R₂] [Algebra S R₂]
  {d₁ d₂ : ℕ} {g₁ : Chart S R₁ d₁} {g₂ : Chart S R₂ d₂}
  (T₁ : FramedPresentation g₁) (T₂ : FramedPresentation g₂) (f : R₁ →ₐ[S] R₂)

private theorem s4e_graphAug_target (b : MvPolynomial (Fin T₂.vars) (Sp p)) :
    graphAug p T₁ T₂ f (MvPolynomial.rename (Fin.natAdd T₁.vars) b) =
      epsAt p T₂.toPolynomialPresentation b := by
  rw [graphAug, MvPolynomial.aeval_rename, epsAt]
  refine congrArg (fun g ↦ MvPolynomial.aeval g b) (funext fun j ↦ ?_)
  rw [Function.comp_apply, Fin.append_right]

private theorem s4e_graphAug_source (a : MvPolynomial (Fin T₁.vars) (Sp p)) :
    graphAug p T₁ T₂ f (MvPolynomial.rename (Fin.castAdd T₂.vars) a) =
      MvPolynomial.aeval (fun i ↦ (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i))) a := by
  rw [graphAug, MvPolynomial.aeval_rename]
  refine congrArg (fun g ↦ MvPolynomial.aeval g a) (funext fun i ↦ ?_)
  rw [Function.comp_apply, Fin.append_left]

private theorem s4e_graphAug_source_toSp (b : P[T₁.vars]) :
    graphAug p T₁ T₂ f (MvPolynomial.rename (Fin.castAdd T₂.vars) (toSp p _ b)) =
      (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε b) := by
  rw [s4e_graphAug_source]
  have key : ((MvPolynomial.aeval (fun i ↦ (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i))) :
      MvPolynomial (Fin T₁.vars) (Sp p) →ₐ[Sp p] Sp p ⊗[S] R₂).restrictScalars S).comp (toSp p T₁.vars) =
      (Algebra.TensorProduct.includeRight (R := S) (A := Sp p) (B := R₂)).comp
        (f.comp T₁.data.ε) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toSp, MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_X, AlgHom.restrictScalars_apply, MvPolynomial.aeval_X,
      Algebra.TensorProduct.includeRight_apply, AlgHom.comp_apply]
  exact congrArg (fun F ↦ F b) key

end EpsAtHelper

/-! ### Private helpers: the coefficient map from the ordinary completion -/

section CoeffHelpers
variable (p : Nat.Primes)

private theorem s4e_h_dvd_qInt_sub : h ∣ qInt p.val - (p.val : S) := by
  rw [ADII.qInt_eq_sum]
  have : (p.val : S) = ∑ _i ∈ Finset.range p.val, (1 : S) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at this

variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

private theorem s4e_fraction_mem (x : MvPolynomial (Fin e) (Sp p)) (hx : x ∈ I) :
    (toricAmbient p e).fraction p x ∈ envelopeAlg p I :=
  Algebra.subset_adjoin ⟨x, hx, 0, rfl⟩

private theorem s4e_mul_fraction (x : MvPolynomial (Fin e) (Sp p)) :
    algebraMap _ (Localization ((toricAmbient p e).denoms p))
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val)) *
        (toricAmbient p e).fraction p x =
      algebraMap _ (Localization ((toricAmbient p e).denoms p))
        ((toricAmbient p e).lambda.adams p.val x) := by
  let d : (toricAmbient p e).denoms p := ⟨algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val),
    (le_sup_right : Submonoid.closure _ ≤ (toricAmbient p e).denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩)⟩
  exact (congrArg (algebraMap _ (Localization ((toricAmbient p e).denoms p)) d.val * ·)
    (Localization.mk_eq_mk'_apply _ d)).trans (IsLocalization.mk'_spec' _ _ d)

private theorem s4e_pow_mem_ph (x : MvPolynomial (Fin e) (Sp p)) (hx : x ∈ I) :
    algebraMap _ (envelopeAlg p I) x ^ p.val ∈ phIdeal p (envelopeAlg p I) := by
  let := (toricAmbient p e).deltaRing p
  obtain ⟨c, hc⟩ := s4e_h_dvd_qInt_sub p
  let fr : envelopeAlg p I := ⟨_, s4e_fraction_mem p I x hx⟩
  let δx : envelopeAlg p I := algebraMap _ _ (DeltaRing.delta p.val x)
  have key : algebraMap _ (envelopeAlg p I) x ^ p.val =
      algebraMap S (envelopeAlg p I) h * (algebraMap S (envelopeAlg p I) c * fr) +
        (p.val : envelopeAlg p I) * (fr - δx) := by
    apply Subtype.ext
    have hfr := s4e_mul_fraction p x
    rw [← ADII.Ambient.frobenius_deltaRing, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
      map_natCast] at hfr
    have hd := congrArg (fun s : S ↦ algebraMap _ (Localization ((toricAmbient p e).denoms p))
      (algebraMap S (MvPolynomial (Fin e) (Sp p)) s)) hc
    simp only [map_sub, map_natCast, map_mul] at hd
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub,
      SubringClass.coe_natCast, Subalgebra.coe_algebraMap, δx, fr,
      IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p))
        (Localization ((toricAmbient p e).denoms p))]
    linear_combination (-1 : Localization ((toricAmbient p e).denoms p)) * hfr +
      (toricAmbient p e).fraction p x * hd
  rw [key, phIdeal]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))

private theorem s4e_pow_le_rectA (A : Type*) [CommRing A] [Algebra S A] (n : ℕ) :
    phIdeal p A ^ (2 * n) ≤ rectIdeal p A n n := by
  have hJ : phIdeal p A = Ideal.span {(p.val : A)} ⊔ Ideal.span {algebraMap S A h} := by
    rw [phIdeal, Ideal.span_insert]
  have hR : rectIdeal p A n n =
      Ideal.span {(p.val : A)} ^ n ⊔ Ideal.span {algebraMap S A h} ^ n := by
    rw [rectIdeal, Ideal.span_insert, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  rw [hJ, hR, two_mul]
  exact Ideal.sup_pow_add_le_pow_sup_pow

end CoeffHelpers

section AbstractLevel

private theorem s4e_abstract_level_le {A B : Type*} [CommRing A] [CommRing B] (ψ : B →+* A)
    {O : Ideal B} {J K : Ideal A} {k m : ℕ} (hk : Ideal.map ψ O ^ k ≤ J) (hJ : J ^ m ≤ K) :
    O ^ (k * m) ≤ K.comap ψ := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, pow_mul]
  exact (Ideal.pow_right_mono hk m).trans hJ

/-- Precision-`m` residue of an adic completion followed by a ring map. -/
private noncomputable def s4eAbsLevel {A B : Type} [CommRing A] [CommRing B] (O : Ideal B)
    (K : Ideal A) (ψ : B →+* A) (m : ℕ) (hm : O ^ m ≤ K.comap ψ) : AdicCompletion O B →+* A ⧸ K :=
  (Ideal.quotientMap K ψ hm).comp (AdicCompletion.evalₐ O m).toRingHom

private theorem s4eAbsLevel_mk {A B : Type} [CommRing A] [CommRing B] (O : Ideal B)
    (K : Ideal A) (ψ : B →+* A) (m : ℕ) (hm : O ^ m ≤ K.comap ψ)
    (c : AdicCompletion.AdicCauchySequence O B) :
    s4eAbsLevel O K ψ m hm (AdicCompletion.mk _ _ c) = Ideal.Quotient.mk K (ψ (c.val m)) := by
  rw [s4eAbsLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]

private theorem s4eAbsLevel_of {A B : Type} [CommRing A] [CommRing B] (O : Ideal B)
    (K : Ideal A) (ψ : B →+* A) (m : ℕ) (hm : O ^ m ≤ K.comap ψ) (b : B) :
    s4eAbsLevel O K ψ m hm (algebraMap B (AdicCompletion O B) b) = Ideal.Quotient.mk K (ψ b) := by
  rw [s4eAbsLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.evalₐ_of,
    Ideal.quotientMap_mk]

private theorem s4eAbsLevel_zero {A B : Type} [CommRing A] [CommRing B] (O : Ideal B)
    (K : Ideal A) (ψ : B →+* A) (m : ℕ) (hm : O ^ m ≤ K.comap ψ) (x : AdicCompletion O B)
    (hx : x.val m = 0) : s4eAbsLevel O K ψ m hm x = 0 := by
  rw [s4eAbsLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (Ideal.mul_top _)),
    AdicCompletion.eval_apply, hx, map_zero, map_zero]

end AbstractLevel

section CoeffMap

variable (p : Nat.Primes)
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
  (T : FramedPresentation g) {e : ℕ} (ι : Fin T.vars ↪o Fin e)
  (I : Ideal (MvPolynomial (Fin e) (Sp p)))

/-- The polynomial coefficient map `P → E^alg(P', I)`. -/
private noncomputable def s4ePsi : P[T.vars] →+* envelopeAlg p I :=
  (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)).comp
    ((MvPolynomial.rename ι : MvPolynomial (Fin T.vars) (Sp p) →ₐ[Sp p] _).toRingHom.comp
      (toSp p T.vars).toRingHom)

private theorem s4ePsi_apply (b : P[T.vars]) : s4ePsi p T ι I b =
    algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.rename ι (toSp p _ b)) :=
  rfl

private theorem s4ePsi_h : s4ePsi p T ι I (algebraMap S _ h) = algebraMap S (envelopeAlg p I) h := by
  rw [s4ePsi_apply, AlgHom.commutes,
    IsScalarTower.algebraMap_apply S (Sp p) (MvPolynomial (Fin T.vars) (Sp p)), AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply S (Sp p) (MvPolynomial (Fin e) (Sp p)),
    ← IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)]

private theorem s4e_exists_pow_le
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    ∃ k, Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I) := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (Ideal.FG.map (IsNoetherian.noetherian _) _)
  rw [Ideal.map_le_iff_le_comap, PolynomialPresentation.ordinaryIdeal, sup_le_iff]
  constructor
  · rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      s4ePsi_h]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · intro b hb
    exact ⟨p.val, s4e_pow_mem_ph p I _ (hI b hb)⟩

private theorem s4e_level_le {k : ℕ}
    (hk : Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I)) (n : ℕ) :
    T.ordinaryIdeal ^ (k * (2 * n)) ≤
      (rectIdeal p (envelopeAlg p I) n n).comap (s4ePsi p T ι I) :=
  s4e_abstract_level_le (s4ePsi p T ι I) (K := rectIdeal p (envelopeAlg p I) n n) hk
    (s4e_pow_le_rectA p (envelopeAlg p I) n)



/-- The coefficient map from the ordinary completion to `E_p`. -/
private noncomputable def s4eKappa {k : ℕ}
    (hk : Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I)) :
    AdicCompletion T.ordinaryIdeal P[T.vars] →+* envelopeComplete p I where
  toFun x := ⟨fun n ↦ s4eAbsLevel T.ordinaryIdeal (rectIdeal p (envelopeAlg p I) n n)
      (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n) x, by
    refine TauCeti.mem_ringTowerLimit.mpr fun n ↦ ?_
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
    have hc := AdicCompletion.Ideal.mk_eq_mk T.ordinaryIdeal
      (show k * (2 * n) ≤ k * (2 * (n + 1)) from Nat.mul_le_mul_left k (by omega)) c
    rw [Ideal.Quotient.eq] at hc
    rw [s4eAbsLevel_mk, s4eAbsLevel_mk]
    have hl := s4e_level_le p T ι I hk n hc
    simp only [Ideal.mem_comap, map_sub] at hl
    exact Ideal.Quotient.eq.mpr hl⟩
  map_zero' := Subtype.ext (funext fun n ↦ map_zero (s4eAbsLevel T.ordinaryIdeal
    (rectIdeal p (envelopeAlg p I) n n) (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n)))
  map_one' := Subtype.ext (funext fun n ↦ map_one (s4eAbsLevel T.ordinaryIdeal
    (rectIdeal p (envelopeAlg p I) n n) (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n)))
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (s4eAbsLevel T.ordinaryIdeal
    (rectIdeal p (envelopeAlg p I) n n) (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n)) x y)
  map_mul' x y := Subtype.ext (funext fun n ↦ map_mul (s4eAbsLevel T.ordinaryIdeal
    (rectIdeal p (envelopeAlg p I) n n) (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n)) x y)

private theorem s4eKappa_val {k : ℕ}
    (hk : Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I))
    (x : AdicCompletion T.ordinaryIdeal P[T.vars]) (n : ℕ) :
    (s4eKappa p T ι I hk x).val n = s4eAbsLevel T.ordinaryIdeal (rectIdeal p (envelopeAlg p I) n n)
      (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n) x := rfl

private theorem s4eKappa_algebraMap {k : ℕ}
    (hk : Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I))
    (b : P[T.vars]) :
    s4eKappa p T ι I hk (algebraMap _ _ b) =
      (diagSystem p (envelopeAlg p I)).of (s4ePsi p T ι I b) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [s4eKappa_val, s4eAbsLevel_of]
  rfl

private theorem s4eKappa_cont {k : ℕ}
    (hk : Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I))
    (n : ℕ) (x : AdicCompletion T.ordinaryIdeal P[T.vars])
    (hx : x.val (k * (2 * n)) = 0) : (s4eKappa p T ι I hk x).val n = 0 := by
  rw [s4eKappa_val, s4eAbsLevel_zero _ _ _ _ _ x hx]

end CoeffMap

section CoeffUnique

variable (p : Nat.Primes)
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
  (T : FramedPresentation g) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

private theorem s4e_val_eq_zero_of_le {x : AdicCompletion T.ordinaryIdeal P[T.vars]} {m n : ℕ}
    (hmn : m ≤ n) (hx : x.val n = 0) : x.val m = 0 := by
  rw [← x.prop hmn, hx, map_zero]

/-- Two maps continuous for the two systems of precisions agreeing on polynomials agree. -/
private theorem s4e_kappa_unique (κ κ' : AdicCompletion T.ordinaryIdeal P[T.vars] →+* envelopeComplete p I)
    (hκ : ∀ b : P[T.vars], κ (algebraMap _ _ b) = κ' (algebraMap _ _ b))
    (cκ : ∀ n, ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars], x.val r = 0 → (κ x).val n = 0)
    (cκ' : ∀ n, ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars], x.val r = 0 → (κ' x).val n = 0) :
    κ = κ' := by
  refine RingHom.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨r, hr⟩ := cκ n
  obtain ⟨r', hr'⟩ := cκ' n
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  set b := c.val (max r r')
  have hd : (AdicCompletion.mk _ _ c - algebraMap _ (AdicCompletion T.ordinaryIdeal P[T.vars]) b).val
      (max r r') = 0 := by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
    change (AdicCompletion.mk _ _ c).val (max r r') - (AdicCompletion.of _ _ b).val (max r r') = 0
    rw [AdicCompletion.of_apply, sub_eq_zero]
    rfl
  have e1 := hr _ (s4e_val_eq_zero_of_le T (le_max_left r r') hd)
  have e2 := hr' _ (s4e_val_eq_zero_of_le T (le_max_right r r') hd)
  rw [RingHom.map_sub, AddSubgroupClass.coe_sub, Pi.sub_apply, sub_eq_zero] at e1 e2
  rw [e1, e2, hκ]

end CoeffUnique

/-! ### Lemma 4.1.9: the section at the last algebra -/

section LastVertex

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
  (T : FramedPresentation g) {e : ℕ} (ι : Fin T.vars ↪o Fin e)
  (I : Ideal (MvPolynomial (Fin e) (Sp p)))

/-- Paper: Complete Lemma A.4.1.10, p. 509. The ordinary `(h, I)`-adic completion of the presentation at `R`
maps to `E_p(P, I)` once its block of variables is included in `P` with the kernel landing in
`I`: modulo `(p, h)` each ordinary generator has `p`th power zero, and there are finitely many.
The map is the unique one extending the polynomial coefficients and continuous for the two
systems of precisions. -/
theorem exists_coeffComplete
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    ∃! κ : AdicCompletion T.ordinaryIdeal P[T.vars] →+* envelopeComplete p I,
      (∀ b : P[T.vars], κ (algebraMap _ _ b) = (diagSystem p (envelopeAlg p I)).of
        (algebraMap Pₚ[e] (envelopeAlg p I) (MvPolynomial.rename ι (toSp p _ b)))) ∧
      ∀ n, ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars], x.val r = 0 → (κ x).val n = 0 := by
  obtain ⟨k, hk⟩ := s4e_exists_pow_le p T ι I hI
  refine ⟨s4eKappa p T ι I hk, ⟨fun b ↦ s4eKappa_algebraMap p T ι I hk b,
    fun n ↦ ⟨k * (2 * n), s4eKappa_cont p T ι I hk n⟩⟩, ?_⟩
  rintro κ' ⟨h1, h2⟩
  exact s4e_kappa_unique p T I _ _
    (fun b ↦ (h1 b).trans (s4eKappa_algebraMap p T ι I hk b).symm) h2
    (fun n ↦ ⟨_, s4eKappa_cont p T ι I hk n⟩)

/-- Paper: Complete Lemma A.4.1.10, p. 509. The coefficient map from the ordinary completion to `E_p(P, I)`. -/
def coeffComplete
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    AdicCompletion T.ordinaryIdeal P[T.vars] →+* envelopeComplete p I :=
  (exists_coeffComplete p T ι I hI).exists.choose

/-- Paper: Complete Lemma A.4.1.10, p. 509. `coeffComplete` extends the polynomial inclusion continuously. -/
theorem coeffComplete_spec
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    (∀ b : P[T.vars], coeffComplete p T ι I hI (algebraMap _ _ b) =
      (diagSystem p (envelopeAlg p I)).of
        (algebraMap Pₚ[e] (envelopeAlg p I) (MvPolynomial.rename ι (toSp p _ b)))) ∧
    ∀ n, ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars],
      x.val r = 0 → (coeffComplete p T ι I hI x).val n = 0 :=
  (exists_coeffComplete p T ι I hI).exists.choose_spec

/-- Paper: Complete Lemma A.4.1.10, p. 509. The coefficient map gives a strict map from the ordinary Jackson
complex of the presentation to `J_p(P, I)`, keeping each wedge along the inclusion of variables.
It commutes with the Jackson operators by formal étaleness as in Proposition 3.4.6. -/
theorem exists_kComplete
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    ∃ k : T.ordinaryComplex ⟶ completeComplex p I,
      (∀ r x (J : Fin r ↪o Fin T.vars), k.f r x (J.trans ι) = coeffComplete p T ι I hI (x J)) ∧
      ∀ r x (K : Fin r ↪o Fin e), (∀ J : Fin r ↪o Fin T.vars, K ≠ J.trans ι) → k.f r x K = 0 := by
  sorry

/-- Paper: Complete Lemma A.4.1.10, p. 509. The strict map from the ordinary Jackson complex to `J_p(P, I)`. -/
def kComplete
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    T.ordinaryComplex ⟶ completeComplex p I :=
  (exists_kComplete p T ι I hI).choose

/-- Paper: Complete Lemma A.4.1.10, p. 509. `kComplete` applies `coeffComplete` on `ι`-relabelled wedges and
kills off-range wedges. -/
theorem kComplete_spec
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    (∀ r x (J : Fin r ↪o Fin T.vars),
      (kComplete p T ι I hI).f r x (J.trans ι) = coeffComplete p T ι I hI (x J)) ∧
    ∀ r x (K : Fin r ↪o Fin e), (∀ J : Fin r ↪o Fin T.vars, K ≠ J.trans ι) →
      (kComplete p T ι I hI).f r x K = 0 :=
  (exists_kComplete p T ι I hI).choose_spec

/-- Paper: Complete Lemma A.4.1.10, p. 509, display (A.4.1.14). The section `j_{R,p} : L → J_p(P, I)` determined by
the chosen étale coordinates: the section `ℓ` of (3.3.34) into the ordinary completion, followed
by the coefficient map to `E_p`. Its `(p, h)`-completion is the printed map `L_p → J_p(P, I)`. -/
@[expose] def jComplete
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    g.complex ⟶ completeComplex p I :=
  T.ell ≫ kComplete p T ι I hI

/-- Paper: Complete Lemma A.4.1.10, p. 509, display (A.4.1.14). The section `j_{R,p,m} : L → J_{p,m}(P, I)`. -/
@[expose] def jHPrec (m : ℕ)
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    g.complex ⟶ hPrecComplex p I m :=
  jComplete p T ι I hI ≫ toHPrecComplex p I m

/-- Paper: Complete Lemma A.4.1.10, p. 509. The base-changed presentation ideal `ker(S_(p)[x] → S_(p) ⊗ R)`. -/
@[expose] def presIdeal : Ideal Pₚ[T.vars] := RingHom.ker (epsAt p T.toPolynomialPresentation).toRingHom

/-- Paper: Complete Lemma A.4.1.10, p. 509. The presentation itself is the graph of the string of length zero
at `R`: its kernel lands in its own base-changed kernel. -/
theorem presIdeal_mem (b : P[T.vars]) (hb : b ∈ RingHom.ker T.data.ε.toRingHom) :
    MvPolynomial.rename (RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)) (toSp p _ b) ∈ presIdeal p T := by
  rw [RingHom.mem_ker] at hb
  rw [presIdeal, RingHom.mem_ker]
  change epsAt p T.toPolynomialPresentation (MvPolynomial.rename id (toSp p _ b)) = 0
  rw [MvPolynomial.rename_id_apply, s4e_epsAt_toSp]
  rw [show T.data.ε b = 0 from hb, TensorProduct.tmul_zero]

/-- Paper: Complete Lemma A.4.1.10, p. 509. For the presentation at `R` itself (a string of length zero),
`j_{R,p,m} : L_{p,m} → J_{p,m}(P, I)` is a quasi-isomorphism for every `m`. -/
theorem quasiIso_jHPrec_presentation (m : ℕ) :
    IsIso ((overApMod p m).map
      (jHPrec p T (RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)) (presIdeal p T) m (presIdeal_mem p T))) := by
  sorry

/-- Paper: Complete Lemma A.4.1.10, p. 509. For the presentation at `R` itself (a string of length zero),
`j_{R,p} : L_p → J_p(P, I)` is a quasi-isomorphism. -/
theorem quasiIso_jComplete_presentation :
    IsIso ((overAp p).map
      (jComplete p T (RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)) (presIdeal p T) (presIdeal_mem p T))) := by
  sorry

variable {R₁ : Type} [CommRing R₁] [Algebra S R₁] {d₁ : ℕ} {g₁ : Chart S R₁ d₁}
  (T₁ : FramedPresentation g₁) (f : R₁ →ₐ[S] R)

/-- Paper: Complete Definition A.4.1.2, p. 506. The kernel of the source presentation lands in the graph
ideal under the source endpoint. -/
theorem graph_source_mem (b : P[T₁.vars]) (hb : b ∈ RingHom.ker T₁.data.ε.toRingHom) :
    MvPolynomial.rename (Fin.castAddOrderEmb T.vars) (toSp p _ b) ∈ graphIdeal p T₁ T f := by
  rw [RingHom.mem_ker] at hb
  rw [graphIdeal, RingHom.mem_ker]
  change graphAug p T₁ T f (MvPolynomial.rename (Fin.castAdd T.vars) (toSp p _ b)) = 0
  rw [s4e_graphAug_source_toSp, show T₁.data.ε b = 0 from hb, map_zero, TensorProduct.tmul_zero]

/-- Paper: Complete Definition A.4.1.2, p. 506. The kernel of the target presentation lands in the graph
ideal under the target endpoint. -/
theorem graph_target_mem (b : P[T.vars]) (hb : b ∈ RingHom.ker T.data.ε.toRingHom) :
    MvPolynomial.rename (Fin.natAddOrderEmb T₁.vars) (toSp p _ b) ∈ graphIdeal p T₁ T f := by
  rw [RingHom.mem_ker] at hb
  rw [graphIdeal, RingHom.mem_ker]
  change graphAug p T₁ T f (MvPolynomial.rename (Fin.natAdd T₁.vars) (toSp p _ b)) = 0
  rw [s4e_graphAug_target, s4e_epsAt_toSp]
  rw [show T.data.ε b = 0 from hb, TensorProduct.tmul_zero]

/-- Paper: Complete Definition A.4.1.2, p. 506. The target endpoint carries the base-changed presentation
ideal into the graph ideal. -/
theorem presIdeal_le_graph :
    presIdeal p T ≤ (graphIdeal p T₁ T f).comap
      (MvPolynomial.rename (Fin.natAddOrderEmb T₁.vars) : Pₚ[T.vars] →ₐ[Sp p] Pₚ[T₁.vars + T.vars]) := by
  intro x hx
  rw [presIdeal, RingHom.mem_ker] at hx
  rw [Ideal.mem_comap, graphIdeal, RingHom.mem_ker]
  change graphAug p T₁ T f (MvPolynomial.rename (Fin.natAdd T₁.vars) x) = 0
  rw [s4e_graphAug_target]
  exact hx

/-- Paper: Complete Lemma A.4.1.10, p. 509. For the polynomial graph of `f : R₁ → R` (a string of length one
ending at `R`), `j_{R,p,m} : L_{p,m} → J_{p,m}(P_f, I_f)` is a quasi-isomorphism for every `m`. -/
theorem quasiIso_jHPrec_graph (m : ℕ) :
    IsIso ((overApMod p m).map
      (jHPrec p T (Fin.natAddOrderEmb T₁.vars) (graphIdeal p T₁ T f) m (graph_target_mem p T T₁ f))) := by
  sorry

/-- Paper: Complete Lemma A.4.1.10, p. 509. For the polynomial graph of `f : R₁ → R`,
`j_{R,p} : L_p → J_p(P_f, I_f)` is a quasi-isomorphism, so it is invertible in `D(A_p)`. -/
theorem quasiIso_jComplete_graph :
    IsIso ((overAp p).map
      (jComplete p T (Fin.natAddOrderEmb T₁.vars) (graphIdeal p T₁ T f) (graph_target_mem p T T₁ f))) := by
  sorry

/-- Paper: Complete Lemma A.4.1.10, p. 509. Consequently the face inclusion of the presentation at `R` into
the graph of `f`, which induces the identity on the last algebra `R`, acts by a
quasi-isomorphism on the graph complexes `J_p`. -/
theorem quasiIso_faceComplete_target :
    IsIso ((overAp p).map (faceComplete p (presIdeal p T) (Fin.natAddOrderEmb T₁.vars)
      (graphIdeal p T₁ T f) (presIdeal_le_graph p T T₁ f))) := by sorry

/-- Paper: Complete Lemma A.4.1.10, p. 509. The same face inclusion acts by a quasi-isomorphism on the graph
complexes `J_{p,m}` for every `m`. -/
theorem quasiIso_faceHPrec_target (m : ℕ) :
    IsIso ((overApMod p m).map (faceHPrec p (presIdeal p T) (Fin.natAddOrderEmb T₁.vars)
      (graphIdeal p T₁ T f) m (presIdeal_le_graph p T T₁ f))) := by sorry

-- Lemma 4.1.9 for the graph of an arbitrary string ending at `R`, and for every face inclusion
-- inducing the identity on the last algebra, is stated as `AffineDiagram.quasiIso_jHPrec_string`,
-- `AffineDiagram.quasiIso_jComplete_string` (the completed map `L_p → J_p` of (4.1.14)) and
-- `AffineDiagram.quasiIso_faceHPrecStr_of_last` in `Sec4g` (§4.2, Definitions 4.2.2–4.2.3).

/-- Paper: Complete Lemma A.4.1.10, p. 509. Joint non-vacuity on the polynomial line: the section into the
completed complex of its own presentation is a nonzero map and its source is nonzero in
`D(A_p)`. -/
theorem jComplete_witness : ∃ T : FramedPresentation (Graph.identityChart 1),
    jComplete p T (RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)) (presIdeal p T) (presIdeal_mem p T) ≠ 0 ∧
      ¬ Limits.IsZero ((overAp p).obj (Graph.identityChart 1).complex) := by sorry

end LastVertex

/-! ### Proposition 4.1.10: the chosen and the primewise graph maps -/

section PrimeComparison

variable (p : Nat.Primes)

variable {R₁ R₂ : Type} [CommRing R₁] [Algebra S R₁] [CommRing R₂] [Algebra S R₂]
  {d₁ d₂ : ℕ} {g₁ : Chart S R₁ d₁} {g₂ : Chart S R₂ d₂}
  (T₁ : FramedPresentation g₁) (T₂ : FramedPresentation g₂) (f : R₁ →ₐ[S] R₂)

/-- Paper: Complete Proposition A.4.1.11, p. 510. The target comparison `j₂` of Proposition 3.4.6 remains
invertible after `(p, h)`-completion. -/
theorem isIso_overAp_j : IsIso ((overAp p).map T₂.j) := by sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.16). The `(p, h)`-completion `(f*_int)_p` of the
integral pullback (3.4.13), `j₂⁻¹ k₂ J(Φ) ℓ₁`, for a parameter lift `l` into a framed presentation
`U` of `R₂` at the same chart.
Deviation: the derived `(p, h)`-completion of the morphism `f*_int` of `D(Ŝ)` is computed on the
representing roof by termwise completion, as for `overAp`. -/
@[expose] def completedPullback (U : FramedPresentation g₂)
    (l : ParameterLift T₁.toPolynomialPresentation U.toPolynomialPresentation f) :
    (overAp p).obj g₁.complex ⟶ (overAp p).obj g₂.complex :=
  letI := isIso_overAp_j p U
  (overAp p).map (T₁.ell ≫ l.map ≫ U.k) ≫ inv ((overAp p).map U.j)

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.15). The source endpoint `j₁^E`: the section
determined by the étale coordinates on `R₁` followed by the inclusion of its presentation in the
graph. -/
@[expose] def sourceEndpoint : g₁.complex ⟶ completeComplex p (graphIdeal p T₁ T₂ f) :=
  jComplete p T₁ (Fin.castAddOrderEmb T₂.vars) (graphIdeal p T₁ T₂ f) (graph_source_mem p T₂ T₁ f)

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.15). The target endpoint `j₂^E`. -/
@[expose] def targetEndpoint : g₂.complex ⟶ completeComplex p (graphIdeal p T₁ T₂ f) :=
  jComplete p T₂ (Fin.natAddOrderEmb T₁.vars) (graphIdeal p T₁ T₂ f) (graph_target_mem p T₂ T₁ f)

/-- Paper: Complete Proposition A.4.1.11, p. 510. By Lemma 4.1.9 the target section `j₂^E` is invertible in
`D(A_p)`. -/
theorem isIso_targetEndpoint : IsIso ((overAp p).map (targetEndpoint p T₁ T₂ f)) :=
  quasiIso_jComplete_graph p T₂ T₁ f

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.16). In `D(A_p)`,
`(f*_int)_p = (j₂^E)⁻¹ j₁^E : (L₁)_p → (L₂)_p`, for every framed presentation `T₁'` of `R₁`
at `g₁`, every framed presentation `U` of `R₂` at `g₂`, and every parameter lift `l`
representing `f*_int`. With `R₁ = R₂` and `f` the identity this includes the change of
étale coordinates. -/
theorem completedPullback_eq (T₁' : FramedPresentation g₁) (U : FramedPresentation g₂)
    (l : ParameterLift T₁'.toPolynomialPresentation U.toPolynomialPresentation f) :
    letI := isIso_targetEndpoint p T₁ T₂ f
    completedPullback p T₁' f U l =
      (overAp p).map (sourceEndpoint p T₁ T₂ f) ≫ inv ((overAp p).map (targetEndpoint p T₁ T₂ f)) := by
  sorry

-- TODO(later): needs §4.2 (Definition 4.2.13) and §5.7. Proposition 4.1.10 also claims that the
-- comparisons commute with inherited étale restriction.

/-- Paper: Complete Proposition A.4.1.11, p. 510. Joint non-vacuity on the polynomial line: for the identity
map there is a parameter lift (e.g. the identity lift) for which the completed pullback is the
identity, and the source endpoint is a nonzero map. -/
theorem completedPullback_witness :
    ∃ (T : FramedPresentation (Graph.identityChart 1))
      (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S _)),
      completedPullback p T (AlgHom.id S _) T l = 𝟙 _ ∧
        sourceEndpoint p T T (AlgHom.id S _) ≠ 0 ∧
        ¬ Limits.IsZero ((overAp p).obj (Graph.identityChart 1).complex) := by sorry

end PrimeComparison

end Masullo.ADI.Primewise
