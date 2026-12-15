module

public import Masullo.AppendixA.CanonicalFunctor.TateGenerator
public import Masullo.PartI.Chapter3.Relative.ProperCohomology
public import Masullo.PartI.Chapter3.CompletedCrystals.QConnections
import Masullo.AppendixA.Relative.GraphComplex_Imports

/-! Complete, Appendix A.

ADI v1, §7.3 "Relative cohomology over a base with étale coordinates", first part, pp. 90–91
(TeX lines 6457–6582): Definition 7.3.1 (`def:i7-relative-base`, display (7.3.1)
`eq:i7-relative-base`), Definition 7.3.2 (`def:i7-relative-graph`, display (7.3.2)
`eq:i7-relative-jackson`), Lemma 7.3.3 (`lem:i7-relative-section`), Definition 7.3.4
(`def:i7-relative-eval`, display (7.3.3) `eq:i7-relative-eval`) and Lemma 7.3.5
(`lem:i7-relative-eval`). Theorem 7.3.6–Proposition 7.3.8 are in `Sec7d2`, Definition 7.3.9–
Proposition 7.3.12 in `Sec7d3`.

Conventions and deviations (whole file).
* The étale coordinates `A₀ = ℤ[T₁, …, T_d] → R` of the base are a `ZFrame d R` (ADII §9.3). The
  coefficient ring `B = R⟦h⟧` is the `h`-adically completed constant lift `hat(S ⊗ R)` of ADII
  (`relBase_powerSeries` identifies it with `R⟦h⟧`), and `B_m = B/hᵐ`.
* A relative graph is a presentation `ℤ[T, w] ↠ U` with one copy of the base parameters `T`
  (`RelPres`); the last chart of Lemma 3.4.2 is recorded by `RelPres.Framed` (étale coordinates among
  the `w`, a regular list of equations in the remaining variables with invertible normal Jacobian).
  Maps of relative graphs relabel the fiber variables by arbitrary injections, with signed minors on
  the symbols (`exists_relFace`), as `ZPres.Hom` in `Sec7a`.
* The ordinary relative complex `D_m(U) = Ω^•_{U/A₀} ⊗ ℤ[h]/(hᵐ)` is written as the de Rham complex of
  `U ⊗ S_m` over `A₀ ⊗ S_m` (`relOrdinary`, with `S_m = S/(hᵐ)`), and the evaluation (7.3.3) lands in
  its termwise `p`-completion, rationally, with the integrality of Lemma 7.3.5 (`exists_relEval`). The
  comparison of Lemma 7.3.5 is stated primewise for `p > m` (where `m!` is a unit) on framed
  presentations; for `p ≤ m` it is part of Theorem 7.3.6 (`Sec7d2`). -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise
open Masullo.ADII.Scholze (ZFrame RelFrame smoothAlgebras relDeRham relCoh relDeRhamCoh constIncl
  constAug IsRelativeComplex IsRelativeComplexModel ProperProjective QConnection)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R]

/-! ### Definition 7.3.1: the relative base -/

/-- Paper: Complete Definition A.7.3.1, p. 576, display (A.7.3.1). The coefficient ring `B = R⟦h⟧`: the completed
constant lift `hat(S ⊗ R)` is identified with `R⟦h⟧`, `h ↦ h` and `r ↦ r` (ADII `constLiftEquiv`). -/
theorem relBase_powerSeries (R : Type) [CommRing R] :
    ∃ e : Ah(R) ≃+* PowerSeries R, e (algebraMap S Ah(R) h) = PowerSeries.X ∧
      ∀ r : R, e (constIncl R r) = PowerSeries.C r :=
  ⟨Masullo.ADII.Scholze.constLiftEquiv R, Masullo.ADII.Scholze.constLiftEquiv_spec R⟩

section Sec7dBasePrecision

/-- `R[X]/(Xᵐ) ≃+* R⟦X⟧/(Xᵐ)` via inclusion of polynomials into power series. -/
private def sec7d_polyQuotEquivPowerSeriesQuot (R : Type) [CommRing R] (m : ℕ) :
    Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ m} ≃+*
      PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ m} := by
  let φ : Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ m} →+*
      PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ m} :=
    Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial R) ^ m})
      ((Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m})).comp
        Polynomial.coeToPowerSeries.ringHom) (fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [RingHom.comp_apply, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
  refine RingEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m})
        ((p - q : Polynomial R) : PowerSeries R) = 0 := by
      have h0 : φ (Ideal.Quotient.mk _ (p - q)) = 0 := by
        rw [map_sub, map_sub, sub_eq_zero]
        exact hxy
      simpa only [φ, Ideal.Quotient.lift_mk, RingHom.comp_apply,
        Polynomial.coeToPowerSeries.ringHom_apply] using h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff] at hsub
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro k hk
    simpa only [Polynomial.coeff_coe] using hsub k hk
  · intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (PowerSeries.trunc m f), ?_⟩
    simp only [φ, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      Polynomial.coeToPowerSeries.ringHom_apply]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hk, sub_self]

private theorem sec7d_polyQuotEquivPowerSeriesQuot_mk (R : Type) [CommRing R] (m : ℕ)
    (p : Polynomial R) :
    sec7d_polyQuotEquivPowerSeriesQuot R m (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (p : PowerSeries R) := rfl

end Sec7dBasePrecision

/-- Paper: Complete Definition A.7.3.1, p. 576, display (A.7.3.1). The finite-precision ring `B_m = R[h]/(hᵐ)`:
`B/hᵐ` is identified with `R[h]/(hᵐ)`. -/
theorem relBase_precision (R : Type) [CommRing R] (m : ℕ) :
    ∃ e : Am(R, m) ≃+* Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ m},
      e (Ideal.Quotient.mk _ (algebraMap S Ah(R) h)) = Ideal.Quotient.mk _ Polynomial.X ∧
      ∀ r : R, e (Ideal.Quotient.mk _ (constIncl R r)) = Ideal.Quotient.mk _ (Polynomial.C r) := by
  obtain ⟨e₀, heh, her⟩ := relBase_powerSeries R
  have hmap : Ideal.span {(PowerSeries.X : PowerSeries R) ^ m} =
      Ideal.map (e₀ : Ah(R) →+* PowerSeries R) ((hIdeal(Ah(R))) ^ m) := by
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
      RingEquiv.coe_toRingHom, map_pow, heh]
  let e₁ : Am(R, m) ≃+* PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ m} :=
    Ideal.quotientEquiv ((hIdeal(Ah(R))) ^ m) (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m})
      e₀ hmap
  let e := e₁.trans (sec7d_polyQuotEquivPowerSeriesQuot R m).symm
  have he₁ (a : Ah(R)) : e₁ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e₀ a) := rfl
  refine ⟨e, ?_, fun r ↦ ?_⟩
  · apply (sec7d_polyQuotEquivPowerSeriesQuot R m).injective
    simp only [e, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
      sec7d_polyQuotEquivPowerSeriesQuot_mk, Polynomial.coe_X, he₁, heh]
  · apply (sec7d_polyQuotEquivPowerSeriesQuot R m).injective
    simp only [e, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
      sec7d_polyQuotEquivPowerSeriesQuot_mk, Polynomial.coe_C, he₁, her]

/-! ### Definition 7.3.2 and Lemma 7.3.3: relative graphs -/

/-- Paper: Complete Definition A.7.3.2, p. 576. A relative presentation over the base with étale coordinates `F`:
a smooth `R`-algebra `U` with a surjection `P⁽⁰⁾ = A₀[w] = ℤ[T, w] ↠ U` sending the base parameters
`Tᵢ` to their images through `A₀ → R → U` (one copy of `T`, followed by the fiber and normal
variables `w`). -/
structure RelPres (F : ZFrame d R) where
  /-- The smooth `R`-algebra `U`. -/
  E : (smoothAlgebras R).FullSubcategory
  /-- The number of fiber and normal variables. -/
  n : ℕ
  /-- The presentation `ℤ[T, w] → U`. -/
  ε : MvPolynomial (Fin (d + n)) ℤ →ₐ[ℤ] E.obj
  /-- It is surjective. -/
  surj : Function.Surjective ε
  /-- The base parameters go to the étale coordinates of `R`. -/
  base : ∀ i : Fin d, ε (MvPolynomial.X (Fin.castAdd n i)) = algebraMap R E.obj (F.x (MvPolynomial.X i))

variable {F : ZFrame d R}

/-- Paper: Complete Definition A.7.3.2, p. 576. The augmentation `P = P⁽⁰⁾[q] → U[q]` after extension of scalars
to `S_(p)`; `I = ker(P → U[q])`. -/
@[expose] def RelPres.augAt (p : Nat.Primes) (P : RelPres F) :
    MvPolynomial (Fin (d + P.n)) (Sp p) →ₐ[Sp p] Sp p ⊗[S] (S ⊗[ℤ] P.E.obj) :=
  MvPolynomial.aeval fun i ↦ (1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] P.ε (MvPolynomial.X i))

/-- Paper: Complete Definition A.7.3.2, p. 576. The ideal `I = ker(P → U[q])` after extension of scalars to
`S_(p)`. -/
@[expose] def RelPres.idealAt (p : Nat.Primes) (P : RelPres F) : Ideal (MvPolynomial (Fin (d + P.n)) (Sp p)) :=
  RingHom.ker (P.augAt p).toRingHom

/-- Paper: Complete Definition A.7.3.2, p. 576, display (A.7.3.2). The relative Aomoto–Jackson complex
`J^{rel}_{p,m}(P, I)` of a relative graph: coefficients `E_{p,m}(P, I)`, exterior symbols `dw_J` in
the fiber and normal variables only, and the Jackson operators `∇_{q,w_k}`; there are no base
symbols `dTᵢ`. -/
@[expose] def relEntry (p : Nat.Primes) (m : ℕ) (P : RelPres F) : CochainComplex (ModuleCat.{0} S) ℕ :=
  ADII.jacksonComplex (fun k : Fin P.n ↦ jacksonHPrec p (P.idealAt p) m (Fin.natAdd d k))
    fun i j ↦ jacksonHPrec_commute p (P.idealAt p) m (Fin.natAdd d i) (Fin.natAdd d j)

/-- Paper: Complete proof of Lemma A.7.3.3, p. 577. The relabelling `(T, w) ↦ (T, v(w))` of the variables of a
relative graph along an injection `v` of fiber variables (fixing the single copy of `T`). -/
@[expose] def relVars {n n' : ℕ} (v : Fin n ↪ Fin n') : Fin (d + n) ↪ Fin (d + n') :=
  (finSumFinEquiv.symm.toEmbedding.trans
    ((Function.Embedding.refl (Fin d)).sumMap v)).trans finSumFinEquiv.toEmbedding

/-- Paper: Complete Lemma A.7.3.3, p. 577 ("Every face preserving the last algebra"). A map of relative
presentations: a map of smooth `R`-algebras and an injection of the fiber and normal variables,
fixing the base parameters, compatible with the presentations. -/
structure RelPres.Hom (P P' : RelPres F) where
  /-- The map of smooth `R`-algebras. -/
  base : P.E ⟶ P'.E
  /-- The map of fiber and normal variables. -/
  vars : Fin P.n ↪ Fin P'.n
  /-- Compatibility with the presentations. -/
  comm : ∀ x, base.hom.hom (P.ε x) = P'.ε (MvPolynomial.rename (relVars vars) x)

/-- Paper: Complete proof of Lemma A.7.3.3, p. 577. A map of relative presentations maps the ideals into each
other, so it induces maps of the envelopes. -/
theorem RelPres.idealAt_le_comap (p : Nat.Primes) {P P' : RelPres F} (f : P.Hom P') :
    P.idealAt p ≤ (P'.idealAt p).comap
      (MvPolynomial.rename (relVars f.vars) : MvPolynomial (Fin (d + P.n)) (Sp p) →ₐ[Sp p] MvPolynomial (Fin (d + P'.n)) (Sp p)) := by
  let φ₁ : S ⊗[ℤ] P.E.obj →ₐ[S] S ⊗[ℤ] P'.E.obj :=
    Algebra.TensorProduct.map (AlgHom.id S S) f.base.hom.hom.toRingHom.toIntAlgHom
  let φ₂ : Sp p ⊗[S] (S ⊗[ℤ] P.E.obj) →ₐ[Sp p] Sp p ⊗[S] (S ⊗[ℤ] P'.E.obj) :=
    Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p)) φ₁
  have hcomm : φ₂.comp (P.augAt p) = (P'.augAt p).comp (MvPolynomial.rename (relVars f.vars)) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, RelPres.augAt, MvPolynomial.aeval_X, MvPolynomial.rename_X,
      φ₂, φ₁, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change (1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] f.base.hom.hom (P.ε (MvPolynomial.X i))) = _
    rw [f.comm (MvPolynomial.X i), MvPolynomial.rename_X]
  intro x hx
  simp only [RelPres.idealAt, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at hx ⊢
  have h := AlgHom.congr_fun hcomm x
  simp only [AlgHom.comp_apply] at h
  rw [← h, hx, map_zero]

section Sec7dRelFace

open scoped Classical

private theorem sec7d_relVars_castAdd {n n' : ℕ} (v : Fin n ↪ Fin n') (i : Fin d) :
    relVars (d := d) v (Fin.castAdd n i) = Fin.castAdd n' i := by
  simp only [relVars, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    finSumFinEquiv_symm_apply_castAdd]
  exact finSumFinEquiv_apply_left i

private theorem sec7d_relVars_natAdd {n n' : ℕ} (v : Fin n ↪ Fin n') (k : Fin n) :
    relVars (d := d) v (Fin.natAdd d k) = Fin.natAdd d (v k) := by
  simp only [relVars, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    finSumFinEquiv_symm_apply_natAdd]
  exact finSumFinEquiv_apply_right (v k)

private theorem sec7d_not_mem_range_relVars {n n' : ℕ} (v : Fin n ↪ Fin n') (k : Fin n')
    (hk : k ∉ Set.range v) : Fin.natAdd d k ∉ Set.range (relVars (d := d) v) := by
  rintro ⟨a, ha⟩
  rcases finSumFinEquiv.surjective a with ⟨i | j, rfl⟩
  · rw [finSumFinEquiv_apply_left, sec7d_relVars_castAdd] at ha
    have hlt := congrArg Fin.val ha
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hlt
    omega
  · rw [finSumFinEquiv_apply_right, sec7d_relVars_natAdd] at ha
    have heq : v j = k := Fin.ext (by
      have h := congrArg Fin.val ha
      simp only [Fin.val_natAdd] at h
      omega)
    exact hk ⟨j, heq⟩

private theorem sec7d_algebraMap_of_h {A B : Type*} [CommRing A] [CommRing B] [Algebra S A]
    [Algebra S B] (f : A →+* B) (hf : f (algebraMap S A h) = algebraMap S B h) (s : S) :
    f (algebraMap S A s) = algebraMap S B s := by
  have key : f.comp (algebraMap S A) = algebraMap S B := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((f.comp (algebraMap S A)).comp Polynomial.C)
        ((algebraMap S B).comp Polynomial.C)) a
    · have hX : (Polynomial.X : S) = h + 1 := by rw [h, sub_add_cancel]
      rw [RingHom.comp_apply, hX, map_add, map_one, map_add, map_one, hf, map_add, map_one]
  exact RingHom.congr_fun key s

private def sec7d_sLin {A B : Type*} [CommRing A] [CommRing B] [Algebra S A]
    [Algebra S B] (f : A →+* B) (hf : f (algebraMap S A h) = algebraMap S B h) : A →ₗ[S] B where
  toFun := f
  map_add' := map_add f
  map_smul' s x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, sec7d_algebraMap_of_h f hf, RingHom.id_apply]

private theorem sec7d_envelopeHPrecMap_val (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (x : envelopeHPrec p I m) (a : ℕ) (y : envelopeAlg p I)
    (hy : x.val a = Ideal.Quotient.mk _ y) :
    (envelopeHPrecMap p I ι I' hI m x).val a = Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
  change Ideal.quotientMap _ _ _ (x.val a) = _
  rw [hy]
  rfl

private theorem sec7d_envelopeHPrecMap_h (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (m : ℕ) :
    envelopeHPrecMap p I ι I' hI m (algebraMap S (envelopeHPrec p I m) h) =
      algebraMap S (envelopeHPrec p I' m) h := by
  refine Subtype.ext (funext fun a ↦ ?_)
  rw [sec7d_envelopeHPrecMap_val p I ι I' hI m _ a (algebraMap S _ h) rfl, envelopeAlgMap_h]
  rfl

private theorem sec7d_envelopeHPrecMap_jackson (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (m : ℕ) (i : Fin e) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I ι I' hI m (jacksonHPrec p I m i x) =
      jacksonHPrec p I' m (ι i) (envelopeHPrecMap p I ι I' hI m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec7d_envelopeHPrecMap_val p I ι I' hI m _ a _ (jacksonHPrec_spec p I m i x a y hy.symm),
    jacksonHPrec_spec p I' m (ι i) _ a _ (sec7d_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_jackson]

private theorem sec7d_envelopeHPrecMap_jackson_new (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (m : ℕ) (j : Fin e') (hj : j ∉ Set.range ι)
    (x : envelopeHPrec p I m) :
    jacksonHPrec p I' m j (envelopeHPrecMap p I ι I' hI m x) = 0 := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [jacksonHPrec_spec p I' m j _ a _ (sec7d_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_jackson_new p I ι I' hI j hj, map_zero]
  rfl

private def sec7d_wedgeDet {r n : ℕ} (I K : Fin r → Fin n) : S :=
  (Matrix.of fun i j : Fin r ↦ if I i = K j then (1 : S) else 0).det

private theorem sec7d_wedgeDet_perm {r n : ℕ} (I K : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    sec7d_wedgeDet I (K ∘ σ) = Equiv.Perm.sign σ * sec7d_wedgeDet I K := by
  rw [sec7d_wedgeDet, sec7d_wedgeDet, ← Matrix.det_permute']
  rfl

private theorem sec7d_wedgeDet_self {r n : ℕ} {K : Fin r → Fin n} (hK : Function.Injective K) :
    sec7d_wedgeDet K K = 1 := by
  have hM : (Matrix.of fun i j : Fin r ↦ if K i = K j then (1 : S) else 0) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, hK.eq_iff]
  rw [sec7d_wedgeDet, hM, Matrix.det_one]

private theorem sec7d_wedgeDet_eq_zero {r n : ℕ} {I K : Fin r → Fin n} (t : Fin r)
    (ht : ∀ s, I s ≠ K t) : sec7d_wedgeDet I K = 0 := by
  rw [sec7d_wedgeDet]
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  simp only [Matrix.of_apply, ht s, ite_false]

private theorem sec7d_wedgeDet_orderEmb {r n : ℕ} (K K' : Fin r ↪o Fin n) :
    sec7d_wedgeDet K K' = if K = K' then 1 else 0 := by
  split_ifs with hKK
  · subst hKK; exact sec7d_wedgeDet_self K.injective
  by_contra hne
  have hsub : Finset.univ.image K' ⊆ Finset.univ.image K := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    by_contra hnot
    refine hne (sec7d_wedgeDet_eq_zero t fun s hs ↦ hnot ?_)
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩
  have hcard : (Finset.univ.image K).card ≤ (Finset.univ.image K').card := by
    rw [Finset.card_image_of_injective _ K.injective, Finset.card_image_of_injective _ K'.injective]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  apply hKK
  rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
  have := congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) heq
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this
  exact this.symm

private theorem sec7d_exists_sort {r n : ℕ} {v : Fin r → Fin n} (hv : Function.Injective v) :
    ∃ (K : Fin r ↪o Fin n) (σ : Equiv.Perm (Fin r)), v = K ∘ σ := by
  have hcard : (Finset.univ.image v).card = r := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.univ.image v).orderIsoOfFin hcard
  let π : Fin r → Fin r := fun t ↦ e.symm ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t)⟩
  have hπ : Function.Injective π := fun a b hab ↦
    hv (congrArg Subtype.val (e.symm.injective hab))
  refine ⟨(Finset.univ.image v).orderEmbOfFin hcard,
    Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ), ?_⟩
  funext t
  simp only [Function.comp_apply, Equiv.ofBijective_apply, π, ← Finset.coe_orderIsoOfFin_apply,
    e, OrderIso.apply_symm_apply]

private theorem sec7d_mem_range_succAbove_iff {r n : ℕ} (J : Fin (r + 1) ↪o Fin n)
    (i : Fin (r + 1)) (x : Fin n) :
    x ∈ Set.range J ↔ x = J i ∨ x ∈ Set.range (i.succAboveOrderEmb.trans J) := by
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : a = i
    · exact Or.inl (congrArg J ha)
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      exact Or.inr ⟨b, rfl⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨_, rfl⟩

private theorem sec7d_not_mem_range_succAbove {r n : ℕ} (J : Fin (r + 1) ↪o Fin n)
    (i : Fin (r + 1)) : J i ∉ Set.range (i.succAboveOrderEmb.trans J) := by
  rintro ⟨a, ha⟩
  exact Fin.succAbove_ne i a (J.injective ha)

private theorem sec7d_sum_insert_remove {M : Type*} [AddCommMonoid M] {r n : ℕ} (t : Fin n)
    (G : (Fin r ↪o Fin n) → M) :
    ∑ J : Fin (r + 1) ↪o Fin n, ∑ i, (if J i = t then G (i.succAboveOrderEmb.trans J) else 0) =
      ∑ K : Fin r ↪o Fin n, (if t ∉ Set.range K then G K else 0) := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2.succAboveOrderEmb.trans p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨J, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp ⊢
    rw [← hp]
    exact sec7d_not_mem_range_succAbove J i
  · rintro ⟨J₁, i₁⟩ h₁ ⟨J₂, i₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at h₁ h₂
    simp only at heq
    have hJ : J₁ = J₂ := by
      rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      rw [sec7d_mem_range_succAbove_iff J₁ i₁, sec7d_mem_range_succAbove_iff J₂ i₂, h₁, h₂, heq]
    subst hJ
    exact Prod.ext rfl (J₁.injective (h₁.trans h₂.symm))
  · intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    have htK : t ∉ Finset.univ.image K := fun h ↦ hK (by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
      exact ⟨a, ha⟩)
    let s := Finset.cons t (Finset.univ.image K) htK
    have hs : s.card = r + 1 := by
      rw [Finset.card_cons, Finset.card_image_of_injective _ K.injective, Finset.card_univ,
        Fintype.card_fin]
    let i := (s.orderIsoOfFin hs).symm ⟨t, Finset.mem_cons_self _ _⟩
    have hi : s.orderEmbOfFin hs i = t := by
      simp only [i, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨(s.orderEmbOfFin hs, i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      exact hi
    · rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      have h1 := sec7d_mem_range_succAbove_iff (s.orderEmbOfFin hs) i x
      rw [Finset.range_orderEmbOfFin, hi] at h1
      have h2 := sec7d_not_mem_range_succAbove (s.orderEmbOfFin hs) i
      rw [hi] at h2
      simp only [s, Finset.coe_cons, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff] at h1
      by_cases hx : x = t
      · subst hx
        exact iff_of_false h2 hK
      · simpa only [hx, false_or] using h1.symm

private theorem sec7d_wedgeDet_succ_column {r n : ℕ} (I : Fin (r + 1) ↪o Fin n)
    (K : Fin (r + 1) → Fin n) (i : Fin (r + 1)) :
    sec7d_wedgeDet I K = ∑ j : Fin (r + 1), (-1 : S) ^ (j + i : ℕ) *
      (if I j = K i then 1 else 0) *
      sec7d_wedgeDet (j.succAboveOrderEmb.trans I) (K ∘ i.succAbove) := by
  rw [sec7d_wedgeDet, Matrix.det_succ_column _ i]
  rfl

private theorem sec7d_sign_cancel (i j : ℕ) : (-1 : S) ^ (j + i) * (-1) ^ i = (-1) ^ j := by
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem sec7d_pullback_comm_core {M N : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {nT nU r : ℕ} (v : Fin nT ↪ Fin nU) (E : Fin nU → M →ₗ[S] N)
    (hE : ∀ u, u ∉ Set.range v → E u = 0) (y : (Fin r ↪o Fin nT) → M)
    (I' : Fin (r + 1) ↪o Fin nU) :
    ∑ j : Fin (r + 1), (-1 : S) ^ (j : ℕ) •
        ∑ K : Fin r ↪o Fin nT,
          sec7d_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K) =
      ∑ J' : Fin (r + 1) ↪o Fin nT, sec7d_wedgeDet I' (v ∘ J') •
        ∑ i : Fin (r + 1), (-1 : S) ^ (i : ℕ) •
          E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
  have hR : ∀ J' : Fin (r + 1) ↪o Fin nT, sec7d_wedgeDet I' (v ∘ J') •
      ∑ i : Fin (r + 1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
      ∑ j : Fin (r + 1), ∑ i : Fin (r + 1), ((-1 : S) ^ (j : ℕ) *
        ((if I' j = v (J' i) then 1 else 0) *
          sec7d_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')))) •
        E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
    intro J'
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sec7d_wedgeDet_succ_column I' _ i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (v ∘ J') ∘ i.succAbove = v ∘ (i.succAboveOrderEmb.trans J') := rfl
    have hs (a b : S) : (-1) ^ (j + i : ℕ) * a * b * (-1) ^ (i : ℕ) = (-1) ^ (j : ℕ) * (a * b) := by
      rw [← sec7d_sign_cancel i j]
      ring
    rw [hc, Function.comp_apply, smul_smul, hs]
  rw [Finset.sum_congr rfl fun J' _ ↦ hR J', Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_smul, ← Finset.smul_sum]
  congr 1
  have hIu : ∀ s, (j.succAboveOrderEmb.trans I') s ≠ I' j := fun s hs ↦
    Fin.succAbove_ne j s (I'.injective hs)
  by_cases hu : I' j ∈ Set.range v
  · obtain ⟨t, ht⟩ := hu
    have hterm : ∀ (J' : Fin (r + 1) ↪o Fin nT) (i : Fin (r + 1)),
        (if I' j = v (J' i) then (1 : S) else 0) •
          sec7d_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
        if J' i = t then
          sec7d_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (I' j) (y (i.succAboveOrderEmb.trans J')) else 0 := by
      intro J' i
      by_cases hJ : J' i = t
      · rw [ite_eq_left hJ, ← ht, hJ, ite_eq_left rfl, one_smul]
      · rw [ite_eq_right hJ, ← ht, ite_eq_right (fun h ↦ hJ (v.injective h).symm), zero_smul]
    simp only [hterm]
    rw [sec7d_sum_insert_remove t
      (fun K ↦ sec7d_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K))]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hK : t ∈ Set.range K
    · obtain ⟨a, ha⟩ := hK
      rw [ite_eq_right (fun h ↦ h ⟨a, ha⟩), sec7d_wedgeDet_eq_zero a (fun s hs ↦ hIu s (by
        rw [hs, Function.comp_apply, ha, ht])), zero_smul]
    · rw [ite_eq_left hK]
  · have hE0 := hE _ hu
    rw [hE0]
    simp only [LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun J' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [ite_eq_right (fun h ↦ hu ⟨_, h.symm⟩), zero_smul]

private theorem sec7d_jd_apply {k r : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (y : (Fin r ↪o Fin k) → A) (I : Fin (r + 1) ↪o Fin k) :
    ADII.jacksonDifferential D r y I =
      ∑ j : Fin (r + 1), (-1 : S) ^ (j : ℕ) • D (I j) (y (j.succAboveOrderEmb.trans I)) := by
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem sec7d_jacksonComplex_d {k : ℕ} {A : Type} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (comm : ∀ i j, Function.Commute (D i) (D j)) (r : ℕ) :
    (ADII.jacksonComplex D comm).d r (r + 1) = ModuleCat.ofHom (ADII.jacksonDifferential D r) := by
  simp only [ADII.jacksonComplex, CochainComplex.of_d]

private def sec7d_signedFormMap {n n' : ℕ} {A B : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] (v : Fin n ↪ Fin n') (φ : A →ₗ[S] B) (r : ℕ) :
    ((Fin r ↪o Fin n) → A) →ₗ[S] ((Fin r ↪o Fin n') → B) :=
  LinearMap.pi fun K ↦ ∑ J : Fin r ↪o Fin n, sec7d_wedgeDet K (v ∘ J) • (φ ∘ₗ LinearMap.proj J)

private theorem sec7d_signedFormMap_apply {n n' : ℕ} {A B : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] (v : Fin n ↪ Fin n') (φ : A →ₗ[S] B) (r : ℕ)
    (y : (Fin r ↪o Fin n) → A) (K : Fin r ↪o Fin n') :
    sec7d_signedFormMap v φ r y K = ∑ J : Fin r ↪o Fin n, sec7d_wedgeDet K (v ∘ J) • φ (y J) := by
  simp only [sec7d_signedFormMap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

private theorem sec7d_signedFormMap_comm {n n' : ℕ} {A B : Type}
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    (D : Fin n → A →ₗ[S] A) (D' : Fin n' → B →ₗ[S] B)
    (v : Fin n ↪ Fin n') (φ : A →ₗ[S] B)
    (hcomm : ∀ k a, φ (D k a) = D' (v k) (φ a))
    (hnew : ∀ l, l ∉ Set.range v → ∀ a, D' l (φ a) = 0)
    (r : ℕ) (y : (Fin r ↪o Fin n) → A) :
    ADII.jacksonDifferential D' r (sec7d_signedFormMap v φ r y) =
      sec7d_signedFormMap v φ (r + 1) (ADII.jacksonDifferential D r y) := by
  funext K
  rw [sec7d_jd_apply, sec7d_signedFormMap_apply]
  simp only [sec7d_signedFormMap_apply, sec7d_jd_apply, map_sum, map_smul]
  have hΦ (k : Fin n) (x : A) : φ (D k x) = (D' (v k) ∘ₗ φ) x := hcomm k x
  simp only [hΦ]
  exact sec7d_pullback_comm_core v (fun l ↦ D' l ∘ₗ φ)
    (fun l hl ↦ LinearMap.ext (hnew l hl)) y K

private theorem sec7d_exists_jackson_signed_map {n n' : ℕ} {A B : Type}
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    (D : Fin n → A →ₗ[S] A) (cD : ∀ i j, Function.Commute (D i) (D j))
    (D' : Fin n' → B →ₗ[S] B) (cD' : ∀ i j, Function.Commute (D' i) (D' j))
    (v : Fin n ↪ Fin n') (φ : A →ₗ[S] B)
    (hcomm : ∀ k a, φ (D k a) = D' (v k) (φ a))
    (hnew : ∀ l, l ∉ Set.range v → ∀ a, D' l (φ a) = 0) :
    ∃ G : ADII.jacksonComplex D cD ⟶ ADII.jacksonComplex D' cD',
      ∀ r (J : Fin r ↪o Fin n) (K : Fin r ↪o Fin n') (b : A),
        ((G.f r).hom (fun I ↦ if I = J then b else 0) : (Fin r ↪o Fin n') → B) K =
          (Matrix.of fun i j : Fin r ↦ if K i = v (J j) then (1 : S) else 0).det • φ b := by
  refine ⟨CochainComplex.ofHom
    (fun r ↦ ModuleCat.ofHom (sec7d_signedFormMap v φ r)) (fun r ↦ ?_), fun r J K b ↦ ?_⟩
  · rw [sec7d_jacksonComplex_d, sec7d_jacksonComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (sec7d_signedFormMap_comm D D' v φ hcomm hnew r y).symm)
  · refine (sec7d_signedFormMap_apply v φ r _ K).trans ?_
    refine (Finset.sum_eq_single_of_mem J (Finset.mem_univ _) fun I _ hIJ ↦ ?_).trans ?_
    · rw [ite_eq_right hIJ, map_zero, smul_zero]
    · rw [ite_eq_left rfl]
      rfl

end Sec7dRelFace

open scoped Classical in
/-- Paper: Complete proof of Lemma A.7.3.3, p. 577 ("every graph inclusion ... fix[es] the single copy of `T`").
A map of relative presentations induces a cochain map of relative complexes: on `b dw_J` it maps the
coefficient along the envelope map and the symbol `dw_J` to `∑_K det[K i = v(J j)] dw_K`, the signed
minor of the relabelling (an increasing `K` meets the image of `J` in a reordering of it, with the
sign of the permutation, and otherwise gives zero). -/
theorem exists_relFace (p : Nat.Primes) (m : ℕ) {P P' : RelPres F} (f : P.Hom P') :
    ∃ G : relEntry p m P ⟶ relEntry p m P',
      ∀ r (J : Fin r ↪o Fin P.n) (K : Fin r ↪o Fin P'.n) (b : envelopeHPrec p (P.idealAt p) m),
        ((G.f r).hom (fun I ↦ if I = J then b else 0) : (Fin r ↪o Fin P'.n) → _) K =
          (Matrix.of fun i j : Fin r ↦ if K i = f.vars (J j) then (1 : S) else 0).det •
            envelopeHPrecMap p _ (relVars f.vars) _ (RelPres.idealAt_le_comap p f) m b := by
  let hI := RelPres.idealAt_le_comap p f
  let φ : envelopeHPrec p (P.idealAt p) m →ₗ[S] envelopeHPrec p (P'.idealAt p) m :=
    sec7d_sLin (envelopeHPrecMap p (P.idealAt p) (relVars f.vars) (P'.idealAt p) hI m)
      (sec7d_envelopeHPrecMap_h p (P.idealAt p) (relVars f.vars) (P'.idealAt p) hI m)
  exact sec7d_exists_jackson_signed_map
    (fun k : Fin P.n ↦ jacksonHPrec p (P.idealAt p) m (Fin.natAdd d k))
    (fun i j ↦ jacksonHPrec_commute p (P.idealAt p) m (Fin.natAdd d i) (Fin.natAdd d j))
    (fun k : Fin P'.n ↦ jacksonHPrec p (P'.idealAt p) m (Fin.natAdd d k))
    (fun i j ↦ jacksonHPrec_commute p (P'.idealAt p) m (Fin.natAdd d i) (Fin.natAdd d j))
    f.vars φ
    (fun k x ↦ by
      change envelopeHPrecMap p _ (relVars f.vars) _ hI m
          (jacksonHPrec p (P.idealAt p) m (Fin.natAdd d k) x) = _
      rw [sec7d_envelopeHPrecMap_jackson, sec7d_relVars_natAdd]
      rfl)
    (fun l hl x ↦
      sec7d_envelopeHPrecMap_jackson_new p _ (relVars f.vars) _ hI m (Fin.natAdd d l)
        (sec7d_not_mem_range_relVars f.vars l hl) x)

/-- Paper: Complete Lemma A.7.3.3, p. 577. The cochain map of relative complexes induced by a map of relative
presentations. -/
def relFace (p : Nat.Primes) (m : ℕ) {P P' : RelPres F} (f : P.Hom P') :
    relEntry p m P ⟶ relEntry p m P' :=
  (exists_relFace p m f).choose

open scoped Classical in
/-- Paper: Complete Lemma A.7.3.3, p. 577. Characterizing lemma: `relFace` maps coefficients along the envelope
map and symbols by signed minors. -/
theorem relFace_spec (p : Nat.Primes) (m : ℕ) {P P' : RelPres F} (f : P.Hom P') :
    ∀ r (J : Fin r ↪o Fin P.n) (K : Fin r ↪o Fin P'.n) (b : envelopeHPrec p (P.idealAt p) m),
      (((relFace p m f).f r).hom (fun I ↦ if I = J then b else 0) : (Fin r ↪o Fin P'.n) → _) K =
        (Matrix.of fun i j : Fin r ↦ if K i = f.vars (J j) then (1 : S) else 0).det •
          envelopeHPrecMap p _ (relVars f.vars) _ (RelPres.idealAt_le_comap p f) m b :=
  (exists_relFace p m f).choose_spec

/-- Paper: Complete Definition A.7.3.2 and proof of Lemma A.7.3.3, pp. 576, 577 ("We apply the presentation construction
of Lemma 3.4.2 with `A₀[x]` held fixed. This gives `P⁽⁰⁾ = A₀[x, z] ↠ U` with a regular list and an
invertible normal Jacobian"). A relative presentation is framed (the last chart): `e` of its fiber
variables (`c`) give étale coordinates `ℤ[T, x] → U` (relative étale coordinates over `A₀`), and the
kernel is generated by a regular list `g` of `k` equations whose Jacobian in the remaining `k`
variables `z` is invertible on `U`. -/
@[expose] def RelPres.Framed (P : RelPres F) : Prop :=
  ∃ (e k : ℕ) (c : Fin e ↪ Fin P.n) (z : Fin k ≃ {j : Fin P.n // j ∉ Set.range c})
    (g : Fin k → MvPolynomial (Fin (d + P.n)) ℤ),
    (P.ε.comp (MvPolynomial.rename (relVars (d := d) c))).toRingHom.Etale ∧
    RingHom.ker P.ε.toRingHom = Ideal.span (Set.range g) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (d + P.n)) ℤ) (List.ofFn g) ∧
    IsUnit (Matrix.of fun i j : Fin k ↦
      P.ε (MvPolynomial.pderiv (Fin.natAdd d (z j).val) (g i))).det

/-- Paper: Complete Lemma A.7.3.3, p. 577 ("Every face preserving the last algebra induces a quasi-isomorphism"),
with its proof (the normal contraction `v^{[b]} dv ↦ v^{[b+1]}` fixes every `Tᵢ` and contracts onto the
ordinary relative complex of the last chart). A map of framed relative presentations of the same
smooth `R`-algebra over the identity induces a quasi-isomorphism of relative complexes. -/
theorem quasiIso_relFace (p : Nat.Primes) (m : ℕ) {P P' : RelPres F} (f : P.Hom P')
    (_hP : P.Framed) (_hP' : P'.Framed) (hE : P.E = P'.E) (_hf : f.base = eqToHom hE) :
    QuasiIso (relFace p m f) := by
  sorry

/-- Paper: Complete Lemma A.7.3.3, p. 577 ("the section determined by the parameters of the last algebra is a
quasi-isomorphism to (7.3.2)"; proof: "The presentation section commutes with them by uniqueness over
`A₀[x]`"). For a framed presentation `P` of the last algebra included in a graph `P'` over the
identity, there is a section `s` of the induced cochain map (`relFace f ≫ s = 𝟙`), and it is a
quasi-isomorphism. -/
theorem exists_relSection (p : Nat.Primes) (m : ℕ) {P P' : RelPres F} (f : P.Hom P')
    (_hP : P.Framed) (hE : P.E = P'.E) (_hf : f.base = eqToHom hE) :
    ∃ s : relEntry p m P' ⟶ relEntry p m P, relFace p m f ≫ s = 𝟙 _ ∧ QuasiIso s := by
  sorry

/-- Paper: Complete Lemma A.7.3.3, p. 577 ("The graph terms at precision `(pᵃ, hᵐ)` are flat over
`A₀ ⊗_ℤ (ℤ/pᵃ)[h]/(hᵐ)`"). The rectangular reduction `E^{a,m}(P, I)` of the envelope of a relative
graph is a flat algebra over `D = A₀ ⊗_ℤ S/(pᵃ, hᵐ)`, through `S` and the single copy of `T`. -/
@[expose] def Tube (F : ZFrame d R) (P : RelPres F) (p : Nat.Primes) (a m : ℕ) : Prop :=
  let A := envelopeAlg p (P.idealAt p)
  let C := A ⧸ rectIdeal p A a m
  let D := (MvPolynomial (Fin d) ℤ) ⊗[ℤ] (S ⧸ Ideal.span {((p : ℕ) : S) ^ a, h ^ m})
  let mk : S →+* S ⧸ Ideal.span {((p : ℕ) : S) ^ a, h ^ m} := Ideal.Quotient.mk _
  ∃ g : D →+* C, (∀ s, g (1 ⊗ₜ[ℤ] mk s) = algebraMap S C s) ∧
    (∀ i : Fin d, g (MvPolynomial.X i ⊗ₜ[ℤ] 1) =
      Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin (d + P.n)) (Sp p)) A
        (MvPolynomial.X (Fin.castAdd P.n i)))) ∧
    (letI := g.toAlgebra; Module.Flat D C)

/-- Paper: Complete Lemma A.7.3.3, p. 577, with its proof ("The reductions are compatible in `a`, so the adic
flatness criterion ... gives flatness"). The graph terms of a framed relative presentation are flat
over the base at every positive precision. -/
theorem tubeFlat (F : ZFrame d R) (P : RelPres F) (_hP : P.Framed) (p : Nat.Primes) (a m : ℕ+) :
    Tube F P p a m := by
  sorry

/-! ### Definition 7.3.4 and Lemma 7.3.5: ordinary evaluation -/

section Evaluation

/-- Paper: Complete Definition A.7.3.4, p. 577. The structure map `A₀ → R → U` of a smooth `R`-algebra `U` over
the étale coordinates of the base. -/
@[expose] def baseAlgHom (F : ZFrame d R) (E : (smoothAlgebras R).FullSubcategory) :
    MvPolynomial (Fin d) ℤ →ₐ[ℤ] E.obj :=
  ((algebraMap R E.obj).comp F.x.toRingHom).toIntAlgHom

/-- Paper: Complete Definition A.7.3.4, p. 577. The base change `A₀ ⊗ S_m → U ⊗ S_m` of `A₀ → U`, `S_m = S/(hᵐ)`. -/
@[expose] def relRingHom (F : ZFrame d R) (E : (smoothAlgebras R).FullSubcategory) (m : ℕ) :
    MvPolynomial (Fin d) ℤ ⊗[ℤ] Sm m →+* E.obj ⊗[ℤ] Sm m :=
  (Algebra.TensorProduct.map (baseAlgHom F E) (AlgHom.id ℤ (Sm m))).toRingHom

/-- Paper: Complete Definition A.7.3.4, p. 577, display (A.7.3.3). The ordinary relative complex
`D_m(U) = Ω^•_{U/A₀} ⊗_ℤ ℤ[h]/(hᵐ)`, written as the de Rham complex of `U ⊗ S_m` over `A₀ ⊗ S_m`
(`S_m = S/(hᵐ) = ℤ[h]/(hᵐ)`; base change of Kähler forms). -/
@[expose] def relOrdinary (F : ZFrame d R) (E : (smoothAlgebras R).FullSubcategory) (m : ℕ) :
    CochainComplex (ModuleCat.{0} (MvPolynomial (Fin d) ℤ ⊗[ℤ] Sm m)) ℕ :=
  letI := (relRingHom F E m).toAlgebra
  KaehlerDifferential.deRhamComplex (MvPolynomial (Fin d) ℤ ⊗[ℤ] Sm m) (E.obj ⊗[ℤ] Sm m)

/-- Paper: Complete Definition A.7.3.4, p. 577 ("On the primewise entries we use the corresponding completed
targets at precision `hᵐ`"). The termwise `p`-completion of `D_m(U)` as a complex over `S_m`. -/
@[expose] def relTargetInt (p : Nat.Primes) (m : ℕ) (F : ZFrame d R)
    (E : (smoothAlgebras R).FullSubcategory) : CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  ((pCompletion m p).mapHomologicalComplex _).obj
    (((ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := MvPolynomial (Fin d) ℤ)
        (B := Sm m)).toRingHom).mapHomologicalComplex _).obj (relOrdinary F E m))

/-- Paper: Complete Definition A.7.3.4, p. 577. The augmentation `P → U ⊗ S_m` of a relative graph at precision
`hᵐ` (`w ↦ ε(w)`, `q ↦ q`). -/
@[expose] def evalRel (P : RelPres F) (m : ℕ) : P[d + P.n] →+* P.E.obj ⊗[ℤ] Sm m :=
  MvPolynomial.eval₂Hom
    ((Algebra.TensorProduct.includeRight (R := ℤ) (A := P.E.obj) (B := Sm m)).toRingHom.comp
      (algebraMap S (Sm m)))
    fun i ↦ P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] 1

/-- Paper: Complete Definition A.7.3.4, p. 577, display (A.7.3.3). The ordinary relative form `ε_dR(y) dx_J` of
`D_m(U)` for a polynomial `y` and a list `J` of fiber variables. -/
@[expose] def relEvalForm (P : RelPres F) (m : ℕ) {r : ℕ} (y : P[d + P.n]) (J : Fin r ↪o Fin P.n) :
    (relOrdinary F P.E m).X r :=
  letI := (relRingHom F P.E m).toAlgebra
  (evalRel P m y • exteriorPower.ιMulti (P.E.obj ⊗[ℤ] Sm m) r fun k ↦
    KaehlerDifferential.D (MvPolynomial (Fin d) ℤ ⊗[ℤ] Sm m) (P.E.obj ⊗[ℤ] Sm m)
      (evalRel P m (MvPolynomial.X (Fin.natAdd d (J k)))) :
    ⋀[P.E.obj ⊗[ℤ] Sm m]^r (Ω[(P.E.obj ⊗[ℤ] Sm m)⁄(MvPolynomial (Fin d) ℤ ⊗[ℤ] Sm m)]))

variable (p : Nat.Primes) (m : ℕ)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

open scoped Classical in
/-- Paper: Complete Definition A.7.3.4, p. 577. The polynomial relative form `b dw_J` of `J^{rel}_{p,m}(P, I)`. -/
@[expose] def relPolyForm (P : RelPres F) {r : ℕ} (b : P[d + P.n]) (J : Fin r ↪o Fin P.n) :
    (relEntry p m P).X r :=
  (fun K ↦ if K = J then
    (rectSystem p (envelopeAlg p (P.idealAt p)) m).of
      (algebraMap Pₚ[d + P.n] (envelopeAlg p (P.idealAt p)) (toSp p _ b)) else 0 :
    (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)

/-- Paper: Complete Definition A.7.3.4, p. 577, display (A.7.3.3), and Lemma 7.3.5, p. 91, with its proof ("these
evaluations land integrally at `p > m` and with the stated bounded denominators at `p ≤ m`. They are
`A₀`-linear and commute with factor inclusions fixing `A₀`"). There is a cochain map
`e_rel : J^{rel}_{p,m}(P, I) → D_m(U)^∧_p ⊗ ℚ` which on polynomial forms is
`b dw_J ↦ ε_dR(T_J⁻¹(b) dw_J)`, `T_J⁻¹` the inverse Taylor operator (4.2.19) in the fiber directions
`J` (written with the bounded denominator `taylorDenom m` cleared), and which is integral up to a
`p`-power, with no denominator for `p > m`. -/
theorem exists_relEval (P : RelPres F) :
    ∃ e : relEntry p m P ⟶ (resC m).obj ((ratCC m).obj (relTargetInt p m F P.E)),
      (∀ (r : ℕ) (b y : P[d + P.n]) (J : Fin r ↪o Fin P.n),
        rmLocOf _ m (rmMk _ m y) = (taylorDenom m : RmLoc P[d + P.n] m) *
          taylorSetInv (Graph.identityChart (d + P.n)) m (J.trans (Fin.natAddOrderEmb d))
            (rmLocOf _ m (rmMk _ m b)) →
        e.f r (relPolyForm p m P b J) =
          (ratC m).map ((pUnitC m p _).f r) (relEvalForm P m y J ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) ∧
      ∃ k : ℕ, (m < p.val → k = 0) ∧
        ∃ e' : relEntry p m P ⟶ (resC m).obj (relTargetInt p m F P.E),
          ((p.val ^ k : ℕ) : ℤ) • e = e' ≫ (resC m).map (ratUnitC m _) := by
  sorry

/-- Paper: Complete Definition A.7.3.4, p. 577. The relative ordinary evaluation `e_rel`. -/
def relEval (P : RelPres F) : relEntry p m P ⟶ (resC m).obj ((ratCC m).obj (relTargetInt p m F P.E)) :=
  (exists_relEval p m P).choose

/-- Paper: Complete Definition A.7.3.4 and Lemma A.7.3.5, p. 577. Characterizing lemma of `relEval`. -/
theorem relEval_spec (P : RelPres F) :
    (∀ (r : ℕ) (b y : P[d + P.n]) (J : Fin r ↪o Fin P.n),
      rmLocOf _ m (rmMk _ m y) = (taylorDenom m : RmLoc P[d + P.n] m) *
        taylorSetInv (Graph.identityChart (d + P.n)) m (J.trans (Fin.natAddOrderEmb d))
          (rmLocOf _ m (rmMk _ m b)) →
      (relEval p m P).f r (relPolyForm p m P b J) =
        (ratC m).map ((pUnitC m p _).f r) (relEvalForm P m y J ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) ∧
    ∃ k : ℕ, (m < p.val → k = 0) ∧
      ∃ e' : relEntry p m P ⟶ (resC m).obj (relTargetInt p m F P.E),
        ((p.val ^ k : ℕ) : ℤ) • relEval p m P = e' ≫ (resC m).map (ratUnitC m _) :=
  (exists_relEval p m P).choose_spec

section Sec7dRelEvalFace

private theorem sec7d_sm_flat_int (m : ℕ) : Module.Flat ℤ (Sm m) := by
  let σ : S ≃ₐ[ℤ] S :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (Polynomial.X + 1 : S))
      (Polynomial.aeval (Polynomial.X - 1 : S))
      (Polynomial.algHom_ext (by simp))
      (Polynomial.algHom_ext (by simp))
  have hσ : σ h = Polynomial.X := by
    simp only [σ, h, AlgEquiv.ofAlgHom_apply, map_sub, Polynomial.aeval_X, map_one,
      add_sub_cancel_right]
  have hmap : Ideal.span {(Polynomial.X : S) ^ m} =
      Ideal.map (σ : S →+* S) (Ideal.span {h ^ m}) := by
    rw [Ideal.map_span, Set.image_singleton, map_pow]
    change Ideal.span {Polynomial.X ^ m} = Ideal.span {σ h ^ m}
    rw [hσ]
  let e₁ : Sm m ≃+* S ⧸ Ideal.span {(Polynomial.X : S) ^ m} :=
    Ideal.quotientEquiv (Ideal.span {h ^ m}) (Ideal.span {(Polynomial.X : S) ^ m}) σ.toRingEquiv hmap
  let φ₀ : S →ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun f k ↦ f.coeff k.val
      map_add' := fun f g ↦ funext fun k ↦ Polynomial.coeff_add f g k.val
      map_smul' := fun c f ↦ funext fun k ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply]
        exact (Polynomial.lcoeff ℤ k.val).map_smul c f }
  let J : Ideal S := Ideal.span {(Polynomial.X : S) ^ m}
  let φ : S ⧸ (J.restrictScalars ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
    Submodule.liftQ (J.restrictScalars ℤ) φ₀ (by
      intro f hf
      rw [LinearMap.mem_ker]
      funext k
      have hdvd : (Polynomial.X : S) ^ m ∣ f := Ideal.mem_span_singleton.mp hf
      exact Polynomial.X_pow_dvd_iff.mp hdvd k.val k.isLt)
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Submodule.Quotient.eq]
      change f - g ∈ J
      rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
      intro k hk
      have h := congrFun hxy ⟨k, hk⟩
      change f.coeff k = g.coeff k at h
      rw [Polynomial.coeff_sub, h, sub_self]
    · intro c
      refine ⟨Submodule.Quotient.mk (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ i.val), ?_⟩
      funext k
      change (Polynomial.lcoeff ℤ k.val)
        (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ i.val) = c k
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k (fun i _ hik ↦ ite_eq_right (fun h ↦ hik (Fin.ext h.symm)))
        (fun hk ↦ absurd (Finset.mem_univ k) hk), ite_eq_left rfl]
  let e₂ : (S ⧸ (J.restrictScalars ℤ)) ≃ₗ[ℤ] (Fin m → ℤ) := LinearEquiv.ofBijective φ hφ_bij
  let e_id : (S ⧸ J) ≃ₗ[ℤ] (S ⧸ (J.restrictScalars ℤ)) :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Flat.of_linearEquiv
    ((e₁.toIntAlgEquiv.toLinearEquiv.trans e_id).trans e₂)

private theorem sec7d_flat_int_of_flat {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    [Module.Flat ℤ B] [Module.Flat B M] : Module.Flat ℤ M := by
  have : IsScalarTower ℤ B M :=
    IsScalarTower.of_algebraMap_smul fun n x ↦ by rw [eq_intCast, Int.cast_smul_eq_zsmul]
  exact Module.Flat.trans ℤ B M

private theorem sec7d_relOrdinary_flat_int {d : ℕ} {R : Type} [CommRing R]
    (F : ZFrame d R) (E : (smoothAlgebras R).FullSubcategory) (m r : ℕ) :
    Module.Flat ℤ ((relOrdinary F E m).X r) := by
  let A₀ := MvPolynomial (Fin d) ℤ
  let : Algebra A₀ R := F.x.toRingHom.toAlgebra
  have : Algebra.Etale A₀ R := RingHom.etale_algebraMap.mp F.etale
  have : Algebra.Smooth R E.obj := E.property
  let : Algebra A₀ E.obj := (baseAlgHom F E).toRingHom.toAlgebra
  have : IsScalarTower A₀ R E.obj := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Smooth A₀ E.obj := Algebra.Smooth.comp A₀ R E.obj
  have : Module.Flat A₀ E.obj := Algebra.Smooth.flat A₀ E.obj
  have : Module.Flat ℤ E.obj := Module.Flat.trans ℤ A₀ E.obj
  have : Module.Flat ℤ (Sm m) := sec7d_sm_flat_int m
  have : Module.Flat E.obj (E.obj ⊗[ℤ] Sm m) := Module.Flat.baseChange ℤ E.obj (Sm m)
  have : Module.Flat ℤ (E.obj ⊗[ℤ] Sm m) := Module.Flat.trans ℤ E.obj (E.obj ⊗[ℤ] Sm m)
  let A := A₀ ⊗[ℤ] Sm m
  let B := E.obj ⊗[ℤ] Sm m
  let : Algebra A B := (relRingHom F E m).toAlgebra
  have : IsScalarTower A₀ A B := IsScalarTower.of_algebraMap_eq fun a₀ ↦ by
    change (baseAlgHom F E a₀) ⊗ₜ[ℤ] (1 : Sm m) = _
    rfl
  let inclE : E.obj →ₐ[A₀] B :=
    { toFun := fun u ↦ u ⊗ₜ[ℤ] (1 : Sm m)
      map_one' := rfl
      map_mul' := fun u v ↦ by
        change (u * v) ⊗ₜ[ℤ] (1 : Sm m) = (u ⊗ₜ[ℤ] (1 : Sm m)) * (v ⊗ₜ[ℤ] (1 : Sm m))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := TensorProduct.zero_tmul _ _
      map_add' := fun u v ↦ TensorProduct.add_tmul u v _
      commutes' := fun _ ↦ rfl }
  let fwd : A ⊗[A₀] E.obj →ₐ[A] B :=
    Algebra.TensorProduct.lift (Algebra.ofId A B) inclE (fun _ _ ↦ mul_comm _ _)
  let bwdE : E.obj →ₐ[ℤ] A ⊗[A₀] E.obj :=
    { toFun := fun u ↦ (1 : A) ⊗ₜ[A₀] u
      map_one' := rfl
      map_mul' := fun u v ↦ by
        change (1 : A) ⊗ₜ[A₀] (u * v) = ((1 : A) ⊗ₜ[A₀] u) * ((1 : A) ⊗ₜ[A₀] v)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := TensorProduct.tmul_zero _ _
      map_add' := fun u v ↦ TensorProduct.tmul_add _ u v
      commutes' := fun n ↦ by
        change (1 : A) ⊗ₜ[A₀] (n : E.obj) = (n : A ⊗[A₀] E.obj)
        rw [← zsmul_one, TensorProduct.tmul_smul]
        exact zsmul_one n }
  let bwdS : Sm m →ₐ[ℤ] A ⊗[A₀] E.obj :=
    { toFun := fun s ↦ ((1 : A₀) ⊗ₜ[ℤ] s) ⊗ₜ[A₀] (1 : E.obj)
      map_one' := rfl
      map_mul' := fun s₁ s₂ ↦ by
        change ((1 : A₀) ⊗ₜ[ℤ] (s₁ * s₂)) ⊗ₜ[A₀] (1 : E.obj) =
          (((1 : A₀) ⊗ₜ[ℤ] s₁) ⊗ₜ[A₀] (1 : E.obj)) * (((1 : A₀) ⊗ₜ[ℤ] s₂) ⊗ₜ[A₀] (1 : E.obj))
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          mul_one]
      map_zero' := by simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul]
      map_add' := fun s₁ s₂ ↦ by simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
      commutes' := fun n ↦ by
        change ((1 : A₀) ⊗ₜ[ℤ] (n : Sm m)) ⊗ₜ[A₀] (1 : E.obj) = (n : A ⊗[A₀] E.obj)
        rw [← zsmul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        exact zsmul_one n }
  let bwd₀ : B →ₐ[ℤ] A ⊗[A₀] E.obj :=
    Algebra.TensorProduct.lift bwdE bwdS (fun _ _ ↦ mul_comm _ _)
  let bwd : B →ₐ[A] A ⊗[A₀] E.obj :=
    { toFun := bwd₀
      map_one' := map_one bwd₀
      map_mul' := map_mul bwd₀
      map_zero' := map_zero bwd₀
      map_add' := map_add bwd₀
      commutes' := fun a ↦ by
        induction a using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a₀ s =>
          change bwd₀ (baseAlgHom F E a₀ ⊗ₜ[ℤ] s) = (a₀ ⊗ₜ[ℤ] s) ⊗ₜ[A₀] (1 : E.obj)
          change ((1 : A) ⊗ₜ[A₀] baseAlgHom F E a₀) *
            (((1 : A₀) ⊗ₜ[ℤ] s) ⊗ₜ[A₀] (1 : E.obj)) = (a₀ ⊗ₜ[ℤ] s) ⊗ₜ[A₀] (1 : E.obj)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          have h1 : baseAlgHom F E a₀ = a₀ • (1 : E.obj) := by
            rw [Algebra.smul_def, mul_one]; rfl
          rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          congr 1
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] }
  let e : A ⊗[A₀] E.obj ≃ₐ[A] B := AlgEquiv.ofAlgHom fwd bwd
    (by
      refine AlgHom.ext fun x ↦ ?_
      change fwd (bwd₀ x) = x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u s =>
        have h1 : fwd (bwdE u) = u ⊗ₜ[ℤ] (1 : Sm m) := by
          change Algebra.ofId A B 1 * inclE u = _
          rw [map_one, one_mul]; rfl
        have h2 : fwd (bwdS s) = (1 : E.obj) ⊗ₜ[ℤ] s := by
          change Algebra.ofId A B ((1 : A₀) ⊗ₜ[ℤ] s) * inclE 1 = _
          rw [map_one, mul_one]
          change baseAlgHom F E 1 ⊗ₜ[ℤ] s = _
          rw [map_one]
        rw [show bwd₀ (u ⊗ₜ[ℤ] s) = bwdE u * bwdS s from Algebra.TensorProduct.lift_tmul ..,
          map_mul, h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
    (by
      refine AlgHom.ext fun x ↦ ?_
      change bwd (fwd x) = x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a u =>
        rw [show fwd (a ⊗ₜ[A₀] u) = algebraMap A B a * (u ⊗ₜ[ℤ] (1 : Sm m)) from rfl,
          map_mul, AlgHom.commutes]
        have hu : bwd (u ⊗ₜ[ℤ] (1 : Sm m)) = (1 : A) ⊗ₜ[A₀] u := by
          change ((1 : A) ⊗ₜ[A₀] u) * (1 : A ⊗[A₀] E.obj) = (1 : A) ⊗ₜ[A₀] u
          rw [mul_one]
        rw [hu]
        change (a ⊗ₜ[A₀] (1 : E.obj)) * ((1 : A) ⊗ₜ[A₀] u) = a ⊗ₜ[A₀] u
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
  have : Algebra.Smooth A B := Algebra.Smooth.of_equiv e
  have : Module.Projective B (Ω[B⁄A]) := Algebra.FormallySmooth.projective_kaehlerDifferential
  have : Module.Projective B (⋀[B]^r (Ω[B⁄A])) := exteriorPower.instProjective r
  have : Module.Flat B (⋀[B]^r (Ω[B⁄A])) := inferInstance
  exact sec7d_flat_int_of_flat (B := B) (M := ⋀[B]^r (Ω[B⁄A]))

private theorem sec7d_mem_span_singleton_smul_top {R₀ M : Type*} [CommRing R₀]
    [AddCommGroup M] [Module R₀ M] (r : R₀) (m : M) :
    m ∈ Ideal.span {r} • (⊤ : Submodule R₀ M) ↔ ∃ m' : M, r • m' = m := by
  rw [Submodule.ideal_span_singleton_smul]
  constructor
  · rintro ⟨m', -, hm'⟩
    exact ⟨m', hm'⟩
  · rintro ⟨m', hm'⟩
    exact ⟨m', Submodule.mem_top, hm'⟩

private theorem sec7d_adicCompletion_p_regular (p' : Nat.Primes) {R₀ M : Type*} [CommRing R₀]
    [AddCommGroup M] [Module R₀ M] [Module.Flat ℤ M]
    (x : AdicCompletion (Ideal.span {(p'.val : R₀)}) M) (hx : (p'.val : ℕ) • x = 0) : x = 0 := by
  have hM : IsSMulRegular M (p'.val : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero
      (Int.natCast_ne_zero.mpr p'.property.ne_zero))
  refine AdicCompletion.ext fun a ↦ ?_
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val (a + 1))
  have hxa : x.val a = Submodule.Quotient.mk m := by
    rw [← x.property (Nat.le_succ a), ← hm]
    rfl
  have hp0 : ((p'.val : ℕ) • x).val (a + 1) = 0 := by rw [hx]; rfl
  have hpm : (p'.val : ℕ) • m ∈ (Ideal.span {(p'.val : R₀)}) ^ (a + 1) • (⊤ : Submodule R₀ M) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (p'.val : ℕ) • Submodule.Quotient.mk m = 0
    rw [hm]
    exact hp0
  rw [Ideal.span_singleton_pow, sec7d_mem_span_singleton_smul_top] at hpm
  obtain ⟨m', hm'⟩ := hpm
  have heq : (p'.val : ℤ) • m = (p'.val : ℤ) • ((p'.val : R₀) ^ a • m') := by
    rw [natCast_zsmul, ← hm', pow_succ', mul_smul, Nat.cast_smul_eq_nsmul R₀, natCast_zsmul]
  have hm_eq : m = (p'.val : R₀) ^ a • m' := hM heq
  change x.val a = 0
  rw [hxa, Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow, sec7d_mem_span_singleton_smul_top]
  exact ⟨m', hm_eq.symm⟩

private theorem sec7d_adicCompletion_coprime_regular (p' : Nat.Primes) {R₀ M : Type*} [CommRing R₀]
    [AddCommGroup M] [Module R₀ M] (u : ℕ) (hu : ¬ p'.val ∣ u)
    (x : AdicCompletion (Ideal.span {(p'.val : R₀)}) M) (hx : u • x = 0) : x = 0 := by
  refine AdicCompletion.ext fun a ↦ ?_
  have hcop : Nat.Coprime u (p'.val ^ a) := (p'.property.coprime_iff_not_dvd.mpr hu).symm.pow_right a
  have hbez := Nat.gcd_eq_gcd_ab u (p'.val ^ a)
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have h1 : (1 : ℤ) • x.val a = (u : ℤ) • (Nat.gcdA u (p'.val ^ a) • x.val a) +
      ((p'.val ^ a : ℕ) : ℤ) • (Nat.gcdB u (p'.val ^ a) • x.val a) := by
    rw [← mul_smul, ← mul_smul, ← add_smul, ← hbez]
  rw [one_zsmul] at h1
  change x.val a = 0
  rw [h1]
  have hu0 : (u : ℤ) • x.val a = 0 := by
    rw [natCast_zsmul]
    change (u • x).val a = 0
    rw [hx]; rfl
  have hp0 : ((p'.val ^ a : ℕ) : ℤ) • x.val a = 0 := by
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val a)
    rw [← hm, natCast_zsmul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Ideal.span_singleton_pow, sec7d_mem_span_singleton_smul_top]
    exact ⟨m, by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul R₀]⟩
  rw [smul_comm, hu0, smul_zero, smul_comm, hp0, smul_zero, add_zero]

private theorem sec7d_adicCompletion_int_regular (p' : Nat.Primes) {R₀ M : Type*} [CommRing R₀]
    [AddCommGroup M] [Module R₀ M] [Module.Flat ℤ M] (n : ℤ) (hn : n ≠ 0)
    (x : AdicCompletion (Ideal.span {(p'.val : R₀)}) M) (hx : n • x = 0) : x = 0 := by
  have hna : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hnx : n.natAbs • x = 0 := by
    rcases Int.natAbs_eq n with h | h
    · rw [← natCast_zsmul, ← h]; exact hx
    · have hneg : (n.natAbs : ℤ) = -n := by omega
      rw [← natCast_zsmul, hneg, neg_smul, hx, neg_zero]
  obtain ⟨k, u, hu, hku⟩ := Nat.exists_eq_pow_mul_and_not_dvd hna p'.val p'.property.ne_one
  rw [hku, mul_comm, mul_smul] at hnx
  have hpk : (p'.val ^ k) • x = 0 := sec7d_adicCompletion_coprime_regular p' u hu _ hnx
  clear hnx hx hku hu hna hn n u
  induction k with
  | zero => simpa only [pow_zero, one_smul] using hpk
  | succ k ih =>
    apply ih
    apply sec7d_adicCompletion_p_regular p'
    rw [← mul_smul, ← pow_succ']
    exact hpk

private theorem sec7d_ratUnit_injective (p' : Nat.Primes) (m : ℕ) {M : Type} [AddCommGroup M]
    [Module (Sm m) M] [Module.Flat ℤ M] :
    Function.Injective (fun x : AdicCompletion (Ideal.span {((p'.val : ℕ) : Sm m)}) M ↦
      (x ⊗ₜ[ℤ] (1 : ℚ) : AdicCompletion (Ideal.span {((p'.val : ℕ) : Sm m)}) M ⊗[ℤ] ℚ)) := by
  have : Module.IsTorsionFree ℤ (AdicCompletion (Ideal.span {((p'.val : ℕ) : Sm m)}) M) :=
    Module.IsTorsionFree.of_smul_eq_zero fun n x hnx ↦
      by_contra fun h ↦ by
        push Not at h
        exact h.2 (sec7d_adicCompletion_int_regular p' n h.1 x hnx)
  have : Module.Flat ℤ (AdicCompletion (Ideal.span {((p'.val : ℕ) : Sm m)}) M) := inferInstance
  intro x y hxy
  apply Module.Flat.tensorProduct_mk_injective ℤ
    (AdicCompletion (Ideal.span {((p'.val : ℕ) : Sm m)}) M) ℚ
  exact congrArg (TensorProduct.comm ℤ _ ℚ) hxy

private theorem sec7d_rectSystem_pow_div (p' : Nat.Primes) {A : Type} [CommRing A] [Algebra S A]
    (m a : ℕ) (x : (rectSystem p' A m).limit) (hx : x.val a = 0) :
    ∃ y : (rectSystem p' A m).limit, (p'.val ^ a : ℕ) • y = x := by
  have hstep : ∀ (n : ℕ) (u : A),
      Ideal.Quotient.mk ((rectSystem p' A m).level (a + n)) u = x.val (a + n) →
      ∃ c : A, Ideal.Quotient.mk ((rectSystem p' A m).level (a + (n + 1)))
        (u + c * (p'.val : A) ^ (a + n)) = x.val (a + (n + 1)) := by
    intro n u hu
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (x.val (a + (n + 1)))
    have hle : a + n ≤ a + (n + 1) := by omega
    have hcomp : Ideal.Quotient.mk ((rectSystem p' A m).level (a + n)) w = x.val (a + n) := by
      rw [← (rectSystem p' A m).compat x hle, ← hw]
      exact Ideal.Quotient.factor_mk ((rectSystem p' A m).anti hle) w
    have hdiff : w - u ∈ rectIdeal p' A (a + n) m := Ideal.Quotient.eq.mp (hcomp.trans hu.symm)
    rw [rectIdeal, Ideal.mem_span_pair] at hdiff
    obtain ⟨c, d', hcd⟩ := hdiff
    refine ⟨c, ?_⟩
    rw [← hw, Ideal.Quotient.eq]
    have heq : (u + c * (p'.val : A) ^ (a + n)) - w = -d' * algebraMap S A h ^ m := by
      calc (u + c * (p'.val : A) ^ (a + n)) - w = -(w - u - c * (p'.val : A) ^ (a + n)) := by ring
        _ = -(d' * algebraMap S A h ^ m) := by rw [← hcd]; ring
        _ = -d' * algebraMap S A h ^ m := by ring
    change _ ∈ rectIdeal p' A (a + (n + 1)) m
    rw [heq, rectIdeal]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  let build : (n : ℕ) → { p_u : A × A //
      p_u.1 = (p'.val : A) ^ a * p_u.2 ∧
      Ideal.Quotient.mk ((rectSystem p' A m).level (a + n)) p_u.1 = x.val (a + n) } :=
    Nat.rec
      ⟨(0, 0), (mul_zero ((p'.val : A) ^ a)).symm, by rw [Nat.add_zero, map_zero, hx]⟩
      fun n prev ↦
        let c := (hstep n prev.val.1 prev.property.2).choose
        ⟨(prev.val.1 + c * (p'.val : A) ^ (a + n), prev.val.2 + c * (p'.val : A) ^ n),
          by rw [prev.property.1, pow_add]; ring,
          (hstep n prev.val.1 prev.property.2).choose_spec⟩
  let v (n : ℕ) : A := (build n).val.2
  have hv_step (n : ℕ) : v (n + 1) - v n ∈ (rectSystem p' A m).level n := by
    have hsucc : v (n + 1) = v n + (hstep n (build n).val.1 (build n).property.2).choose *
        (p'.val : A) ^ n := rfl
    have hdiff : v (n + 1) - v n =
        (hstep n (build n).val.1 (build n).property.2).choose * (p'.val : A) ^ n := by
      rw [hsucc]; ring
    change _ ∈ rectIdeal p' A n m
    rw [hdiff, rectIdeal]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  let y : (rectSystem p' A m).limit :=
    ⟨fun n ↦ Ideal.Quotient.mk ((rectSystem p' A m).level n) (v n),
      TauCeti.mem_ringTowerLimit.mpr fun n ↦
        (Ideal.Quotient.factor_mk _ _).trans (Ideal.Quotient.eq.mpr (hv_step n))⟩
  refine ⟨y, Subtype.ext (funext fun n ↦ ?_)⟩
  have hle : n ≤ a + n := Nat.le_add_left n a
  have hx_eq : x.val n = Ideal.Quotient.mk ((rectSystem p' A m).level n) ((build n).val.1) := by
    have h1 := (rectSystem p' A m).compat x hle
    have h2 := (build n).property.2
    have h3 := congrArg (Ideal.Quotient.factor ((rectSystem p' A m).anti hle)) h2
    rw [Ideal.Quotient.factor_mk, h1] at h3
    exact h3.symm
  rw [hx_eq, (build n).property.1]
  change (p'.val ^ a : ℕ) • Ideal.Quotient.mk ((rectSystem p' A m).level n) (v n) = _
  rw [nsmul_eq_mul, map_mul, map_pow, map_natCast, Nat.cast_pow]

private theorem sec7d_orbit_qInt_eq_sum (p' : Nat.Primes) (e j : ℕ) :
    ((toricAmbient p' e).lambda.adams p'.val)^[j]
        (algebraMap S (MvPolynomial (Fin e) (Sp p')) (qInt p'.val)) =
      ∑ i ∈ Finset.range p'.val,
        ((algebraMap S (MvPolynomial (Fin e) (Sp p')) Polynomial.X) ^ (p'.val ^ j)) ^ i := by
  let L := toricAmbient p' e
  let q := algebraMap S (MvPolynomial (Fin e) (Sp p')) Polynomial.X
  let φ := L.special.adamsRingHom (n := p'.val) p'.property.ne_zero
  have hφ : (φ : MvPolynomial (Fin e) (Sp p') → MvPolynomial (Fin e) (Sp p')) =
      L.lambda.adams p'.val :=
    L.special.coe_adamsRingHom p'.property.ne_zero
  have hq : φ q = q ^ p'.val := (congrFun hφ q).trans (L.adams_q _ p'.property.ne_zero)
  rw [← hφ]
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, pow_one, ADII.qInt_eq_sum, map_sum, map_pow]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change φ ((q ^ (p'.val ^ j)) ^ i) = (q ^ (p'.val ^ (j + 1))) ^ i
    rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]

private theorem sec7d_add_dvd_pow_mod {R₀ : Type*} [CommRing R₀] (p₀ hh b : R₀) (m : ℕ) :
    ∃ c r : R₀, (p₀ + hh * b) * c = p₀ ^ (m + 1) + hh ^ (m + 1) * r := by
  set u := hh * b
  let c : R₀ := ∑ k ∈ Finset.range (m + 1), (-1 : R₀) ^ k * p₀ ^ (m - k) * u ^ k
  have htele : (p₀ + u) * c = p₀ ^ (m + 1) - (-u) ^ (m + 1) := by
    have h1 : p₀ * c + u * c =
        (∑ k ∈ Finset.range (m + 1), (-1 : R₀) ^ k * p₀ ^ (m + 1 - k) * u ^ k) -
        (∑ k ∈ Finset.range (m + 1), (-1 : R₀) ^ (k + 1) * p₀ ^ (m - k) * u ^ (k + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : m + 1 - k = (m - k) + 1 := by omega
        rw [hpow, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ, pow_succ]
        ring
    rw [add_mul, h1]
    let g (k : ℕ) : R₀ := (-1 : R₀) ^ k * p₀ ^ (m + 1 - k) * u ^ k
    have h2 : ∑ k ∈ Finset.range (m + 1), (-1 : R₀) ^ (k + 1) * p₀ ^ (m - k) * u ^ (k + 1) =
        ∑ k ∈ Finset.range (m + 1), g (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g, Nat.add_sub_add_right]
    rw [h2, ← Finset.sum_sub_distrib, Finset.sum_range_sub' g (m + 1)]
    simp only [g, pow_zero, one_mul, Nat.sub_zero, mul_one, Nat.sub_self, u]
    ring
  refine ⟨c, -((-1 : R₀) ^ (m + 1) * b ^ (m + 1)), ?_⟩
  rw [htele]
  have hu_pow : (-u) ^ (m + 1) = hh ^ (m + 1) * ((-1 : R₀) ^ (m + 1) * b ^ (m + 1)) := by
    rw [neg_eq_neg_one_mul u, mul_pow]
    simp only [u, mul_pow]
    ring
  rw [hu_pow]
  ring

private theorem sec7d_qInt_orbit_dvd_p_pow_mod_h (p' : Nat.Primes) (e m j : ℕ) :
    ∃ c r : MvPolynomial (Fin e) (Sp p'),
      (((toricAmbient p' e).lambda.adams p'.val)^[j]
          (algebraMap S (MvPolynomial (Fin e) (Sp p')) (qInt p'.val))) * c =
        (p'.val : MvPolynomial (Fin e) (Sp p')) ^ m +
          algebraMap S (MvPolynomial (Fin e) (Sp p')) h ^ m * r := by
  cases m with
  | zero => exact ⟨0, -1, by simp⟩
  | succ m =>
    let dj : MvPolynomial (Fin e) (Sp p') :=
      ((toricAmbient p' e).lambda.adams p'.val)^[j]
        (algebraMap S (MvPolynomial (Fin e) (Sp p')) (qInt p'.val))
    let q : MvPolynomial (Fin e) (Sp p') :=
      algebraMap S (MvPolynomial (Fin e) (Sp p')) Polynomial.X
    let hh : MvPolynomial (Fin e) (Sp p') := algebraMap S (MvPolynomial (Fin e) (Sp p')) h
    have hq1 : q - 1 = hh := by simp only [q, hh, h, map_sub, map_one]
    have hdvd_u : hh ∣ dj - (p'.val : MvPolynomial (Fin e) (Sp p')) := by
      have hsum : dj - (p'.val : MvPolynomial (Fin e) (Sp p')) =
          ∑ i ∈ Finset.range p'.val, ((q ^ (p'.val ^ j)) ^ i - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]
        exact congrArg (· - (p'.val : MvPolynomial (Fin e) (Sp p')))
          (sec7d_orbit_qInt_eq_sum p' e j)
      rw [hsum]
      refine Finset.dvd_sum fun i _ ↦ ?_
      rw [← pow_mul, ← hq1]
      simpa only [one_pow] using sub_dvd_pow_sub_pow q 1 (p'.val ^ j * i)
    obtain ⟨b, hb⟩ := hdvd_u
    have hdj : dj = (p'.val : MvPolynomial (Fin e) (Sp p')) + hh * b := eq_add_of_sub_eq' hb
    rw [show ((toricAmbient p' e).lambda.adams p'.val)^[j]
        (algebraMap S (MvPolynomial (Fin e) (Sp p')) (qInt p'.val)) = dj from rfl, hdj]
    exact sec7d_add_dvd_pow_mod (p'.val : MvPolynomial (Fin e) (Sp p')) hh b m

private theorem sec7d_submonoid_dvd_p_pow_mod_h (p' : Nat.Primes) (e m : ℕ)
    {s : MvPolynomial (Fin e) (Sp p')}
    (hs : s ∈ Submonoid.closure (insert (p'.val : MvPolynomial (Fin e) (Sp p')) (Set.range fun j : ℕ ↦
      ((toricAmbient p' e).lambda.adams p'.val)^[j]
        (algebraMap S (MvPolynomial (Fin e) (Sp p')) (qInt p'.val))))) :
    ∃ (N : ℕ) (c r : MvPolynomial (Fin e) (Sp p')),
      s * c = (p'.val : MvPolynomial (Fin e) (Sp p')) ^ N +
        algebraMap S (MvPolynomial (Fin e) (Sp p')) h ^ m * r := by
  induction hs using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨j, rfl⟩
    · exact ⟨1, 1, 0, by simp⟩
    · obtain ⟨c, r, hcr⟩ := sec7d_qInt_orbit_dvd_p_pow_mod_h p' e m j
      exact ⟨m, c, r, hcr⟩
  | one => exact ⟨0, 1, 0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨N₁, c₁, r₁, h₁⟩ := hx
    obtain ⟨N₂, c₂, r₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, c₁ * c₂,
      (p'.val : MvPolynomial (Fin e) (Sp p')) ^ N₁ * r₂ +
        (p'.val : MvPolynomial (Fin e) (Sp p')) ^ N₂ * r₁ +
        algebraMap S (MvPolynomial (Fin e) (Sp p')) h ^ m * (r₁ * r₂), ?_⟩
    calc (x * y) * (c₁ * c₂) = (x * c₁) * (y * c₂) := by ring
      _ = ((p'.val : MvPolynomial (Fin e) (Sp p')) ^ N₁ +
            algebraMap S (MvPolynomial (Fin e) (Sp p')) h ^ m * r₁) *
          ((p'.val : MvPolynomial (Fin e) (Sp p')) ^ N₂ +
            algebraMap S (MvPolynomial (Fin e) (Sp p')) h ^ m * r₂) := by rw [h₁, h₂]
      _ = (p'.val : MvPolynomial (Fin e) (Sp p')) ^ (N₁ + N₂) +
            algebraMap S (MvPolynomial (Fin e) (Sp p')) h ^ m *
          ((p'.val : MvPolynomial (Fin e) (Sp p')) ^ N₁ * r₂ +
            (p'.val : MvPolynomial (Fin e) (Sp p')) ^ N₂ * r₁ +
            algebraMap S (MvPolynomial (Fin e) (Sp p')) h ^ m * (r₁ * r₂)) := by rw [pow_add]; ring

private theorem sec7d_toSp_clear (p' : Nat.Primes) {e : ℕ} (z : MvPolynomial (Fin e) (Sp p')) :
    ∃ (n : ℤ) (b : P[e]), n ≠ 0 ∧ n • z = toSp p' e b := by
  induction z using MvPolynomial.induction_on' with
  | monomial α c =>
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hcs⟩ := IsLocalization.surj (primeToDenoms p') c
    obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p' s).mp hs
    have hn0 : n ≠ 0 := fun h0 ↦ hn (h0 ▸ dvd_zero _)
    refine ⟨n, MvPolynomial.monomial α a, hn0, ?_⟩
    rw [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_monomial]
    change n • MvPolynomial.monomial α c = MvPolynomial.monomial α (algebraMap S (Sp p') a)
    rw [← hcs, map_intCast, mul_comm, MvPolynomial.smul_monomial, zsmul_eq_mul]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨n₁, b₁, hn₁, hb₁⟩ := h₁
    obtain ⟨n₂, b₂, hn₂, hb₂⟩ := h₂
    refine ⟨n₁ * n₂, n₂ • b₁ + n₁ • b₂, mul_ne_zero hn₁ hn₂, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, ← hb₁, ← hb₂, smul_add, mul_smul, mul_smul,
      smul_comm n₁ n₂ z₁]

private theorem sec7d_ringHom_map_zsmul {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (f : R₁ →+* R₂) (n : ℤ) (x : R₁) : f (n • x) = n • f x :=
  map_zsmul f n x

private theorem sec7d_ringHom_map_natCast {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (f : R₁ →+* R₂) (n : ℕ) : f (n : R₁) = (n : R₂) :=
  map_natCast f n

private theorem sec7d_envelopeHPrec_hom_eq_zero (p' : Nat.Primes) (m : ℕ) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p'))) {M : Type} [AddCommGroup M] [Module (Sm m) M]
    [Module.Flat ℤ M]
    (ψ : envelopeHPrec p' I m →+ AdicCompletion (Ideal.span {((p'.val : ℕ) : Sm m)}) M)
    (hpoly : ∀ b : P[e], ψ ((rectSystem p' (envelopeAlg p' I) m).of
      (algebraMap (MvPolynomial (Fin e) (Sp p')) (envelopeAlg p' I) (toSp p' e b))) = 0) :
    ∀ x, ψ x = 0 := by
  let A := envelopeAlg p' I
  let B := envelopeHPrec p' I m
  let ofRect : A →+* B := (rectSystem p' A m).of
  have hPp : ∀ z : MvPolynomial (Fin e) (Sp p'),
      ψ (ofRect (algebraMap (MvPolynomial (Fin e) (Sp p')) A z)) = 0 := by
    intro z
    obtain ⟨n, b, hn0, hnb⟩ := sec7d_toSp_clear p' z
    apply sec7d_adicCompletion_int_regular p' n hn0
    have hz : n • ofRect (algebraMap (MvPolynomial (Fin e) (Sp p')) A z) =
        ofRect (algebraMap (MvPolynomial (Fin e) (Sp p')) A (toSp p' e b)) := by
      rw [← hnb, sec7d_ringHom_map_zsmul (algebraMap (MvPolynomial (Fin e) (Sp p')) A),
        sec7d_ringHom_map_zsmul ofRect]
    rw [← ψ.map_zsmul, hz]
    exact hpoly b
  have hAlg : ∀ w : A, ψ (ofRect w) = 0 := by
    intro w
    have := isLocalization_Ploc p' e
    obtain ⟨⟨z, ⟨s, hs⟩⟩, hsw⟩ := IsLocalization.surj
      (Submonoid.closure (insert (p'.val : MvPolynomial (Fin e) (Sp p')) (Set.range fun j : ℕ ↦
        ((toricAmbient p' e).lambda.adams p'.val)^[j]
          (algebraMap S (MvPolynomial (Fin e) (Sp p')) (qInt p'.val))))) w.val
    obtain ⟨N, c, r, hcr⟩ := sec7d_submonoid_dvd_p_pow_mod_h p' e m hs
    have heq_alg : algebraMap (MvPolynomial (Fin e) (Sp p')) A s * w =
        algebraMap (MvPolynomial (Fin e) (Sp p')) A z := by
      apply Subtype.ext
      change w.val * algebraMap (MvPolynomial (Fin e) (Sp p')) _ s = _ at hsw
      rw [mul_comm] at hsw
      exact hsw
    have hhm : ofRect (algebraMap S A h ^ m) = 0 := by
      refine Subtype.ext (funext fun a ↦ ?_)
      change Ideal.Quotient.mk (rectIdeal p' A a m) _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, rectIdeal]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hmul : (p'.val ^ N : ℕ) • ofRect w =
        ofRect (algebraMap (MvPolynomial (Fin e) (Sp p')) A (c * z)) := by
      have hsc_alg : algebraMap (MvPolynomial (Fin e) (Sp p')) A (s * c) =
          (p'.val : A) ^ N +
            algebraMap S A h ^ m *
              algebraMap (MvPolynomial (Fin e) (Sp p')) A r := by
        rw [hcr, map_add, map_pow, map_natCast, map_mul, map_pow,
          ← IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p')) A h]
      have h1 : ofRect (algebraMap (MvPolynomial (Fin e) (Sp p')) A (s * c)) *
          ofRect w =
          ofRect (algebraMap (MvPolynomial (Fin e) (Sp p')) A (c * z)) := by
        rw [← ofRect.map_mul, map_mul (algebraMap (MvPolynomial (Fin e) (Sp p')) A),
          mul_comm (algebraMap _ _ s), mul_assoc, heq_alg,
          ← map_mul (algebraMap (MvPolynomial (Fin e) (Sp p')) A)]
      rw [hsc_alg, ofRect.map_add, ofRect.map_pow, sec7d_ringHom_map_natCast ofRect, ofRect.map_mul,
        hhm, zero_mul, add_zero, ← Nat.cast_pow, ← nsmul_eq_mul] at h1
      exact h1
    apply sec7d_adicCompletion_int_regular p' (p'.val ^ N : ℕ)
      (Int.natCast_ne_zero.mpr (pow_ne_zero N p'.property.ne_zero))
    rw [natCast_zsmul, ← map_nsmul ψ, hmul]
    exact hPp (c * z)
  intro x
  refine AdicCompletion.ext fun a ↦ ?_
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (x.val a)
  have hx0 : (x - ofRect w).val a = 0 := by
    change x.val a - Ideal.Quotient.mk _ w = 0
    rw [hw, sub_self]
  obtain ⟨y, hy⟩ := sec7d_rectSystem_pow_div p' m a (x - ofRect w) hx0
  let y' : B := y
  have hy' : (p'.val ^ a : ℕ) • y' = x - ofRect w := hy
  have hψ : ψ x = (p'.val ^ a : ℕ) • ψ y' := by
    have : x = ofRect w + (p'.val ^ a : ℕ) • y' := by
      rw [hy', add_sub_cancel]
    rw [this, map_add, map_nsmul, hAlg w, zero_add]
  change (ψ x).val a = 0
  rw [hψ]
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ ((ψ y').val a)
  change (p'.val ^ a : ℕ) • (ψ y').val a = 0
  rw [← hu, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow,
    sec7d_mem_span_singleton_smul_top]
  exact ⟨u, by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul (Sm m)]⟩

private theorem sec7d_taylorChartInv_rename {n n' : ℕ} (m : ℕ) (κ : Fin n ↪ Fin n') (i : Fin n)
    (b : RmLoc P[n] m) :
    taylorChartInv (Graph.identityChart n') m (κ i) (rmLocMap (MvPolynomial.rename κ) m b) =
      rmLocMap (MvPolynomial.rename κ) m (taylorChartInv (Graph.identityChart n) m i b) := by
  have h := taylorChart_rename m κ i (taylorChartInv (Graph.identityChart n) m i b)
  have h1 : taylorChart (Graph.identityChart n) m i
      (taylorChartInv (Graph.identityChart n) m i b) = b :=
    LinearMap.congr_fun (taylorChart_inv (Graph.identityChart n) m i).1 b
  rw [h1] at h
  have h2 := congrArg (taylorChartInv (Graph.identityChart n') m (κ i)) h
  have h3 : taylorChartInv (Graph.identityChart n') m (κ i)
      (taylorChart (Graph.identityChart n') m (κ i)
        (rmLocMap (MvPolynomial.rename κ) m (taylorChartInv (Graph.identityChart n) m i b))) =
      rmLocMap (MvPolynomial.rename κ) m (taylorChartInv (Graph.identityChart n) m i b) :=
    LinearMap.congr_fun (taylorChart_inv (Graph.identityChart n') m (κ i)).2 _
  rw [h3] at h2
  exact h2.symm

private theorem sec7d_taylorChartInv_commute {n : ℕ} (m : ℕ) (i j : Fin n) :
    Commute (taylorChartInv (Graph.identityChart n) m i)
      (taylorChartInv (Graph.identityChart n) m j) := by
  show taylorChartInv (Graph.identityChart n) m i ∘ₗ taylorChartInv (Graph.identityChart n) m j =
    taylorChartInv (Graph.identityChart n) m j ∘ₗ taylorChartInv (Graph.identityChart n) m i
  refine LinearMap.ext fun b ↦ ?_
  have hinj (k : Fin n) {x y : RmLoc P[n] m}
      (hxy : taylorChart (Graph.identityChart n) m k x =
        taylorChart (Graph.identityChart n) m k y) : x = y := by
    have := congrArg (taylorChartInv (Graph.identityChart n) m k) hxy
    simpa only [← LinearMap.comp_apply, (taylorChart_inv _ m k).2, LinearMap.id_apply] using this
  apply hinj j
  apply hinj i
  have hcomm (x : RmLoc P[n] m) :
      taylorChart (Graph.identityChart n) m i (taylorChart (Graph.identityChart n) m j x) =
      taylorChart (Graph.identityChart n) m j (taylorChart (Graph.identityChart n) m i x) :=
    LinearMap.congr_fun (taylorChart_commute (Graph.identityChart n) m i j) x
  have hinv (k : Fin n) (x : RmLoc P[n] m) :
      taylorChart (Graph.identityChart n) m k (taylorChartInv (Graph.identityChart n) m k x) = x :=
    LinearMap.congr_fun (taylorChart_inv (Graph.identityChart n) m k).1 x
  simp only [LinearMap.comp_apply]
  rw [hcomm, hinv j, hinv i, hinv i, hinv j]

private theorem sec7d_list_prod_perm {M : Type*} [Monoid M] {r : ℕ} (g : Fin r → M)
    (hcomm : ∀ a b, Commute (g a) (g b)) (σ : Equiv.Perm (Fin r)) :
    (List.ofFn (g ∘ σ)).prod = (List.ofFn g).prod := by
  have hperm_fin : ((List.finRange r).map σ).Perm (List.finRange r) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange r).map σ.injective)
      (List.nodup_finRange r)).mpr fun x ↦ ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨σ.symm x, σ.apply_symm_apply x⟩
  have hperm : (List.ofFn (g ∘ σ)).Perm (List.ofFn g) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
    exact hperm_fin.map g
  refine hperm.prod_eq' (List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ ?_)
  simp only [List.getElem_ofFn, Function.comp_apply]
  exact hcomm _ _

private theorem sec7d_taylorSetInv_rename {d n n' r : ℕ} (m : ℕ) (v : Fin n ↪ Fin n')
    (J : Fin r ↪o Fin n) (K₀ : Fin r ↪o Fin n') (σ : Equiv.Perm (Fin r))
    (hσ : (v : Fin n → Fin n') ∘ J = K₀ ∘ σ) (b : RmLoc P[d + n] m) :
    taylorSetInv (Graph.identityChart (d + n')) m (K₀.trans (Fin.natAddOrderEmb d))
        (rmLocMap (MvPolynomial.rename (relVars (d := d) v)) m b) =
      rmLocMap (MvPolynomial.rename (relVars (d := d) v)) m
        (taylorSetInv (Graph.identityChart (d + n)) m (J.trans (Fin.natAddOrderEmb d)) b) := by
  have hstep : ∀ (L : List (Fin (d + n))) (z : RmLoc P[d + n] m),
      (L.map fun i ↦ taylorChartInv (Graph.identityChart (d + n')) m (relVars (d := d) v i)).prod
        (rmLocMap (MvPolynomial.rename (relVars (d := d) v)) m z) =
      rmLocMap (MvPolynomial.rename (relVars (d := d) v)) m
        ((L.map fun i ↦ taylorChartInv (Graph.identityChart (d + n)) m i).prod z) := by
    intro L
    induction L with
    | nil => intro z; rfl
    | cons a as ih =>
      intro z
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rw [ih, sec7d_taylorChartInv_rename]
  have hperm : taylorSetInv (Graph.identityChart (d + n')) m (K₀.trans (Fin.natAddOrderEmb d)) =
      (List.ofFn fun k : Fin r ↦
        taylorChartInv (Graph.identityChart (d + n')) m
          (relVars (d := d) v (Fin.natAdd d (J k)))).prod := by
    rw [taylorSetInv]
    have hfun : (fun k : Fin r ↦ taylorChartInv (Graph.identityChart (d + n')) m
        (relVars (d := d) v (Fin.natAdd d (J k)))) =
        (fun k : Fin r ↦ taylorChartInv (Graph.identityChart (d + n')) m
          ((K₀.trans (Fin.natAddOrderEmb d)) k)) ∘ σ := by
      funext k
      have hk : v (J k) = K₀ (σ k) := congrFun hσ k
      simp only [Function.comp_apply, RelEmbedding.trans_apply, Fin.natAddOrderEmb_apply,
        sec7d_relVars_natAdd, hk]
    rw [hfun]
    exact (sec7d_list_prod_perm
      (fun k : Fin r ↦ taylorChartInv (Graph.identityChart (d + n')) m
        ((K₀.trans (Fin.natAddOrderEmb d)) k))
      (fun a b ↦ sec7d_taylorChartInv_commute m _ _) σ).symm
  rw [hperm, taylorSetInv]
  have hL1 : (List.ofFn fun k : Fin r ↦
      taylorChartInv (Graph.identityChart (d + n')) m
        (relVars (d := d) v (Fin.natAdd d (J k)))) =
      ((List.ofFn fun k : Fin r ↦ (J.trans (Fin.natAddOrderEmb d)) k).map fun i ↦
        taylorChartInv (Graph.identityChart (d + n')) m (relVars (d := d) v i)) := by
    rw [List.map_ofFn]
    rfl
  have hL2 : (List.ofFn fun k : Fin r ↦
      taylorChartInv (Graph.identityChart (d + n)) m ((J.trans (Fin.natAddOrderEmb d)) k)) =
      ((List.ofFn fun k : Fin r ↦ (J.trans (Fin.natAddOrderEmb d)) k).map fun i ↦
        taylorChartInv (Graph.identityChart (d + n)) m i) := by
    rw [List.map_ofFn]
    rfl
  rw [hL1, hL2]
  exact hstep _ b

private theorem sec7d_rat_zsmul_eq_zero {M : Type} [AddCommGroup M] (n : ℤ) (hn : n ≠ 0)
    (x : M ⊗[ℤ] ℚ) (hx : n • x = 0) : x = 0 := by
  let inv : (M ⊗[ℤ] ℚ) →ₗ[ℤ] (M ⊗[ℤ] ℚ) :=
    TensorProduct.map LinearMap.id (LinearMap.mulLeft ℤ ((n : ℚ)⁻¹))
  have hinv_n (y : M ⊗[ℤ] ℚ) : inv (n • y) = y := by
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [smul_add, map_add, ha, hb]
    | tmul m q =>
      rw [← TensorProduct.tmul_smul]
      change TensorProduct.map LinearMap.id (LinearMap.mulLeft ℤ ((n : ℚ)⁻¹))
        (m ⊗ₜ[ℤ] (n • q)) = m ⊗ₜ[ℤ] q
      rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulLeft_apply, zsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hn), one_mul]
  rw [← hinv_n x, hx, map_zero]

private theorem sec7d_envelopeHPrecMap_toSp (p' : Nat.Primes) (m : ℕ) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p'))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p')))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p') →ₐ[Sp p']
      MvPolynomial (Fin e') (Sp p'))) (b : P[e]) :
    envelopeHPrecMap p' I ι I' hI m ((rectSystem p' (envelopeAlg p' I) m).of
        (algebraMap (MvPolynomial (Fin e) (Sp p')) (envelopeAlg p' I) (toSp p' e b))) =
      (rectSystem p' (envelopeAlg p' I') m).of
        (algebraMap (MvPolynomial (Fin e') (Sp p')) (envelopeAlg p' I')
          (toSp p' e' (MvPolynomial.rename ι b))) := by
  have htoSp : MvPolynomial.rename ι (toSp p' e b) = toSp p' e' (MvPolynomial.rename ι b) := by
    have hcomp : ((MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p') →ₐ[Sp p'] _).restrictScalars S).comp
        (toSp p' e) = (toSp p' e').comp (MvPolynomial.rename ι) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, toSp, MvPolynomial.mapAlgHom_apply,
        MvPolynomial.map_X, MvPolynomial.rename_X]
    exact AlgHom.congr_fun hcomp b
  refine Subtype.ext (funext fun a ↦ ?_)
  let x₀ : envelopeHPrec p' I m := (rectSystem p' (envelopeAlg p' I) m).of
    (algebraMap (MvPolynomial (Fin e) (Sp p')) (envelopeAlg p' I) (toSp p' e b))
  have hx₀ : x₀.val a = Ideal.Quotient.mk _
      (algebraMap (MvPolynomial (Fin e) (Sp p')) (envelopeAlg p' I) (toSp p' e b)) := rfl
  change (envelopeHPrecMap p' I ι I' hI m x₀).val a = _
  rw [sec7d_envelopeHPrecMap_val p' I ι I' hI m x₀ a _ hx₀, envelopeAlgMap_algebraMap, htoSp]
  rfl

private theorem sec7d_relEvalForm_perm {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {r : ℕ} (σ : Equiv.Perm (Fin r)) (c : B) (v₁ v₂ : Fin r → Ω[B⁄A]) (hvec : v₁ = v₂ ∘ σ) :
    (Equiv.Perm.sign σ : ℤ) • (c • exteriorPower.ιMulti B r v₂) =
      c • exteriorPower.ιMulti B r v₁ := by
  rw [hvec, AlternatingMap.map_perm, Units.smul_def, smul_comm]

private theorem sec7d_moduleCat_intCast_smul (X : ModuleCat.{0} S) (n : ℤ) (x : X) :
    (n : S) • x = n • x :=
  Int.cast_smul_eq_zsmul S n x

end Sec7dRelEvalFace

/-- Paper: Complete proof of Lemma A.7.3.5, p. 577 ("They ... commute with factor inclusions fixing `A₀`"). The
evaluation commutes with the maps of relative graphs over the identity of `U`. -/
theorem relEval_face {P P' : RelPres F} (f : P.Hom P') (hE : P.E = P'.E) (_hf : f.base = eqToHom hE) :
    relFace p m f ≫ relEval p m P' = relEval p m P ≫ eqToHom (by rw [hE]) := by
  classical
  rcases P with ⟨E, n, ε, surj, base⟩
  rcases P' with ⟨E', n', ε', surj', base'⟩
  dsimp only at hE
  subst hE
  rw [eqToHom_refl, Category.comp_id]
  let P : RelPres F := ⟨E, n, ε, surj, base⟩
  let P' : RelPres F := ⟨E, n', ε', surj', base'⟩
  have hf_base : f.base = 𝟙 E := _hf
  have hf_comm : ∀ x, P.ε x = P'.ε (MvPolynomial.rename (relVars f.vars) x) := fun x ↦ by
    have h := f.comm x
    rw [hf_base] at h
    exact h
  have hevalRel : ∀ z : P[d + P.n], evalRel P' m (MvPolynomial.rename (relVars f.vars) z) =
      evalRel P m z := fun z ↦ by
    have hcomp : (evalRel P' m).comp (MvPolynomial.rename (relVars f.vars) : P[d + P.n] →ₐ[S]
        P[d + P'.n]).toRingHom = evalRel P m := by
      refine MvPolynomial.ringHom_ext (fun s ↦ ?_) (fun i ↦ ?_)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_C, evalRel, MvPolynomial.eval₂Hom_C]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, evalRel, MvPolynomial.eval₂Hom_X']
        have hi := hf_comm (MvPolynomial.X i)
        rw [MvPolynomial.rename_X] at hi
        rw [hi]
    exact RingHom.congr_fun hcomp z
  obtain ⟨hspecP, k₂, _, e₂', he₂'⟩ := relEval_spec p m P
  obtain ⟨hspecP', k₁, _, e₁', he₁'⟩ := relEval_spec p m P'
  have he₁'' : ((p.val ^ k₁ : ℕ) : ℤ) • relEval p m P' =
      e₁' ≫ (resC m).map (ratUnitC m (relTargetInt p m F E)) := he₁'
  have he₂'' : ((p.val ^ k₂ : ℕ) : ℤ) • relEval p m P =
      e₂' ≫ (resC m).map (ratUnitC m (relTargetInt p m F E)) := he₂'
  let K := max k₁ k₂
  let Δ : relEntry p m P ⟶ (resC m).obj (relTargetInt p m F E) :=
    ((p.val ^ (K - k₁) : ℕ) : ℤ) • (relFace p m f ≫ e₁') -
      ((p.val ^ (K - k₂) : ℕ) : ℤ) • e₂'
  have hΔ_rat : Δ ≫ (resC m).map (ratUnitC m _) =
      ((p.val ^ K : ℕ) : ℤ) • (relFace p m f ≫ relEval p m P' - relEval p m P) := by
    have hk₁ : K - k₁ + k₁ = K := Nat.sub_add_cancel (le_max_left k₁ k₂)
    have hk₂ : K - k₂ + k₂ = K := Nat.sub_add_cancel (le_max_right k₁ k₂)
    calc Δ ≫ (resC m).map (ratUnitC m (relTargetInt p m F E))
        = ((p.val ^ (K - k₁) : ℕ) : ℤ) •
            (relFace p m f ≫ (e₁' ≫ (resC m).map (ratUnitC m (relTargetInt p m F E)))) -
            ((p.val ^ (K - k₂) : ℕ) : ℤ) •
              (e₂' ≫ (resC m).map (ratUnitC m (relTargetInt p m F E))) := by
          simp only [Δ, Preadditive.sub_comp, Preadditive.zsmul_comp, Category.assoc]
      _ = ((p.val ^ (K - k₁) : ℕ) : ℤ) •
            (relFace p m f ≫ (((p.val ^ k₁ : ℕ) : ℤ) • relEval p m P')) -
            ((p.val ^ (K - k₂) : ℕ) : ℤ) • (((p.val ^ k₂ : ℕ) : ℤ) • relEval p m P) := by
          rw [← he₁'', ← he₂'']
      _ = ((p.val ^ K : ℕ) : ℤ) • (relFace p m f ≫ relEval p m P' - relEval p m P) := by
          have hm₁ : ((p.val ^ (K - k₁) : ℕ) : ℤ) * ((p.val ^ k₁ : ℕ) : ℤ) = ((p.val ^ K : ℕ) : ℤ) := by
            rw [← Nat.cast_mul, ← pow_add, hk₁]
          have hm₂ : ((p.val ^ (K - k₂) : ℕ) : ℤ) * ((p.val ^ k₂ : ℕ) : ℤ) = ((p.val ^ K : ℕ) : ℤ) := by
            rw [← Nat.cast_mul, ← pow_add, hk₂]
          rw [Preadditive.comp_zsmul, smul_smul, smul_smul, hm₁, hm₂, smul_sub]
  let M : CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
    ((ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := MvPolynomial (Fin d) ℤ)
        (B := Sm m)).toRingHom).mapHomologicalComplex _).obj (relOrdinary F E m)
  have hpoly_eq : ∀ (r : ℕ) (b : P[d + P.n]) (J : Fin r ↪o Fin P.n),
      (relFace p m f ≫ relEval p m P').f r (relPolyForm p m P b J) =
        (relEval p m P).f r (relPolyForm p m P b J) := by
    intro r b J
    obtain ⟨y₀, hy₀⟩ := (taylorDenom_clears (Graph.identityChart (d + P.n)) m
      (J.trans (Fin.natAddOrderEmb d)) (rmMk _ m b)).2
    obtain ⟨y, hy_mk⟩ := Ideal.Quotient.mk_surjective y₀
    have hy : rmLocOf _ m (rmMk _ m y) = (taylorDenom m : RmLoc P[d + P.n] m) *
        taylorSetInv (Graph.identityChart (d + P.n)) m (J.trans (Fin.natAddOrderEmb d))
          (rmLocOf _ m (rmMk _ m b)) := by
      change rmLocOf _ m (Ideal.Quotient.mk _ y) = _
      rw [hy_mk]
      exact hy₀.symm
    obtain ⟨K₀, σ, hσ⟩ := sec7d_exists_sort (f.vars.injective.comp J.injective)
    have hface_poly : (relFace p m f).f r (relPolyForm p m P b J) =
        ((Equiv.Perm.sign σ : ℤ) : S) •
          relPolyForm p m P' (MvPolynomial.rename (relVars f.vars) b) K₀ := by
      let B' := envelopeHPrec p (P'.idealAt p) m
      let val' : B' := (rectSystem p (envelopeAlg p (P'.idealAt p)) m).of
        (algebraMap Pₚ[d + P'.n] (envelopeAlg p (P'.idealAt p))
          (toSp p _ (MvPolynomial.rename (relVars f.vars) b)))
      funext K
      have hspec := relFace_spec p m f r J K
        ((rectSystem p (envelopeAlg p (P.idealAt p)) m).of
          (algebraMap Pₚ[d + P.n] (envelopeAlg p (P.idealAt p)) (toSp p _ b)))
      change (((relFace p m f).f r).hom (fun I ↦ if I = J then _ else 0) :
        (Fin r ↪o Fin P'.n) → B') K = _
      rw [hspec, sec7d_envelopeHPrecMap_toSp]
      change sec7d_wedgeDet K ((f.vars : Fin P.n → Fin P'.n) ∘ J) • val' =
        ((Equiv.Perm.sign σ : ℤ) : S) • (if K = K₀ then val' else (0 : B'))
      rw [hσ, sec7d_wedgeDet_perm, sec7d_wedgeDet_orderEmb]
      by_cases hKK : K = K₀
      · subst hKK
        simp only [ite_true, mul_one]
      · simp only [hKK, ite_false, mul_zero, zero_smul, smul_zero]
    have hy' : rmLocOf _ m (rmMk _ m (MvPolynomial.rename (relVars f.vars) y)) =
        (taylorDenom m : RmLoc P[d + P'.n] m) *
          taylorSetInv (Graph.identityChart (d + P'.n)) m (K₀.trans (Fin.natAddOrderEmb d))
            (rmLocOf _ m (rmMk _ m (MvPolynomial.rename (relVars f.vars) b))) := by
      let ren : P[d + P.n] →ₐ[S] P[d + P'.n] := MvPolynomial.rename (relVars f.vars)
      have hmap := congrArg (rmLocMap ren m) hy
      have h1 : rmLocMap ren m (rmLocOf P[d + P.n] m (rmMk P[d + P.n] m y)) =
          rmLocOf P[d + P'.n] m (rmMk P[d + P'.n] m (ren y)) := by
        rw [rmLocMap_of, rmMap_mk]
      have h2 : rmLocMap ren m (rmLocOf P[d + P.n] m (rmMk P[d + P.n] m b)) =
          rmLocOf P[d + P'.n] m (rmMk P[d + P'.n] m (ren b)) := by
        rw [rmLocMap_of, rmMap_mk]
      rw [h1, map_mul, map_natCast] at hmap
      rw [hmap, ← h2]
      exact congrArg _ (sec7d_taylorSetInv_rename m f.vars J K₀ σ hσ _).symm
    have hevalForm : (Equiv.Perm.sign σ : ℤ) •
        (relEvalForm P' m (MvPolynomial.rename (relVars f.vars) y) K₀ : M.X r) =
        (relEvalForm P m y J : M.X r) := by
      let := (relRingHom F E m).toAlgebra
      have hvec : (fun k : Fin r ↦
          KaehlerDifferential.D (MvPolynomial (Fin d) ℤ ⊗[ℤ] Sm m) (E.obj ⊗[ℤ] Sm m)
            (evalRel P m (MvPolynomial.X (Fin.natAdd d (J k))))) =
          (fun k : Fin r ↦
            KaehlerDifferential.D (MvPolynomial (Fin d) ℤ ⊗[ℤ] Sm m) (E.obj ⊗[ℤ] Sm m)
              (evalRel P' m (MvPolynomial.X (Fin.natAdd d (K₀ k))))) ∘ σ := by
        funext k
        have hk : f.vars (J k) = K₀ (σ k) := congrFun hσ k
        have hX : evalRel P m (MvPolynomial.X (Fin.natAdd d (J k))) =
            evalRel P' m (MvPolynomial.X (Fin.natAdd d (K₀ (σ k)))) := by
          rw [← hevalRel, MvPolynomial.rename_X, sec7d_relVars_natAdd, hk]
        exact congrArg (KaehlerDifferential.D _ _) hX
      have hperm := sec7d_relEvalForm_perm σ (evalRel P m y) _ _ hvec
      change (Equiv.Perm.sign σ : ℤ) •
          (evalRel P' m (MvPolynomial.rename (relVars f.vars) y) • exteriorPower.ιMulti _ r _) =
          evalRel P m y • exteriorPower.ιMulti _ r _
      rw [hevalRel y]
      exact hperm
    have hsp1 : (relEval p m P').f r (relPolyForm p m P' (MvPolynomial.rename (relVars f.vars) b) K₀) =
        ((ratC m).map ((pUnitC m p M).f r)).hom
          ((relEvalForm P' m (MvPolynomial.rename (relVars f.vars) y) K₀ : M.X r) ⊗ₜ[ℤ]
            ((taylorDenom m : ℚ)⁻¹)) := hspecP' r _ _ K₀ hy'
    have hsp2 : (relEval p m P).f r (relPolyForm p m P b J) =
        ((ratC m).map ((pUnitC m p M).f r)).hom
          ((relEvalForm P m y J : M.X r) ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹)) := hspecP r b y J hy
    change (relEval p m P').f r ((relFace p m f).f r (relPolyForm p m P b J)) = _
    rw [hface_poly, map_smul, hsp1, hsp2]
    refine (sec7d_moduleCat_intCast_smul
      (((resC m).obj ((ratCC m).obj (relTargetInt p m F E))).X r)
      (Equiv.Perm.sign σ : ℤ) _).trans ?_
    let a₁ : M.X r := relEvalForm P' m (MvPolynomial.rename (relVars f.vars) y) K₀
    let a₂ : M.X r := relEvalForm P m y J
    have ha : (Equiv.Perm.sign σ : ℤ) • a₁ = a₂ := hevalForm
    have hlin : (Equiv.Perm.sign σ : ℤ) •
        (((ratC m).map ((pUnitC m p M).f r)).hom (a₁ ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) =
        ((ratC m).map ((pUnitC m p M).f r)).hom (a₂ ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹)) := by
      have ht : ((Equiv.Perm.sign σ : ℤ) • (a₁ ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹) : M.X r ⊗[ℤ] ℚ)) =
          a₂ ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹) := by
        rw [TensorProduct.smul_tmul', ha]
      exact (map_zsmul ((ratC m).map ((pUnitC m p M).f r)).hom (Equiv.Perm.sign σ : ℤ)
        (a₁ ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))).symm.trans (congrArg _ ht)
    exact hlin
  have hΔ_zero : Δ = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    have : Module.Flat ℤ (M.X r) := sec7d_relOrdinary_flat_int F E m r
    let x' : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m := x
    let single (J : Fin r ↪o Fin P.n) (c : envelopeHPrec p (P.idealAt p) m) : (relEntry p m P).X r :=
      (fun K ↦ if K = J then c else 0 : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)
    have hdecomp_fun : x' = ∑ J : Fin r ↪o Fin P.n, fun K ↦ if K = J then x' J else 0 := by
      funext K
      rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]
    have hdecomp : x = ∑ J : Fin r ↪o Fin P.n, single J (x' J) := hdecomp_fun
    change (Δ.f r).hom x = 0
    rw [hdecomp, map_sum]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    let ψ : envelopeHPrec p (P.idealAt p) m →+
        AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)}) (M.X r) :=
      { toFun := fun c ↦ (Δ.f r).hom (single J c)
        map_zero' := by
          have : single J 0 = 0 := by
            change (fun K : Fin r ↪o Fin P.n ↦ if K = J then (0 : envelopeHPrec p (P.idealAt p) m) else 0) = 0
            funext K; simp only [ite_self]; rfl
          rw [this, map_zero]
          rfl
        map_add' := fun c₁ c₂ ↦ by
          have : single J (c₁ + c₂) = single J c₁ + single J c₂ := by
            change (fun K : Fin r ↪o Fin P.n ↦ if K = J then c₁ + c₂ else 0) =
              (fun K ↦ if K = J then c₁ else 0) + (fun K ↦ if K = J then c₂ else 0)
            funext K
            by_cases hKJ : K = J
            · simp only [hKJ, ite_true, Pi.add_apply]
            · simp only [hKJ, ite_false, Pi.add_apply, add_zero]
          rw [this, map_add]
          rfl }
    exact sec7d_envelopeHPrec_hom_eq_zero p m (P.idealAt p) ψ (fun b ↦ by
      apply sec7d_ratUnit_injective p m (M := M.X r)
      dsimp only
      have hcomp := congrArg (fun φ : relEntry p m P ⟶ _ ↦ φ.f r (relPolyForm p m P b J)) hΔ_rat
      change (ψ ((rectSystem p (envelopeAlg p (P.idealAt p)) m).of
        (algebraMap Pₚ[d + P.n] (envelopeAlg p (P.idealAt p)) (toSp p _ b)))) ⊗ₜ[ℤ] (1 : ℚ) =
        ((p.val ^ K : ℕ) : ℤ) • ((relFace p m f ≫ relEval p m P').f r (relPolyForm p m P b J) -
          (relEval p m P).f r (relPolyForm p m P b J)) at hcomp
      rw [hcomp, hpoly_eq r b J, sub_self, smul_zero, TensorProduct.zero_tmul]
      rfl) (x' J)
  rw [hΔ_zero, Limits.zero_comp] at hΔ_rat
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  have hcomp := congrArg (fun φ : relEntry p m P ⟶ _ ↦ φ.f r x) hΔ_rat.symm
  change ((p.val ^ K : ℕ) : ℤ) • (((relFace p m f ≫ relEval p m P').f r) x -
      ((relEval p m P).f r) x) = 0 at hcomp
  exact sub_eq_zero.mp (sec7d_rat_zsmul_eq_zero ((p.val ^ K : ℕ) : ℤ)
    (Int.natCast_ne_zero.mpr (pow_ne_zero K p.property.ne_zero)) _ hcomp)

/-- Paper: Complete Lemma A.7.3.5, p. 577, `lem:i7-relative-eval` ("At precision `hᵐ` its ordinary evaluation
(7.3.3) identifies the two complexes after inverting `m!`. At `m = 1` the comparison is integral").
Primewise form: for `p > m` (so `m!` is a `p`-adic unit; this includes every `p` at `m = 1`) the
evaluation of a framed relative graph is integral, `e_rel = e' ⊗ ℚ`, with `e'` a quasi-isomorphism
onto `D_m(U)^∧_p`.
Deviation: the identification for `p ≤ m` after inverting `m!` is not stated separately; it is part
of Theorem 7.3.6 (`IsRelConstruction`, `Sec7d2`). -/
theorem relEval_quasiIso (P : RelPres F) (_hP : P.Framed) (_hm : m < p.val) :
    ∃ e' : relEntry p m P ⟶ (resC m).obj (relTargetInt p m F P.E),
      e' ≫ (resC m).map (ratUnitC m _) = relEval p m P ∧ QuasiIso e' := by
  sorry

end Evaluation

end Masullo.ADI.Scholze
