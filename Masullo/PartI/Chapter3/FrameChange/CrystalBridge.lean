module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge_Imports
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! Complete, Part I, Chapter 3.

ADII v1, §8.3, p. 19, and §9.4, p. 28. The category `𝒬_x(R)` of §9.4 (`QObj`, over
the completed constant lift `hat(S ⊗ R)`) is the framed category of Theorem 8.3.1
(`Masullo.ADII.Site.Frame.Connection`, over `R⟦h⟧ = PowerSeries R`, `Sec8f`).

The bridge: an étale frame `F : ZFrame d R` is a framed smooth ring
`F.toSiteFrame : Site.Frame`, and every `Site.Frame` arises this way; the unique ring
isomorphism `hat(S ⊗ R) ≃ R⟦h⟧` sending `h = q - 1` to the formal variable and fixing
`R` (`constLiftEquiv`) carries the lifted dilations and Jackson derivatives of `F.lift` to
`Frame.shift` and `Frame.partialOp`; restriction of scalars along it is an equivalence
`QObj F ≌ F.toSiteFrame.Connection` (`toSiteEquiv`), braided for a tensor structure of
`Sec8f`. Theorem 9.4.1 is then restated on `Site.Frame.Connection`, so that it composes
with Theorem 8.3.1 (`Site.Frame.crystal_equivalence`). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory MonoidalCategory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)

variable {d : ℕ} {R : Type} [CommRing R]

section Sec9iModuleHelpers

/-- Finiteness transfers along restriction of scalars through a ring isomorphism. -/
private theorem sec9i_finite_compHom {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] (e : A ≃+* B) [Module.Finite A M] :
    @Module.Finite B M _ _ (Module.compHom M e.symm.toRingHom) := by
  let : Module B M := Module.compHom M e.symm.toRingHom
  let f : M →ₛₗ[e.toRingHom] M :=
    { toFun := fun v => v
      map_add' := fun _ _ => rfl
      map_smul' := fun a v => (congrArg (fun t : A => t • v) (e.symm_apply_apply a)).symm }
  exact Module.Finite.of_surjective f (fun v => ⟨v, rfl⟩)

/-- Projectivity transfers along restriction of scalars through a ring isomorphism. -/
private theorem sec9i_projective_compHom {A B M : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] (e : A ≃+* B) [Module.Projective A M] :
    @Module.Projective B _ M _ (Module.compHom M e.symm.toRingHom) := by
  let : Module B M := Module.compHom M e.symm.toRingHom
  let i1 : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨RingHom.ext e.symm_apply_apply, RingHom.ext e.apply_symm_apply⟩
  let i2 : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨RingHom.ext e.apply_symm_apply, RingHom.ext e.symm_apply_apply⟩
  let f : @LinearEquiv A B _ _ e.toRingHom e.symm.toRingHom i1 i2 M M _ _ _ _ :=
    { toFun := fun v => v
      invFun := fun v => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a v => (congrArg (fun t : A => t • v) (e.symm_apply_apply a)).symm }
  exact Module.Projective.of_equiv f

/-- Elements of `(a, b) • M` are of the form `a • w + b • z`. -/
private theorem sec9i_mem_pair_smul_top {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (a b : A) (x : M) (hx : x ∈ Ideal.span {a, b} • (⊤ : Submodule A M)) :
    ∃ w z : M, x = a • w + b • z := by
  refine Submodule.smul_induction_on hx (fun r hr m _ => ?_) (fun x y hx hy => ?_)
  · obtain ⟨c, e, rfl⟩ := Ideal.mem_span_pair.mp hr
    exact ⟨c • m, e • m, by rw [add_smul, mul_smul, mul_smul, smul_comm c a, smul_comm e b]⟩
  · obtain ⟨w, z, rfl⟩ := hx
    obtain ⟨w', z', rfl⟩ := hy
    exact ⟨w + w', z + z', by rw [smul_add, smul_add]; abel⟩

end Sec9iModuleHelpers

/-! ### Frames -/

/-- Paper: ADII §9.4, p. 28 ("we now take `R` smooth over `ℤ`"). A ring with an étale frame
over ℤ is smooth over ℤ. -/
theorem zframe_smooth (F : ZFrame d R) : Algebra.Smooth ℤ R := by
  have h1 : (algebraMap ℤ (MvPolynomial (Fin d) ℤ)).Smooth :=
    RingHom.smooth_algebraMap.mpr
      { formallySmooth := inferInstance, finitePresentation := inferInstance }
  have h2 : F.x.toRingHom.Smooth :=
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp F.etale).2
  have h3 : algebraMap ℤ R = F.x.toRingHom.comp (algebraMap ℤ (MvPolynomial (Fin d) ℤ)) :=
    Subsingleton.elim _ _
  rw [← RingHom.smooth_algebraMap, h3]
  exact h1.comp h2

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. An étale frame over ℤ as a framed smooth ring
in the sense of Theorem 8.3.1, with the same coordinate map. -/
@[expose] def ZFrame.toSiteFrame (F : ZFrame d R) : Site.Frame where
  R := ⟨CommRingCat.of R, zframe_smooth F⟩
  dim := d
  coord := F.x.toRingHom
  etale := F.etale

/-- Paper: Complete §I.3.4.2. Every framed smooth ring of Theorem 8.3.1 is the image of an
étale frame over ℤ of its ring. -/
theorem toSiteFrame_surjective (G : Site.Frame) :
    ∃ F : ZFrame G.dim G.R.obj, F.toSiteFrame = G :=
  ⟨⟨G.coord.toIntAlgHom, G.etale⟩, rfl⟩

/-! ### The coefficient rings -/

section Sec9iCompletion

open PowerSeries in
/-- Ring maps of power series fixing `X` are determined by the constants. -/
private theorem sec9i_hom_ext {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (g₁ g₂ : PowerSeries R₁ →+* PowerSeries R₂) (h₁ : g₁ X = X) (h₂ : g₂ X = X)
    (hC : ∀ r, g₁ (C r) = g₂ (C r)) : g₁ = g₂ := by
  have hpoly : g₁.comp (Polynomial.coeToPowerSeries.ringHom) =
      g₂.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, hC]
    · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, h₁, h₂]
  ext f n
  have key : (X : PowerSeries R₂) ^ (n + 1) ∣ g₁ f - g₂ f := by
    obtain ⟨b, hb⟩ : (X : PowerSeries R₁) ^ (n + 1) ∣
        f - (PowerSeries.trunc (n + 1) f : PowerSeries R₁) := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp only [hm, ↓reduceIte, sub_self]
    have hf : f = (PowerSeries.trunc (n + 1) f : PowerSeries R₁) + X ^ (n + 1) * b := by
      rw [← hb]; ring
    have ht := RingHom.congr_fun hpoly (PowerSeries.trunc (n + 1) f)
    simp only [RingHom.coe_comp, Function.comp_apply,
      Polynomial.coeToPowerSeries.ringHom_apply] at ht
    rw [hf, map_add, map_add, map_mul, map_mul, map_pow, map_pow, h₁, h₂, ht]
    exact ⟨g₁ b - g₂ b, by ring⟩
  rw [X_pow_dvd_iff] at key
  have := key n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

variable {A R : Type} [CommRing A] [CommRing R] (τ : A ≃+* Polynomial R) (t : A)

private theorem sec9i_mk_eq_iff (ht : τ t = Polynomial.X) (n : ℕ) (p q : A) :
    Ideal.Quotient.mk (Ideal.span {t} ^ n) p = Ideal.Quotient.mk (Ideal.span {t} ^ n) q ↔
    ∀ k < n, (τ p).coeff k = (τ q).coeff k := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← map_dvd_iff τ, map_pow, ht, map_sub, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_sub, sub_eq_zero]

/-- Truncate a power series and transport it to the quotient of `A` by `t ^ n`. -/
private def sec9i_residue (ht : τ t = Polynomial.X) (n : ℕ) : PowerSeries R →+* A ⧸ (Ideal.span {t} ^ n) where
  toFun f := Ideal.Quotient.mk _ (τ.symm (PowerSeries.trunc n f))
  map_zero' := by simp only [map_zero]
  map_add' f g := by simp only [map_add]
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {t} ^ n)), sec9i_mk_eq_iff τ t ht]
    intro k hk
    rw [RingEquiv.apply_symm_apply, PowerSeries.coeff_trunc, ite_eq_left hk,
      map_one τ, ← Polynomial.coe_one, Polynomial.coeff_coe]
  map_mul' f g := by
    rw [← map_mul, ← map_mul, sec9i_mk_eq_iff τ t ht]
    intro k hk
    simp only [RingEquiv.apply_symm_apply]
    have hc := congrArg (fun p : Polynomial R ↦ p.coeff k)
      (PowerSeries.trunc_trunc_mul_trunc (n := n) f g)
    simpa only [← Polynomial.coe_mul, PowerSeries.coeff_trunc,
      ite_eq_left hk, Polynomial.coeff_coe] using hc.symm

private theorem sec9i_residue_apply (ht : τ t = Polynomial.X) (n : ℕ) (f : PowerSeries R) :
    sec9i_residue τ t ht n f = Ideal.Quotient.mk _ (τ.symm (PowerSeries.trunc n f)) :=
  rfl

private theorem sec9i_residue_eq_mk_iff (ht : τ t = Polynomial.X) (n : ℕ) (f : PowerSeries R) (p : A) :
    sec9i_residue τ t ht n f = Ideal.Quotient.mk (Ideal.span {t} ^ n) p ↔
    ∀ k < n, PowerSeries.coeff k f = (τ p).coeff k := by
  rw [sec9i_residue_apply, sec9i_mk_eq_iff τ t ht]
  refine forall₂_congr fun k hk => ?_
  rw [RingEquiv.apply_symm_apply, PowerSeries.coeff_trunc, ite_eq_left hk]

private theorem sec9i_residue_compatible (ht : τ t = Polynomial.X) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {t}) hmn).comp (sec9i_residue τ t ht n) =
      sec9i_residue τ t ht m := by
  apply RingHom.ext
  intro f
  rw [RingHom.comp_apply, sec9i_residue_apply τ t ht n, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, eq_comm, sec9i_residue_eq_mk_iff]
  intro k hk
  rw [RingEquiv.apply_symm_apply, PowerSeries.coeff_trunc, ite_eq_left (hk.trans_le hmn)]

private theorem sec9i_eval_compatible (z : AdicCompletion (Ideal.span {t}) A)
    {m n : ℕ} (hmn : m ≤ n) :
    Ideal.Quotient.factorPow (Ideal.span {t}) hmn (AdicCompletion.evalₐ (Ideal.span {t}) n z) =
      AdicCompletion.evalₐ (Ideal.span {t}) m z := by
  induction z using AdicCompletion.induction_on with
  | h x =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk (Ideal.span {t}) hmn x

private theorem sec9i_lift_bijective (ht : τ t = Polynomial.X) :
    Function.Bijective (AdicCompletion.liftRingHom (Ideal.span {t}) (sec9i_residue τ t ht)
      (sec9i_residue_compatible τ t ht)) := by
  constructor
  · intro f g hfg
    apply PowerSeries.ext
    intro k
    have hk := congrArg (AdicCompletion.evalₐ (Ideal.span {t}) (k + 1)) hfg
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_liftRingHom,
      sec9i_residue_apply τ t ht (k + 1) g, sec9i_residue_eq_mk_iff] at hk
    have hk' := hk k k.lt_succ_self
    rwa [RingEquiv.apply_symm_apply, PowerSeries.coeff_trunc, ite_eq_left k.lt_succ_self] at hk'
  · intro z
    choose p hp using fun n : ℕ ↦
      Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (Ideal.span {t}) n z)
    refine ⟨PowerSeries.mk (fun k ↦ (τ (p (k + 1))).coeff k), ?_⟩
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, ← hp n, sec9i_residue_eq_mk_iff]
    intro k hk
    rw [PowerSeries.coeff_mk]
    have hkn : k + 1 ≤ n := hk
    have hres := sec9i_eval_compatible t z hkn
    rw [← hp n, ← hp (k + 1), Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
      sec9i_mk_eq_iff τ t ht] at hres
    exact (hres k k.lt_succ_self).symm

/-- A ring isomorphic to `R[X]` with `t ↦ X` has `t`-adic completion `R⟦X⟧`. -/
private theorem sec9i_completion_equiv (ht : τ t = Polynomial.X) :
    ∃ e : AdicCompletion (Ideal.span {t}) A ≃+* PowerSeries R,
      ∀ a : A, e (AdicCompletion.of (Ideal.span {t}) A a) = ((τ a : Polynomial R) : PowerSeries R) := by
  let lift := AdicCompletion.liftRingHom (Ideal.span {t}) (sec9i_residue τ t ht)
    (sec9i_residue_compatible τ t ht)
  let e := RingEquiv.ofBijective lift (sec9i_lift_bijective τ t ht)
  refine ⟨e.symm, fun a => e.injective ?_⟩
  rw [RingEquiv.apply_symm_apply]
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [AdicCompletion.evalₐ_of]
  dsimp only [e, RingEquiv.ofBijective_apply, lift]
  rw [AdicCompletion.evalₐ_liftRingHom]
  symm
  rw [sec9i_residue_eq_mk_iff]
  exact fun k _ ↦ Polynomial.coeff_coe (τ a) k

end Sec9iCompletion

section Sec9iTau

/-- `ℤ[q] ⊗ R ≃ R[X]`, with `h = q - 1 ↦ X`. -/
private def sec9i_tau (R : Type) [CommRing R] : S ⊗[ℤ] R ≃+* Polynomial R :=
  ((Algebra.TensorProduct.comm ℤ S R).trans (polyEquivTensor ℤ R).symm).toRingEquiv.trans
    (Polynomial.taylorEquiv (1 : R)).toRingEquiv

private theorem sec9i_tau_tmul (R : Type) [CommRing R] (p : S) (r : R) :
    sec9i_tau R (p ⊗ₜ[ℤ] r) = Polynomial.taylor 1 (r • p.map (algebraMap ℤ R)) := rfl

private theorem sec9i_tau_h (R : Type) [CommRing R] :
    sec9i_tau R (algebraMap S (S ⊗[ℤ] R) h) = Polynomial.X := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, sec9i_tau_tmul,
    one_smul, h, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, map_sub,
    Polynomial.taylor_X, Polynomial.taylor_one, map_one, add_sub_cancel_right]

private theorem sec9i_tau_incl (R : Type) [CommRing R] (r : R) :
    sec9i_tau R ((1 : S) ⊗ₜ[ℤ] r) = Polynomial.C r := by
  rw [sec9i_tau_tmul, Polynomial.map_one, Polynomial.smul_eq_C_mul, mul_one, Polynomial.taylor_C]

end Sec9iTau


/-- Paper: Complete §I.3.4.2, and §9.4, p. 28 (`A = R⟦h⟧`). There is a unique ring isomorphism
from the completed constant lift `hat(S ⊗ R) = R[q]^∧_{(q-1)}` to the power series ring
`R⟦h⟧` sending `h = q - 1` to the formal variable and `1 ⊗ r` to the constant `r`. -/
theorem exists_constLiftEquiv (R : Type) [CommRing R] :
    ∃! e : Ah(R) ≃+* PowerSeries R,
      e (algebraMap S Ah(R) h) = PowerSeries.X ∧ ∀ r : R, e (constIncl R r) = PowerSeries.C r := by
  obtain ⟨e, he⟩ := sec9i_completion_equiv (sec9i_tau R) (algebraMap S (S ⊗[ℤ] R) h)
    (sec9i_tau_h R)
  have hX : e (algebraMap S Ah(R) h) = PowerSeries.X := by
    rw [AdicCompletion.algebraMap_apply, he, sec9i_tau_h, Polynomial.coe_X]
  have hC : ∀ r : R, e (constIncl R r) = PowerSeries.C r := fun r =>
    (he ((1 : S) ⊗ₜ[ℤ] r)).trans (by rw [sec9i_tau_incl, Polynomial.coe_C])
  refine ⟨e, ⟨hX, hC⟩, fun e' ⟨h1, h2⟩ => ?_⟩
  have hg := sec9i_hom_ext (e'.toRingHom.comp e.symm.toRingHom) (RingHom.id _)
    (by
      show e' (e.symm PowerSeries.X) = PowerSeries.X
      rw [← hX, RingEquiv.symm_apply_apply, h1, hX]) rfl
    (fun r => by
      show e' (e.symm (PowerSeries.C r)) = PowerSeries.C r
      rw [← hC r, RingEquiv.symm_apply_apply, h2, hC])
  exact RingEquiv.ext fun a =>
    (congrArg e' (e.symm_apply_apply a).symm).trans (RingHom.congr_fun hg (e a))

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. The canonical isomorphism `hat(S ⊗ R) ≃ R⟦h⟧`. -/
def constLiftEquiv (R : Type) [CommRing R] : Ah(R) ≃+* PowerSeries R :=
  (exists_constLiftEquiv R).exists.choose

/-- Paper: Complete §I.3.4.2. Characterizing lemma of `constLiftEquiv`: `h ↦ X`, `1 ⊗ r ↦ C r`. -/
theorem constLiftEquiv_spec (R : Type) [CommRing R] :
    constLiftEquiv R (algebraMap S Ah(R) h) = PowerSeries.X ∧
      ∀ r : R, constLiftEquiv R (constIncl R r) = PowerSeries.C r :=
  (exists_constLiftEquiv R).exists.choose_spec

section Sec9iShiftHelpers

/-- The framed dilations fix the image of `ℤ⟦h⟧`. -/
private theorem sec9i_shift_map (G : Site.Frame) (i : Fin G.dim) (c : PowerSeries ℤ) :
    G.shift i (PowerSeries.map (Int.castRingHom G.R.obj) c) =
      PowerSeries.map (Int.castRingHom G.R.obj) c := by
  have hX : ((G.shift i).comp (PowerSeries.map (Int.castRingHom G.R.obj))) PowerSeries.X =
      PowerSeries.X := by
    rw [RingHom.comp_apply, PowerSeries.map_X]
    exact (G.shift_spec i).1
  have h := sec9i_hom_ext ((G.shift i).comp (PowerSeries.map (Int.castRingHom G.R.obj)))
    (PowerSeries.map (Int.castRingHom G.R.obj)) hX (PowerSeries.map_X _) (fun n => by
      rw [RingHom.comp_apply, PowerSeries.map_C, eq_intCast, map_intCast, map_intCast])
  exact RingHom.congr_fun h c

private theorem sec9i_e_h (R : Type) [CommRing R] :
    constLiftEquiv R (algebraMap S Ah(R) h) = PowerSeries.X :=
  (constLiftEquiv_spec R).1

private theorem sec9i_symm_X (R : Type) [CommRing R] :
    (constLiftEquiv R).symm PowerSeries.X = algebraMap S Ah(R) h := by
  rw [RingEquiv.symm_apply_eq]
  exact (sec9i_e_h R).symm

private theorem sec9i_e_q (R : Type) [CommRing R] :
    constLiftEquiv R (algebraMap S Ah(R) Polynomial.X) = 1 + PowerSeries.X := by
  have hq : (Polynomial.X : S) = 1 + h := by rw [h]; ring
  rw [hq, map_add, map_one, map_add, map_one, sec9i_e_h]

private theorem sec9i_e_t (F : ZFrame d R) (j : Fin d) :
    constLiftEquiv R (F.lift.t j) = F.toSiteFrame.x j := by
  have ht : F.lift.t j = constIncl R (F.x (MvPolynomial.X j)) :=
    congrArg (algebraMap (S ⊗[ℤ] R) Ah(R)) (F.lift_g_X j)
  have h1 : constLiftEquiv R (F.lift.t j) = PowerSeries.C (F.x (MvPolynomial.X j)) := by
    rw [ht]
    exact (constLiftEquiv_spec R).2 _
  exact h1.trans (F.toSiteFrame.x_def j).symm

/-- The conjugate of the lifted dilation fixes `X`. -/
private theorem sec9i_conj_X (F : ZFrame d R) (i : Fin d) :
    constLiftEquiv R (F.lift.shift i ((constLiftEquiv R).symm PowerSeries.X)) =
      PowerSeries.X := by
  rw [sec9i_symm_X, AlgHom.commutes, sec9i_e_h]

/-- The lifted dilation is the identity on constant terms. -/
private theorem sec9i_conj_const (F : ZFrame d R) (i : Fin d) (b : Ah(R)) :
    PowerSeries.constantCoeff (constLiftEquiv R (F.lift.shift i b)) =
      PowerSeries.constantCoeff (constLiftEquiv R b) := by
  have hd := congrArg (fun z => PowerSeries.constantCoeff (constLiftEquiv R z))
    (F.lift.partial_difference i b)
  simp only [map_mul, map_sub, sec9i_e_h, PowerSeries.constantCoeff_X, zero_mul] at hd
  exact sub_eq_zero.mp hd.symm

/-- The conjugate of the lifted dilation on the framed coordinates. -/
private theorem sec9i_conj_t (F : ZFrame d R) (i j : Fin d) (y : PowerSeries R)
    (hy : y = constLiftEquiv R (F.lift.t j)) :
    constLiftEquiv R (F.lift.shift i ((constLiftEquiv R).symm y)) =
      if i = j then (1 + PowerSeries.X) * y else y := by
  subst hy
  rw [RingEquiv.symm_apply_apply, F.lift.shift_t]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, map_mul, sec9i_e_q]
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]

/-- The conjugate of the lifted dilation by the canonical isomorphism is `Frame.shift`. -/
private theorem sec9i_conj_shift (F : ZFrame d R) (i : Fin d) :
    (((constLiftEquiv R).toRingHom.comp
      ((F.lift.shift i).toRingHom.comp (constLiftEquiv R).symm.toRingHom)) :
      PowerSeries F.toSiteFrame.R.obj →+* PowerSeries F.toSiteFrame.R.obj) =
      F.toSiteFrame.shift i :=
  (F.toSiteFrame.exists_shift i).unique
    ⟨sec9i_conj_X F i,
      fun a => (sec9i_conj_const F i ((constLiftEquiv R).symm a)).trans
        (congrArg PowerSeries.constantCoeff ((constLiftEquiv R).apply_symm_apply a)),
      fun j => sec9i_conj_t F i j _ (sec9i_e_t F j).symm⟩
    (F.toSiteFrame.shift_spec i)

/-- The conjugated Jackson difference identity over `R⟦h⟧`. -/
private theorem sec9i_conj_partial (F : ZFrame d R) (i : Fin d) (b x s : PowerSeries R)
    (hx : x = constLiftEquiv R (F.lift.t i))
    (hs : s = constLiftEquiv R (F.lift.shift i ((constLiftEquiv R).symm b))) :
    PowerSeries.X * x *
        constLiftEquiv R (F.lift.partialOp i ((constLiftEquiv R).symm b)) = s - b := by
  subst hx hs
  have hd := congrArg (constLiftEquiv R)
    (F.lift.partial_difference i ((constLiftEquiv R).symm b))
  rw [map_mul, map_mul, sec9i_e_h, map_sub, RingEquiv.apply_symm_apply] at hd
  exact hd

end Sec9iShiftHelpers

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. The canonical isomorphism carries the lifted
dilation `γᵢ` of the constant lift (`F.lift.shift`) to the dilation `Frame.shift` of
`R⟦h⟧`: both fix `h`, reduce to the identity and send `xᵢ` to `q xᵢ`. -/
theorem constLiftEquiv_shift (F : ZFrame d R) (i : Fin d) (a : Ah(R)) :
    constLiftEquiv R (F.lift.shift i a) =
      F.toSiteFrame.shift i (constLiftEquiv R a : PowerSeries F.toSiteFrame.R.obj) := by
  refine Eq.trans ?_ (RingHom.congr_fun (sec9i_conj_shift F i) (constLiftEquiv R a))
  show _ = constLiftEquiv R (F.lift.shift i ((constLiftEquiv R).symm (constLiftEquiv R a)))
  rw [RingEquiv.symm_apply_apply]

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. The canonical isomorphism carries the Jackson
derivative `∂_{q,i}` of the constant lift to `Frame.partialOp`: both are characterized by
`h xᵢ ∂_{q,i} = γᵢ - 1`, `h xᵢ` being regular. -/
theorem constLiftEquiv_partialOp (F : ZFrame d R) (i : Fin d) (a : Ah(R)) :
    constLiftEquiv R (F.lift.partialOp i a) =
      F.toSiteFrame.partialOp i (constLiftEquiv R a : PowerSeries F.toSiteFrame.R.obj) := by
  let D' : PowerSeries F.toSiteFrame.R.obj →+ PowerSeries F.toSiteFrame.R.obj :=
    (constLiftEquiv R).toAddMonoidHom.comp
      ((F.lift.partialOp i).toAddMonoidHom.comp (constLiftEquiv R).symm.toAddMonoidHom)
  have hD' : ∀ b, PowerSeries.X * F.toSiteFrame.x i * D' b = F.toSiteFrame.shift i b - b :=
    fun b => sec9i_conj_partial F i b _ _ (sec9i_e_t F i).symm
      ((constLiftEquiv_shift F i ((constLiftEquiv R).symm b)).trans
        (congrArg (F.toSiteFrame.shift i) ((constLiftEquiv R).apply_symm_apply b))).symm
  have hu := (F.toSiteFrame.exists_partial i).unique hD' (F.toSiteFrame.partial_spec i)
  refine Eq.trans ?_ (DFunLike.congr_fun hu (constLiftEquiv R a))
  show _ = constLiftEquiv R (F.lift.partialOp i ((constLiftEquiv R).symm (constLiftEquiv R a)))
  rw [RingEquiv.symm_apply_apply]

/-! ### The bridge `𝒬_x(R) ≌ F.Connection` -/

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. The underlying `A`-module of an object of
`𝒬_x(R)`, as a module over `R⟦h⟧` through the canonical isomorphism. -/
@[expose] def toSiteModule {F : ZFrame d R} (X : QObj F) :
    ModuleCat.{0} (PowerSeries F.toSiteFrame.R.obj) :=
  (ModuleCat.restrictScalars.{0}
    ((constLiftEquiv R).symm.toRingHom : PowerSeries F.toSiteFrame.R.obj →+* Ah(R))).obj X.M

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. The operators `Dᵢ` of an object of `𝒬_x(R)` on
its underlying `R⟦h⟧`-module (the same additive maps). -/
@[expose] def toSiteD {F : ZFrame d R} (X : QObj F) (i : Fin d) : toSiteModule X →+ toSiteModule X :=
  X.conn.D i

/-- Paper: ADII §9.4, p. 28. Finiteness is preserved by the ring isomorphism. -/
theorem toSiteModule_finite {F : ZFrame d R} (X : QObj F) :
    Module.Finite (PowerSeries F.toSiteFrame.R.obj) (toSiteModule X) :=
  haveI := X.finite
  sec9i_finite_compHom (M := X.M) (constLiftEquiv R)

/-- Paper: ADII §9.4, p. 28. Projectivity is preserved by the ring isomorphism. -/
theorem toSiteModule_projective {F : ZFrame d R} (X : QObj F) :
    Module.Projective (PowerSeries F.toSiteFrame.R.obj) (toSiteModule X) :=
  haveI := X.projective
  sec9i_projective_compHom (M := X.M) (constLiftEquiv R)

/-- Paper: Complete §I.3.4.2. The operators of a `q`-connection are linear over the image of
`ℤ⟦h⟧`, which the dilations fix and the Jackson derivatives kill. -/
theorem toSiteModule_scalar {F : ZFrame d R} (X : QObj F) (i : Fin d) (c : PowerSeries ℤ)
    (v : toSiteModule X) :
    toSiteD X i (PowerSeries.map (Int.castRingHom F.toSiteFrame.R.obj) c • v) =
      PowerSeries.map (Int.castRingHom F.toSiteFrame.R.obj) c • toSiteD X i v := by
  have hγ : F.lift.shift i ((constLiftEquiv R).symm
      (PowerSeries.map (Int.castRingHom F.toSiteFrame.R.obj) c)) =
      (constLiftEquiv R).symm (PowerSeries.map (Int.castRingHom F.toSiteFrame.R.obj) c) :=
    (constLiftEquiv R).injective ((constLiftEquiv_shift F i _).trans
      ((congrArg (F.toSiteFrame.shift i) ((constLiftEquiv R).apply_symm_apply _)).trans
        ((sec9i_shift_map F.toSiteFrame i c).trans
          ((constLiftEquiv R).apply_symm_apply _).symm)))
  have hp : F.lift.partialOp i ((constLiftEquiv R).symm
      (PowerSeries.map (Int.castRingHom F.toSiteFrame.R.obj) c)) = 0 := by
    apply F.lift.ht_regular i
    show algebraMap S Ah(R) h * F.lift.t i * _ = algebraMap S Ah(R) h * F.lift.t i * 0
    rw [F.lift.partial_difference, hγ, sub_self, mul_zero]
  let v' : X.M := v
  have hl := X.conn.leibniz i ((constLiftEquiv R).symm
    (PowerSeries.map (Int.castRingHom F.toSiteFrame.R.obj) c)) v'
  rw [hp, hγ, zero_smul, zero_add] at hl
  exact hl

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. The twisted Leibniz rule over `R⟦h⟧`, by
`constLiftEquiv_shift` and `constLiftEquiv_partialOp`. -/
theorem toSiteModule_leibniz {F : ZFrame d R} (X : QObj F) (i : Fin d)
    (a : PowerSeries F.toSiteFrame.R.obj) (v : toSiteModule X) :
    toSiteD X i (a • v) = F.toSiteFrame.partialOp i a • v + F.toSiteFrame.shift i a • toSiteD X i v := by
  have h1 : (constLiftEquiv R).symm (F.toSiteFrame.partialOp i a) =
      F.lift.partialOp i ((constLiftEquiv R).symm a) :=
    (constLiftEquiv R).symm_apply_eq.mpr
      ((constLiftEquiv_partialOp F i ((constLiftEquiv R).symm a)).trans
        (congrArg (F.toSiteFrame.partialOp i) ((constLiftEquiv R).apply_symm_apply a))).symm
  have h2 : (constLiftEquiv R).symm (F.toSiteFrame.shift i a) =
      F.lift.shift i ((constLiftEquiv R).symm a) :=
    (constLiftEquiv R).symm_apply_eq.mpr
      ((constLiftEquiv_shift F i ((constLiftEquiv R).symm a)).trans
        (congrArg (F.toSiteFrame.shift i) ((constLiftEquiv R).apply_symm_apply a))).symm
  let v' : X.M := v
  exact (X.conn.leibniz i ((constLiftEquiv R).symm a) v').trans
    (congrArg₂ (fun s t : Ah(R) => s • v' + t • X.conn.D i v') h1.symm h2.symm)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92, and (I.3.4.1.2), p. 28. The two formulations of divided
power quasi-nilpotence of the special fibre agree. -/
theorem toSiteModule_quasiNilpotent {F : ZFrame d R} (X : QObj F) :
    F.toSiteFrame.FactorialQN (toSiteModule X) (toSiteD X) := by
  intro v i n
  obtain ⟨K, hK⟩ := X.qn v i n.val n.pos
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨w, z, hwz⟩ := sec9i_mem_pair_smul_top _ _ _ (hK k hk)
  have hX : (constLiftEquiv R).symm PowerSeries.X = algebraMap S Ah(R) h := by
    rw [RingEquiv.symm_apply_eq]
    exact (constLiftEquiv_spec R).1.symm
  refine ⟨w, z, hwz.trans ?_⟩
  rw [Nat.cast_smul_eq_nsmul, ← hX]
  rfl

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. An object of `𝒬_x(R)` as an object of the framed
category of Theorem 8.3.1: the same module and operators, with scalars restricted along
`R⟦h⟧ ≃ hat(S ⊗ R)`. -/
@[expose] def toSiteConnection {F : ZFrame d R} (X : QObj F) : F.toSiteFrame.Connection where
  M := toSiteModule X
  finite := toSiteModule_finite X
  projective := toSiteModule_projective X
  D := toSiteD X
  scalar := toSiteModule_scalar X
  leibniz := toSiteModule_leibniz X
  commute i j := X.conn.comm i j
  quasiNilpotent := toSiteModule_quasiNilpotent X

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. The bridge functor
`𝒬_x(R) → F.toSiteFrame.Connection`, the identity on underlying maps. -/
@[expose] def toSiteFunctor (F : ZFrame d R) : QObj F ⥤ F.toSiteFrame.Connection where
  obj := toSiteConnection
  map u := ⟨(ModuleCat.restrictScalars.{0}
      ((constLiftEquiv R).symm.toRingHom : PowerSeries F.toSiteFrame.R.obj →+* Ah(R))).map
        (ModuleCat.ofHom u.f), u.horizontal⟩

section Sec9iEquivalence

/-- A linear map for the restricted scalars is linear for the original scalars. -/
private theorem sec9i_linear_of_compHom {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (e : A ≃+* B)
    (g : @LinearMap B B _ _ (RingHom.id B) M N _ _ (Module.compHom M e.symm.toRingHom)
      (Module.compHom N e.symm.toRingHom)) :
    ∃ u : M →ₗ[A] N, ∀ v, u v = g v := by
  let : Module B M := Module.compHom M e.symm.toRingHom
  let : Module B N := Module.compHom N e.symm.toRingHom
  refine ⟨{ toFun := fun v => g v
            map_add' := fun v w => g.map_add v w
            map_smul' := fun a v => ?_ }, fun _ => rfl⟩
  have h := g.map_smul (e a) v
  have h1 : (e a • v : M) = a • v := congrArg (fun t : A => t • v) (e.symm_apply_apply a)
  have h2 : (e a • g v : N) = a • g v := congrArg (fun t : A => t • g v) (e.symm_apply_apply a)
  exact (congrArg g h1.symm).trans (h.trans h2)

private theorem sec9i_faithful (F : ZFrame d R) {X Y : QObj F} (u w : X ⟶ Y)
    (huw : (toSiteFunctor F).map u = (toSiteFunctor F).map w) : u = w :=
  QObj.hom_ext (LinearMap.ext fun v =>
    congrArg (fun g : toSiteConnection X ⟶ toSiteConnection Y =>
      (Site.Frame.Connection.Hom.linear g).hom v) huw)

private theorem sec9i_full (F : ZFrame d R) {X Y : QObj F}
    (g : toSiteConnection X ⟶ toSiteConnection Y) :
    ∃ u : X ⟶ Y, (toSiteFunctor F).map u = g := by
  obtain ⟨u, hu⟩ := sec9i_linear_of_compHom (M := X.M) (N := Y.M) (constLiftEquiv R)
    (Site.Frame.Connection.Hom.linear g).hom
  refine ⟨⟨u, fun i v => ?_⟩, ?_⟩
  · exact (hu _).trans ((Site.Frame.Connection.Hom.horizontal g i v).trans
      (congrArg (Y.conn.D i) (hu v).symm))
  · exact Site.Frame.Connection.Hom.ext (ModuleCat.hom_ext (LinearMap.ext hu))

/-- The module of a framed connection, over `hat(S ⊗ R)` through the canonical isomorphism. -/
private def sec9i_backModule {F : ZFrame d R} (N : F.toSiteFrame.Connection) :
    ModuleCat.{0} Ah(R) :=
  (ModuleCat.restrictScalars.{0}
    ((constLiftEquiv R).toRingHom : Ah(R) →+* PowerSeries F.toSiteFrame.R.obj)).obj N.M

private theorem sec9i_back_finite {F : ZFrame d R} (N : F.toSiteFrame.Connection) :
    Module.Finite Ah(R) (sec9i_backModule N) :=
  haveI := N.finite
  sec9i_finite_compHom (A := PowerSeries F.toSiteFrame.R.obj) (M := N.M) (constLiftEquiv R).symm

private theorem sec9i_back_projective {F : ZFrame d R} (N : F.toSiteFrame.Connection) :
    Module.Projective Ah(R) (sec9i_backModule N) :=
  haveI := N.projective
  sec9i_projective_compHom (A := PowerSeries F.toSiteFrame.R.obj) (M := N.M)
    (constLiftEquiv R).symm

/-- The canonical isomorphism, typed over the ring of the framed category. -/
private def sec9i_eqv (F : ZFrame d R) : Ah(R) ≃+* PowerSeries F.toSiteFrame.R.obj :=
  constLiftEquiv R

private theorem sec9i_back_leibniz {F : ZFrame d R} (N : F.toSiteFrame.Connection) (i : Fin d)
    (f : Ah(R)) (v : N.M) :
    N.D i (sec9i_eqv F f • v) =
      sec9i_eqv F (F.lift.partialOp i f) • v + sec9i_eqv F (F.lift.shift i f) • N.D i v :=
  (N.leibniz i (sec9i_eqv F f) v).trans
    (congrArg₂ (fun s t : PowerSeries F.toSiteFrame.R.obj => s • v + t • N.D i v)
      (constLiftEquiv_partialOp F i f).symm (constLiftEquiv_shift F i f).symm)

/-- The `q`-connection over `hat(S ⊗ R)` of a framed connection. -/
private def sec9i_backConn {F : ZFrame d R} (N : F.toSiteFrame.Connection) :
    QConnection F (sec9i_backModule N) where
  D := N.D
  comm i j v := N.commute i j v
  leibniz i f v := sec9i_back_leibniz N i f v

private theorem sec9i_back_qn {F : ZFrame d R} (N : F.toSiteFrame.Connection) :
    (sec9i_backConn N).QuasiNilpotent := by
  intro v i n hn
  obtain ⟨k₀, hk⟩ := N.quasiNilpotent v i ⟨n, hn⟩
  refine ⟨k₀, fun k hkk => ?_⟩
  obtain ⟨w, z, hwz⟩ := hk k hkk
  let w' : sec9i_backModule N := w
  let z' : sec9i_backModule N := z
  have hmem : (((n.factorial : ℕ) : Ah(R)) • w' + algebraMap S Ah(R) h • z') ∈
      Ideal.span {((n.factorial : ℕ) : Ah(R)), algebraMap S Ah(R) h} •
        (⊤ : Submodule Ah(R) (sec9i_backModule N)) :=
    Submodule.add_mem _
      (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert _ _)) Submodule.mem_top)
      (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        Submodule.mem_top)
  have heq : (⇑((sec9i_backConn N).D i))^[k] v =
      ((n.factorial : ℕ) : Ah(R)) • w' + algebraMap S Ah(R) h • z' := by
    refine hwz.trans ?_
    rw [Nat.cast_smul_eq_nsmul]
    exact congrArg (fun t : N.M => n.factorial • w + t)
      (congrArg (fun c : PowerSeries F.toSiteFrame.R.obj => c • z) (sec9i_e_h R).symm)
  exact heq ▸ hmem

/-- The object of `𝒬_x(R)` underlying a framed connection. -/
private def sec9i_back {F : ZFrame d R} (N : F.toSiteFrame.Connection) : QObj F where
  M := sec9i_backModule N
  finite := sec9i_back_finite N
  projective := sec9i_back_projective N
  conn := sec9i_backConn N
  qn := sec9i_back_qn N

private theorem sec9i_essSurj {F : ZFrame d R} (N : F.toSiteFrame.Connection) :
    ∃ X : QObj F, Nonempty (toSiteConnection X ≅ N) := by
  let φ : (toSiteConnection (sec9i_back N)).M ≃ₗ[PowerSeries F.toSiteFrame.R.obj] N.M :=
    { toFun := fun v => v
      invFun := fun v => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun b (v : N.M) =>
        congrArg (fun t : PowerSeries F.toSiteFrame.R.obj => (t • v : N.M))
          ((constLiftEquiv R).apply_symm_apply b) }
  exact ⟨sec9i_back N,
    ⟨{ hom := ⟨φ.toModuleIso.hom, fun _ _ => rfl⟩
       inv := ⟨φ.toModuleIso.inv, fun _ _ => rfl⟩
       hom_inv_id := Site.Frame.Connection.Hom.ext φ.toModuleIso.hom_inv_id
       inv_hom_id := Site.Frame.Connection.Hom.ext φ.toModuleIso.inv_hom_id }⟩⟩

end Sec9iEquivalence

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. The bridge functor is an equivalence: `R⟦h⟧`-
and `hat(S ⊗ R)`-linearity agree, and every object of the framed category arises by
restriction of scalars from a `q`-connection over `hat(S ⊗ R)`. -/
theorem toSiteFunctor_isEquivalence (F : ZFrame d R) : (toSiteFunctor F).IsEquivalence where
  faithful := ⟨fun {_ _} u w huw => sec9i_faithful F u w huw⟩
  full := ⟨fun g => sec9i_full F g⟩
  essSurj := ⟨fun N => sec9i_essSurj N⟩

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. The equivalence `𝒬_x(R) ≌ F.toSiteFrame.Connection`
between the category of §9.4 and the framed category of Theorem 8.3.1. -/
def toSiteEquiv (F : ZFrame d R) : QObj F ≌ F.toSiteFrame.Connection :=
  haveI := toSiteFunctor_isEquivalence F
  (toSiteFunctor F).asEquivalence

section Sec9iBraided

open Functor.LaxMonoidal Functor.Monoidal
open Functor.OplaxMonoidal (η δ)

section Coherence

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- A braided structure on the composite lifts if its two comparison
isomorphisms lift after removing the comparisons of the faithful functor. -/
private theorem liftBraided (J : C ⥤ D) (G : D ⥤ E) [G.Faithful] [G.Braided]
    [(J ⋙ G).Braided] (u : 𝟙_ D ≅ J.obj (𝟙_ C))
    (m : ∀ X Y, J.obj X ⊗ J.obj Y ≅ J.obj (X ⊗ Y))
    (hu : ε G ≫ G.map u.hom = ε (J ⋙ G))
    (hm : ∀ X Y, μ G (J.obj X) (J.obj Y) ≫ G.map (m X Y).hom = μ (J ⋙ G) X Y) :
    ∃ b : J.Braided, letI := b
      ε J = u.hom ∧ ∀ X Y, μ J X Y = (m X Y).hom := by
  let c : J.CoreMonoidal :=
    { εIso := u
      μIso := m
      μIso_hom_natural_left := fun {X Y} f W => by
        apply G.map_injective
        rw [G.map_comp, G.map_comp, ← cancel_epi (μ G (J.obj X) (J.obj W)),
          ← μ_natural_left_assoc, hm, ← Category.assoc, hm]
        exact μ_natural_left (J ⋙ G) f W
      μIso_hom_natural_right := fun {X Y} W f => by
        apply G.map_injective
        rw [G.map_comp, G.map_comp, ← cancel_epi (μ G (J.obj W) (J.obj X)),
          ← μ_natural_right_assoc, hm, ← Category.assoc, hm]
        exact μ_natural_right (J ⋙ G) W f
      associativity := fun X Y Z => by
        apply G.map_injective
        simp only [Functor.map_comp]
        rw [← cancel_epi (μ G (J.obj X ⊗ J.obj Y) (J.obj Z)),
          ← cancel_epi (μ G (J.obj X) (J.obj Y) ▷ G.obj (J.obj Z)),
          ← μ_natural_left_assoc, ← Category.assoc (μ G _ _) (G.map (m _ _).hom), hm,
          ← Category.assoc, ← comp_whiskerRight, hm, associativity_assoc,
          ← μ_natural_right_assoc, hm, ← Category.assoc (_ ◁ _), ← whiskerLeft_comp, hm]
        exact associativity (J ⋙ G) X Y Z
      left_unitality := fun X => by
        apply G.map_injective
        rw [G.map_comp, G.map_comp, ← cancel_epi (μ G (𝟙_ D) (J.obj X)),
          ← cancel_epi (ε G ▷ G.obj (J.obj X)), ← left_unitality,
          ← μ_natural_left_assoc, ← Category.assoc (μ G _ _), hm, ← Category.assoc,
          ← comp_whiskerRight, hu]
        exact left_unitality (J ⋙ G) X
      right_unitality := fun X => by
        apply G.map_injective
        rw [G.map_comp, G.map_comp, ← cancel_epi (μ G (J.obj X) (𝟙_ D)),
          ← cancel_epi (G.obj (J.obj X) ◁ ε G), ← right_unitality,
          ← μ_natural_right_assoc, ← Category.assoc (μ G _ _), hm, ← Category.assoc,
          ← whiskerLeft_comp, hu]
        exact right_unitality (J ⋙ G) X }
  refine ⟨{ toMonoidal := c.toMonoidal, braided := fun X Y => ?_ }, rfl, fun _ _ => rfl⟩
  change (m X Y).hom ≫ _ = _ ≫ (m Y X).hom
  apply G.map_injective
  rw [G.map_comp, G.map_comp, ← cancel_epi (μ G (J.obj X) (J.obj Y)),
    Functor.LaxBraided.braided_assoc, hm, ← Category.assoc, hm]
  exact Functor.LaxBraided.braided (F := J ⋙ G) X Y

end Coherence

section Scalars

variable {A B : Type} [CommRing A] [CommRing B] (e : B ≃+* A)

-- The unit and counit of this adjunction are isomorphisms because restriction
-- along a ring isomorphism is an equivalence.
open ModuleCat in
private theorem scalar_unit_iso :
    IsIso (ε (restrictScalars.{0} e.toRingHom)) := by
  change IsIso ((extendRestrictScalarsAdj e.toRingHom).homEquiv _ _ (η _))
  rw [Adjunction.homEquiv_unit]
  infer_instance

open ModuleCat in
private theorem scalar_tensor_iso (X Y : ModuleCat.{0} A) :
    IsIso (μ (restrictScalars e.toRingHom) X Y) := by
  let adj := extendRestrictScalarsAdj e.toRingHom
  change IsIso (adj.homEquiv _ _ (δ (extendScalars e.toRingHom) _ _ ≫
    (adj.counit.app X ⊗ₘ adj.counit.app Y)))
  rw [Adjunction.homEquiv_unit]
  infer_instance

open ModuleCat in
private theorem scalar_braid (X Y : ModuleCat.{0} A) :
    let H := restrictScalars e.toRingHom
    μ H X Y ≫ H.map (β_ X Y).hom = (β_ (H.obj X) (H.obj Y)).hom ≫ μ H Y X := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  refine (congrArg (fun t : (restrictScalars e.toRingHom).obj (X ⊗ Y) =>
    (restrictScalars e.toRingHom).map (β_ X Y).hom t)
    (restrictScalars_μ_tmul e.toRingHom X Y x y)).trans ?_
  exact (restrictScalars_μ_tmul e.toRingHom Y X y x).symm

open ModuleCat in
@[instance_reducible] private def scalarBraided : (restrictScalars.{0} e.toRingHom).Braided :=
  have := scalar_unit_iso e
  have := scalar_tensor_iso e
  { toMonoidal := Functor.Monoidal.ofLaxMonoidal _
    braided := scalar_braid e }

end Scalars

section Horizontal

variable {G : Site.Frame}
local notation "P" => PowerSeries G.R.obj
local notation "V" => G.forgetConnection

/-- The additive operator used for testing horizontality. -/
private def act (M : G.Connection) (i : Fin G.dim) : M.M →+ M.M :=
  AddMonoidHom.id M.M +
    (DistribSMul.toAddMonoidHom M.M (PowerSeries.X * G.x i)).comp (M.D i)

private theorem act_apply (M : G.Connection) (i : Fin G.dim) (v : M.M) :
    act M i v = v + (PowerSeries.X * G.x i) • M.D i v := rfl

private theorem act_natural {M N : G.Connection} (f : M ⟶ N) (i : Fin G.dim) (v : M.M) :
    (V).map f (act M i v) = act N i ((V).map f v) := by
  change f.linear (act M i v) = act N i (f.linear v)
  rw [act_apply, act_apply, map_add, map_smul, f.horizontal]

private theorem forget_faithful (G : Site.Frame) : G.forgetConnection.Faithful where
  map_injective h := Site.Frame.Connection.Hom.ext h

private theorem iso_surj {A : Type} [CommRing A] {X Y : ModuleCat.{0} A}
    (s : X ≅ Y) (v : Y) : ∃ w : X, s.hom w = v := ⟨s.inv v, s.inv_hom_id_apply v⟩

/-- A linear comparison preserving dilations is horizontal if the Jackson
denominator acts injectively on the target. Its inverse is then horizontal too. -/
private theorem liftIso {M N : G.Connection} (s : M.M ≅ N.M)
    (hN : ∀ i : Fin G.dim, IsSMulRegular N.M (PowerSeries.X * G.x i))
    (hs : ∀ i v, s.hom (act M i v) = act N i (s.hom v)) :
    ∃ t : M ≅ N, (V).map t.hom = s.hom := by
  have hh (i : Fin G.dim) (v : M.M) : s.hom (M.D i v) = N.D i (s.hom v) := by
    have h := hs i v
    rw [act_apply, act_apply, map_add, map_smul] at h
    exact hN i (add_left_cancel h)
  have hi (i : Fin G.dim) (v : N.M) : s.inv (N.D i v) = M.D i (s.inv v) := by
    have h := congrArg (fun x : N.M => s.inv x) (hh i (s.inv v))
    rw [s.hom_inv_id_apply, s.inv_hom_id_apply] at h
    exact h.symm
  exact ⟨{ hom := ⟨s.hom, hh⟩
           inv := ⟨s.inv, hi⟩
           hom_inv_id := Site.Frame.Connection.Hom.ext s.hom_inv_id
           inv_hom_id := Site.Frame.Connection.Hom.ext s.inv_hom_id }, rfl⟩

variable [MonoidalCategory G.Connection] [BraidedCategory G.Connection] [G.forgetConnection.Braided]

/-- The tensor rule in terms of the additive operators on the modules. -/
private def tensorRule (G : Site.Frame) [MonoidalCategory G.Connection]
    [BraidedCategory G.Connection] [G.forgetConnection.Braided] : Prop :=
  ∀ (M N : G.Connection) (i : Fin G.dim) (v : M.M) (w : N.M),
    act (M ⊗ N) i (μ G.forgetConnection M N (v ⊗ₜ[PowerSeries G.R.obj] w)) =
      μ G.forgetConnection M N (act M i v ⊗ₜ[PowerSeries G.R.obj] act N i w)

private theorem compare_apply {A : Type} [CommRing A] {X Y Z : ModuleCat.{0} A}
    (a : X ≅ Y) (b : X ≅ Z) (x : X) : (a.symm ≪≫ b).hom (a.hom x) = b.hom x :=
  congrArg (fun t : X => b.hom t) (a.hom_inv_id_apply x)

private theorem tensor_ind {A : Type} [CommRing A] {X Y Z W : ModuleCat.{0} A}
    (a : X ⊗ Y ⟶ Z) (s : Z ⟶ W) (D : Z →+ Z) (E : W →+ W)
    (h : ∀ (x : X) (y : Y), s (D (a (x ⊗ₜ[A] y))) = E (s (a (x ⊗ₜ[A] y))))
    (z : X ⊗[A] Y) : s (D (a z)) = E (s (a z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem tensor_lift (hT : tensorRule G) (M N L : G.Connection)
    (hL : ∀ i : Fin G.dim, IsSMulRegular L.M (PowerSeries.X * G.x i))
    (b : M.M ⊗ N.M ≅ L.M)
    (hb : ∀ (i : Fin G.dim) (v : M.M) (w : N.M),
      act L i (b.hom (v ⊗ₜ[P] w)) = b.hom (act M i v ⊗ₜ[P] act N i w)) :
    ∃ t : M ⊗ N ≅ L, μ V M N ≫ (V).map t.hom = b.hom := by
  let a := μIso V M N
  let s := a.symm ≪≫ b
  have hs (i : Fin G.dim) (x : (M ⊗ N).M) :
      s.hom (act (M ⊗ N) i x) = act L i (s.hom x) := by
    obtain ⟨z, rfl⟩ := iso_surj a x
    change s.hom (act (M ⊗ N) i (μ V M N z)) = act L i (s.hom (μ V M N z))
    have eq (y : M.M ⊗[P] N.M) : s.hom (μ V M N y) = b.hom y := compare_apply a b y
    refine tensor_ind (X := M.M) (Y := N.M) (Z := (M ⊗ N).M) (W := L.M)
      (μ V M N) s.hom (act (M ⊗ N) i) (act L i) ?_ z
    intro v w
    erw [hT M N i v w, eq, eq]
    exact (hb i v w).symm
  obtain ⟨t, ht⟩ := liftIso (M := M ⊗ N) (N := L) s hL hs
  refine ⟨t, ?_⟩
  rw [ht]
  exact a.hom_inv_id_assoc b.hom

/-- Left unitality evaluated on a pure tensor. -/
private theorem unitor_apply (N : G.Connection) (r : P) (w : N.M) :
    (V).map (λ_ N).hom (μ V (𝟙_ G.Connection) N (ε V r ⊗ₜ[P] w)) = r • w := by
  have h := congrArg (fun f : 𝟙_ (ModuleCat.{0} P) ⊗ N.M ⟶ N.M => f (r ⊗ₜ[P] w))
    (left_unitality V N)
  exact h.symm.trans (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := N.M) r w)

/-- Tensor with the generator of the free rank one connection and apply
its unitor. This recovers the comparison on every element of the unit. -/
private theorem unitor_compare (N : G.Connection) (b : 𝟙_ (ModuleCat.{0} P) ≅ N.M)
    (v : (𝟙_ G.Connection).M) :
    (V).map (λ_ N).hom (μ V (𝟙_ G.Connection) N (v ⊗ₜ[P] b.hom (1 : P))) =
      ((εIso V).symm ≪≫ b).hom v := by
  obtain ⟨r, rfl⟩ := iso_surj (εIso V) v
  rw [compare_apply]
  refine (unitor_apply N r _).trans ?_
  symm
  have hr : r = (r : P) • (1 : P) := (mul_one (r : P)).symm
  exact (congrArg (fun t : P => b.hom t) hr).trans
    (map_smul b.hom.hom (r : P) (1 : 𝟙_ (ModuleCat.{0} P)))

private theorem unit_lift (hT : tensorRule G) (N : G.Connection)
    (hN : ∀ i : Fin G.dim, IsSMulRegular N.M (PowerSeries.X * G.x i))
    (b : 𝟙_ (ModuleCat.{0} P) ≅ N.M)
    (hb : ∀ i, act N i (b.hom (1 : P)) = b.hom (1 : P)) :
    ∃ t : 𝟙_ G.Connection ≅ N, ε V ≫ (V).map t.hom = b.hom := by
  let s := (εIso V).symm ≪≫ b
  have hs (i : Fin G.dim) (x : (𝟙_ G.Connection).M) :
      s.hom (act (𝟙_ G.Connection) i x) = act N i (s.hom x) := by
    dsimp only [s]
    erw [← unitor_compare, ← unitor_compare, ← act_natural, hT _ _ i x _, hb]
  obtain ⟨t, ht⟩ := liftIso (M := 𝟙_ G.Connection) (N := N) s hN hs
  refine ⟨t, ?_⟩
  rw [ht]
  exact (εIso V).hom_inv_id_assoc b.hom

/-- Both constraints lift horizontally, so coherence can be checked in modules. -/
private theorem braided_lift {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (J : C ⥤ G.Connection) [(J ⋙ V).Braided]
    (hT : tensorRule G)
    (hreg : ∀ (X : C) (i : Fin G.dim),
      IsSMulRegular (J.obj X).M (PowerSeries.X * G.x i))
    (hε : ∀ i, act (J.obj (𝟙_ C)) i (ε (J ⋙ V) (1 : P)) = ε (J ⋙ V) (1 : P))
    (hμ : ∀ (X Y : C) (i : Fin G.dim) (v : (J.obj X).M) (w : (J.obj Y).M),
      act (J.obj (X ⊗ Y)) i (μ (J ⋙ V) X Y (v ⊗ₜ[P] w)) =
        μ (J ⋙ V) X Y (act (J.obj X) i v ⊗ₜ[P] act (J.obj Y) i w)) :
    let u₀ := ε (J ⋙ V)
    let m₀ := μ (J ⋙ V)
    ∃ b : J.Braided, letI := b
      ε V ≫ (V).map (ε J) = u₀ ∧
      ∀ X Y, μ V (J.obj X) (J.obj Y) ≫ (V).map (μ J X Y) = m₀ X Y := by
  have := forget_faithful G
  obtain ⟨u, hu⟩ := unit_lift hT _ (hreg (𝟙_ C)) (εIso (J ⋙ V)) hε
  choose m hm using fun X Y =>
    tensor_lift hT (J.obj X) (J.obj Y) (J.obj (X ⊗ Y)) (hreg (X ⊗ Y))
      (μIso (J ⋙ V) X Y) (hμ X Y)
  obtain ⟨b, hbu, hbm⟩ := liftBraided J V u m hu hm
  let := b
  refine ⟨b, ?_, fun X Y => ?_⟩
  · rw [hbu]
    exact hu
  · rw [hbm]
    exact hm X Y

end Horizontal

section Bridge

variable (F : ZFrame d R)

local notation "B" => PowerSeries F.toSiteFrame.R.obj
local notation "U" => F.toSiteFrame.forgetConnection
local notation "H" => (toSiteFunctor F ⋙ U)

/-- The composite with the underlying module functor is restriction of scalars. -/
@[instance_reducible] private def underlyingBraided : (H).Braided :=
  let e : B ≃+* Ah(R) := (constLiftEquiv R).symm
  let := scalarBraided e
  (inferInstance : (QObj.forget F ⋙ ModuleCat.restrictScalars e.toRingHom).Braided)

attribute [local instance] underlyingBraided

private theorem underlying_unit (b : B) :
    ε H b = (constLiftEquiv R).symm b :=
  ModuleCat.restrictScalars_η (constLiftEquiv R).symm.toRingHom b

private theorem underlying_tensor (X Y : QObj F) (x : X.M) (y : Y.M) :
    μ H X Y ((x : toSiteModule X) ⊗ₜ[B] (y : toSiteModule Y)) = x ⊗ₜ[Ah(R)] y :=
  ModuleCat.restrictScalars_μ_tmul (constLiftEquiv R).symm.toRingHom X.M Y.M x y

private theorem shiftCoeff (i : Fin d) :
    (constLiftEquiv R).symm (PowerSeries.X * F.toSiteFrame.x i) =
      algebraMap S Ah(R) h * F.lift.t i := by
  have ht : F.lift.t i = constIncl R (F.x (MvPolynomial.X i)) :=
    congrArg (algebraMap (S ⊗[ℤ] R) Ah(R)) (F.lift_g_X i)
  rw [RingEquiv.symm_apply_eq, map_mul, (constLiftEquiv_spec R).1, ht,
    (constLiftEquiv_spec R).2]
  exact congrArg (fun t : B => PowerSeries.X * t) (F.toSiteFrame.x_def i)

private theorem shiftSmul (X : QObj F) (i : Fin d) (v : toSiteModule X) :
    (PowerSeries.X * F.toSiteFrame.x i) • v =
      (algebraMap S Ah(R) h * F.lift.t i) • (show X.M from v) :=
  congrArg (fun a : Ah(R) => a • (show X.M from v)) (shiftCoeff F i)

/-- Étale regularity of the lifted coordinates passes to every projective
coefficient module, including the tensor product. -/
private theorem shiftRegular (X : QObj F) (i : Fin d) :
    IsSMulRegular (toSiteModule X) (PowerSeries.X * F.toSiteFrame.x i) := by
  have := X.projective
  have hr : IsRegular (algebraMap S Ah(R) h * F.lift.t i) :=
    (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr (F.lift.ht_regular i)
  intro v w hvw
  exact Module.Flat.isSMulRegular_of_isRegular (M := X.M) hr
    ((shiftSmul F X i v).symm.trans (hvw.trans (shiftSmul F X i w)))

private theorem act_toSite (X : QObj F) (i : Fin d) (v : X.M) :
    act (toSiteConnection X) i v = X.conn.dilation i v :=
  congrArg (fun t : X.M => v + t) (shiftSmul F X i (X.conn.D i v))

private theorem dilation_tensor (X Y : QObj F) (i : Fin d) (v : X.M) (w : Y.M) :
    (X ⊗ Y).conn.dilation i (v ⊗ₜ[Ah(R)] w) =
      X.conn.dilation i v ⊗ₜ[Ah(R)] Y.conn.dilation i w := by
  let c := algebraMap S Ah(R) h * F.lift.t i
  change v ⊗ₜ[Ah(R)] w + c • tensorD X.conn Y.conn i (v ⊗ₜ[Ah(R)] w) =
    (v + c • X.conn.D i v) ⊗ₜ[Ah(R)] (w + c • Y.conn.D i w)
  simp only [tensorD_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, c]
  abel

private theorem act_unit (i : Fin d) :
    act (toSiteConnection (𝟙_ (QObj F))) i (ε H (1 : B)) = ε H (1 : B) := by
  have he : ε H (1 : B) = (1 : Ah(R)) :=
    (underlying_unit F 1).trans (map_one (constLiftEquiv R).symm)
  have hp : F.lift.partialOp i 1 = 0 := by
    apply F.lift.ht_regular i
    beta_reduce
    rw [F.lift.partial_difference, map_one, sub_self, mul_zero]
  rw [he]
  refine (act_toSite F (𝟙_ (QObj F)) i _).trans ?_
  change (1 : Ah(R)) + (algebraMap S Ah(R) h * F.lift.t i) • F.lift.partialOp i 1 = 1
  rw [hp, smul_zero, add_zero]

private theorem act_tensor (X Y : QObj F) (i : Fin d) (v : toSiteModule X) (w : toSiteModule Y) :
    act (toSiteConnection (X ⊗ Y)) i (μ H X Y (v ⊗ₜ[B] w)) =
      μ H X Y (act (toSiteConnection X) i v ⊗ₜ[B] act (toSiteConnection Y) i w) := by
  erw [underlying_tensor F X Y v w, act_toSite, dilation_tensor,
    act_toSite F X i v, act_toSite F Y i w]
  exact (underlying_tensor F X Y (X.conn.dilation i v) (Y.conn.dilation i w)).symm

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The underlying module functor of the bridge
is braided monoidal. The unit comparison is the inverse of the canonical scalar
isomorphism and the tensor comparison sends pure tensors to pure tensors. -/
private theorem toSite_underlying_braided :
    ∃ b : (H).Braided, letI := b
      (∀ r : B, ε H r = (constLiftEquiv R).symm r) ∧
      ∀ (X Y : QObj F) (v : toSiteModule X) (w : toSiteModule Y),
        μ H X Y (v ⊗ₜ[B] w) = (show X.M from v) ⊗ₜ[Ah(R)] (show Y.M from w) :=
  ⟨underlyingBraided F, underlying_unit F, underlying_tensor F⟩

/-- Paper: Complete Lemma I.3.4.2.3, p. 94, and Theorem 9.4.1, pp. 28, 32. The bridge
with the equivalence and the dilation formula written out. The unit and tensor
constraints are characterized relative to the supplied forgetful functor. -/
private theorem toSite_braided_explicit [MonoidalCategory F.toSiteFrame.Connection]
    [BraidedCategory F.toSiteFrame.Connection] [F.toSiteFrame.forgetConnection.Braided]
    (hT : let g (M : F.toSiteFrame.Connection) (i : Fin d) (v : M.M) :=
            v + (PowerSeries.X * F.toSiteFrame.x i) • M.D i v
          ∀ (M N : F.toSiteFrame.Connection) (i : Fin d) (v : M.M) (w : N.M),
            g (M ⊗ N) i (μ U M N (v ⊗ₜ[B] w)) =
              μ U M N (g M i v ⊗ₜ[B] g N i w)) :
    letI := toSiteFunctor_isEquivalence F
    let J := (toSiteFunctor F).asEquivalence.functor
    ∃ b : J.Braided, letI := b
      (∀ r : B, (ε U ≫ (U).map (ε J)) r = (constLiftEquiv R).symm r) ∧
      ∀ (X Y : QObj F) (v : toSiteModule X) (w : toSiteModule Y),
        (μ U (J.obj X) (J.obj Y) ≫ (U).map (μ J X Y)) (v ⊗ₜ[B] w) =
          (show X.M from v) ⊗ₜ[Ah(R)] (show Y.M from w) := by
  obtain ⟨b, hb, hm⟩ :=
    braided_lift (toSiteFunctor F) hT (shiftRegular F) (act_unit F) (act_tensor F)
  refine ⟨b, fun r => ?_, fun X Y v w => ?_⟩
  · exact (congrArg (fun f : 𝟙_ (ModuleCat.{0} B) ⟶ (H).obj (𝟙_ (QObj F)) => f r) hb).trans
      (underlying_unit F r)
  · exact (congrArg (fun f : toSiteModule X ⊗ toSiteModule Y ⟶ toSiteModule (X ⊗ Y) =>
      f (v ⊗ₜ[B] w)) (hm X Y)).trans (underlying_tensor F X Y v w)

/-- Paper: Complete Lemma I.3.4.2.3, p. 94, and Theorem 9.4.1, p. 28.
The bridge preserves every framed tensor structure. The hypothesis spells out
the defining equation of `Connection.dilate` from §8.3. -/
private theorem toSiteFunctor_braided_of_dilate
    (T : Site.Frame.TensorStructure F.toSiteFrame)
    (hd : ∀ (M : F.toSiteFrame.Connection) (i : Fin d) (v : M.M),
      M.dilate i v = v + (PowerSeries.X * F.toSiteFrame.x i) • M.D i v) :
    letI := T.monoidal
    letI := T.symmetric
    Nonempty (toSiteFunctor F).Braided := by
  let := T.monoidal
  let := T.symmetric
  let := T.braided
  suffices hr : tensorRule F.toSiteFrame by
    obtain ⟨b, -⟩ := toSite_braided_explicit F hr
    exact ⟨b⟩
  intro M N i v w
  have he := T.on_tensors M N i v w
  dsimp only at he
  erw [hd, hd, hd] at he
  exact he

end Bridge
end Sec9iBraided

/-- Paper: Complete Lemma I.3.4.2.3, p. 94, and Theorem 9.4.1, p. 28. The bridge is braided
monoidal for every tensor structure `T` of the framed category in the sense of `Sec8f`
(`Site.Frame.TensorStructure`), so that braided composites can be formed with the
**same** structure supplied by §8 (`Frame.crystal_equivalence`). -/
theorem toSite_braided (F : ZFrame d R) (T : Site.Frame.TensorStructure F.toSiteFrame) :
    letI := T.monoidal
    letI := T.symmetric
    Nonempty (toSiteEquiv F).functor.Braided := by
  exact toSiteFunctor_braided_of_dilate F T
    (fun _ _ _ => rfl)

section Sec9iTransport

open Functor.LaxMonoidal

section Transport

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- Give the target of an equivalence the transported symmetry, retaining both
braided functors without changing the underlying target type. -/
private theorem transportSymmetry [MonoidalCategory C] [SymmetricCategory C] (e : C ≌ D) :
    ∃ m : MonoidalCategory D, ∃ s : @SymmetricCategory D _ m,
      letI := m
      letI := s
      Nonempty e.functor.Braided ∧ Nonempty e.inverse.Braided := by
  exact ⟨Monoidal.transport e, Monoidal.Transported.instSymmetricCategory e,
    ⟨inferInstanceAs (Monoidal.equivalenceTransported e).functor.Braided⟩,
    ⟨inferInstanceAs (Monoidal.equivalenceTransported e).inverse.Braided⟩⟩

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- The tensor comparison of a braided functor transported through a natural iso. -/
private theorem transportBraided {K U : D ⥤ E} [K.Braided] (i : K ≅ U) :
    ∃ b : U.Braided, letI := b
      ∀ X Y, μ U X Y = (i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ K X Y ≫ i.hom.app (X ⊗ Y) := by
  let := Functor.Monoidal.transport i
  have : i.hom.IsMonoidal := Functor.Monoidal.natTransIsMonoidal_of_transport i
  let := Functor.LaxBraided.ofNatIso i
  exact ⟨{}, fun X Y => rfl⟩

/-- Pull the composite back along the inverse and identify it with the original
functor via the counit. All three outside maps come from the middle category. -/
private theorem descendBraided (e : C ≌ D) (U : D ⥤ E) [e.inverse.Braided]
    [(e.functor ⋙ U).Braided] :
    ∃ b : U.Braided, letI := b
      ∀ M N : D, ∃ t : e.functor.obj (e.inverse.obj M ⊗ e.inverse.obj N) ⟶ M ⊗ N,
        μ U M N = (U.map (e.counitIso.inv.app M) ⊗ₘ U.map (e.counitIso.inv.app N)) ≫
          μ (e.functor ⋙ U) (e.inverse.obj M) (e.inverse.obj N) ≫ U.map t := by
  obtain ⟨b, hb⟩ := transportBraided (e.invFunIdAssoc U)
  let := b
  refine ⟨b, fun M N =>
    ⟨e.functor.map (μ e.inverse M N) ≫ e.counit.app (M ⊗ N), ?_⟩⟩
  rw [hb, Equivalence.invFunIdAssoc_inv_app, Equivalence.invFunIdAssoc_inv_app,
    Equivalence.invFunIdAssoc_hom_app, comp_μ, Category.assoc, U.map_comp]
  rfl

end Transport

section Dilation

variable {G : Site.Frame}

local notation "P" => PowerSeries G.R.obj
local notation "V" => G.forgetConnection

/-- Horizontal maps commute with the corresponding dilations. -/
private theorem dilate_natural {M N : G.Connection} (f : M ⟶ N) (i : Fin G.dim) (v : M.M) :
    f.linear (M.dilate i v) = N.dilate i (f.linear v) := by
  rw [Site.Frame.Connection.dilate, Site.Frame.Connection.dilate, map_add, map_smul, f.horizontal]

/-- The dilation rule for an underlying module map, before choosing a tensor
structure on connections. -/
private def respectsDilation (M N L : G.Connection) (k : M.M ⊗ N.M ⟶ L.M) : Prop :=
  ∀ (i : Fin G.dim) (v : M.M) (w : N.M),
    L.dilate i (k (v ⊗ₜ[P] w)) = k (M.dilate i v ⊗ₜ[P] N.dilate i w)

/-- The rule is preserved by horizontal maps on the two inputs and the output. -/
private theorem respectsDilation_comp {M N L X Y Z : G.Connection}
    (a : M ⟶ X) (b : N ⟶ Y) (c : Z ⟶ L) {k : X.M ⊗ Y.M ⟶ Z.M}
    (hk : respectsDilation X Y Z k) :
    respectsDilation M N L (((V).map a ⊗ₘ (V).map b) ≫ k ≫ (V).map c) := by
  intro i v w
  change L.dilate i (c.linear (k (a.linear v ⊗ₜ[P] b.linear w))) =
    c.linear (k (a.linear (M.dilate i v) ⊗ₜ[P] b.linear (N.dilate i w)))
  rw [← dilate_natural c, hk i, dilate_natural a, dilate_natural b]

/-- For an equivalence into framed connections it suffices to give braided
comparisons on the underlying modules of image objects and check their dilations. -/
private theorem framedTransport {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (e : C ≌ G.Connection) [(e.functor ⋙ V).Braided]
    (h : ∀ X Y, respectsDilation (e.functor.obj X) (e.functor.obj Y)
      (e.functor.obj (X ⊗ Y)) (μ (e.functor ⋙ V) X Y)) :
    ∃ T : Site.Frame.TensorStructure G,
      letI := T.monoidal
      letI := T.symmetric
      Nonempty e.functor.Braided := by
  obtain ⟨m, s, hf, ⟨bi⟩⟩ := transportSymmetry e
  let := m
  let := s
  obtain ⟨b, hb⟩ := descendBraided e V
  let := b
  refine ⟨⟨m, s, b, ?_⟩, hf⟩
  intro M N
  obtain ⟨t, ht⟩ := hb M N
  dsimp only
  rw [ht]
  exact respectsDilation_comp (e.counitIso.inv.app M) (e.counitIso.inv.app N) t (h _ _)

end Dilation

/-- Paper: Complete Lemma I.3.4.2.3, p. 94, and Theorem 9.4.1, p. 28. The bridge is symmetric
monoidal: for some tensor structure of the framed category in the sense of `Sec8f`
(`Site.Frame.TensorStructure`), the bridge functor is braided monoidal. -/
theorem exists_toSite_braided (F : ZFrame d R) :
    ∃ T : Site.Frame.TensorStructure F.toSiteFrame,
      letI := T.monoidal
      letI := T.symmetric
      Nonempty (toSiteFunctor F).Braided := by
  have := toSiteFunctor_isEquivalence F
  let : ((toSiteFunctor F).asEquivalence.functor ⋙ F.toSiteFrame.forgetConnection).Braided :=
    underlyingBraided F
  exact framedTransport (toSiteFunctor F).asEquivalence
    (fun X Y i v w => act_tensor F X Y i v w)

end Sec9iTransport

/-- Paper: Complete Theorem I.3.4.2.1, p. 92, and Lemma 8.3.3, pp. 20–21. Every framed
smooth ring admits the specified tensor structure on its connections. -/
theorem nonempty_tensorStructure (G : Site.Frame) : Nonempty (Site.Frame.TensorStructure G) := by
  obtain ⟨F, hF⟩ := toSiteFrame_surjective G
  obtain ⟨T, -⟩ := exists_toSite_braided F
  rw [← hF]
  exact ⟨T⟩

/-- Paper: Complete §I.3.4.2, and §9.4, p. 28. Non-vacuity witness for the bridge: for the
identity frame of `ℤ[x]`, the image of the unit object has a nonzero operator. -/
theorem toSite_witness :
    (toSiteConnection (QObj.unit (ZFrame.polynomial 1))).D (0 : Fin 1) ≠ 0 :=
  qObj_witness.2

/-! ### Theorem 9.4.1 on the framed category of Theorem 8.3.1 -/

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. A canonical change of frame `𝒬_x(R) ≃ 𝒬_y(R)`,
transported along the bridges to the framed categories of Theorem 8.3.1. -/
def CanonicalFrameChange.toSite {d' : ℕ} {F : ZFrame d R} {F' : ZFrame d' R}
    (Φ : CanonicalFrameChange F F') :
    F.toSiteFrame.Connection ≌ F'.toSiteFrame.Connection :=
  (toSiteEquiv F).symm.trans (Φ.equiv.trans (toSiteEquiv F'))

section Sec9iBraidedInverse

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The inverse of a braided monoidal equivalence is braided. -/
private theorem sec9i_inverse_braided {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (e : C ≌ D) [e.functor.Braided] : Nonempty e.inverse.Braided := by
  let := e.inverseMonoidal
  refine ⟨{ toMonoidal := e.inverseMonoidal, braided := fun X Y => ?_ }⟩
  apply e.functor.map_injective
  rw [← cancel_mono (e.counitIso.hom.app (Y ⊗ X))]
  have hnat : e.functor.map (e.inverse.map (β_ X Y).hom) ≫ e.counitIso.hom.app (Y ⊗ X) =
      e.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom := e.counitIso.hom.naturality (β_ X Y).hom
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hnat,
    e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor_assoc,
    e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor, Functor.map_braiding,
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    BraidedCategory.braiding_naturality]

end Sec9iBraidedInverse

/-- Paper: ADII Theorem 9.4.1 (Conjecture 7.5 with quasi-nilpotent special fibre), p. 28, on the
framed category of Theorem 8.3.1. For two étale frames `x, y` of `R` there is a canonical
change of frame (`CanonicalFrameChange`), and its transport
`F.toSiteFrame.Connection ≌ F'.toSiteFrame.Connection` is braided monoidal for some tensor
structures of `Sec8f` on both sides. (Every `Site.Frame` is some `F.toSiteFrame`, by
`toSiteFrame_surjective`.)
Forward proof: `Masullo.ArithmeticDeformations.II.Sec9` (§9.5). -/
theorem exists_siteFrameChange {d' : ℕ} (F : ZFrame d R) (F' : ZFrame d' R) :
    ∃ (Φ : CanonicalFrameChange F F') (T : Site.Frame.TensorStructure F.toSiteFrame)
      (T' : Site.Frame.TensorStructure F'.toSiteFrame),
      letI := T.monoidal
      letI := T.symmetric
      letI := T'.monoidal
      letI := T'.symmetric
      Nonempty Φ.toSite.functor.Braided := by
  obtain ⟨Φ⟩ := exists_frameChange F F'
  obtain ⟨T, -⟩ := exists_toSite_braided F
  obtain ⟨T', -⟩ := exists_toSite_braided F'
  refine ⟨Φ, T, T', ?_⟩
  let := T.monoidal
  let := T.symmetric
  let := T'.monoidal
  let := T'.symmetric
  obtain ⟨b⟩ := toSite_braided F T
  obtain ⟨b'⟩ := toSite_braided F' T'
  let := b
  let := b'
  obtain ⟨bi⟩ := sec9i_inverse_braided (toSiteEquiv F)
  let := bi
  let := Φ.braided
  exact ⟨inferInstanceAs
    ((toSiteEquiv F).inverse ⋙ Φ.equiv.functor ⋙ (toSiteEquiv F').functor).Braided⟩

section Sec9iCocycle

variable {C₁ C₂ C₃ C₄ D₁ D₂ D₃ D₄ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Category C₄] [Category D₁] [Category D₂] [Category D₃] [Category D₄]

/-- Conjugating a composition isomorphism of functors by equivalences. -/
private def sec9i_conjIso (E₁ : C₁ ≌ D₁) (E₂ : C₂ ≌ D₂) (E₃ : C₃ ≌ D₃)
    {P₁₂ : C₁ ⥤ C₂} {P₂₃ : C₂ ⥤ C₃} {P₁₃ : C₁ ⥤ C₃} (c : P₁₂ ⋙ P₂₃ ≅ P₁₃) :
    (E₁.inverse ⋙ P₁₂ ⋙ E₂.functor) ⋙ (E₂.inverse ⋙ P₂₃ ⋙ E₃.functor) ≅
      E₁.inverse ⋙ P₁₃ ⋙ E₃.functor :=
  NatIso.ofComponents
    (fun X => E₃.functor.mapIso
      (P₂₃.mapIso (E₂.unitIso.symm.app (P₁₂.obj (E₁.inverse.obj X))) ≪≫
        c.app (E₁.inverse.obj X)))
    (fun {X Y} f => by
      show E₃.functor.map (P₂₃.map (E₂.inverse.map (E₂.functor.map
            (P₁₂.map (E₁.inverse.map f))))) ≫
          E₃.functor.map (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj Y))) ≫
            c.hom.app (E₁.inverse.obj Y)) =
        E₃.functor.map (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
            c.hom.app (E₁.inverse.obj X)) ≫
          E₃.functor.map (P₁₃.map (E₁.inverse.map f))
      have h1 : E₂.inverse.map (E₂.functor.map (P₁₂.map (E₁.inverse.map f))) ≫
            E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj Y)) =
          E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X)) ≫ P₁₂.map (E₁.inverse.map f) :=
        E₂.unitIso.inv.naturality (P₁₂.map (E₁.inverse.map f))
      have h2 : P₂₃.map (P₁₂.map (E₁.inverse.map f)) ≫ c.hom.app (E₁.inverse.obj Y) =
          c.hom.app (E₁.inverse.obj X) ≫ P₁₃.map (E₁.inverse.map f) :=
        c.hom.naturality (E₁.inverse.map f)
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      refine congrArg E₃.functor.map ?_
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h1,
        CategoryTheory.Functor.map_comp, Category.assoc, h2, Category.assoc])

/-- The conjugated composition isomorphisms inherit the cocycle identity. -/
private theorem sec9i_conjIso_cocycle (E₁ : C₁ ≌ D₁) (E₂ : C₂ ≌ D₂) (E₃ : C₃ ≌ D₃)
    (E₄ : C₄ ≌ D₄) {P₁₂ : C₁ ⥤ C₂} {P₂₃ : C₂ ⥤ C₃} {P₃₄ : C₃ ⥤ C₄} {P₁₃ : C₁ ⥤ C₃}
    {P₂₄ : C₂ ⥤ C₄} {P₁₄ : C₁ ⥤ C₄} (c₁₂₃ : P₁₂ ⋙ P₂₃ ≅ P₁₃) (c₁₃₄ : P₁₃ ⋙ P₃₄ ≅ P₁₄)
    (c₂₃₄ : P₂₃ ⋙ P₃₄ ≅ P₂₄) (c₁₂₄ : P₁₂ ⋙ P₂₄ ≅ P₁₄)
    (hc : ∀ Y, P₃₄.map (c₁₂₃.hom.app Y) ≫ c₁₃₄.hom.app Y =
      c₂₃₄.hom.app (P₁₂.obj Y) ≫ c₁₂₄.hom.app Y) (X : D₁) :
    (E₃.inverse ⋙ P₃₄ ⋙ E₄.functor).map ((sec9i_conjIso E₁ E₂ E₃ c₁₂₃).hom.app X) ≫
        (sec9i_conjIso E₁ E₃ E₄ c₁₃₄).hom.app X =
      (sec9i_conjIso E₂ E₃ E₄ c₂₃₄).hom.app ((E₁.inverse ⋙ P₁₂ ⋙ E₂.functor).obj X) ≫
        (sec9i_conjIso E₁ E₂ E₄ c₁₂₄).hom.app X := by
  show E₄.functor.map (P₃₄.map (E₃.inverse.map (E₃.functor.map
        (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₃.hom.app (E₁.inverse.obj X))))) ≫
      E₄.functor.map (P₃₄.map (E₃.unitIso.inv.app (P₁₃.obj (E₁.inverse.obj X))) ≫
        c₁₃₄.hom.app (E₁.inverse.obj X)) =
    E₄.functor.map (P₃₄.map (E₃.unitIso.inv.app (P₂₃.obj (E₂.inverse.obj (E₂.functor.obj
          (P₁₂.obj (E₁.inverse.obj X)))))) ≫
        c₂₃₄.hom.app (E₂.inverse.obj (E₂.functor.obj (P₁₂.obj (E₁.inverse.obj X))))) ≫
      E₄.functor.map (P₂₄.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
        c₁₂₄.hom.app (E₁.inverse.obj X))
  have h3 : E₃.inverse.map (E₃.functor.map
        (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₃.hom.app (E₁.inverse.obj X))) ≫
        E₃.unitIso.inv.app (P₁₃.obj (E₁.inverse.obj X)) =
      E₃.unitIso.inv.app (P₂₃.obj (E₂.inverse.obj (E₂.functor.obj
          (P₁₂.obj (E₁.inverse.obj X))))) ≫
        (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₃.hom.app (E₁.inverse.obj X)) :=
    E₃.unitIso.inv.naturality _
  have h4 : c₂₃₄.hom.app (E₂.inverse.obj (E₂.functor.obj (P₁₂.obj (E₁.inverse.obj X)))) ≫
        P₂₄.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₄.hom.app (E₁.inverse.obj X) =
      P₃₄.map (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X)))) ≫
        c₂₃₄.hom.app (P₁₂.obj (E₁.inverse.obj X)) ≫ c₁₂₄.hom.app (E₁.inverse.obj X) :=
    (c₂₃₄.hom.naturality_assoc (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) _).symm
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  refine congrArg E₄.functor.map ?_
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h3]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hc, h4]

end Sec9iCocycle

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, on the framed category of Theorem 8.3.1. For three frames
the transported canonical equivalences have natural composition isomorphisms
`c : Φ_{yz} ∘ Φ_{xy} ≅ Φ_{xz}` satisfying the associativity condition for four frames.
Forward proof: `Masullo.ArithmeticDeformations.II.Sec9` (§9.5, the triple-envelope
cocycle (9.5.1)). -/
theorem exists_siteFrameChange_cocycle (R : Type) [CommRing R] :
    ∃ (Φ : ∀ {d₁ d₂ : ℕ} (G₁ : ZFrame d₁ R) (G₂ : ZFrame d₂ R), CanonicalFrameChange G₁ G₂)
      (c : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        (Φ F₁ F₂).toSite.functor ⋙ (Φ F₂ F₃).toSite.functor ≅ (Φ F₁ F₃).toSite.functor),
      ∀ {d₁ d₂ d₃ d₄ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (F₄ : ZFrame d₄ R) (X : F₁.toSiteFrame.Connection),
        ((Φ F₃ F₄).toSite.functor.map ((c F₁ F₂ F₃).hom.app X) ≫ (c F₁ F₃ F₄).hom.app X :
          (Φ F₃ F₄).toSite.functor.obj
              ((Φ F₂ F₃).toSite.functor.obj ((Φ F₁ F₂).toSite.functor.obj X)) ⟶
            (Φ F₁ F₄).toSite.functor.obj X) =
          ((c F₂ F₃ F₄).hom.app ((Φ F₁ F₂).toSite.functor.obj X) ≫ (c F₁ F₂ F₄).hom.app X :
            (Φ F₃ F₄).toSite.functor.obj
                ((Φ F₂ F₃).toSite.functor.obj ((Φ F₁ F₂).toSite.functor.obj X)) ⟶
              (Φ F₁ F₄).toSite.functor.obj X) := by
  obtain ⟨Φ, c, -, -, -, hc⟩ := exists_frameChange_cocycle R
  exact ⟨@Φ, fun F₁ F₂ F₃ =>
      sec9i_conjIso (toSiteEquiv F₁) (toSiteEquiv F₂) (toSiteEquiv F₃) (c F₁ F₂ F₃),
    fun F₁ F₂ F₃ F₄ X =>
      sec9i_conjIso_cocycle (toSiteEquiv F₁) (toSiteEquiv F₂) (toSiteEquiv F₃) (toSiteEquiv F₄)
        (c F₁ F₂ F₃) (c F₁ F₃ F₄) (c F₂ F₃ F₄) (c F₁ F₂ F₄) (fun Y => hc F₁ F₂ F₃ F₄ Y) X⟩

end Masullo.ADII.Scholze
