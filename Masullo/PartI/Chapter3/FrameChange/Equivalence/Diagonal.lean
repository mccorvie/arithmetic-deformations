module

public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition
import StacksFrontier.RingTheory.AdicCompletion.MapOfPowLe
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Coprime.Lemmas
import StacksFrontier.RingTheory.AdicCompletion.Basic
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian

/-! Complete, Part I, Chapter 3.

ADII v1, §§9.4–9.5. For a repeated frame, use its own completed lift as a
diagonal test. The evaluation factors through the integral lattice at every precision. -/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))
local notation "pIdeal(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "phIdeal(" p "," A ")" => Ideal.span {((p : ℕ) : A), algebraMap S A h}
local notation "P[" d "]" => MvPolynomial (Fin d) S

section Frobenius

variable {d p : ℕ} [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]

/-- Reduction of Frobenius, including the case of a zero quotient. -/
private def sec9h_modFrob (p : ℕ) [Fact p.Prime] (B : Type) [CommRing B] :
    B →+* B ⧸ pIdeal(p, B) where
  toFun x := Ideal.Quotient.mk _ (x ^ p)
  map_one' := by rw [one_pow, map_one]
  map_zero' := by rw [zero_pow (Fact.out : p.Prime).ne_zero, map_zero]
  map_mul' x y := by rw [mul_pow, map_mul]
  map_add' x y := by
    rw [← map_add]
    apply Eq.symm
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨_, (DeltaRing.natCast_mul_addCorrection (p := p) x y).symm⟩

variable [Algebra S A]

/-- Lift the toric assignment along the étale chart into a p-complete target. -/
private theorem sec9h_frob_on_chart (E : EtaleFrame d A) (a : A →+* B)
    (p : ℕ) [Fact p.Prime] [IsAdicComplete (pIdeal(p, B)) B] :
    ∃ f : A →+* B, (∀ x, Ideal.Quotient.mk (pIdeal(p, B)) (f x) = sec9h_modFrob p B (a x)) ∧
      f (algebraMap S A Polynomial.X) = a (algebraMap S A Polynomial.X) ^ p ∧
      ∀ i, f (E.g (MvPolynomial.X i)) = a (E.g (MvPolynomial.X i)) ^ p := by
  let q := algebraMap S A Polynomial.X
  let c : S →+* B := (Polynomial.aeval (a q ^ p)).toRingHom
  let t (i : Fin d) := E.g (MvPolynomial.X i)
  let b : P[d] →+* B := MvPolynomial.eval₂Hom c fun i => a (t i) ^ p
  let I := pIdeal(p, B)
  let π := Ideal.Quotient.mk I
  let r := (sec9h_modFrob p B).comp a
  have hc : π.comp c = r.comp (algebraMap S A) := by
    apply Polynomial.ringHom_ext
    · intro z
      rw [show (Polynomial.C z : S) = (z : S) from map_intCast Polynomial.C z,
        map_intCast, map_intCast]
    · change π (Polynomial.aeval (a q ^ p) Polynomial.X) = _
      rw [Polynomial.aeval_X]
      rfl
  have hb : π.comp b = r.comp E.g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change π (MvPolynomial.eval₂Hom c _ (MvPolynomial.C z)) = r (E.g (algebraMap S P[d] z))
      rw [MvPolynomial.eval₂Hom_C, E.g.commutes]
      exact RingHom.congr_fun hc z
    · intro i
      change π (MvPolynomial.eval₂Hom c _ (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval₂Hom_X']
      rfl
  let : Algebra P[d] A := E.g.toRingHom.toAlgebra
  let : Algebra P[d] B := b.toAlgebra
  have : Algebra.Etale P[d] A := E.etale
  let s : A →ₐ[P[d]] B ⧸ I := { r with commutes' := fun z => (RingHom.congr_fun hb z).symm }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete s
  refine ⟨f.toRingHom, AlgHom.congr_fun hf, ?_, fun i => (f.commutes (MvPolynomial.X i)).trans
    (MvPolynomial.eval₂Hom_X' _ _ i)⟩
  have he : f (E.g (algebraMap S P[d] Polynomial.X)) = b (MvPolynomial.C Polynomial.X) :=
    f.commutes _
  rw [E.g.commutes, show b (MvPolynomial.C Polynomial.X) = c Polynomial.X from
    MvPolynomial.eval₂Hom_C _ _ _] at he
  exact he.trans (Polynomial.aeval_X _)

private theorem sec9h_closed {B : Type} [CommRing B] [IsNoetherianRing B]
    (I J : Ideal B) [IsAdicComplete I B] :
    (⨅ n : ℕ, J ⊔ I ^ n) = J := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun _ => le_sup_left)
  have hm : J.mkQ x ∈ ⨅ n : ℕ, I ^ n • (⊤ : Submodule B (B ⧸ J)) := by
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx n)
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr hy, zero_add]
    apply Submodule.smul_top_le_comap_smul_top (I ^ n) J.mkQ
    rwa [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [Ideal.iInf_pow_smul_eq_bot_of_le_jacobson I (IsAdicComplete.le_jacobson I)] at hm
  exact (Submodule.Quotient.mk_eq_zero J).mp hm

/-- Frobenius on the completed chart with the prescribed toric coordinates. -/
public theorem sec9h_frob_complete [IsNoetherianRing A] (E : EtaleFrame d A)
    (p : ℕ) [Fact p.Prime] :
    let I := phIdeal(p, A)
    let B := AdicCompletion I A
    let a := algebraMap A B
    ∃ f : B →+* B, DeltaRing.IsFrobeniusLift p f ∧
      f (a (algebraMap S A Polynomial.X)) = a (algebraMap S A Polynomial.X) ^ p ∧
      ∀ i, f (a (E.g (MvPolynomial.X i))) = a (E.g (MvPolynomial.X i)) ^ p := by
  intro I B a
  let J := I.map a
  have ⟨hnoeth, hcomplete⟩ := completion_noetherian A I inferInstance I.fg_of_isNoetherianRing
  have hp : pIdeal(p, B) ≤ J := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [← map_natCast a p]
    exact Ideal.mem_map_of_mem a (Ideal.subset_span (Set.mem_insert _ _))
  have : IsAdicComplete (pIdeal(p, B)) B :=
    isAdicComplete_of_le_of_fg_of_isAdicComplete hp hcomplete (Submodule.fg_span_singleton _)
  obtain ⟨g, hg, hgq, hgt⟩ := sec9h_frob_on_chart E a p
  have hmap : I.map g.toIntAlgHom ≤ J := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro x (rfl | hx)
    · change g (p : A) ∈ J
      rw [map_natCast]
      exact hp (Ideal.mem_span_singleton_self _)
    · obtain rfl := Set.mem_singleton_iff.mp hx
      have hh : a (algebraMap S A h) ∈ J :=
        Ideal.mem_map_of_mem a (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      change g (algebraMap S A h) ∈ J
      simp only [show h = (Polynomial.X : S) - 1 from rfl, map_sub, map_one, hgq] at hh ⊢
      rw [← QCrys.qInteger_mul_sub_one]
      exact Ideal.mul_mem_left _ _ hh
  obtain ⟨f, hf⟩ := AdicCompletion.exists_algHom_of_isAdicComplete I J g.toIntAlgHom hmap
  have he (x : A) : f (a x) = g x := hf x
  refine ⟨f.toRingHom, ?_, (he _).trans hgq, fun i => (he _).trans (hgt i)⟩
  let π := Ideal.Quotient.mk (pIdeal(p, B))
  have : IsHausdorff (J.map π) (B ⧸ pIdeal(p, B)) :=
    IsHausdorff.map_algebraMap_iff.mpr
      (IsHausdorff.of_le_jacobson J _ (IsAdicComplete.le_jacobson J))
  have heq := AdicCompletion.algHom_ext_of_isHausdorff I I.fg_of_isNoetherianRing
    (J.map π) (π.comp f.toRingHom).toIntAlgHom (sec9h_modFrob p B).toIntAlgHom
    (fun x => (congrArg π (he x)).trans (hg x)) (fun x hx => by
      apply Ideal.mem_map_of_mem π
      change f (a x) ∈ J
      rw [he]
      exact hmap (Ideal.mem_map_of_mem _ hx))
  exact (DeltaRing.isFrobeniusLift_iff_mk_eq _).mpr (AlgHom.congr_fun heq)

end Frobenius

section Test

variable {d p : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra S A]

/-- An étale polynomial chart over the deformation line is noetherian. -/
public theorem sec9h_chart_noetherian (E : EtaleFrame d A) : IsNoetherianRing A := by
  let : Algebra P[d] A := E.g.toRingHom.toAlgebra
  have : Algebra.Etale P[d] A := E.etale
  exact Algebra.FiniteType.isNoetherianRing P[d] A

/-- Regularity of scalars survives the étale chart and its adic completion. -/
private theorem sec9h_regular (E : EtaleFrame d A) (I : Ideal A) {s : S} (hs : s ≠ 0) :
    IsRegular (algebraMap A (AdicCompletion I A) (algebraMap S A s)) := by
  let : Algebra P[d] A := E.g.toRingHom.toAlgebra
  have : Algebra.Etale P[d] A := E.etale
  have : IsNoetherianRing A := sec9h_chart_noetherian E
  have hp : algebraMap S P[d] s ≠ 0 :=
    fun h0 => hs (MvPolynomial.C_injective (Fin d) S (h0.trans (map_zero (algebraMap S P[d])).symm))
  have hr := Module.Flat.isSMulRegular_of_isRegular (M := A) (IsRegular.of_ne_zero hp)
  change IsLeftRegular (E.g (algebraMap S P[d] s)) at hr
  rw [E.g.commutes] at hr
  have hA : IsRegular (algebraMap S A s) := (Commute.isRegular_iff (Commute.all _)).mpr hr
  apply (Commute.isRegular_iff (Commute.all _)).mpr
  exact Module.Flat.isSMulRegular_of_isRegular (M := AdicCompletion I A) hA

/-- Stability of the base ideal under the q-divided power in a toric δ-ring. -/
private theorem sec9h_gamma_base [Fact p.Prime] [DeltaRing p B] {q : B}
    (hq : DeltaRing.delta p q = 0) (hr : IsRegular (QCrys.qInteger q p))
    (z : B) (hz : z ∈ Ideal.span {q - 1}) :
    QCrys.gamma p q z ∈ Ideal.span {q - 1} := by
  have hmem := Ideal.mem_span_singleton_self (q - 1)
  have hd : DeltaRing.delta p (q - 1) ∈ Ideal.span {q - 1} := by
    have he := DeltaRing.delta_add (p := p) (q - 1) 1
    rw [sub_add_cancel, hq, DeltaRing.delta_one, add_zero] at he
    rw [eq_neg_of_add_eq_zero_left he.symm]
    exact neg_mem (DeltaRing.addCorrection_mem_of_mem_left _ hmem)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [QCrys.gamma_mul hr b (QCrys.sub_one_mem_frobeniusPreimageIdeal hq),
    QCrys.gamma_sub_one hq hr]
  exact sub_mem (Ideal.mul_mem_left _ _ (sub_mem hmem hd))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hmem p (Fact.out : p.Prime).pos))

end Test

section Diagonal

variable {d : ℕ} {A : Type} [CommRing A] [Algebra S A]

/-- The map to the integral lattice is continuous since the m-th power of h is zero
there. Use the same exponent for comparison of the two maps out of the h-completion. -/
private theorem sec9h_to_lattice (p m : ℕ) :
    let I := phIdeal(p, A)
    let B := AdicCompletion I A
    let M := hat(A) ⧸ (hIdeal(hat(A))) ^ m
    let L := AdicCompletion (pIdeal(p, M)) M
    ∃ (a : hat(A) →+* B) (g : B →+* L),
      (∀ x : A, a (algebraMap A _ x) = algebraMap A B x) ∧
      g.comp a = (algebraMap M L).comp (Ideal.Quotient.mk _) := by
  intro I B M L
  let J := pIdeal(p, M)
  let π : hat(A) →ₐ[A] M := Ideal.Quotient.mkₐ A _
  let f := (IsScalarTower.toAlgHom A A (hat(A)))
  let r := π.comp f
  have hh : (hIdeal(A)).map r ^ m = ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow (r _)]
    have hr : r (algebraMap S A h) = Ideal.Quotient.mk ((hIdeal(hat(A))) ^ m)
        (algebraMap S hat(A) h) := by
      exact congrArg π (IsScalarTower.algebraMap_apply S A hat(A) h).symm
    rw [hr, ← map_pow, Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  have hI : I = pIdeal(p, A) ⊔ hIdeal(A) := Ideal.span_insert _ _
  have hpow : (I ^ (1 + m)).map r ≤ J := by
    rw [Ideal.map_pow, hI, Ideal.map_sup]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans ?_
    rw [pow_one, hh, sup_bot_eq, Ideal.map_span, Set.image_singleton, map_natCast]
  have hsmall : (hIdeal(A) ^ 1).map (AlgHom.id A A) ≤ I := by
    rw [pow_one, Ideal.map_span, Set.image_singleton, AlgHom.id_apply, hI]
    exact le_sup_right
  let a := AdicCompletion.algHomOfMapPowLe A (AlgHom.id A A) hsmall
  let g := AdicCompletion.algHomOfMapPowLe A r hpow
  have ha (x : A) : a (algebraMap A _ x) = algebraMap A B x :=
    AdicCompletion.algHomOfMapPowLe_algebraMap _ _ _ x
  refine ⟨a.toRingHom, g.toRingHom, ha, ?_⟩
  let l : hat(A) →ₐ[A] L := (IsScalarTower.toAlgHom A M L).comp π
  have heq : g.comp a = l := by
    apply AdicCompletion.algHom_ext_of_of A _ (Submodule.fg_span_singleton _) J r
      ((Ideal.map_mono (Ideal.pow_right_mono (le_sup_right.trans hI.ge) _)).trans hpow)
    · intro x
      change g (a (algebraMap A _ x)) = _
      rw [ha]
      exact AdicCompletion.algHomOfMapPowLe_algebraMap _ _ _ x
    · intro x
      rfl
  exact RingHom.ext (AlgHom.congr_fun heq)

/-- The two regular elements on the completed chart. -/
public theorem sec9h_test_regular (E : EtaleFrame d A) (p : ℕ) [Fact p.Prime] :
    let B := AdicCompletion (phIdeal(p, A)) A
    IsRegular (p : B) ∧
      IsRegular (QCrys.qInteger (algebraMap A B (algebraMap S A Polynomial.X)) p) := by
  intro B
  have hp := (Fact.out : p.Prime).ne_zero
  constructor
  · simpa only [map_natCast] using sec9h_regular E (phIdeal(p, A)) (Nat.cast_ne_zero.mpr hp)
  · rw [← QCrys.map_qInteger, ← QCrys.map_qInteger]
    apply sec9h_regular E
    rw [QCrys.qInteger_eq_sum]
    exact (Polynomial.monic_geom_sum_X hp).ne_zero

/-- The frame lift, completed at (p,h), supplies the repeated toric point and an
integral map to the p-completion of every precision quotient. -/
private theorem sec9h_integral_test {R : Type} [CommRing R] (F : ZFrame d R) (p : ℕ) [Fact p.Prime] (m : ℕ) :
    let L := AdicCompletion (pIdeal(p, Am(R, m))) Am(R, m)
    ∃ (T : PDTest p) (a : Ah(R) →+* T.B) (g : T.B →+* L),
      Endpoints T F F a a ∧ g.comp a = (algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _) := by
  intro L
  let D := S ⊗[ℤ] R
  let I := phIdeal(p, D)
  let B := AdicCompletion I D
  let ι := algebraMap D B
  let q := ι (algebraMap S D Polynomial.X)
  have : IsNoetherianRing D := sec9h_chart_noetherian F.lift
  have ⟨hnoeth, hc⟩ := completion_noetherian D I inferInstance I.fg_of_isNoetherianRing
  have hI : I.map ι = Ideal.span {(p : B), q - 1} := by
    simp only [I, q, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
      show h = (Polynomial.X : S) - 1 from rfl, map_sub, map_one]
  have hcomp : IsAdicComplete (Ideal.span {(p : B), q - 1}) B := hI ▸ hc
  obtain ⟨hp, hr⟩ := sec9h_test_regular F.lift p
  obtain ⟨f, hf, hfq, hft⟩ := sec9h_frob_complete F.lift p
  let : DeltaRing p B := DeltaRing.ofFrobeniusLift hp f hf
  have hδ (x : B) (hx : f x = x ^ p) : DeltaRing.delta p x = 0 := by
    apply hp.left
    beta_reduce
    rw [mul_zero]
    exact (DeltaRing.natCast_mul_delta_ofFrobeniusLift hp f hf x).trans (sub_eq_zero.mpr hx)
  have hq : DeltaRing.delta p q = 0 := hδ q hfq
  let T : PDTest p :=
    { B := B
      q := q
      J := Ideal.span {q - 1}
      toric := hq
      base := Ideal.mem_span_singleton_self _
      complete := hcomp
      closed := sec9h_closed _ _
      preg := hp
      regular := hr
      pre := (Ideal.span_singleton_le_iff_mem _).mpr (QCrys.sub_one_mem_frobeniusPreimageIdeal hq)
      gamma := sec9h_gamma_base hq hr }
  obtain ⟨a, g, ha, hg⟩ := sec9h_to_lattice (A := D) p m
  have haq : a (algebraMap S Ah(R) Polynomial.X) = q := by
    rw [IsScalarTower.algebraMap_apply S D Ah(R)]
    exact ha _
  have hat (i : Fin d) : DeltaRing.delta p (a (F.lift.t i)) = 0 := by
    rw [EtaleFrame.t, ha]
    exact hδ _ (hft i)
  exact ⟨T, a, g, ⟨haq, haq, fun r => by rw [sub_self]; exact Ideal.zero_mem _, hat, hat⟩, hg⟩

end Diagonal

section Rationalization

/-- Every nonzero integer is a unit after inverting p in a p-complete ring. -/
private theorem sec9h_isUnit_nat {B : Type} [CommRing B] (p : ℕ) [Fact p.Prime]
    [IsAdicComplete (pIdeal(p, B)) B] (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : Localization.Away (p : B)) := by
  let C := Localization.Away (p : B)
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact (hn rfl).elim
  | prime_pow l k hl =>
    rw [Nat.cast_pow]
    apply IsUnit.pow
    rw [← map_natCast (algebraMap B C)]
    by_cases he : l = p
    · subst l
      exact IsLocalization.Away.algebraMap_isUnit _
    have hcop := (Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes hl (Fact.out : p.Prime)).mpr he)).map (Int.castRingHom B)
    simp only [map_natCast] at hcop
    obtain ⟨u, v, huv⟩ := hcop
    apply IsUnit.map
    apply isUnit_of_mul_isUnit_right (x := u)
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [show u * (l : B) - 1 = -(v * (p : B)) by linear_combination huv]
    exact (IsAdicComplete.le_jacobson (pIdeal(p, B)))
      (neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  | coprime a b ha hb _ ia ib =>
    rw [Nat.cast_mul]
    exact (ia (by omega)).mul (ib (by omega))

private theorem sec9h_lift_away {A M C : Type} [CommRing A] [CommRing M] [CommRing C]
    (π : A →+* M) (r : M →+* C) (n : ℕ) (hu : IsUnit (n : C)) :
    ∃ k : Localization.Away (n : M) →+* C,
      k.comp ((algebraMap M (Localization.Away (n : M))).comp π) = r.comp π := by
  have h : IsUnit (r (n : M)) := by rwa [map_natCast]
  refine ⟨IsLocalization.Away.lift (n : M) h, RingHom.ext fun x => ?_⟩
  exact IsLocalization.Away.lift_eq («S» := Localization.Away (n : M)) (n : M) h (π x)

private theorem sec9h_precision_to_overlap {A M : Type} [CommRing A] [CommRing M]
    (π : A →+* M) (p : ℕ) [Fact p.Prime] (m : ℕ) :
    let L := AdicCompletion (pIdeal(p, M)) M
    let C := Localization.Away (p : L)
    let N := ((m + 1).factorial : M)
    ∃ k : Localization.Away N →+* C,
      k.comp ((algebraMap M (Localization.Away N)).comp π) =
        (algebraMap L C).comp ((algebraMap M L).comp π) := by
  intro L C N
  have hc : IsAdicComplete (pIdeal(p, L)) L := by
    have hm : (pIdeal(p, M)).map (algebraMap M L) = pIdeal(p, L) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [← hm, IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  let r := (algebraMap L C).comp (algebraMap M L)
  exact sec9h_lift_away π r (m + 1).factorial
    (sec9h_isUnit_nat (B := L) p _ (Nat.factorial_ne_zero _))

end Rationalization

/-- Paper: Complete proof of Theorem I.3.5.6.1, p. 110, (I.3.5.7.5)–(I.3.5.7.7). In a repeated frame
the same toric evaluation can be used for both endpoints, and its map to the overlap
has denominator bound zero. -/
public theorem exists_self_diagonal_test {d : ℕ} {R : Type} [CommRing R]
    (F : ZFrame d R) (p : ℕ) [Fact p.Prime] (m : ℕ) :
    let L := AdicCompletion (pIdeal(p, Am(R, m))) Am(R, m)
    let C := Localization.Away (p : L)
    let ι := algebraMap L C
    let r := ι.comp ((algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _))
    ∃ (T : PDTest p) (a : Ah(R) →+* T.B) (_ : Endpoints T F F a a)
      (g : T.B →+* C) (k : Bm(R, m) →+* C),
      g.comp a = r ∧ k.comp (precMap R m) = r ∧ ∀ z, ∃ y, g z = ι y := by
  intro L C ι r
  obtain ⟨T, a, l, c, hl⟩ := sec9h_integral_test F p m
  obtain ⟨k, hk⟩ := sec9h_precision_to_overlap
    (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m)) p m
  exact ⟨T, a, c, ι.comp l, k, congrArg ι.comp hl, hk, fun z => ⟨l z, rfl⟩⟩

section EndpointEquality

variable {d p : ℕ} [Fact p.Prime]

/-- A test ideal is in the Jacobson radical, since every p-th power from the
ideal vanishes modulo (p,q-1). -/
private theorem sec9h_test_jacobson (T : PDTest p) : T.J ≤ Ring.jacobson T.B := by
  let I := Ideal.span {(p : T.B), T.q - 1}
  have : IsAdicComplete I T.B := T.complete
  have hp : (p : T.B) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hq : QCrys.qInteger T.q p ∈ I := by
    let π := Ideal.Quotient.mk I
    have he : π T.q = 1 := by
      rw [← map_one π, Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [← Ideal.Quotient.eq_zero_iff_mem, QCrys.map_qInteger, he, QCrys.qInteger_one_left,
      ← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  intro x hx
  have hf : DeltaRing.frobenius p T.B x ∈ I := by
    obtain ⟨z, hz⟩ := QCrys.mem_frobeniusPreimageIdeal.mp (T.pre hx)
    rw [hz]
    exact Ideal.mul_mem_right _ _ hq
  rw [DeltaRing.frobenius_apply] at hf
  have hpow : x ^ p ∈ I := by
    simpa only [add_sub_cancel_right] using I.sub_mem hf
      (I.mul_mem_right (DeltaRing.delta p x) hp)
  have hr : (Ring.jacobson T.B).IsRadical := by
    rw [← Ideal.jacobson_bot]
    exact Ideal.isRadical_jacobson _
  exact hr ⟨p, IsAdicComplete.le_jacobson I hpow⟩

open Algebra.FormallyUnramified in
/-- Étale points agreeing over the parameter algebra and modulo the Jacobson radical coincide. -/
public theorem sec9h_etale_ext {P A B : Type} [CommRing P] [CommRing A] [CommRing B]
    (e : P →+* A) (he : e.Etale) (a b : A →+* B) (hab : a.comp e = b.comp e)
    (hJ : ∀ x, a x - b x ∈ Ring.jacobson B) : a = b := by
  let : Algebra P A := e.toAlgebra
  let : Algebra P B := (a.comp e).toAlgebra
  have : Algebra.Etale P A := he
  let f : A →ₐ[P] B := { a with commutes' := fun _ => rfl }
  let g : A →ₐ[P] B := { b with commutes' := fun x => (RingHom.congr_fun hab x).symm }
  have hu : IsUnit (equalizerIdempotent f g) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [← neg_sub, neg_mem_iff, ← Ideal.span_singleton_le_iff_mem, span_equalizerIdempotent_one_sub_eq,
      Ideal.span_le, Set.range_subset_iff]
    exact hJ
  have hfg : f = g := equalizerIdempotent_eq_one_iff.mp
    ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp (isIdempotentElem_equalizerIdempotent f g))
  exact RingHom.ext (AlgHom.congr_fun hfg)

/-- A repeated-frame pair is determined by its coordinates. This uses the
q-PD condition even when the test is not Noetherian. -/
public theorem Endpoints.eq_of_coordinates {R : Type} [CommRing R] {F : ZFrame d R}
    {T : PDTest p} {a b : Ah(R) →+* T.B} (c : Endpoints T F F a b)
    (hx : ∀ i, a (F.lift.t i) = b (F.lift.t i)) : a = b := by
  let A := S ⊗[ℤ] R
  let ι := algebraMap A Ah(R)
  let I := Ideal.span {(p : T.B), T.q - 1}
  have : IsAdicComplete I T.B := T.complete
  have hq : a.comp (algebraMap S Ah(R)) = b.comp (algebraMap S Ah(R)) := by
    apply Polynomial.ringHom_ext
    · intro n
      rw [show (Polynomial.C n : S) = (n : S) from map_intCast Polynomial.C n,
        map_intCast, map_intCast]
    · exact c.first.trans c.second.symm
  have hg : (a.comp ι).comp F.lift.g.toRingHom = (b.comp ι).comp F.lift.g.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) hx
    change a (algebraMap A Ah(R) (F.lift.g (algebraMap S (MvPolynomial (Fin d) S) s))) =
      b (algebraMap A Ah(R) (F.lift.g (algebraMap S (MvPolynomial (Fin d) S) s)))
    rw [F.lift.g.commutes, ← IsScalarTower.algebraMap_apply]
    exact RingHom.congr_fun hq s
  have hbase := sec9h_etale_ext _ F.lift.etale _ _ hg
    (fun y => sec9h_test_jacobson T (c.agree (ι y)))
  apply RingHom.ext
  refine AlgHom.congr_fun (φ₁ := a.toIntAlgHom) (φ₂ := b.toIntAlgHom) ?_
  apply AdicCompletion.algHom_ext_of_isHausdorff _ (Submodule.fg_span_singleton _) I
    _ _ (RingHom.congr_fun hbase)
  intro x hxx
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hxx
  change a (algebraMap A Ah(R) (z * algebraMap S A h)) ∈ I
  rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply]
  apply Ideal.mul_mem_left
  change a (algebraMap S Ah(R) (Polynomial.X - 1)) ∈ I
  rw [map_sub, map_one, map_sub, map_one, c.first]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

end EndpointEquality

end Masullo.ADII.Scholze
