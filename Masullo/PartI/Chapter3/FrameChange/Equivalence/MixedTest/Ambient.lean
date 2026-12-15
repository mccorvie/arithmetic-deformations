module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Envelope
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Ideal.Quotient.PowLift

/-! Complete, Part I, Chapter 3.

ADII §9.5, p. 29, Complete I.3.5.7, p. 111. The joint coefficient algebra
is the p-completed tensor product. Its two Frobenius lifts use separate frames.
-/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "P₀(" p "," R ")" => pc(p, R ⊗[ℤ] R)

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

namespace MixedTest

variable {B : Type} [CommRing B]

/-- Completeness at p of the coefficient completion, with its intrinsic ideal. -/
public theorem complete_p (p : ℕ) (R : Type) [CommRing R] :
    IsAdicComplete (pI(p, pc(p, R))) pc(p, R) := by
  have hm : (pI(p, R)).map (algebraMap R pc(p, R)) = pI(p, pc(p, R)) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← hm, IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

/-- The p-adic completion inherits regularity of p. -/
public theorem regular_p (p : ℕ) (hp : IsRegular (p : R)) : IsRegular (p : pc(p, R)) := by
  simpa only [map_natCast] using hp.adicCompletion

/-- The p-adic constants in a test are flat over the p-adic integers. -/
public theorem padic_flat (T : PDTest p) (f : ℤ_[p] →+* T.B) : f.Flat := by
  let := f.toAlgebra
  have : Module.IsTorsionFree ℤ_[p] T.B := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro x y hxy
    by_cases hx : x = 0
    · exact .inl hx
    have hr : IsRegular (f x) := by
      rw [PadicInt.unitCoeff_spec hx, map_mul, map_pow, map_natCast]
      exact ((PadicInt.unitCoeff hx).isUnit.map f).isRegular.mul (T.preg.pow _)
    change f x * y = 0 at hxy
    exact .inr (hr.left (hxy.trans (mul_zero _).symm))
  exact (inferInstance : Module.Flat ℤ_[p] T.B)

private theorem regular_int (R : Type) [CommRing R] [Module.Flat ℤ R] (p : ℕ) [Fact p.Prime] :
    IsRegular (p : R) := by
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht := Module.Flat.isSMulRegular_of_isRegular (M := R) (IsRegular.of_ne_zero hp)
  apply (Commute.isRegular_iff (Commute.all _)).mpr
  intro x y he
  apply ht
  simpa only [Algebra.smul_def, map_natCast] using he

private theorem flat_frame (F : ZFrame d R) : Module.Flat ℤ R := by
  let : Algebra (MvPolynomial (Fin d) ℤ) R := F.x.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
  exact Module.Flat.trans ℤ (MvPolynomial (Fin d) ℤ) R

/-- Regularity of the prime on each étale chart. -/
public theorem frame_regular (F : ZFrame d R) (p : ℕ) [Fact p.Prime] : IsRegular (p : R) := by
  have := flat_frame F
  exact regular_int R p

/-- Regularity of p on the completed joint ring. -/
public theorem joint_regular (F : ZFrame d R) (p : ℕ) [Fact p.Prime] :
    IsRegular (p : P₀(p, R)) := by
  have := flat_frame F
  have : Module.Flat ℤ (R ⊗[ℤ] R) := Module.Flat.trans ℤ R _
  exact regular_p p (regular_int _ p)

/-- First constant factor in the completed tensor product. -/
@[expose] public def first (p : ℕ) (R : Type) [CommRing R] : R →+* P₀(p, R) :=
  (algebraMap (R ⊗[ℤ] R) P₀(p, R)).comp Algebra.TensorProduct.includeLeftRingHom

/-- Second constant factor in the completed tensor product. -/
@[expose] public def second (p : ℕ) (R : Type) [CommRing R] : R →+* P₀(p, R) :=
  (algebraMap (R ⊗[ℤ] R) P₀(p, R)).comp Algebra.TensorProduct.includeRight.toRingHom

section Pair

variable (p : ℕ) [IsAdicComplete (pI(p, B)) B] (a b : R →+* B)

private def pair : R ⊗[ℤ] R →+* B :=
  (Algebra.TensorProduct.lift a.toIntAlgHom b.toIntAlgHom (fun _ _ => Commute.all _ _)).toRingHom

/-- Extend a pair of maps to the completed tensor product, in particular
multiplication when the maps coincide. -/
public def join : P₀(p, R) →+* B :=
  AdicCompletion.liftOfComplete (J := pI(p, B)) (pair a b)
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])

/-- The joint map restricts on the first factor to the given map. -/
public theorem join_first (x : R) : join p a b (first p R x) = a x := by
  rw [first, RingHom.comp_apply, join, AdicCompletion.liftOfComplete_algebraMap]
  change Algebra.TensorProduct.lift _ _ _ (x ⊗ₜ[ℤ] 1) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

/-- The joint map restricts on the second factor to the given map. -/
public theorem join_second (x : R) : join p a b (second p R x) = b x := by
  rw [second, RingHom.comp_apply, join, AdicCompletion.liftOfComplete_algebraMap]
  change Algebra.TensorProduct.lift _ _ _ ((1 : R) ⊗ₜ[ℤ] x) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

end Pair

/-- Maps on the completed joint algebra are determined by their two legs. -/
public theorem joint_ext (p : ℕ) [IsHausdorff (pI(p, B)) B] {f g : P₀(p, R) →+* B}
    (ha : ∀ x, f (first p R x) = g (first p R x))
    (hb : ∀ x, f (second p R x) = g (second p R x)) : f = g := by
  apply AdicCompletion.ringHom_ext (J := pI(p, B)) (Submodule.fg_span_singleton _)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  exact Algebra.TensorProduct.ringHom_ext (RingHom.ext ha) (RingHom.ext hb)

private theorem chart_lift (p : ℕ) [Fact p.Prime] [IsAdicComplete (pI(p, B)) B]
    (F : ZFrame d R) (a : R →+* B) :
    ∃ f : R →+* B, (∀ i, f (F.x (MvPolynomial.X i)) = a (F.x (MvPolynomial.X i)) ^ p) ∧
      ∀ x, Ideal.Quotient.mk (pI(p, B)) (f x) = Ideal.Quotient.mk _ (a x ^ p) := by
  let P := MvPolynomial (Fin d) ℤ
  let r := (Ideal.Quotient.powMk p (Ideal.mem_span_singleton_self (p : B))).comp a
  let b : P →+* B := (MvPolynomial.aeval fun i => a (F.x (MvPolynomial.X i)) ^ p).toRingHom
  let π := Ideal.Quotient.mk (pI(p, B))
  have he : π.comp b = r.comp F.x.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n
      rw [show (MvPolynomial.C n : P) = (n : P) from map_intCast MvPolynomial.C n,
        map_intCast, map_intCast]
    · intro i
      simp only [RingHom.comp_apply, b, r, π, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, Ideal.Quotient.powMk_apply]
  let : Algebra P R := F.x.toRingHom.toAlgebra
  let : Algebra P B := b.toAlgebra
  have : Algebra.Etale P R := F.etale
  let s : R →ₐ[P] B ⧸ pI(p, B) := { r with commutes' := fun z => (RingHom.congr_fun he z).symm }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete s
  refine ⟨f.toRingHom, fun i => (f.commutes (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ i),
    fun x => (AlgHom.congr_fun hf x).trans (Ideal.Quotient.powMk_apply _ _ _)⟩


/-- Paper: Complete §I.3.5.7. The two assignments on parameters give a single
δ-structure on the p-completed tensor product, without a compatibility
assumption on the two Frobenius lifts along multiplication. -/
public theorem joint_delta (F : ZFrame d R) (G : ZFrame e R) (p : ℕ) [Fact p.Prime] :
    ∃ _ : DeltaRing p P₀(p, R),
      (∀ i, DeltaRing.delta p (first p R (F.x (MvPolynomial.X i))) = 0) ∧
      (∀ i, DeltaRing.delta p (second p R (G.x (MvPolynomial.X i))) = 0) := by
  let A := P₀(p, R)
  have := complete_p p (R ⊗[ℤ] R)
  obtain ⟨f, hf, hf₀⟩ := chart_lift p F (first p R)
  obtain ⟨g, hg, hg₀⟩ := chart_lift p G (second p R)
  let φ := join p f g
  let π := Ideal.Quotient.mk (pI(p, A))
  let ψ := Ideal.Quotient.powMk p (Ideal.mem_span_singleton_self (p : A))
  have hπ : IsHausdorff (pI(p, A ⧸ pI(p, A))) (A ⧸ pI(p, A)) := by
    have hzero : (p : A ⧸ pI(p, A)) = 0 := by
      rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    rw [hzero, Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  have hφ : π.comp φ = ψ := by
    apply joint_ext p
    · intro x
      rw [RingHom.comp_apply, show φ (first p R x) = f x from join_first p f g x]
      exact (hf₀ x).trans (Ideal.Quotient.powMk_apply _ _ _).symm
    · intro x
      rw [RingHom.comp_apply, show φ (second p R x) = g x from join_second p f g x]
      exact (hg₀ x).trans (Ideal.Quotient.powMk_apply _ _ _).symm
  have hl : DeltaRing.IsFrobeniusLift p φ := (DeltaRing.isFrobeniusLift_iff_mk_eq _).mpr
    fun x => (RingHom.congr_fun hφ x).trans (Ideal.Quotient.powMk_apply _ _ _)
  have hp := joint_regular F p
  let δ := DeltaRing.ofFrobeniusLift hp φ hl
  have hz (x : A) (he : φ x = x ^ p) : DeltaRing.delta p x = 0 := by
    apply hp.left
    exact (DeltaRing.natCast_mul_delta_ofFrobeniusLift hp φ hl x).trans
      ((sub_eq_zero.mpr he).trans (mul_zero _).symm)
  exact ⟨δ, fun i => hz _ ((join_first p f g _).trans (hf i)),
    fun i => hz _ ((join_second p f g _).trans (hg i))⟩

private theorem frob_ext (F : ZFrame d R) [IsHausdorff (pI(p, B)) B]
    {a f g : R →+* B} (hf : ∀ x, (p : B) ∣ f x - a x ^ p)
    (hg : ∀ x, (p : B) ∣ g x - a x ^ p)
    (ht : ∀ i, f (F.x (MvPolynomial.X i)) = g (F.x (MvPolynomial.X i))) : f = g := by
  let P := MvPolynomial (Fin d) ℤ
  have he : f.comp F.x.toRingHom = g.comp F.x.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) ht
    rw [show (MvPolynomial.C n : P) = (n : P) from map_intCast MvPolynomial.C n,
      map_intCast, map_intCast]
  let : Algebra P R := F.x.toRingHom.toAlgebra
  let : Algebra P B := (g.comp F.x.toRingHom).toAlgebra
  have : Algebra.Etale P R := F.etale
  let u : R →ₐ[P] B := { f with commutes' := RingHom.congr_fun he }
  let v : R →ₐ[P] B := { g with commutes' := fun _ => rfl }
  have hsep : (⨅ n : ℕ, pI(p, B) ^ n) = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsHausdorff.iInf_pow_smul (I := pI(p, B)) (M := B) inferInstance)
  have huv : u = v := Algebra.FormallyUnramified.ext_of_iInf _ hsep fun x => by
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    change (p : B) ∣ f x - g x
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hf x) (hg x)
  exact congrArg AlgHom.toRingHom huv

private theorem on_frame {A : Type} [CommRing A] [DeltaRing p A] [DeltaRing p B]
    [IsHausdorff (pI(p, B)) B] (F : ZFrame d R) (a : R →+* A) (f : A →+* B)
    (ha : ∀ i, DeltaRing.delta p (a (F.x (MvPolynomial.X i))) = 0)
    (hf : ∀ i, DeltaRing.delta p (f (a (F.x (MvPolynomial.X i)))) = 0) :
    ∀ x, f (DeltaRing.frobenius p A (a x)) = DeltaRing.frobenius p B (f (a x)) := by
  refine RingHom.congr_fun (frob_ext (p := p) (a := f.comp a)
    (f := (f.comp (DeltaRing.frobenius p A)).comp a)
    (g := (DeltaRing.frobenius p B).comp (f.comp a)) F ?_ ?_ ?_)
  · intro x
    have hd := map_dvd f ((DeltaRing.isFrobeniusLift_frobenius (p := p) (A := A)).dvd_sub_pow (a x))
    simpa only [map_natCast, map_sub, map_pow, RingHom.comp_apply] using hd
  · exact fun x => (DeltaRing.isFrobeniusLift_frobenius (p := p) (A := B)).dvd_sub_pow _
  · intro i
    simp only [RingHom.comp_apply, DeltaRing.frobenius_apply_of_delta_eq_zero (ha i),
      DeltaRing.frobenius_apply_of_delta_eq_zero (hf i), map_pow]

/-- The test topology also gives completeness for p alone. -/
public theorem test_complete_p (T : PDTest p) : IsAdicComplete (pI(p, T.B)) T.B := by
  have := T.complete
  exact IsAdicComplete.span_singleton_of_mem (I := Ideal.span {(p : T.B), T.q - 1})
    (Ideal.subset_span (Set.mem_insert _ _))

/-- Every endpoint pair defines a δ-map on the joint coefficient ring. -/
public theorem joint_isDeltaMap [DeltaRing p P₀(p, R)] (F : ZFrame d R) (G : ZFrame e R)
    (hF : ∀ i, DeltaRing.delta p (first p R (F.x (MvPolynomial.X i))) = 0)
    (hG : ∀ i, DeltaRing.delta p (second p R (G.x (MvPolynomial.X i))) = 0)
    {T : PDTest p} {a b : Ah(R) →+* T.B} (c : Endpoints T F G a b) :
    letI := test_complete_p T
    DeltaRing.IsDeltaMap p (join p (a.comp (constIncl R)) (b.comp (constIncl R))) := by
  have := test_complete_p T
  rw [DeltaRing.isDeltaMap_iff_comp_frobenius T.preg]
  apply joint_ext p
  · apply on_frame F _ _ hF
    intro i
    rw [join_first, RingHom.comp_apply]
    have he : F.lift.t i = constIncl R (F.x (MvPolynomial.X i)) := by
      rw [EtaleFrame.t, F.lift_g_X]
      rfl
    rw [← he]
    exact c.x i
  · apply on_frame G _ _ hG
    intro i
    rw [join_second, RingHom.comp_apply]
    have he : G.lift.t i = constIncl R (G.x (MvPolynomial.X i)) := by
      rw [EtaleFrame.t, G.lift_g_X]
      rfl
    rw [← he]
    exact c.y i

end MixedTest
end Masullo.ADII.Scholze
