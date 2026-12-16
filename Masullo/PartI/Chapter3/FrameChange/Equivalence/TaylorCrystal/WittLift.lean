module

public import TauCeti.RingTheory.DeltaRing.Basic
public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.RingTheory.WittVector.Ramified.PTypical

/-! Complete I.3.5.7, pp. 111–112. Lifting geometric points of
p-regular q-PD tests by the Dwork congruences. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing
variable {p : ℕ} [Fact p.Prime] {B K : Type} [CommRing B] [DeltaRing p B] [CommRing K]
local notation "φ" => DeltaRing.frobenius p B
local notation "W(" A ")" => _root_.WittVector p A

private theorem ghost_section (hp : IsRegular (p : B)) :
    ∃ s : B →+* W(B), ∀ (x : B) n, WittVector.ghostComponent n (s x) = (φ^[n]) x := by
  have h (x : B) := (TauCeti.WittVector.mem_range_ghostMap_iff φ
    (DeltaRing.natCast_dvd_frobenius_sub_pow (p := p)) (fun n => (φ^[n]) x)).mpr
      (fun n => by simp only [Function.iterate_succ_apply', sub_self, dvd_zero])
  choose a ha using h
  have he (x : B) (n : ℕ) : WittVector.ghostComponent n (a x) = (φ^[n]) x := congrFun (ha x) n
  have inj := TauCeti.WittVector.ghostMap_injective (isRegular_iff_mem_nonZeroDivisors.mp hp)
  let s : B →+* W(B) :=
    { toFun := a
      map_zero' := by
        apply inj
        funext n
        rw [WittVector.ghostMap_apply, he, map_zero]
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih]; exact map_zero _
      map_one' := by
        apply inj
        funext n
        rw [WittVector.ghostMap_apply, he, map_one]
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih]; exact map_one _
      map_add' := by
        intro x y
        apply inj
        funext n
        simp only [WittVector.ghostMap_apply, map_add, he]
        induction n with
        | zero => rfl
        | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
      map_mul' := by
        intro x y
        apply inj
        funext n
        simp only [WittVector.ghostMap_apply, map_mul, he]
        induction n with
        | zero => rfl
        | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul] }
  exact ⟨s, he⟩

/-- Any point of a p-regular δ-ring lifts to a Frobenius-compatible
Witt point. Toric elements lift to the exact Teichmüller representatives. -/
theorem exists_witt_lift (hp : IsRegular (p : B)) (a : B →+* K) :
    ∃ b : B →+* W(K), (∀ x, (b x).coeff 0 = a x) ∧
      (∀ x, b (φ x) = WittVector.frobenius (b x)) ∧
      ∀ x, delta p x = 0 → b x = WittVector.teichmuller p (a x) := by
  obtain ⟨s, hs⟩ := ghost_section hp
  have inj := TauCeti.WittVector.ghostMap_injective (isRegular_iff_mem_nonZeroDivisors.mp hp)
  refine ⟨(WittVector.map a).comp s, ?_, ?_, ?_⟩
  · intro x
    have h := hs x 0
    rw [WittVector.ghostComponent_apply, wittPolynomial_zero, MvPolynomial.aeval_X] at h
    exact (WittVector.map_coeff a (s x) 0).trans (congrArg a h)
  · intro x
    have he : s (φ x) = WittVector.frobenius (s x) := by
      apply inj
      funext n
      rw [WittVector.ghostMap_apply, WittVector.ghostMap_apply,
        WittVector.ghostComponent_frobenius, hs, hs, Function.iterate_succ_apply]
    exact (congrArg (WittVector.map a) he).trans ((WittVector.frobenius_isPoly p).map a (s x))
  · intro x hx
    have he : s x = WittVector.teichmuller p x := by
      apply inj
      funext n
      rw [WittVector.ghostMap_apply, WittVector.ghostMap_apply, hs,
        WittVector.ghostComponent_teichmuller]
      induction n with
      | zero => rw [pow_zero, pow_one, Function.iterate_zero_apply]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, map_pow, frobenius_apply_of_delta_eq_zero hx,
          pow_succ', pow_mul]
    exact (congrArg (WittVector.map a) he).trans (WittVector.map_teichmuller p a x)

end Masullo.ADII.Scholze.TaylorCrystal
