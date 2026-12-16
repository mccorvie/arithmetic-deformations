module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PolynomialLinear
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Average

/-! Complete I.3.5.7, p. 112. Extend a linear average to the
completed relative algebra over another base. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial
variable {A B Z W ι : Type} [CommRing A] [CommRing B] [CommRing Z] [CommRing W]
  [Algebra A B] [Algebra Z W]
local notation "P(" T ")" => MvPolynomial ι T

private theorem scalar_mod (l : B →ₗ[A] A) (I : Ideal A)
    (x : B) (hx : x ∈ Ideal.map (algebraMap A B) I) : l x ∈ I := by
  change x ∈ (Ideal.map (algebraMap A B) I).restrictScalars A at hx
  rw [← Ideal.smul_top_eq_map] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b _
    rw [map_smul,smul_eq_mul]
    exact I.mul_mem_right _ ha
  · intro a b ha hb
    rw [map_add]
    exact I.add_mem ha hb

theorem base_average (I : Ideal A) (J : Ideal B) (K : Ideal Z) (H : Ideal W)
    [IsAdicComplete K Z] (a : A →+* Z) (b : B →+* W)
    (hI : Ideal.map (algebraMap A B) I = J) (ha : I.map a = K) (hb : J.map b = H)
    (π : P(A) →+* B) (g : P(Z) →+* W)
    (hπ : ∀ x, π (C x) = algebraMap A B x) (hg : ∀ x, g (C x) = algebraMap Z W x)
    (hpg : ∀ x, g (MvPolynomial.map a x) = b (π x))
    (dp : ∀ n : ℕ, ∀ y : B, ∃ x, y - π x ∈ J ^ n)
    (dg : ∀ n : ℕ, ∀ y : W, ∃ x, y - g x ∈ H ^ n)
    (L : Ideal P(A)) (hl : ∀ x ∈ L, π x = 0)
    (hk : ∀ n : ℕ, ∀ x, g x ∈ H ^ n →
      x ∈ (K ^ n).map C ⊔ L.map (MvPolynomial.map a))
    (r : B →ₗ[A] A) : ∃ R : W →ₗ[Z] Z, ∀ x, R (b x) = a (r x) := by
  let u : P(A) →ₐ[A] B := { π with commutes' := hπ }
  let l := r.comp u.toLinearMap
  obtain ⟨F,hF⟩ := extend_functional a l
  have hL (x) (hx : x ∈ L) : l x = 0 := by
    change r (π x) = 0
    rw [hl x hx,map_zero]
  have hn (n : ℕ) (x) (hx : g x ∈ H ^ n) : F x ∈ K ^ n := by
    obtain ⟨x,hx₁,y,hy,rfl⟩ := Submodule.mem_sup.mp (hk n x hx)
    rw [map_add,kills_extended a L l F hF hL y hy,add_zero]
    exact scalar_linear _ _ _ hx₁
  obtain ⟨R,hR⟩ := lift_approximation K H g (fun _ => F) hg dg
    (fun m _ _ x y he => by
      rw [← map_sub]
      exact hn m _ (by rw [map_sub]; exact he))
  refine ⟨R,fun y => ?_⟩
  apply (IsHausdorff.eq_iff_smodEq (I := K)).mpr
  intro n
  obtain ⟨x,hx⟩ := dp n y
  have hw : b y - g (MvPolynomial.map a x) ∈ H ^ n := by
    rw [hpg, ← map_sub, ← hb, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  have h := hR _ _ _ hw
  rw [hF] at h
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top,
    ← sub_sub_sub_cancel_right _ _ (a (l x))]
  apply Ideal.sub_mem _ h
  change a (r y) - a (r (π x)) ∈ K ^ n
  rw [← map_sub,← map_sub,← ha,← Ideal.map_pow]
  apply Ideal.mem_map_of_mem
  apply scalar_mod
  rw [Ideal.map_pow,hI]
  exact hx

end Masullo.ADII.Scholze.TaylorCrystal.Relative
