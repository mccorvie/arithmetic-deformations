module

public import Masullo.ArithmeticDeformations.IV.Sec4Examples_Comparison
import Masullo.ArithmeticDeformations.IV.Sec4Examples_Obstruction
import Masullo.ArithmeticDeformations.IV.Sec4Examples_Pullback

/-! Testing the cocycle on the two infinitesimal scalings of a torus. -/

noncomputable section
namespace Masullo.ADIV.Torus
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth

variable {B : CrystalSpace.{0}} {C : DiagonalChart B.toBase}
  {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {T : Cris S}
  {H : Type} [CommRing H] [Algebra ℚ H]
local notation "V₁" => SimplexCategory.mk 1
local notation "R₀" => botDPRing (B.ring ⧸ B.prism.I)
local notation "π" t:max => Ideal.Quotient.mk (Ideal.span {t^2})

private theorem delta_value {U : Cris S} {f g : T ⟶ U} {D : Type} [CommRing D]
    (ψ : U.B →+* D) (z : T.Bˣ) (a : D)
    (h : ψ (f.hom z) = (1+a)*ψ (g.hom z)) :
    ψ (delta f g z) = a := by
  have he : ψ (g.hom z) * ψ (g.hom (↑z⁻¹ : T.B)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  rw [delta,map_mul,map_sub,h,add_mul,one_mul,add_sub_cancel_left,mul_assoc,he,mul_one]

private theorem test_values [IsAddTorsionFree T.B]
    (hi : Function.Injective T.augmentation) {x y : T.Bˣ}
    {v : C.V → T.B} {u l r : R C V₁} {t₀ : B.ring}
    (h : FirstOrder (Ideal.Quotient.mk B.prism.I t₀) x y v u l r)
    {β : B.ring →+* H} {t : H} (ht : β t₀ = t)
    (hβ : B.prism.I ^ 2 ≤ RingHom.ker β)
    (χ : T.B →+* H ⧸ Ideal.span {t^2})
    (hχ : χ.comp (baseMap (B := B) T) = (π t).comp β)
    {w : C.V → H} (hw : ∀ j, (π t) (w j) = χ (v j))
    {a : H} (ha : a^2 = 0)
    (σ : H →+* H) (hs : ∀ z, σ z - z ∈ Ideal.span {a}) (hsβ : σ.comp β = β)
    (p q : H) (hx : ∀ z, (π t) z = χ x → (π t) (σ z) = (π t) ((1+p)*z))
    (hy : ∀ z, (π t) z = χ y → (π t) (σ z) = (π t) ((1+q)*z))
    {α : R C V₁ →+* H} (hα : Values α β ![w,fun j => σ (w j)]) :
    (π t) (α u) = 1 ∧ (π t) (α l) = (π t) (t*p) ∧ (π t) (α r) = (π t) (t*q) := by
  let I := Ideal.span {t^2}
  have : IsAddTorsionFree (H ⧸ I) := torsionFree _
  have st : σ t = t := by rw [← ht]; exact RingHom.congr_fun hsβ _
  have hI : I ≤ I.comap σ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow,st]
    exact Ideal.subset_span (Set.mem_singleton _)
  let s := Ideal.quotientMap I σ hI
  have hs' (z : H) : s ((π t) z) = (π t) (σ z) := rfl
  have he (z : T.B) : (s.comp χ) z - χ z ∈ Ideal.span {(π t) a} := by
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (χ z)
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (hs b)
    rw [RingHom.comp_apply, ← hb, hs', ← map_sub, hc, map_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have hj : Ideal.span {(π t) a} ^ 2 = 0 := by
    rw [Ideal.span_singleton_pow, ← map_pow, ha, map_zero, Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  have hc (z : R₀) : (s.comp χ) (algebraMap R₀ T.B z) = χ (algebraMap R₀ T.B z) := by
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (I := B.prism.I) z
    have hb' : χ (algebraMap R₀ T.B z) = (π t) (β b) := by
      rw [← hb]
      exact RingHom.congr_fun hχ _
    rw [RingHom.comp_apply, hb', hs', show σ (β b) = β b from RingHom.congr_fun hsβ b]
  obtain ⟨U,hU,f,g,ψ,hpd,hf,hg⟩ := pull hi (s.comp χ) χ hj he hc
  obtain ⟨γ,hγ,h₁,h₂,h₃⟩ := h U f g hpd
  have hbase : ψ.comp (baseMap (B := B) U) = (π t).comp β := by
    rw [← hχ, ← hg, RingHom.comp_assoc]
    exact congrArg ψ.comp (RingHom.ext fun b => (g.hom.commutes _).symm)
  have hw' := hγ.post ψ
  rw [hbase] at hw'
  have eq : (π t).comp α = ψ.comp γ := by
    apply (hα.post (π t)).unique
    · convert hw' using 1
      funext i j
      fin_cases i
      · exact (hw j).trans (RingHom.congr_fun hg _).symm
      · exact (hs' _).symm.trans ((congrArg s (hw j)).trans (RingHom.congr_fun hf _).symm)
    · intro z hz
      exact RingHom.mem_ker.mpr ((congrArg (π t) (RingHom.mem_ker.mp (hβ hz))).trans (map_zero _))
  have hd (z : T.Bˣ) (d : H)
      (hz : ∀ b, (π t) b = χ z → (π t) (σ b) = (π t) ((1+d)*b)) :
      ψ (delta f g z) = (π t) d := by
    apply delta_value
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (χ z)
    refine (RingHom.congr_fun hf z).trans ?_
    change s (χ z) = (1 + _) * (ψ.comp g.hom.toRingHom) z
    rw [hg, ← hb, hs', hz b hb, map_mul,map_add,map_one]
  have hτ : ψ (algebraMap R₀ U.B (Ideal.Quotient.mk B.prism.I t₀)) = (π t) t :=
    (RingHom.congr_fun hbase t₀).trans (congrArg (π t) ht)
  refine ⟨(RingHom.congr_fun eq u).trans ?_, (RingHom.congr_fun eq l).trans ?_,
    (RingHom.congr_fun eq r).trans ?_⟩
  · rw [RingHom.comp_apply,h₁,map_one]
  · rw [RingHom.comp_apply,h₂,map_mul,hτ,hd x p hx,map_mul]
  · rw [RingHom.comp_apply,h₃,map_mul,hτ,hd y q hy,map_mul]


private theorem vertex_kernel {ρ : S.R ≃+* Γ(B.scheme, C.U)}
    (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (hi : Function.Injective T.augmentation)
    {β : B.ring →+* H} {t : H}
    (χ : T.B →+* H ⧸ Ideal.span {t^2})
    (hχ : χ.comp (baseMap (B := B) T) = (π t).comp β)
    {v : C.V → T.B} (hv : ∀ j, ρ (T.augmentation (v j)) = j.val)
    {w : C.V → H} (hw : ∀ j, (π t) (w j) = χ (v j)) :
    C.kernel 2 ≤ (Ideal.span {t^2}).comap
      (MvPolynomial.eval₂Hom β (fun i : Fin 3 × C.V => w i.2)) := by
  let f := MvPolynomial.eval₂Hom (baseMap (B := B) T) (fun i : Fin 3 × C.V => v i.2)
  have he : (ρ.toRingHom.comp T.augmentation.toRingHom).comp f = C.evaluation 2 := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [f,DiagonalChart.evaluation, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact (congrArg ρ (T.augmentation.commutes _)).trans (RingHom.congr_fun hρ _)
    · intro i
      simp only [f,DiagonalChart.evaluation, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact hv _
  let g := MvPolynomial.eval₂Hom β (fun i : Fin 3 × C.V => w i.2)
  have hg : (π t).comp g = χ.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [g,f,RingHom.comp_apply,MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun hχ.symm _
    · intro i
      simp only [g,f,RingHom.comp_apply,MvPolynomial.eval₂Hom_X']
      exact hw _
  intro z hz
  have h : f z = 0 := (ρ.injective.comp hi) (((RingHom.congr_fun he z).trans
    (RingHom.mem_ker.mp hz)).trans (map_zero (ρ.toRingHom.comp T.augmentation.toRingHom)).symm)
  change g z ∈ Ideal.span {t^2}
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun hg z).trans
    ((congrArg χ h).trans (map_zero _)))


private theorem scaled_residue {t : H} (σ : H →+* H) (ht : σ t = t)
    {X a : H} (hX : σ X = (1+a)*X)
    {y : H ⧸ Ideal.span {t^2}} (hy : y = (π t) X) :
    ∀ z, (π t) z = y → (π t) (σ z) = (π t) ((1+a)*z) := by
  intro z hz
  have h : σ z - σ X ∈ Ideal.span {t^2} := by
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hz.trans hy))
    rw [← map_sub, hu,map_mul,map_pow,ht]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  refine (Ideal.Quotient.eq.mpr h).trans ?_
  rw [hX, map_mul, map_mul, hz, hy]

/-- No matrix with the prescribed reductions can satisfy the cocycle.
The two parameters scale the two coordinates independently. -/
public theorem impossible [IsAddTorsionFree T.B]
    {ρ : S.R ≃+* Γ(B.scheme, C.U)}
    (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (hi : Function.Injective T.augmentation) {x y : T.Bˣ}
    {v : C.V → T.B} (hv : ∀ j, ρ (T.augmentation (v j)) = j.val)
    {u l r : R C V₁} {t₀ : B.ring}
    (hc : Cocycle u l r) (h : FirstOrder (Ideal.Quotient.mk B.prism.I t₀) x y v u l r)
    (hI : B.prism.I = Ideal.span {t₀^2})
    (β : B.ring →+* H) (a b X Y : H) (ht : β t₀ ^ 3 = 0) (ha : a^2 = 0) (hb : b^2 = 0)
    (χ : T.B →+* H ⧸ Ideal.span {(β t₀)^2})
    (hχ : χ.comp (baseMap (B := B) T) = (π (β t₀)).comp β)
    (hx : χ x = (π (β t₀)) X) (hy : χ y = (π (β t₀)) Y)
    (σ τ : H →+* H) (hs : ∀ z, σ z - z ∈ Ideal.span {a})
    (hr : ∀ z, τ z - z ∈ Ideal.span {b}) (hsβ : σ.comp β = β) (hrβ : τ.comp β = β)
    (hcomm : ∀ z, σ (τ z) = τ (σ z)) (hsb : σ b = b)
    (hsx : σ X = (1+a)*X) (hsy : σ Y = Y) (hrx : τ X = X) (hry : τ Y = (1+b)*Y)
    {K : Type} [AddCommGroup K] (ct : H →+ K)
    (hcs : ∀ z, ct (σ z) = ct z) (hcr : ∀ z, ct (τ z) = ct z)
    (hne : ct ((β t₀)^2*a*b) ≠ 0) : False := by
  let t := β t₀
  have st : σ t = t := RingHom.congr_fun hsβ _
  have rt : τ t = t := RingHom.congr_fun hrβ _
  have hβ : B.prism.I ^ 2 ≤ RingHom.ker β := by
    rw [hI, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,
      map_pow,map_pow,← pow_mul, show 2*2 = 3+1 from rfl,pow_succ,ht,zero_mul]
  choose w hw using fun j => Ideal.Quotient.mk_surjective (χ (v j))
  obtain ⟨α,γ,hα,hγ,eq⟩ := paths β hβ ht ha hb σ τ hs hr hsβ hrβ hcomm w
    (vertex_kernel hρ hi χ hχ hv hw) hc
  have hy' : σ Y = (1+(0:H))*Y := by rw [hsy,add_zero,one_mul]
  have hx' : τ X = (1+(0:H))*X := by rw [hrx,add_zero,one_mul]
  obtain ⟨h₁,h₂,h₃⟩ := test_values hi h rfl hβ χ hχ hw ha σ hs hsβ a 0
    (scaled_residue σ st hsx hx) (scaled_residue σ st hy' hy) hα
  obtain ⟨h₄,h₅,h₆⟩ := test_values hi h rfl hβ χ hχ hw hb τ hr hrβ 0 b
    (scaled_residue τ rt hx' hx) (scaled_residue τ rt hry hy) hγ
  rw [mul_zero,map_zero] at h₃ h₅
  exact hne (obstruction ct σ τ hcs hcr ht st rt hsb eq h₁ h₂ h₃ h₄ h₅ h₆)

end Masullo.ADIV.Torus
