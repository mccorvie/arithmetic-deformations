module

public import Masullo.ArithmeticDeformations.IV.Sec4Examples_Edges

/-! Two commuting infinitesimal scalings and the constant coefficient obstruction. -/

noncomputable section
namespace Masullo.ADIV.Torus
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth

variable {H : Type} [CommRing H]

public theorem torsionFree (H : Type) [CommRing H] [Algebra ℚ H] : IsAddTorsionFree H := by
  refine ⟨fun n hn a b _ h => ?_⟩
  have hu : IsUnit (n : H) := by
    rw [← map_natCast (algebraMap ℚ H)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map _
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact hu.mul_right_inj.mp h

private theorem expand {t z w : H}
    (h : Ideal.Quotient.mk (Ideal.span {t^2}) z = Ideal.Quotient.mk _ w) :
    ∃ d, z = w + t^2 * d := by
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  exact ⟨d,sub_eq_iff_eq_add'.mp hd⟩

private theorem diagonal {t : H} (ht : t^3 = 0) (x y : H) :
    (1 + t^2*x)*(1 + t^2*y) = 1 + t^2*x + t^2*y := by
  linear_combination t*x*y*ht

private theorem cross {t : H} (ht : t^3 = 0) (a b x y : H) :
    (t*a + t^2*x)*(t*b + t^2*y) = t^2*a*b := by
  linear_combination (a*y + b*x + t*x*y)*ht

/-- The upper left entry of two paths in the square forces the constant
coefficient of the commutator to vanish. -/
public theorem obstruction {K : Type} [AddCommGroup K] (ct : H →+ K)
    (σ τ : H →+* H) (hs : ∀ z, ct (σ z) = ct z) (hr : ∀ z, ct (τ z) = ct z)
    {t a b : H} (ht : t^3 = 0) (st : σ t = t) (rt : τ t = t) (sb : σ b = b)
    {u v w x y z : H} (h : σ x * u + σ z * v = τ u * x + τ w * y)
    (hu : Ideal.Quotient.mk (Ideal.span {t^2}) u = 1)
    (hv : Ideal.Quotient.mk (Ideal.span {t^2}) v = Ideal.Quotient.mk _ (t*a))
    (hw : Ideal.Quotient.mk (Ideal.span {t^2}) w = 0)
    (hx : Ideal.Quotient.mk (Ideal.span {t^2}) x = 1)
    (hy : Ideal.Quotient.mk (Ideal.span {t^2}) y = 0)
    (hz : Ideal.Quotient.mk (Ideal.span {t^2}) z = Ideal.Quotient.mk _ (t*b)) :
    ct (t^2*a*b) = 0 := by
  obtain ⟨u',rfl⟩ := expand (hu.trans (map_one _).symm)
  obtain ⟨v',rfl⟩ := expand hv
  obtain ⟨w',rfl⟩ := expand (hw.trans (map_zero _).symm)
  obtain ⟨x',rfl⟩ := expand (hx.trans (map_one _).symm)
  obtain ⟨y',rfl⟩ := expand (hy.trans (map_zero _).symm)
  obtain ⟨z',rfl⟩ := expand hz
  have hd (p q : H) : (0 + t^2*p)*(0 + t^2*q) = 0 := by
    linear_combination t*p*q*ht
  simp only [map_add,map_mul,map_pow,map_one,map_zero,st,rt,sb,
    diagonal ht,cross ht,hd,add_zero] at h
  have hs' : ct (t^2 * σ x') = ct (t^2*x') := by
    exact (congrArg ct (show σ (t^2*x') = _ by rw [map_mul,map_pow,st])).symm.trans (hs _)
  have hr' : ct (t^2 * τ u') = ct (t^2*u') := by
    exact (congrArg ct (show τ (t^2*u') = _ by rw [map_mul,map_pow,rt])).symm.trans (hr _)
  have he := congrArg ct h
  rw [show t^2*b*a = t^2*a*b by ring] at he
  simp only [map_add, hs', hr'] at he
  rw [add_right_comm (ct 1)] at he
  exact add_eq_left.mp he


private theorem nil_four {u v w : H} (hu : u^2 = 0) (hv : v^2 = 0) (hw : w^2 = 0) :
    (Ideal.span {u} ⊔ Ideal.span {v} ⊔ Ideal.span {w})^4 = ⊥ := by
  have nil {z : H} (hz : z^2 = 0) : Ideal.span {z} ^ 2 = 0 := by
    rw [Ideal.span_singleton_pow,hz,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.zero_eq_bot]
  rw [← Ideal.add_eq_sup, ← Ideal.add_eq_sup, show (4 : ℕ) = 2 * 2 from rfl,
    pow_mul,add_sq,add_sq (Ideal.span {u}) (Ideal.span {v}),nil hu,nil hv,nil hw,zero_add,add_zero,add_zero,
    add_sq,mul_pow,mul_pow,nil hu,nil hv,mul_pow,mul_pow,nil hw]
  simp only [mul_zero, add_zero]
  ring_nf
  simp only [nil hu,nil hv,zero_mul,mul_zero,add_zero]
  rfl

variable {B : CrystalSpace.{0}} {C : DiagonalChart B.toBase}
local notation "V₁" => SimplexCategory.mk 1
local notation "V₂" => SimplexCategory.mk 2

private theorem triple [Algebra ℚ H] (β : B.ring →+* H)
    (hβ : B.prism.I ^ 2 ≤ RingHom.ker β)
    {t a b : H} (ht : t^3 = 0) (ha : a^2 = 0) (hb : b^2 = 0)
    (σ τ : H →+* H) (hs : ∀ z, σ z - z ∈ Ideal.span {a})
    (hr : ∀ z, τ z - z ∈ Ideal.span {b})
    (w : C.V → H) (hw : C.kernel 2 ≤
      (Ideal.span {t^2}).comap (MvPolynomial.eval₂Hom β
        (fun i : Fin 3 × C.V => w i.2))) :
    ∃ α : R C V₂ →+* H, Values α β ![w,fun j => σ (w j),fun j => σ (τ (w j))] := by
  let J := Ideal.span {t^2} ⊔ Ideal.span {a} ⊔ Ideal.span {b}
  let π := Ideal.Quotient.mk J
  let v : Fin 3 → C.V → H := ![w,fun j => σ (w j),fun j => σ (τ (w j))]
  have hσ (z : H) : π (σ z) = π z :=
    Ideal.Quotient.eq.mpr ((show Ideal.span {a} ≤ J from le_sup_right.trans le_sup_left) (hs z))
  have hτ (z : H) : π (τ z) = π z := Ideal.Quotient.eq.mpr ((show Ideal.span {b} ≤ J from le_sup_right) (hr z))
  let g := MvPolynomial.eval₂Hom β (fun i : Fin 3 × C.V => v i.1 i.2)
  let f := MvPolynomial.eval₂Hom β (fun i : Fin 3 × C.V => w i.2)
  have he : π.comp g = π.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp only [g,f,RingHom.comp_apply,MvPolynomial.eval₂Hom_C]
    · rintro ⟨i,j⟩
      simp only [g,f,RingHom.comp_apply,MvPolynomial.eval₂Hom_X']
      fin_cases i
      · rfl
      · exact hσ _
      · exact (hσ _).trans (hτ _)
  have hK : (C.kernel 2).map g ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change g z ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun he z).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr ((show Ideal.span {t^2} ≤ J from le_sup_left.trans le_sup_left) (hw hz))))
  have hJ : J^4 = ⊥ := nil_four (by rw [← pow_mul, show 2*2 = 3+1 from rfl,
    pow_succ,ht,zero_mul]) ha hb
  apply values_exists hβ
  exact (Ideal.map_eq_bot_iff_le_ker g).mp
    (by rw [Ideal.map_pow]; exact eq_bot_iff.mpr ((Ideal.pow_right_mono hK 4).trans hJ.le))


/-- Evaluate along both paths in the square. Corresponding edges agree
by uniqueness of evaluation on polynomial representatives. -/
public theorem paths [Algebra ℚ H] (β : B.ring →+* H)
    (hβ : B.prism.I ^ 2 ≤ RingHom.ker β)
    {t a b : H} (ht : t^3 = 0) (ha : a^2 = 0) (hb : b^2 = 0)
    (σ τ : H →+* H) (hs : ∀ z, σ z - z ∈ Ideal.span {a})
    (hr : ∀ z, τ z - z ∈ Ideal.span {b}) (hsβ : σ.comp β = β) (hrβ : τ.comp β = β)
    (hcomm : ∀ z, σ (τ z) = τ (σ z))
    (w : C.V → H) (hw : C.kernel 2 ≤
      (Ideal.span {t^2}).comap (MvPolynomial.eval₂Hom β
        (fun i : Fin 3 × C.V => w i.2)))
    {u v z : R C V₁} (hc : Cocycle u v z) :
    ∃ α γ : R C V₁ →+* H, Values α β ![w,fun j => σ (w j)] ∧
      Values γ β ![w,fun j => τ (w j)] ∧
      σ (γ u)*α u + σ (γ z)*α v = τ (α u)*γ u + τ (α z)*γ v := by
  have : IsAddTorsionFree H := torsionFree H
  obtain ⟨p,hp⟩ := triple β hβ ht ha hb σ τ hs hr w hw
  obtain ⟨q,hq⟩ := triple β hβ ht hb ha τ σ hr hs w hw
  let e := SimplexCategory.δ (n := 1) 2
  let f := SimplexCategory.δ (n := 1) 0
  let g := SimplexCategory.δ (n := 1) 1
  let α := p.comp (face C e)
  let γ := q.comp (face C e)
  have hα : Values α β ![w,fun j => σ (w j)] := by
    convert hp.face e using 1
    funext i; fin_cases i <;> rfl
  have hγ : Values γ β ![w,fun j => τ (w j)] := by
    convert hq.face e using 1
    funext i; fin_cases i <;> rfl
  have h₁ : p.comp (face C f) = σ.comp γ := by
    have h := hγ.post σ
    rw [hsβ] at h
    refine (hp.face f).unique ?_ hβ
    convert h using 1
    funext i; fin_cases i <;> rfl
  have h₂ : q.comp (face C f) = τ.comp α := by
    have h := hα.post τ
    rw [hrβ] at h
    refine (hq.face f).unique ?_ hβ
    convert h using 1
    funext i; fin_cases i <;> rfl
  have h₃ : p.comp (face C g) = q.comp (face C g) := by
    refine (hp.face g).unique ?_ hβ
    convert hq.face g using 1
    funext i j
    fin_cases i
    · rfl
    · exact hcomm _
  refine ⟨α,γ,hα,hγ,?_⟩
  have he (l : R C V₂ →+* H) :
      (l.comp (face C g)) u =
        (l.comp (face C f)) u * (l.comp (face C e)) u +
        (l.comp (face C f)) z * (l.comp (face C e)) v :=
    (congrArg l hc).trans (by rw [map_add,map_mul,map_mul]; rfl)
  have h := (he p).symm.trans ((RingHom.congr_fun h₃ u).trans (he q))
  rw [h₁,h₂] at h
  exact h

end Masullo.ADIV.Torus
