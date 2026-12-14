module

public import Masullo.ArithmeticDeformations.IV.Sec4Examples_Laurent

/-! Coefficient specialization and commuting substitutions on Laurent polynomials. -/

noncomputable section
namespace Masullo.ADIV.Torus
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth

open AddMonoidAlgebra
local notation "Λ" A:max => AddMonoidAlgebra A (ℤ × ℤ)
local notation "X₁" => AddMonoidAlgebra.single (1,0) 1
local notation "X₂" => AddMonoidAlgebra.single (0,1) 1

variable {K : Type} [CommRing K]
local notation "ι" => algebraMap K (Λ K)

private theorem congruent (a : K) (σ : Λ K →+* Λ K) (hs : ∀ z, σ (ι z) = ι z)
    (hx : σ X₁ - X₁ ∈ Ideal.span {ι a}) (hy : σ X₂ - X₂ ∈ Ideal.span {ι a}) :
    ∀ z, σ z - z ∈ Ideal.span {ι a} := by
  let π := Ideal.Quotient.mk (Ideal.span {ι a})
  have h : π.comp σ = π := laurent_ext (fun z => congrArg π (hs z))
    (Ideal.Quotient.eq.mpr hx) (Ideal.Quotient.eq.mpr hy)
  exact fun z => Ideal.Quotient.eq.mp (RingHom.congr_fun h z)

public theorem both (a b : K) (ha : a^2 = 0) (hb : b^2 = 0) :
    ∃ σ τ : Λ K →+* Λ K, (∀ z, σ z - z ∈ Ideal.span {ι a}) ∧
      (∀ z, τ z - z ∈ Ideal.span {ι b}) ∧
      (∀ z, σ (ι z) = ι z) ∧ (∀ z, τ (ι z) = ι z) ∧
      (∀ z, σ (τ z) = τ (σ z)) ∧
      σ X₁ = (1+ι a)*X₁ ∧ σ X₂ = X₂ ∧ τ X₁ = X₁ ∧ τ X₂ = (1+ι b)*X₂ ∧
      (∀ z, ct K (σ z) = ct K z) ∧ (∀ z, ct K (τ z) = ct K z) := by
  obtain ⟨σ,hs,hx,hy,hc⟩ := scaling a 0 ha (by simp)
  obtain ⟨τ,hr,hu,hv,hd⟩ := scaling 0 b (by simp) hb
  rw [map_zero,add_zero,one_mul] at hu hy
  refine ⟨σ,τ,congruent a σ hs ?_ ?_,congruent b τ hr ?_ ?_,hs,hr,?_,hx,hy,hu,hv,hc,hd⟩
  · rw [hx,add_mul,one_mul,add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · rw [hy,sub_self]; exact Ideal.zero_mem _
  · rw [hu,sub_self]; exact Ideal.zero_mem _
  · rw [hv,add_mul,one_mul,add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · have h : σ.comp τ = τ.comp σ := by
      apply laurent_ext
      · intro z; rw [RingHom.comp_apply,RingHom.comp_apply,hs,hr,hs]
      · rw [RingHom.comp_apply,RingHom.comp_apply,hu,hx,map_mul,map_add,map_one,hr,hu]
      · rw [RingHom.comp_apply,RingHom.comp_apply,hy,hv,map_mul,map_add,map_one,hs,hy]
    exact fun z => RingHom.congr_fun h _

public theorem specialize {A : Type} [CommRing A] (I : Ideal A) (t : A)
    (hI : I = Ideal.span {t^2}) (β : A →+* Λ K) :
    let J := Ideal.span {(β t)^2}
    ∃ χ : Λ (A ⧸ I) →+* (Λ K) ⧸ J,
      (∀ z, χ (algebraMap (A ⧸ I) _ (Ideal.Quotient.mk I z)) = Ideal.Quotient.mk J (β z)) ∧
      χ X₁ = Ideal.Quotient.mk J X₁ ∧ χ X₂ = Ideal.Quotient.mk J X₂ := by
  intro J
  let π := Ideal.Quotient.mk J
  have he : I ≤ J.comap β := by
    rw [hI,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  let φ := Ideal.quotientMap J β he
  let := φ.toAlgebra
  let χ := AddMonoidAlgebra.lift (A ⧸ I) ((Λ K) ⧸ J) (ℤ × ℤ)
    (π.toMonoidHom.comp (AddMonoidAlgebra.of K _))
  have hm (i : ℤ × ℤ) : χ (single i 1) = π (single i 1) := by
    unfold χ
    rw [lift_single, one_smul]
    rfl
  exact ⟨χ.toRingHom,fun z => χ.commutes (Ideal.Quotient.mk I z),hm _,hm _⟩

end Masullo.ADIV.Torus
