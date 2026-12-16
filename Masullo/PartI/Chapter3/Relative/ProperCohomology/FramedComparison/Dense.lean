module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Test
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Expanded

/-! Complete I.3.5.5.1. Transport exactness on the fibre from
unexpanded rings to their Taylor completions. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
local notation "S" => Polynomial ℤ
variable {e : ℕ}

section

variable {X Y X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y']
local notation "I[" p "]" => Fin p ↪o Fin e

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Taylor completion preserves
the fibre calculation. It suffices that the coefficient maps be dense
and detect divisibility by the parameter. -/
private theorem fibreExact_dense
    {f : X → Y} {D : Fin e → Y → Y} {u : X → X} {v : Y → Y}
    (g : X' →+ Y') (G' : Fin e → Y' →+ Y') (u' : X' →+ X') (v' : Y' →+ Y')
    (p : X →+ X') (q : Y →+ Y')
    (hp : ∀ x, ∃ y z, x = p y + u' z) (hq : ∀ x, ∃ y z, x = q y + v' z)
    (hpu : ∀ x, p (u x) = u' (p x)) (hqv : ∀ x, q (v x) = v' (q x))
    (hdiv : ∀ x y, q x = v' y → ∃ z, x = v z)
    (hf : ∀ x, q (f x) = g (p x)) (hd : ∀ i x, q (D i x) = G' i (q x))
    (hg : ∀ x, g (u' x) = v' (g x)) (hG : ∀ i x, G' i (v' x) = v' (G' i x))
    (h : FibreExact f D u v) : FibreExact g (fun i => G' i) u' v' := by
  have he (n : ℕ) (a : I[n] → Y) (b : I[n] → Y') (i : I[n+1]) :
      diff (fun i => G' i) n ((q ∘ a) + (v' ∘ b)) i =
        q (diff D n a i) + v' (diff (fun i => G' i) n b i) := by
    rw [diff_add, diff_map D _ q hd, diff_map _ _ v' (fun i x => (hG i x).symm)]
  have hc (n : ℕ) (x : I[n] → Y')
      (hx : ∀ i, ∃ y, diff (fun i => G' i) n x i = v' y) :
      ∃ (a : I[n] → Y) (b : I[n] → Y'), x = q ∘ a + v' ∘ b ∧
        ∀ i, ∃ y, diff D n a i = v y := by
    choose a b hab using fun i => hq (x i)
    have eq : x = q ∘ a + v' ∘ b := funext hab
    refine ⟨a,b,eq,fun i => ?_⟩
    obtain ⟨z,hz⟩ := hx i
    rw [eq, he] at hz
    exact hdiv _ (z - diff (fun i => G' i) n b i) (by rw [map_sub, ← hz, add_sub_cancel_right])
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨y,hy⟩
    obtain ⟨a,b,rfl⟩ := hp x
    rw [map_add, hg, ← hf] at hy
    obtain ⟨z,hz⟩ := h.1 a (hdiv _ (y - g b) (by rw [map_sub, ← hy, add_sub_cancel_right]))
    exact ⟨p z + b, by rw [map_add, ← hpu, hz]⟩
  · intro x hx
    obtain ⟨a,b,rfl,ha⟩ := hc _ x hx
    obtain ⟨z,hz⟩ := h.2.1 a ha
    refine ⟨p z,fun i => ?_⟩
    obtain ⟨w,hw⟩ := hz i
    exact ⟨q w - b i, by rw [map_sub, ← hqv, ← hw, map_sub, hf, Pi.add_apply,
      Function.comp_apply, Function.comp_apply, sub_add_eq_sub_sub]⟩
  · intro n x hx
    obtain ⟨a,b,rfl,ha⟩ := hc _ x hx
    obtain ⟨z,hz⟩ := h.2.2 n a ha
    refine ⟨q ∘ z,fun i => ?_⟩
    obtain ⟨w,hw⟩ := hz i
    exact ⟨q w - b i, by rw [map_sub, ← hqv, ← hw, map_sub, diff_map D _ q hd, Pi.add_apply,
      Function.comp_apply, Function.comp_apply, sub_add_eq_sub_sub]⟩
end

local notation "H" => algebraMap S Habiro h
section
variable {C T : CommAlgCat.{0} Habiro}
private theorem op_parameter (D : C →ₗ[Habiro] C) (x : AdicCompletion (taylorIdeal C) C) :
    adicPartial D (H • x) = H • adicPartial D x := by
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (taylorIdeal C) n x)
  have hm (z : AdicCompletion (taylorIdeal C) C) (b : C)
      (hb : AdicCompletion.evalₐ (taylorIdeal C) n z = Ideal.Quotient.mk _ b) :
      AdicCompletion.evalₐ (taylorIdeal C) n (H • z) = Ideal.Quotient.mk _ (H • b) := by
    rw [← IsScalarTower.algebraMap_smul C (H) z, map_smul, hb, Algebra.smul_def (H) b]
    exact ((Ideal.Quotient.mkₐ C ((taylorIdeal C)^n)).toLinearMap.map_smul
      (algebraMap Habiro C (H)) b).symm
  exact (adicPartial_eval D n _ _ (hm x y hy.symm)).trans
    ((congrArg (Ideal.Quotient.mk _) (D.map_smul (H) y)).trans
      (hm _ _ (adicPartial_eval D n x y hy.symm)).symm)

private theorem lift_residue (hr : IsSMulRegular C (H)) (x : completeAlgebra.obj C) :
    ∃ (y : C) (z : completeAlgebra.obj C), x = expand.app C y + H • z := by
  obtain ⟨y,z,hz⟩ := (expand_reduction C hr).lift x
  exact ⟨y,z,(sub_eq_iff_eq_add'.mp hz)⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Exactness modulo h
before Taylor expansion suffices for the same calculation after expansion. -/
theorem fibreExact_expand (f : C ⟶ T) (D : Fin e → T →ₗ[Habiro] T)
    (hc : IsSMulRegular C (H)) (ht : IsSMulRegular T (H))
    (he : FibreExact f (fun j => D j) (H • ·) (H • ·)) :
    FibreExact (completeAlgebra.map f) (fun j => adicPartial (D j)) (H • ·) (H • ·) := by
  refine fibreExact_dense (completeAlgebra.map f).hom.toRingHom.toAddMonoidHom
    (fun i => adicPartial (D i)) (DistribSMul.toAddMonoidHom (completeAlgebra.obj C) (H))
    (DistribSMul.toAddMonoidHom (completeAlgebra.obj T) (H))
    (expand.app C).hom.toRingHom.toAddMonoidHom (expand.app T).hom.toRingHom.toAddMonoidHom
    (lift_residue hc) (lift_residue ht) ((expand.app C).hom.toLinearMap.map_smul (H))
    ((expand.app T).hom.toLinearMap.map_smul (H)) (expand_reduction T ht).kernel
    (fun x => ConcreteCategory.congr_hom (expand.naturality f) x)
    (fun i x => (adicPartial_of (D i) x).symm)
    ((completeAlgebra.map f).hom.toLinearMap.map_smul (H))
    (fun i x => op_parameter (D i) x) he

end

end Masullo.ADII.Scholze.RelativeTotal.Framed
