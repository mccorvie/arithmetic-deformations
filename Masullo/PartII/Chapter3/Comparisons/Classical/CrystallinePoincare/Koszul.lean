module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Koszul
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso

/-! The Koszul complex in a single vertex of a polynomial presentation. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.Poincare
open CategoryTheory HomologicalComplex exteriorPower
open scoped TensorProduct Classical

universe u

variable {B M N ι : Type u} [CommRing B] [AddCommGroup M] [AddCommGroup N]
    [Module B M] [Module B N] [Fintype ι]
local notation "Ω" i:arg p:arg => (⋀[B]^(p) (i →₀ B))

/-- The exterior differential with respect to the operators D. -/
public def slotD (D : ι → M →ₗ[B] M) (p : ℕ) :
    M ⊗[B] Ω ι p →ₗ[B] M ⊗[B] Ω ι (p+1) :=
  ∑ i, TensorProduct.map (D i) (wedgeLeft (Finsupp.single i (1 : B)) p)

/-- On a decomposable tensor this is the sum of the coordinate derivatives. -/
public theorem slotD_apply (D : ι → M →ₗ[B] M) (p : ℕ) (x : M) (w : Ω ι p) :
    slotD D p (x ⊗ₜ w) =
      ∑ i, D i x ⊗ₜ[B] wedgeLeft (Finsupp.single i (1 : B)) p w := by
  simp only [slotD, LinearMap.sum_apply, TensorProduct.map_tmul]

/-- Commuting partials give a square-zero differential. -/
public theorem slotD_sq (D : ι → M →ₗ[B] M)
    (h : ∀ i j x, D i (D j x) = D j (D i x)) (p : ℕ) (z : M ⊗[B] Ω ι p) :
    slotD D (p+1) (slotD D p z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, zero_add]
  | tmul x w =>
    simp only [slotD_apply, map_sum]
    rw [← Fintype.sum_prod_type']
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i,j⟩
      dsimp only [Prod.swap]
      rw [h i j, ← TensorProduct.tmul_add]
      suffices hz : wedgeLeft (Finsupp.single j 1) (p+1) (wedgeLeft (Finsupp.single i 1) p w) +
          wedgeLeft (Finsupp.single i 1) (p+1) (wedgeLeft (Finsupp.single j 1) p w) = 0 by
        rw [hz, TensorProduct.tmul_zero]
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_zero, coe_wedgeLeft, ← mul_assoc, ← add_mul,
        ExteriorAlgebra.ι_add_mul_swap, zero_mul]
    · rintro ⟨i,j⟩ hn e
      obtain rfl : j = i := congrArg Prod.fst e
      apply hn
      rw [← LinearMap.comp_apply _ _ w, wedgeLeft_comp_wedgeLeft, LinearMap.zero_apply,
        TensorProduct.tmul_zero]
    · exact fun _ => Finset.mem_univ _
    · exact Prod.swap_swap


variable (D : ι → M →ₗ[B] M)

/-- The cochain column, including the empty wedge in degree zero. -/
@[expose] public def column (h : ∀ i j x, D i (D j x) = D j (D i x)) : CochainComplex (ModuleCat.{u} B) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of B (M ⊗[B] Ω ι q))
    (fun q => ModuleCat.ofHom (slotD D q))
    (fun q => ModuleCat.hom_ext (LinearMap.ext (slotD_sq D h q)))

/-- Successive arrows of the column. -/
public theorem column_d (h : ∀ i j x, D i (D j x) = D j (D i x)) (q : ℕ) :
    ((column D h).d q (q+1)).hom = slotD D q :=
  congrArg ModuleCat.Hom.hom (CochainComplex.of_d
    (fun k => ModuleCat.of B (M ⊗[B] Ω ι k)) (fun k => ModuleCat.ofHom (slotD D k)) q)

/-- Primitives in the separate coordinates suffice for positive exactness. -/
public theorem column_positive (h : ∀ i j x, D i (D j x) = D j (D i x))
    (hp : ∀ i, ∃ H : M →ₗ[B] M, (∀ x, D i (H x) = x) ∧
      ∀ j, i ≠ j → ∀ x, D j (H x) = H (D j x)) (q : ℕ) (z : (column D h).X (q+1))
    (hz : (column D h).d (q+1) (q+2) z = 0) :
    ∃ y, (column D h).d q (q+1) y = z := by
  choose H hH hc using hp
  have he : slotD D (q+1) z = 0 := by rw [← column_d D h]; exact hz
  obtain ⟨y,hy⟩ := SlotKoszul.positive D H (slotD D) (slotD_apply D) (slotD_sq D h)
    hH hc q z he
  exact ⟨y, (LinearMap.congr_fun (column_d D h q) y).trans hy⟩

/-- Functoriality for coefficient maps intertwining the partial derivatives. -/
public theorem slotD_map (E : ι → N →ₗ[B] N) (f : M →ₗ[B] N)
    (hf : ∀ i x, E i (f x) = f (D i x)) (q : ℕ) (z : M ⊗[B] Ω ι q) :
    slotD E q (f.rTensor _ z) = f.rTensor _ (slotD D q z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x w => simp only [LinearMap.rTensor_tmul, slotD_apply, map_sum, hf]

end Masullo.ADIV.PrimeComparison.Poincare
