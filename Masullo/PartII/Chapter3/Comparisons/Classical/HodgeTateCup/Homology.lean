module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Cochains

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Descent of the Alexander–Whitney product to the homology of affine cochains. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex
open scoped Simplicial

universe u

variable {S : Type u} [CommRing S] (E : CosimplicialObject (CommAlgCat.{u} S))
    {i j n : ℕ}

local notation "T" m:arg => E.obj ⦋m⦌
local notation "K" => Functor.obj (affineCochains S) E
local notation "H" m:arg => ModuleCat.carrier (homology (K) m)
local notation:max "ι" m:arg => ModuleCat.Hom.hom (homologyι (K) m)
/-- Project the algebra in degree n to cochains modulo coboundaries. -/
@[expose] def project (n : ℕ) : T n →ₗ[S] (K).opcycles n := ((K).pOpcycles n).hom

local notation:max "q" m:arg => project E m

theorem representative (n : ℕ) (a : H n) : ∃ x : T n, ι n a = q n x := by
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective ((K).pOpcycles n)).mp inferInstance (ι n a)
  exact ⟨x,hx.symm⟩

theorem homology_iff (n : ℕ) (x : T n) :
    (∃ a : H n, ι n a = q n x) ↔ diagonalDifferential E n x = 0 := by
  let t := ShortComplex.mk _ _ ((K).homologyι_comp_fromOpcycles n (n+1))
  have ht : t.Exact := t.exact_of_f_is_kernel
    ((K).homologyIsKernel n (n+1) (ComplexShape.next_eq' _ rfl))
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht
  refine (h (q n x)).symm.trans ?_
  change (K).fromOpcycles n (n+1) ((K).pOpcycles n x) = 0 ↔ _
  exact iff_of_eq (congrArg (· = 0) ((ConcreteCategory.congr_hom
    ((K).p_fromOpcycles n (n+1)) x).trans (affineCochains_d_apply E n x)))

theorem boundary_iff (n : ℕ) (x : T (n+1)) :
    q (n+1) x = 0 ↔ ∃ z : T n, diagonalDifferential E n z = x := by
  let t := ShortComplex.mk _ _ ((K).d_pOpcycles n (n+1))
  have ht : t.Exact := t.exact_of_g_is_cokernel
    ((K).opcyclesIsCokernel n (n+1) (ComplexShape.prev_eq' _ rfl))
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht
  refine (h x).trans (exists_congr fun z => ?_)
  exact iff_of_eq (congrArg (· = x) (affineCochains_d_apply E n z))

section Descent

private theorem aw_boundary_left (h : i+j = n) (x : T i) (y : T j)
    (hx : q i x = 0) (hy : diagonalDifferential E j y = 0) :
    q n (aw E h x y) = 0 := by
  cases i with
  | zero =>
    have he : x = 0 := (ModuleCat.mono_iff_injective ((K).pOpcycles 0)).mp inferInstance
      (hx.trans (map_zero (q 0)).symm)
    rw [he, aw, map_zero, zero_mul, map_zero]
  | succ i =>
    obtain ⟨z,rfl⟩ := (boundary_iff E i x).mp hx
    obtain rfl : i+j+1 = n := by omega
    refine (boundary_iff E (i+j) _).mpr ⟨aw E (rfl : i+j = i+j) z y, ?_⟩
    rw [aw_leibniz, hy]
    simp only [aw, map_zero, mul_zero, smul_zero, add_zero]

private theorem aw_boundary_right (h : i+j = n) (x : T i) (y : T j)
    (hx : diagonalDifferential E i x = 0) (hy : q j y = 0) :
    q n (aw E h x y) = 0 := by
  cases j with
  | zero =>
    have he : y = 0 := (ModuleCat.mono_iff_injective ((K).pOpcycles 0)).mp inferInstance
      (hy.trans (map_zero (q 0)).symm)
    rw [he, aw, map_zero, mul_zero, map_zero]
  | succ j =>
    obtain ⟨z,rfl⟩ := (boundary_iff E j y).mp hy
    subst n
    refine (boundary_iff E (i+j) _).mpr ⟨(-1 : ℤ)^i • aw E (rfl : i+j = i+j) x z, ?_⟩
    rw [map_zsmul, aw_leibniz, hx]
    simp only [aw, map_zero, zero_mul, zero_add, ← mul_smul, ← mul_pow, neg_mul_neg,
      one_mul, one_pow, one_zsmul]

/-- Changing both cocycles by boundaries preserves the class of the product,
including when one of the degrees is zero. -/
theorem aw_congr (h : i+j = n) (x x' : T i) (y y' : T j)
    (hx : diagonalDifferential E i x = 0) (hy : diagonalDifferential E j y' = 0)
    (ex : q i x = q i x') (ey : q j y = q j y') :
    q n (aw E h x y) = q n (aw E h x' y') := by
  have a := aw_boundary_left E h (x-x') y' (by rw [map_sub, ex, sub_self]) hy
  have b := aw_boundary_right E h x (y-y') hx (by rw [map_sub, ey, sub_self])
  simp only [aw, map_sub, sub_mul, mul_sub, sub_eq_zero] at a b
  exact b.trans a

private theorem cup_exists (h : i+j = n) (a : H i) (b : H j) :
    ∃ c : H n, ∀ (x : T i) (y : T j), ι i a = q i x → ι j b = q j y →
      ι n c = q n (aw E h x y) := by
  obtain ⟨x,hx⟩ := representative E i a
  obtain ⟨y,hy⟩ := representative E j b
  have dx := (homology_iff E i x).mp ⟨a,hx⟩
  have dy := (homology_iff E j y).mp ⟨b,hy⟩
  have dz : diagonalDifferential E n (aw E h x y) = 0 := by
    rw [aw_leibniz, dx, dy]
    simp only [aw, map_zero, mul_zero, zero_mul, smul_zero, add_zero]
  obtain ⟨c,hc⟩ := (homology_iff E n _).mpr dz
  exact ⟨c, fun x' y' hx' hy' => hc.trans (aw_congr E h x x' y y' dx
    ((homology_iff E j y').mp ⟨b,hy'⟩) (hx.symm.trans hx') (hy.symm.trans hy'))⟩

end Descent

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. The bilinear product on cohomology.
For the Cartier fibre use E = D.algebras ⋙ cartierFibre J. -/
def cup (h : i+j = n) : H i →ₗ[S] H j →ₗ[S] H n := by
  let f := fun a b => (cup_exists E h a b).choose
  have hf (a : H i) (b : H j) (x : T i) (y : T j)
      (hx : ι i a = q i x) (hy : ι j b = q j y) :
      ι n (f a b) = q n (aw E h x y) := (cup_exists E h a b).choose_spec x y hx hy
  have hi : Function.Injective (ι n) := (ModuleCat.mono_iff_injective _).mp inferInstance
  refine LinearMap.mk₂ S f ?_ ?_ ?_ ?_
  · intro a a' b
    obtain ⟨x,hx⟩ := representative E i a
    obtain ⟨x',hx'⟩ := representative E i a'
    obtain ⟨y,hy⟩ := representative E j b
    apply hi
    rw [hf _ _ (x+x') y (by rw [map_add, hx, hx', map_add]) hy, aw_add_left, map_add,
      map_add, hf _ _ x y hx hy, hf _ _ x' y hx' hy]
  · intro s a b
    obtain ⟨x,hx⟩ := representative E i a
    obtain ⟨y,hy⟩ := representative E j b
    apply hi
    rw [hf _ _ (s • x) y (by rw [map_smul, hx, map_smul]) hy, aw_smul_left,
      map_smul, map_smul, hf _ _ x y hx hy]
  · intro a b b'
    obtain ⟨x,hx⟩ := representative E i a
    obtain ⟨y,hy⟩ := representative E j b
    obtain ⟨y',hy'⟩ := representative E j b'
    apply hi
    rw [hf _ _ x (y+y') hx (by rw [map_add, hy, hy', map_add]), aw_add_right, map_add,
      map_add, hf _ _ x y hx hy, hf _ _ x y' hx hy']
  · intro s a b
    obtain ⟨x,hx⟩ := representative E i a
    obtain ⟨y,hy⟩ := representative E j b
    apply hi
    rw [hf _ _ x (s • y) hx (by rw [map_smul, hy, map_smul]), aw_smul_right,
      map_smul, map_smul, hf _ _ x y hx hy]

/-- Evaluate the product with any two representatives. -/
theorem cup_apply (h : i+j = n) (a : H i) (b : H j) (x : T i) (y : T j)
    (hx : ι i a = q i x) (hy : ι j b = q j y) :
    ι n (cup E h a b) = q n (aw E h x y) :=
  (cup_exists E h a b).choose_spec x y hx hy

theorem cup_assoc {k l m : ℕ} (hi : i+j = l) (hj : j+k = m)
    (hn : l+k = n) (a : H i) (b : H j) (c : H k) :
    cup E hn (cup E hi a b) c =
      cup E (by omega : i+m = n) a (cup E hj b c) := by
  obtain ⟨x,hx⟩ := representative E i a
  obtain ⟨y,hy⟩ := representative E j b
  obtain ⟨z,hz⟩ := representative E k c
  apply (ModuleCat.mono_iff_injective ((K).homologyι n)).mp inferInstance
  exact (cup_apply E hn _ _ _ _ (cup_apply E hi _ _ x y hx hy) hz).trans
    ((congrArg (q n) (aw_assoc E hi hj hn x y z)).trans
      (cup_apply E _ _ _ _ _ hx (cup_apply E hj _ _ y z hy hz)).symm)

/-- Skew symmetry in degree one. For the square this only gives twice the
class equal to zero. -/
theorem cup_skew (a b : H 1) :
    cup E (rfl : 1+1 = 2) a b + cup E (rfl : 1+1 = 2) b a = 0 := by
  obtain ⟨x,hx⟩ := representative E 1 a
  obtain ⟨y,hy⟩ := representative E 1 b
  have hi : Function.Injective (ι 2) := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  rw [map_add, map_zero, cup_apply E _ _ _ x y hx hy, cup_apply E _ _ _ y x hy hx,
    ← map_add, boundary_iff E 1]
  exact ⟨_, (aw_skew E x y ((homology_iff E 1 x).mp ⟨a,hx⟩)
    ((homology_iff E 1 y).mp ⟨b,hy⟩)).symm⟩

section Naturality

variable {F : CosimplicialObject (CommAlgCat.{u} S)} (α : E ⟶ F)

local notation "g" => CategoryTheory.Functor.map (affineCochains S) α
local notation "L" => Functor.obj (affineCochains S) F

theorem representative_map (n : ℕ) (a : H n) (x : T n) (hx : ι n a = q n x) :
    ((L).homologyι n).hom (homologyMap g n a) = project F n ((α.app ⦋n⦌).hom x) := by
  have he := ConcreteCategory.congr_hom (homologyι_naturality g n) a
  exact he.trans ((congrArg (opcyclesMap g n).hom hx).trans
    (ConcreteCategory.congr_hom (p_opcyclesMap g n) x))

/-- Naturality for every cosimplicial algebra map, in particular for a
restriction whiskered with the quotient functor. -/
theorem cup_natural (h : i+j = n) (a : H i) (b : H j) :
    homologyMap g n (cup E h a b) =
      cup F h (homologyMap g i a) (homologyMap g j b) := by
  obtain ⟨x,hx⟩ := representative E i a
  obtain ⟨y,hy⟩ := representative E j b
  apply (ModuleCat.mono_iff_injective ((L).homologyι n)).mp inferInstance
  exact (representative_map E α n _ _ (cup_apply E h _ _ x y hx hy)).trans
    ((congrArg (project F n) (aw_natural E α h x y)).trans
      (cup_apply F h _ _ _ _ (representative_map E α i a x hx)
        (representative_map E α j b y hy)).symm)

end Naturality

end Masullo.ADIV.PrimeComparison.HodgeTateCup
