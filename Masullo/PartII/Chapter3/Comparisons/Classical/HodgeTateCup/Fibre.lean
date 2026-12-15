module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Homology

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The product on the Cartier fibre respects reduction of representatives
and makes the oriented Bockstein a graded derivation. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex
open scoped Simplicial

universe u

variable {S : Type u} [CommRing S] (I : Ideal S) (D : CosimplicialObject (CommAlgCat.{u} S))
    {i j n : ℕ}

local notation "E" => D ⋙ cartierFibre I
local notation "T" m:arg => D.obj ⦋m⦌
local notation "K" => Functor.obj (affineCochains (S ⧸ I)) E
local notation "H" m:arg => ModuleCat.carrier (homology (K) m)
local notation:max "ι" m:arg => ModuleCat.Hom.hom (homologyι (K) m)
local notation:max "red" m:arg => Ideal.Quotient.mk (Ideal.map (algebraMap S (T m)) I)

theorem aw_mk (h : i+j = n) (x : T i) (y : T j) :
    aw E h (red i x) (red j y) = red n (aw D h x y) := rfl

/-- On the quotient cosimplicial algebras take the product before or after
reduction. No regularity or flatness is required. -/
theorem fibre_cup_apply (h : i+j = n) (a : H i) (b : H j) (x : T i) (y : T j)
    (hx : ι i a = fibreProjection I D i x) (hy : ι j b = fibreProjection I D j y) :
    ι n (cup E h a b) = fibreProjection I D n (aw D h x y) := by
  rw [fibreProjection_apply] at hx hy ⊢
  exact cup_apply E h a b (red i x) (red j y) hx hy

variable (d : S)

/-- Every class has an integral lift with differential divisible by the
equation. After division one obtains an *integral* cocycle, lifting the
Bockstein. -/
theorem divided_lift (hI : I = Ideal.span {d}) (hd : ∀ a, IsSMulRegular (D.obj a) d)
    (n : ℕ) (a : H n) :
    ∃ (x : T n) (b : T (n+1)), ι n a = fibreProjection I D n x ∧
      diagonalDifferential D n x = d • b ∧ diagonalDifferential D (n+1) b = 0 ∧
      ι (n+1) (fibreBockstein I D d hI hd n a) = fibreProjection I D (n+1) b := by
  obtain ⟨r,hr⟩ := representative E n a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap S (T n))) r
  have hx : ι n a = fibreProjection I D n x := by rw [fibreProjection_apply]; exact hr
  obtain ⟨b,hb,_,hv⟩ := fibreBockstein_mod_square I D d hI hd n a x hx
  refine ⟨x,b,hx,hb,hd ⦋n+2⦌ ?_,hv⟩
  change d • diagonalDifferential D (n+1) b = d • (0 : T (n+2))
  rw [← diagonalDifferential_smul, ← hb, diagonalDifferential_square, smul_zero]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. Leibniz rule with the sign of the
alternating coface differential and a fixed Cartier equation. -/
theorem bockstein_leibniz (hI : I = Ideal.span {d}) (hd : ∀ a, IsSMulRegular (D.obj a) d)
    (h : i+j = n) (a : H i) (b : H j) :
    fibreBockstein I D d hI hd n (cup E h a b) =
      cup E (by omega : i+1+j = n+1) (fibreBockstein I D d hI hd i a) b +
      (-1 : ℤ)^i • cup E (by omega : i+(j+1) = n+1) a (fibreBockstein I D d hI hd j b) := by
  obtain ⟨x,u,hx,dx,_,hu⟩ := divided_lift I D d hI hd i a
  obtain ⟨y,v,hy,dy,_,hv⟩ := divided_lift I D d hI hd j b
  have hl : i+1+j = n+1 := by omega
  have hr : i+(j+1) = n+1 := by omega
  have hz : diagonalDifferential D n (aw D h x y) =
      d • (aw D hl u y + (-1 : ℤ)^i • aw D hr x v) := by
    rw [aw_leibniz, dx, dy, aw_smul_left, aw_smul_right, smul_add, smul_comm d ((-1 : ℤ)^i)]
  have hi : Function.Injective (ι (n+1)) := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  have e := fibreBockstein_apply I D d hI hd n _ _ _ (fibre_cup_apply I D h a b x y hx hy) hz
  refine e.trans ?_
  rw [map_add, map_zsmul, map_add, map_zsmul, fibre_cup_apply I D hl _ _ u y hu hy,
    fibre_cup_apply I D hr _ _ x v hx hv]

end Masullo.ADIV.PrimeComparison.HodgeTateCup
