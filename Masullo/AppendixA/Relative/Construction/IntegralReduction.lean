module

public import Masullo.AppendixA.Relative.Construction.IntegralCoefficients
public import Masullo.AppendixA.Relative.Construction.IntegralFiltration

/-! Complete A.7.3.6. The localized integral comparison as a morphism
of the precision filtration, including changes in the localization. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory RelativeTotal RelativeTotal.Precision
open scoped TensorProduct
open RelFrame.Precision (gen gen_induction)
local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "hA" => algebraMap S (A) h
local notation "Am[" n "]" => (A) ⧸ (Ideal.span {hA} ^ n)
local notation "B[" n "," N "]" => Localization.Away ((Nat.factorial N : ℕ) : Am[n])
local notation "f[" n "," N "]" => coefficient R n N
local notation "c[" n "," N "]" => RingHom.comp (f[n,N]) (constIncl R)
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "K" => Functor.obj (relativeComplex F) E
local notation "W" => Functor.obj (relDeRham R) E
variable {m n M N : ℕ}

variable (R) in
theorem coefficient_lift (hn : n ≤ m) (h : M ≤ N) :
    ∃ u : B[m,M] →+* B[n,N], u.comp (f[m,M]) = f[n,N] := by
  refine lift hA m M.factorial _ (pow_eq_zero_of_le hn (coefficient_nil R n N)) ?_
  have hu : IsUnit (algebraMap (Am[n]) (B[n,N]) (N.factorial : Am[n])) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_natCast] at hu
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) hu

/-- Compatibility for any transition from a higher precision to a
lower one, also allowing an increase in denominator bound. -/
theorem coefficient_transition (hm : m ≤ M) (hn : n ≤ N) (hle : n ≤ m)
    (u : B[m,M] →+* B[n,N]) (e : u.comp (f[m,M]) = f[n,N])
    (i : ℕ) (x : (K).X i) :
    lower (c[m,M]) u (c[n,N]) (congrArg (fun a => RingHom.comp a (constIncl R)) e) ((W).X i)
      (((integralComparison F (lattice F hm)).app E).f i (gen (f[m,M]) _ x)) =
        ((integralComparison F (lattice F hn)).app E).f i (gen (f[n,N]) _ x) := by
  let v : (Am[m]) ⊗[ℤ] ℚ →+* (Am[n]) ⊗[ℤ] ℚ := (Algebra.TensorProduct.map
    ((Ideal.Quotient.factor (Ideal.pow_le_pow_right hle)).toIntAlgHom)
    (AlgHom.id ℤ ℚ)).toRingHom
  have hv : v.comp (ratPrecMap R m) = ratPrecMap R n := RingHom.ext fun _ => rfl
  have h : v.comp (embed (Am[m]) M) = (embed (Am[n]) N).comp u := by
    apply IntegralOrbit.ext hA m M.factorial
    change (v.comp _).comp (f[m,M]) = ((embed _ N).comp u).comp (f[m,M])
    rw [RingHom.comp_assoc, RingHom.comp_assoc, e, embed_coefficient, embed_coefficient, hv]
  exact integral_transition F (lattice F hm) (lattice F hn) u v e h E i x

local notation "a[" i "]" => coefficient R i N
local notation "g[" i "]" => RingHom.comp (a[i]) (constIncl R)
local notation "cmp(" h ")" => NatTrans.app (integralComparison F (lattice F h)) E
local notation "lo(" b "," e ")" => lower (a[m]) b (a[n]) e
local notation "co(" b "," e ")" => lower (g[m]) b (g[n])
  (congrArg (fun a => RingHom.comp a (constIncl R)) e)
local notation "L[" i "]" => HomologicalComplex.X (K) i
local notation "T[" i "]" => HomologicalComplex.X (W) i

/-- Compatibility on every cochain at a fixed denominator bound. -/
theorem integral_square (hm : m ≤ N) (hn : n ≤ N) (hle : n ≤ m)
    (u : B[m,N] →+* B[n,N]) (e : u.comp (a[m]) = a[n])
    (i : ℕ) (x : (ModuleCat.extendScalars (a[m])).obj L[i]) :
    co(u,e) T[i] ((cmp(hm)).f i x) = (cmp(hn)).f i (lo(u,e) L[i] x) := by
  induction x using gen_induction (a[m]) L[i] with
  | ht r x =>
    rw [map_smul, down_smul, down_smul, down_gen, map_smul]
    exact congrArg (u r • ·) (coefficient_transition F E hm hn hle u e i x)
  | ha x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Reduction with the kernel formulas required to lift primitives. -/
@[expose] def reduction (hm : m ≤ N) (hn : n ≤ N) (hle : n ≤ m)
    (u : B[m,N] →+* B[n,N]) (e : u.comp (a[m]) = a[n]) :
    Reduction (cmp(hm)) (cmp(hn)) ((a[m]) (hA ^ n)) where
  left i := lo(u,e) L[i]
  right i := co(u,e) T[i]
  square := integral_square F E hm hn hle u e
  diff i j x := ConcreteCategory.congr_hom ((down (a[m]) u (a[n]) e).naturality ((K).d i j)) x
  surj i := (FiniteLayer.filtration hA N.factorial (constIncl R)
    (fun k => a[k]) rfl m n u e L[i] T[i]).1
  kerL i := (FiniteLayer.filtration hA N.factorial (constIncl R)
    (fun k => a[k]) rfl m n u e L[i] T[i]).2.1
  kerR i := (FiniteLayer.filtration hA N.factorial (constIncl R)
    (fun k => a[k]) rfl m n u e L[i] T[i]).2.2

end Masullo.ADI.Scholze.Construction.IntegralOrbit
