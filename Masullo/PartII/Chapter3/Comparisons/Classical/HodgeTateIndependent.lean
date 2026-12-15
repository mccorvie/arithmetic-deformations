module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.PD
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateIndependent.Detection
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateIndependent.Projective
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateIndependent.Scalars

/-!
# Independence of Hodge–Tate symbols on the closed crystalline fibre

ADIV v1, Theorem 5.4.1, pp. 31–32 (`thm:p-ht`), and Complete,
Theorem II.3.8.3.1, p. 209 (`2:thm:p-ht`). The products of the degree-one
classes satisfy only the relations of the reduced exterior powers.
The proof uses all minors of a family of tangent vectors. It does not
require the chart generators to be coordinates.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open scoped TensorProduct

universe u

section Naturality

variable {R M T L : Type u} [CommRing R] [CommRing T] [AddCommGroup M] [Module R M]
    [LinearOrder L] [Fintype L]

private theorem map_minor (e : R →+* T) (g : M →ₗ[R] (L → R))
    {n : ℕ} (s : Set.powersetCard L n) (v : Fin n → M) :
    e ((((Pi.basisFun R L).exteriorPower n).coord s).comp (exteriorPower.map n g)
        (exteriorPower.ιMulti R n v)) =
      ((Pi.basisFun T L).exteriorPower n).equivFun
        (exteriorPower.ιMulti T n (fun i k => e (g (v i) k))) s := by
  rw [minor_apply, RingHom.map_det, Module.Basis.equivFun_apply,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  apply congrArg Matrix.det
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    Module.Basis.coord_apply, Pi.basisFun_repr]

private theorem sum_tests {I X P L : Type u} [AddCommGroup X] [AddCommGroup P]
    (u : X →+ T) (f : I → X) (e : P →+ (L → T)) (v : I → P) (k : L)
    (hv : ∀ i, u (f i) = e (v i) k) (l : List I) :
    u (l.map f).sum = e (l.map v).sum k := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, map_zero,
      map_zero, Pi.zero_apply]
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, map_add, map_add,
      Pi.add_apply, ih, hv]

end Naturality

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p) (Z : CrystallineFibre G R p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "T" => R ⧸ pI R
local notation "qr" => Ideal.Quotient.mk (pI R)
local notation "Term" n:arg => B × List V.generators × (Fin n → V.generators)
local notation:max "prodR" l:arg => List.prod (List.map (fun i : V.generators => i.val) l)
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "Ω" => KaehlerDifferential A₀ R
local notation:max "φ" n:arg => algebraicSymbol V p n

variable {L : Type u} [LinearOrder L] [Fintype L]
local notation:max "minor" l:arg g:arg s:arg n:arg =>
  LinearMap.comp (Module.Basis.coord (Module.Basis.exteriorPower n (Pi.basisFun R l)) s)
    (exteriorPower.map n g)
local notation:max "baseMinor" l:arg g:arg s:arg n:arg =>
  LinearMap.baseChange C (LinearMap.restrictScalars A₀ (minor l g s n))
local notation:max "scalar" s:arg =>
  CrystallineFibre.residue Z (Ideal.Quotient.mk IB s.1) * qr (prodR s.2.1) ^ p.val

private theorem on_symbol (g : Ω →ₗ[R] (L → R)) {n : ℕ}
    (s : Set.powersetCard L n) (v : Term n) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ t : C ⊗[A₀] R →+* T,
      (∀ (z : B) (a : R), t (π z ⊗ₜ[A₀] a) =
        Z.residue (Ideal.Quotient.mk IB z) * qr a ^ p.val) →
      t (baseMinor L g s n (φ n v)) =
        ((scalar v) • ((Pi.basisFun T L).exteriorPower n).equivFun
          (exteriorPower.ιMulti T n (fun i k =>
            qr (g (KaehlerDifferential.D A₀ R (v.2.2 i).val) k) ^ p.val))) s := by
  let := (completedResidue G p).toAlgebra
  intro t ht
  let e : R →+* T :=
    t.comp (Algebra.TensorProduct.includeRight : R →ₐ[A₀] C ⊗[A₀] R).toRingHom
  have he (a : R) : e a = qr a ^ p.val := by
    have h := ht 1 a
    rw [map_one, map_one, map_one, one_mul] at h
    exact h
  let w := fun i => KaehlerDifferential.D A₀ R (v.2.2 i).val
  have hm := map_minor e g s w
  simp only [he] at hm
  rw [algebraicSymbol, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
    map_smul, smul_eq_mul, ht, map_mul, mul_pow, ← mul_assoc, Pi.smul_apply, smul_eq_mul]
  exact congrArg ((scalar v) * ·) hm

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. In every positive degree, if a
finite sum of PD symbols is an alternating coboundary modulo p, the
corresponding algebraic form over the Adams base is divisible by the
image of the generator of I. This holds for any smooth chart. -/
theorem pdIndependent (hD : D.IsAdamsDiagonal) (h : A)
    (hI : G.I = Ideal.span {h}) (n : ℕ) : PDIndependent V Z h n := by
  let := (completedResidue G p).toAlgebra
  intro l w hw
  have := V.smooth
  obtain ⟨t,ht,ker⟩ := pd_scalar_test D Z hD h hI
  apply exterior_test (R := R) (M := Ω) (n+1)
  intro L _ _ g s
  -- A linear map to a free module gives one derivation per component.
  let δ (k : L) := ((LinearMap.proj k).comp g).compDer (KaehlerDifferential.D A₀ R)
  obtain ⟨e,he,hs⟩ := pd_residues V Z δ n
  -- A single scalar test detects divisibility of each minor.
  apply (ker _).mp
  let u := t.toAddMonoidHom.comp (baseMinor L g s (n+1)).toAddMonoidHom
  have eq (v : Term (n+1)) : u (φ (n+1) v) = e (pdSymbol V Z (n+1) v) s := by
    rw [hs]
    exact on_symbol Z g s v t ht
  exact (sum_tests u (φ (n+1)) e (pdSymbol V Z (n+1)) s eq l).trans
    (by rw [hw, he, Pi.zero_apply])

end Masullo.ADIV.PrimeComparison.HodgeTateCup
