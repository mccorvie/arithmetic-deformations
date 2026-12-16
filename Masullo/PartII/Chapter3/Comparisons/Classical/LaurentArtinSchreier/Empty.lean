module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Crystalline
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Regular
import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.BaseChange
import Mathlib.RingTheory.Flat.Stability
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Prismatic.Rigidity

/-!
# The affine comparison for an empty generic fibre

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1838).
Complete, II.3.8.4.1, p. 211 (`2:eq:p-etale-affine`, lines 17494–17521).

Emptiness is imposed only on the generic fibre of the given affine. The
target prism can be mixed characteristic. We use the markings to transfer
a finite divisibility relation to the flat uncompleted tensor products,
where the bound on p-power torsion applies. Rigidity then shows that
the actual Laurent rings all invert p.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open AlgebraicGeometry CategoryTheory Limits TauCeti
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

/-- An empty generic fibre forces a finite p-power relation in the original ring. -/
theorem empty_relation {S : Type u} [CommRing S] (p : ℕ)
    (h : let W := AdicCompletion (Ideal.span {(p : S)}) S
         IsEmpty (Spec (CommRingCat.of (Localization.Away (p : W))))) :
    ∃ (n : ℕ) (x : S), (p : S)^n * (1 - p * x) = 0 := by
  let I := Ideal.span {(p : S)}
  let W := AdicCompletion I S
  let Z := Localization.Away (p : W)
  have : Subsingleton Z := PrimeSpectrum.isEmpty_iff_subsingleton.mp h
  have he : algebraMap W Z 1 = algebraMap W Z 0 := Subsingleton.elim _ _
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (p : W)) Z).mp he
  change (p : W)^n * 1 = (p : W)^n * 0 at hn
  rw [mul_one, mul_zero] at hn
  have hp : (p : S)^n ∈ I^(n+1) := by
    apply (AdicCompletion.algebraMap_mem_map_pow_iff _).mp
    rw [map_pow, map_natCast, hn]
    exact zero_mem _
  rw [show I = Ideal.span {(p : S)} from rfl, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hp
  obtain ⟨x, hx⟩ := hp
  exact ⟨n, x, by rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, sub_eq_zero, hx]⟩

private theorem map_relation {S Z : Type u} [CommRing S] [CommRing Z] (f : S →+* Z)
    (p n : ℕ) (y : S) (h : (p : S)^n * (1 - p * y) = 0) :
    (p : Z)^n * (1 - p * f y) = 0 := by
  simpa only [map_mul, map_pow, map_natCast, map_sub, map_one, map_zero] using congrArg f h

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}

local instance emptyFibrePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Mark

variable (T D) (a : SimplexCategory)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "Dₐ" => D.algebras.obj a
local notation "U" => B' ⊗[B] Dₐ
local notation "d" => algebraMap B' U T.e
local notation "K" => Ideal.span {d}
local notation "i" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight : Dₐ →ₐ[B] U)

private theorem transfer_empty (h : IsEmpty (EtaleCoefficients.genericFibre T R)) :
    ∃ (n : ℕ) (x : U), d ∣ (p.val : U)^n * (1 - p.val * x) := by
  let := T.delta
  let C₁ := B' ⧸ T.prism.ideal
  let C₀ := B ⧸ J
  let Y : CommAlgCat.{u} C₀ := @adamsPullback A _ G R _ _ p
  let : Algebra C₀ C₁ := T.residue.toAlgebra
  let base := TensorProduct C₀ C₁ Y
  have hi (b : B) : i (algebraMap B Dₐ b) = algebraMap B' U (algebraMap B B' b) :=
    (Algebra.TensorProduct.includeRight : Dₐ →ₐ[B] U).commutes b |>.trans
      (IsScalarTower.algebraMap_apply B B' U b)
  have hK : Ideal.map (algebraMap B' U) T.prism.ideal = K := by
    rw [T.generated, Ideal.map_span, Set.image_singleton]
  let u : C₁ →+* U ⧸ K :=
    Ideal.quotientMap (K) (algebraMap B' U) (Ideal.map_le_iff_le_comap.mp hK.le)
  have hm : Ideal.map (algebraMap B Dₐ) (J) ≤ (K).comap (i) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← hK, ← T.extended]
    conv_rhs => rw [Ideal.map_map]
    exact le_of_eq (congrArg (fun f : B →+* U => (J).map f) (RingHom.ext hi))
  let v : Y →+* U ⧸ K := (Ideal.quotientMap (K) (i) hm).comp (D.point a).mark
  let : Algebra C₀ (U ⧸ K) := (u.comp T.residue).toAlgebra
  let u' : C₁ →ₐ[C₀] U ⧸ K := { toRingHom := u, commutes' := fun _ => rfl }
  have hv (c : C₀) : v (algebraMap C₀ Y c) = algebraMap C₀ (U ⧸ K) c := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) c
    change Ideal.quotientMap (K) (i) hm
        ((D.point a).mark (algebraMap C₀ Y (Ideal.Quotient.mk (J) b))) =
      Ideal.Quotient.mk (K) (algebraMap B' U (algebraMap B B' b))
    exact (congrArg (Ideal.quotientMap (K) (i) hm) ((D.point a).over b)).trans
      (congrArg (Ideal.Quotient.mk (K)) (hi b))
  let v' : Y →ₐ[C₀] U ⧸ K := { toRingHom := v, commutes' := hv }
  let f := Algebra.TensorProduct.productMap u' v'
  obtain ⟨n, y, hy⟩ := empty_relation (S := base) p.val h
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := K) (f y)
  refine ⟨n, x, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_mul, map_pow, map_natCast, map_sub, map_one, map_mul, map_natCast, hx]
  exact map_relation f.toRingHom p.val n y hy

variable {T D} (L : LaurentChart T D)

local notation "Z" => L.charts.obj a

/-- The divisor on each chart contains p if the formal affine has
empty generic fibre. This does not require p in the base prism ideal. -/
theorem prime_mem_stage_of_empty (hD : D.IsCechAlexander)
    (h : IsEmpty (EtaleCoefficients.genericFibre T R)) :
    (p.val : Z) ∈ @Prism.ideal p.val _ (Z) _ (L.stage a).delta (L.stage a).prism := by
  let := (L.stage a).delta
  obtain ⟨n, x, hx⟩ := transfer_empty T D a h
  have := cechAlexander_flat_completedBase D hD a
  have hd := flat_residue_torsion T n _ hx
  let := ((algebraMap B' Z).comp (algebraMap B B')).toAlgebra
  let f : B' →ₐ[B] Z := { toRingHom := algebraMap B' Z, commutes' := fun _ => rfl }
  let g : Dₐ →ₐ[B] Z := { toRingHom := L.fromChart a, commutes' := L.base a }
  let t := Algebra.TensorProduct.productMap f g
  have ht : t (d) = algebraMap B' Z T.e := Algebra.TensorProduct.productMap_left_apply f g T.e
  have hv := map_dvd t hd
  rw [ht, map_mul, map_natCast, map_sub, map_one, map_mul, map_natCast] at hv
  have hu : IsUnit (1 - (p.val : Z) * t x) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [sub_right_comm, sub_self, zero_sub]
    exact neg_mem (Ideal.mul_mem_right _ _ (L.stage a).prism.natCast_mem_jacobson)
  rw [(L.stage a).ideal_eq, Ideal.mem_span_singleton]
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
  simpa only [mul_assoc, hz, mul_one] using dvd_mul_of_dvd_left hv z

end Mark

variable (L : LaurentChart T D)

/-- Rigidity on the stages, followed by inversion of e. -/
theorem laurent_prime_unit_of_empty (hD : D.IsCechAlexander)
    (h : IsEmpty (EtaleCoefficients.genericFibre T R)) (a : SimplexCategory) :
    IsUnit (p.val : L.laurent.obj a) := by
  let := (L.stage a).delta
  let S := L.charts.obj a
  let P := (L.stage a).prism
  let e := algebraMap B' S T.e
  have he : Ideal.span {(p.val : S)} = P.ideal :=
    DeltaRing.eq_of_le_of_natCast_mem_sup_map_frobenius
      ((Ideal.span_singleton_le_iff_mem _).mpr (L.prime_mem_stage_of_empty a hD h))
      P.ideal_le_jacobson P.natCast_mem_jacobson (Ideal.mem_sup_left
        (Ideal.mem_span_singleton_self _))
  have hd : (p.val : S) ∣ e := by
    rw [← Ideal.mem_span_singleton, he, (L.stage a).ideal_eq]
    exact Ideal.mem_span_singleton_self _
  have hu : IsUnit (L.loc a e) := by
    rw [← L.awayToLaurent_apply]
    exact (IsLocalization.Away.algebraMap_isUnit e).map _
  have hp := map_dvd (L.loc a) hd
  rw [map_natCast] at hp
  exact isUnit_of_dvd_unit hp hu

/-- Paper: ADIV Theorem 5.5.1, p. 32. The full generic-fibre comparison
for an empty generic fibre, at every exponent. -/
def etaleIsoOfEmpty (hD : D.IsCechAlexander)
    (h : IsEmpty (EtaleCoefficients.genericFibre T R)) (r : ℕ) :
    EtaleCoefficients.value (EtaleCoefficients.genericFibre T R) (p.val ^ r) ≅
      FiniteFixed.lift.{u}.obj (L.fixedPoints r) :=
  L.etaleIsoOfEmptyAndUnits h (L.laurent_prime_unit_of_empty hD h) r

/-- The witnesses requested by the affine formula in the empty case. -/
theorem affine_etale_of_empty (hD : D.IsCechAlexander)
    (h : IsEmpty (EtaleCoefficients.genericFibre T R)) (r : ℕ+) :
    let η := EtaleCoefficients.genericFibre T R
    ∃ (I : InjectiveResolution (EtaleCoefficients.coefficients η (p.val ^ r.val))) (O : η.Etale),
      Nonempty (IsTerminal O) ∧
        Nonempty (EtaleCoefficients.model I O ≅ FiniteFixed.lift.{u}.obj (L.fixedPoints r.val)) :=
  (EtaleCoefficients.model_iff _ _ _).mpr ⟨L.etaleIsoOfEmpty hD h r.val⟩

end Masullo.ADIV.PrimeComparison.LaurentChart
