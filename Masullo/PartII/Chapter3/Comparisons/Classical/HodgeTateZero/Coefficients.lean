module

public import Masullo.PartII.Chapter3.PrimewiseComparison
import Masullo.PartII.Chapter3.PrimewiseComparison.FreePD_Completion
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Coefficients of the closed
fibre. We keep both the untwisted and the Adams maps from A/I. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateZero

open scoped TensorProduct
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
    (R : Type u) [CommRing R] [Algebra (A ⧸ G.I) R] (p : Nat.Primes)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (algebraMap A B) Ideal.le_comap_map
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "ι" => RingHom.comp (algebraMap C Y) (RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B))
local notation "t" => pullbackCoordinate G R p

/-- Coefficients modulo (p,I) are already represented in A. -/
theorem base_approx (z : B) :
    ∃ a : A, z - algebraMap A B a ∈ Ideal.span {(p.val : B)} ⊔ IB := by
  let K := Ideal.span {(p.val : A)} ⊔ G.I
  have hfg : K.FG := (Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg
  let e := completedBaseEquiv G p
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg 1 (e z)
  have h := Ideal.mem_map_of_mem e.symm.toRingHom ha
  rw [pow_one, Ideal.map_map, show e.symm.toRingHom.comp (algebraMap A (AdicCompletion K A)) =
    algebraMap A B from RingHom.ext e.symm.commutes] at h
  refine ⟨a, ?_⟩
  rw [map_sub] at h
  change e.symm (e z) - e.symm (algebraMap A _ a) ∈ K.map (algebraMap A B) at h
  rw [AlgEquiv.symm_apply_apply, e.symm.commutes] at h
  simpa only [K, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast] using h

/-- Agreement on A/I determines maps from S to any characteristic-p ring. -/
theorem coefficient_ext {M : Type u} [CommRing M] (hm : (p.val : M) = 0)
    (f g : S →+* M) (he : f.comp (ρ) = g.comp (ρ)) : f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := base_approx p z
  have eq (u : S →+* M) : u (Ideal.Quotient.mk IB z) =
      u ((ρ) (Ideal.Quotient.mk G.I a)) := by
    have hk : Ideal.span {(p.val : B)} ⊔ IB ≤ RingHom.ker (u.comp (Ideal.Quotient.mk IB)) := by
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ?_
      · rw [RingHom.mem_ker, map_natCast, hm]
      · intro x hx
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    have h := RingHom.mem_ker.mp (hk ha)
    rw [map_sub, sub_eq_zero] at h
    exact h
  exact (eq f).trans ((RingHom.congr_fun he _).trans (eq g).symm)

/-- Adams-twisted scalar action on the completed tensor product. -/
theorem pullback_scalar (a : A₀) :
    t (algebraMap A₀ R a) = algebraMap C Y (completedResidue G p a) := by
  let := (completedResidue G p).toAlgebra
  let Z := C ⊗[A₀] R
  let inc := algebraMap Z (AdicCompletion (Ideal.span {(p.val : Z)}) Z)
  exact (congrArg inc ((Algebra.TensorProduct.includeRight (A := C) («B» := R)).commutes a)).trans
    ((congrArg inc (IsScalarTower.algebraMap_apply A₀ C Z a)).trans
      (IsScalarTower.algebraMap_apply C Z (AdicCompletion (Ideal.span {(p.val : Z)}) Z) _).symm)

/-- The pullback is classically complete at p. -/
theorem pullback_complete :
    IsAdicComplete (Ideal.span {(p.val : Y)}) Y := by
  let := (completedResidue G p).toAlgebra
  let Z := C ⊗[A₀] R
  let I := Ideal.span {(p.val : Z)}
  have h : IsAdicComplete (I.map (algebraMap Z (AdicCompletion I Z))) (AdicCompletion I Z) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  dsimp only [I] at h
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h

include N in
/-- On the Cartier fibre the h- and p-adic filtrations are cofinal. -/
theorem pullback_parameter (h : A) (hI : G.I = Ideal.span {h}) :
    ι h ∣ (p.val : Y) ∧ (p.val : Y) ∣ ι h ^ p.val := by
  have hj (x : A) (hx : x ∈ G.J p) : ι x = 0 := by
    rw [RingHom.comp_apply, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx), map_zero]
  have hd := hj _ ((N.generates p) ▸ Ideal.mem_span_singleton_self (N.d p))
  have hm : N.d p - (p.val : A) ∈ G.I :=
    Ideal.Quotient.eq.mp ((N.residue p).trans (map_natCast _ _).symm)
  rw [hI, Ideal.mem_span_singleton] at hm
  have hv := map_dvd (ι) hm
  rw [map_sub, hd, zero_sub, dvd_neg, map_natCast] at hv
  refine ⟨hv, ?_⟩
  have hi : h ∈ G.I := hI.symm ▸ Ideal.mem_span_singleton_self _
  have he := hj _ (G.map_I_le p (Ideal.mem_map_of_mem _ hi))
  rw [G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special p, map_add,
    map_pow, map_mul, map_natCast] at he
  exact ⟨-ι (canonicalDelta G.lambda p h), by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left he⟩

section Closed

variable (parameter : A)
local notation "q" => Ideal.Quotient.mk (Ideal.span {ι parameter})
local notation "Z" => Y ⧸ Ideal.span {ι parameter}

include N in
/-- The closed fibre is generated by the untwisted coefficients and the
images of functions. Its structural scalar relation is Frobenius. -/
theorem closed_coefficients (hI : G.I = Ideal.span {parameter}) :
    (p.val : Z) = 0 ∧ ∃ b : A₀ →+* Z,
      (∀ a : A, b (Ideal.Quotient.mk G.I a) = q (ι a)) ∧
      (∀ a, q (t (algebraMap A₀ R a)) = b a ^ p.val) ∧
      ∀ {M : Type u} [CommRing M] (f g : Z →+* M),
        (∀ a, f (b a) = g (b a)) → (∀ a, f (q (t a)) = g (q (t a))) → f = g := by
  have hz : (p.val : Z) = 0 := (map_natCast (q) p.val).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (pullback_parameter N R p parameter hI).1))
  have hi : G.I ≤ RingHom.ker ((q).comp (ι)) := by
    rw [hI, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let b := Ideal.Quotient.lift G.I _ hi
  refine ⟨hz, b, fun _ => rfl, ?_, ?_⟩
  · intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [pullback_scalar, completedResidue_mk]
    change ((q).comp (ι)) (G.phi p a) = ((q).comp (ι)) a ^ p.val
    rw [GlobalPrism.phi, G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special p,
      map_add, map_pow, map_mul, map_natCast, hz, zero_mul, add_zero]
  intro M _ f g hb ht
  have hc (z : C) : f (q (algebraMap C Y z)) = g (q (algebraMap C Y z)) := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := base_approx p z
    let l := ((q).comp (algebraMap C Y)).comp (Ideal.Quotient.mk J)
    have hk : Ideal.span {(p.val : B)} ⊔ IB ≤ RingHom.ker l := by
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ?_
      · rw [RingHom.mem_ker, map_natCast, hz]
      · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]; exact hi
    have hla := RingHom.mem_ker.mp (hk ha)
    rw [map_sub, sub_eq_zero] at hla
    change f (l z) = g (l z)
    rw [hla]
    exact hb (Ideal.Quotient.mk G.I a)
  have eq (z : Y) : f (q z) = g (q z) := by
    let := (completedResidue G p).toAlgebra
    let L := C ⊗[A₀] R
    let j := algebraMap L (AdicCompletion (Ideal.span {(p.val : L)}) L)
    obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (I := Ideal.span {(p.val : L)}) (Submodule.fg_span_singleton _) 1 z
    rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at hx
    obtain ⟨u, hu⟩ := hx
    let qj : L →+* Z := (q).comp j
    have hq : q z = qj x := by
      apply Ideal.Quotient.eq.mpr
      exact Ideal.mem_span_singleton.mpr ((pullback_parameter N R p parameter hI).1.trans ⟨u, hu⟩)
    rw [hq]
    clear hu hq
    induction x using TensorProduct.inductionOn with
    | add x y h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | tmul z a =>
      have he : j (z ⊗ₜ[A₀] a) = algebraMap C Y z * t a := by
        rw [show algebraMap C Y z = j (algebraMap C L z) from
          IsScalarTower.algebraMap_apply C L (AdicCompletion (Ideal.span {(p.val : L)}) L) z]
        change j _ = j _ * j (1 ⊗ₜ[A₀] a)
        rw [← map_mul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have ht' : qj (z ⊗ₜ[A₀] a) = q (algebraMap C Y z) * q (t a) :=
        (congrArg (q) he).trans (map_mul _ _ _)
      rw [ht', map_mul, map_mul, hc, ht]
  exact RingHom.ext fun z => by obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z; exact eq y

end Closed
end Masullo.ADIV.PrimeComparison.HodgeTateZero
