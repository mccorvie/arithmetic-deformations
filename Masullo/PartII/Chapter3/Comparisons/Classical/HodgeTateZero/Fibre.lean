module

public import Masullo.PartII.Chapter3.PrimewiseComparison
import Masullo.PartII.Chapter3.PrimewiseComparison.Evaluation
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Comparing the ordinary double
reduction of the marked diagonal with the two PD envelopes modulo p.
In particular, the comparison on the unraised variables controls the
cofaces on the whole completed envelope. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateZero

open Crystalline CategoryTheory MvPolynomial
open scoped Simplicial

universe u

section Reduction

variable {U E F : Type u} [CommRing U] [CommRing E] [CommRing F] (p : ℕ)
local notation:max "pI" R:arg => Ideal.span {(p : R)}
local notation:max "hat" R:arg => AdicCompletion (pI R) R
local notation:max "ev" R:arg => AlgHom.toRingHom (AdicCompletion.evalOneₐ (pI R))
local notation:max "j" R:arg => algebraMap R (hat R)

/-- In a ring with d = p modulo h, the reduction modulo h of the
Cartier fibre agrees with reduction modulo p on the crystalline side. -/
theorem switch_reduction (I J : Ideal U) (h d : U) (hi : I = Ideal.span {h})
    (hj : J = Ideal.span {d}) (hd : Ideal.Quotient.mk I d = (p : U ⧸ I))
    (e : (U ⧸ I) ≃+* hat E) :
    ∃ k : (U ⧸ J) →+* E ⧸ pI E,
      (∀ x, k (Ideal.Quotient.mk J x) = ev E (e (Ideal.Quotient.mk I x))) ∧
      RingHom.ker k = Ideal.span {Ideal.Quotient.mk J h} := by
  let f := (ev E).comp (e.toRingHom.comp (Ideal.Quotient.mk I))
  have hz (x : U) : f x = 0 ↔ Ideal.Quotient.mk I d ∣ Ideal.Quotient.mk I x := by
    rw [RingHom.comp_apply, ← RingHom.mem_ker, AdicCompletion.ker_evalOneₐ_eq_map _
      (Submodule.fg_span_singleton _), Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.mem_span_singleton, RingHom.comp_apply, ← map_dvd_iff e, hd, map_natCast]
    rfl
  have hk : J ≤ RingHom.ker f := by
    rw [hj, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hz]
  let k := Ideal.Quotient.lift J f hk
  have kq (x : U) : k (Ideal.Quotient.mk J x) = f x := rfl
  refine ⟨k, kq, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, kq, hz] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq, hi, Ideal.mem_span_singleton] at hy
    have hm := map_dvd (Ideal.Quotient.mk J) hy
    have h0 : Ideal.Quotient.mk J d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hj.symm ▸ Ideal.mem_span_singleton_self _)
    rwa [map_sub, map_mul, h0, zero_mul, sub_zero, ← Ideal.mem_span_singleton] at hm
  · rw [RingHom.mem_ker, kq, hz, Ideal.Quotient.eq_zero_iff_mem.mpr
      (show h ∈ I from hi.symm ▸ Ideal.mem_span_singleton_self _)]
    exact dvd_zero _

/-- Extending a homomorphism to p-completions respects ordinary reduction. -/
theorem complete_map (d : E →+* F) :
    ∃ g : hat E →+* hat F,
      (∀ z, g (j E z) = j F (d z)) ∧
      ∀ x z, ev E x = Ideal.Quotient.mk (pI E) z →
        ev F (g x) = Ideal.Quotient.mk (pI F) (d z) := by
  have hf : pI E ≤ (pI F).comap d.toIntAlgHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact (map_natCast d p).symm ▸ Ideal.mem_span_singleton_self (p : F)
  let g := (AdicCompletion.mapₐ d.toIntAlgHom hf).toRingHom
  have hg (z) : g (j E z) = j F (d z) := AdicCompletion.mapₐ_of d.toIntAlgHom hf z
  refine ⟨g, hg, fun x z h => ?_⟩
  have hz : x - j E z ∈ RingHom.ker (ev E) :=
    RingHom.mem_ker.mpr ((map_sub _ _ _).trans (sub_eq_zero.mpr h))
  rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _),
    Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at hz
  have h' := map_dvd g hz
  rw [map_natCast, map_sub, hg] at h'
  have hm : g x - j F (d z) ∈ RingHom.ker (ev F) := by
    rwa [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _),
      Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton]
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hm
  exact hm

/-- Completeness in the intrinsic p-adic topology. -/
theorem complete_hat (F : Type u) [CommRing F] :
    IsAdicComplete (pI (hat F)) (hat F) := by
  have h := AdicCompletion.isAdicComplete_self (pI F) (Submodule.fg_span_singleton _)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

end Reduction

section Diagram

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (algebraMap A B) Ideal.le_comap_map
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "Y" => adamsPullback G R p
local notation "ι" => RingHom.comp (algebraMap (B ⧸ J) Y)
  (RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B))
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "hat" T:arg => AdicCompletion (pI T) T
local notation:max "ev" T:arg => AlgHom.toRingHom (AdicCompletion.evalOneₐ (pI T))
local notation:max "j" T:arg => algebraMap T (hat T)
local notation "qr" => Ideal.Quotient.mk (pI R)
variable (W : CrystallineFibre G R p) (D : MarkedDiagram N V p)
local notation "U" a:arg => D.algebras.obj a
local notation "I" a:arg => Ideal.map (algebraMap B (U a)) IB
local notation "L" a:arg => Ideal.map (algebraMap B (U a)) J
local notation:max "red" a:arg => Ideal.Quotient.mk (L a)
local notation:max "π" a:arg => Ideal.Quotient.mk (I a)
local notation:max "c" a:arg => algebraMap B (U a)
local notation "E" n:arg => CrystallineFibre.envelope W (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "T" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "varD" proof:arg a:arg => fun i => MarkedDiagram.polynomialMap D proof a (MvPolynomial.X i)

/-- The crystalline equivalence reduces the Cartier fibre to the
uncompleted envelope modulo p, with its exact kernel. -/
theorem closed_map (a : SimplexCategory) (h : A) (hI : G.I = Ideal.span {h})
    (e : ((U a) ⧸ I a) ≃+* hat (T a.len)) :
    ∃ k : ((U a) ⧸ L a) →+* (T a.len) ⧸ pI (T a.len),
      (∀ z, k (red a z) = ev (T a.len) (e (π a z))) ∧
      RingHom.ker k = Ideal.span {(D.point a).mark (ι h)} := by
  let b := (c a).comp (algebraMap A B)
  have hi : I a = Ideal.span {b h} := by rw [hI, Ideal.map_map, Ideal.map_span, Set.image_singleton]
  have hj : L a = Ideal.span {b (N.d p)} := by
    rw [← N.generates p, Ideal.map_map, Ideal.map_span, Set.image_singleton]
  have hd : π a (b (N.d p)) = (p.val : (U a) ⧸ I a) := by
    have hm : N.d p - (p.val : A) ∈ G.I := Ideal.Quotient.eq.mp
      ((N.residue p).trans (map_natCast _ _).symm)
    rw [← map_natCast (π a), ← map_natCast b, Ideal.Quotient.eq, ← map_sub]
    rw [hi, Ideal.mem_span_singleton]
    rw [hI, Ideal.mem_span_singleton] at hm
    exact map_dvd _ hm
  have hm : (D.point a).mark (ι h) = red a (b h) := (D.point a).over _
  rw [hm]
  exact switch_reduction p.val _ _ _ _ hi hj hd e

local notation "aug" n:arg => (eval₂Hom (CrystallineFibre.residue W)
  (fun i : Fin (n+1) × V.generators => qr (Subtype.val (Prod.snd i))))
local notation "K" n:arg => (Ideal.map (AlgHom.toRingHom (MvPolynomial.rename
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators))) (RingHom.ker (aug n)) ⊔
  Ideal.map MvPolynomial.C (pI S))

variable (V) in
/-- The extra summand from the base and the identity renaming do not
change the ideal of the ordinary PD envelope. -/
theorem toric_ideal (n : ℕ) : K n = RingHom.ker (aug n) := by
  have he : (rename (R := S) (id : Fin (n+1) × V.generators → _)).toRingHom =
      RingHom.id _ := by rw [rename_id]; rfl
  rw [he, Ideal.map_id, sup_eq_left, Ideal.map_le_iff_le_comap, RingHom.comap_ker,
    Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
  exact (map_natCast (qr) p.val).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))

variable (V) in
/-- All residue functions have polynomial representatives in one vertex. -/
theorem toric_surjective : Function.Surjective (aug 0) := by
  have hs : Function.Surjective (aeval (R := A₀) (Subtype.val : V.generators → R)) :=
    (AlgHom.range_eq_top _).mp ((Algebra.adjoin_eq_range A₀
      (V.generators : Set R)).symm.trans V.generate)
  let l : MvPolynomial V.generators A₀ →+* MvPolynomial (Fin 1 × V.generators) S :=
    eval₂Hom (MvPolynomial.C.comp (ρ)) (fun i => X (0, i))
  have he : (aug 0).comp l = (qr).comp
      (aeval (R := A₀) (Subtype.val : V.generators → R)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [l, RingHom.comp_apply, eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_C, Ideal.quotientMap_mk, W.residue_coeff]
    · intro i
      simp only [l, RingHom.comp_apply, eval₂Hom_X', AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X]
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨w, rfl⟩ := hs a
  exact ⟨l w, RingHom.congr_fun he w⟩

local notation:max "face" i:arg => CommAlgCat.Hom.hom (D.algebras.map (SimplexCategory.δ i))

/-- The two substitutions on the closed fibre are exactly the PD
cofaces. This uses p-regularity before reducing the target. -/
theorem closed_face (hD : D.IsAdamsDiagonal) (i : Fin 2) (d : (T 0) →+* (T 1))
    (hc : d.comp (E 0).structureMap.toRingHom = (E 1).structureMap.toRingHom)
    (hx : ∀ t, d ((E 0).algebraMap.toRingHom (X (0,t))) =
      (E 1).algebraMap.toRingHom (X ((SimplexCategory.δ i).toOrderHom 0,t)))
    (e : ((U ⦋0⦌) ⧸ I ⦋0⦌) ≃+* hat (T 0))
    (e' : ((U ⦋1⦌) ⧸ I ⦋1⦌) ≃+* hat (T 1))
    (eb : ∀ b, e (π ⦋0⦌ (c ⦋0⦌ b)) = j (T 0) ((E 0).structureMap (Ideal.Quotient.mk IB b)))
    (ex : ∀ t, e (π ⦋0⦌ (varD hD ⦋0⦌ t)) = j (T 0) ((E 0).algebraMap.toRingHom (X t)))
    (eb' : ∀ b, e' (π ⦋1⦌ (c ⦋1⦌ b)) = j (T 1) ((E 1).structureMap (Ideal.Quotient.mk IB b)))
    (ex' : ∀ t, e' (π ⦋1⦌ (varD hD ⦋1⦌ t)) = j (T 1) ((E 1).algebraMap.toRingHom (X t)))
    (w : U ⦋0⦌) (z : T 0) (hw : ev (T 0) (e (π ⦋0⦌ w)) = Ideal.Quotient.mk (pI (T 0)) z) :
    ev (T 1) (e' (π ⦋1⦌ ((face i) w))) = Ideal.Quotient.mk (pI (T 1)) (d z) := by
  obtain ⟨g, hg, hm⟩ := complete_map p.val d
  have hl : I ⦋0⦌ ≤ (I ⦋1⦌).comap (face i).toRingHom := by
    rw [← Ideal.map_le_iff_le_comap]
    exact (Ideal.map_map _ (face i).toRingHom).trans_le
      (congrArg (fun l => (IB).map l) (face i).comp_algebraMap).le
  let f := Ideal.quotientMap (I ⦋1⦌) (face i).toRingHom hl
  have hcomp : IsAdicComplete (pI (hat (T 1))) (hat (T 1)) := complete_hat p.val _
  have hreg : IsLeftRegular (p.val : hat (T 1)) := (crystalline_toric_equiv W D hD ⦋1⦌).1
  have : Fact p.val.Prime := ⟨p.property⟩
  have he : e'.toRingHom.comp f = g.comp e.toRingHom := by
    apply completedPD_equiv_ext (E 0) hreg e (Ideal.Quotient.mk IB) Ideal.Quotient.mk_surjective
      ((π ⦋0⦌).comp (c ⦋0⦌)) ((π ⦋0⦌) ∘ (varD hD ⦋0⦌)) eb ex
    · intro b
      change e' (π ⦋1⦌ ((face i) (c ⦋0⦌ b))) = g (e (π ⦋0⦌ (c ⦋0⦌ b)))
      rw [(face i).commutes, eb', eb, hg, show d ((E 0).structureMap _) = _ from
        RingHom.congr_fun hc (Ideal.Quotient.mk IB b)]
      rfl
    · rintro ⟨l,t⟩
      obtain rfl : l = 0 := Fin.eq_zero l
      change e' (π ⦋1⦌ ((face i) (varD hD ⦋0⦌ (0,t)))) = g (e (π ⦋0⦌ (varD hD ⦋0⦌ (0,t))))
      have hv : (face i) (varD hD ⦋0⦌ (0,t)) = varD hD ⦋1⦌ ((SimplexCategory.δ i).toOrderHom 0,t) :=
        hD.choose_spec.2.2.2.2 (SimplexCategory.δ i) (0,t)
      rw [hv, ex', ex, hg, hx]
  exact (congrArg (ev (T 1)) (RingHom.congr_fun he (π ⦋0⦌ w))).trans (hm _ _ hw)

end Diagram

end Masullo.ADIV.PrimeComparison.HodgeTateZero
