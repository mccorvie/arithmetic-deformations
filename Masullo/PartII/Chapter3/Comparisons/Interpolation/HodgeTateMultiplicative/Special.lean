module

public import Masullo.PartII.Chapter3.PrimewiseComparison
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete II.3.8.3.1. The special fibre of the completed Adams base change. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

universe u
variable {A : Type u} [CommRing A]
local notation "m(" R "," p ")" => Ideal.span {((p : ℕ) : R)}

private theorem res_mem (p : Nat.Primes) (I : Ideal A) (a : A) :
    Ideal.Quotient.mk I a ∈ m(A ⧸ I,p) ↔ a ∈ m(A,p) ⊔ I := by
  have e := Ideal.comap_map_mk (show I ≤ m(A,p) ⊔ I from le_sup_right)
  rw [Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_span,
    Set.image_singleton, map_natCast] at e
  exact Iff.of_eq (congrArg (a ∈ ·) e)

private theorem complete_mem (p : Nat.Primes) {C : Type u} [CommRing C]
    (e : AdicCompletion m(A,p) A ≃+* C) (a : A) :
    e (algebraMap A (AdicCompletion m(A,p) A) a) ∈ m(C,p) ↔ a ∈ m(A,p) := by
  have h := AdicCompletion.algebraMap_mem_map_pow_iff (I := m(A,p)) 1 (x := a)
  rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast] at h
  rw [← h, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    ← map_natCast e p.val, map_dvd_iff e]

private theorem complete_surj (p : Nat.Primes) {C : Type u} [CommRing C]
    (e : AdicCompletion m(A,p) A ≃+* C) (x : C) :
    ∃ a : A, x - e (algebraMap A (AdicCompletion m(A,p) A) a) ∈ m(C,p) := by
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p.val : A)) 1 y
  rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast] at ha
  refine ⟨a, ?_⟩
  rw [← map_sub, Ideal.mem_span_singleton, ← map_natCast e p.val]
  exact map_dvd e (Ideal.mem_span_singleton.mp ha)

variable (G : GlobalPrism A) (p : Nat.Primes)
local notation "R" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Q" => A ⧸ G.J p
local notation "π" => RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B)

private theorem completedIso (N : Normalization G) :
    ∃ e : AdicCompletion m(Q,p) Q ≃+* C, ∀ x : A,
      e (algebraMap Q _ (Ideal.Quotient.mk (G.J p) x)) = π x :=
  by
    let e := completedBaseEquiv G p
    have hJ : (G.J p).map (algebraMap A (AdicCompletion (m(A,p) ⊔ G.I) A)) =
        Ideal.map e.toRingHom J := by
      rw [Ideal.map_map]
      exact congrArg (fun f => (G.J p).map f) e.toAlgHom.comp_algebraMap.symm
    let eJ := Ideal.quotientEquivAlg J _ e hJ
    obtain ⟨d, hd⟩ := G.comparison_quotient p (N.bounded p)
    refine ⟨d.trans eJ.toRingEquiv.symm, fun x => ?_⟩
    apply eJ.toRingEquiv.symm_apply_eq.mpr
    exact (hd x).trans ((Ideal.quotientEquivAlg_mk _ e hJ (algebraMap A B x)).trans
      (congrArg (Ideal.Quotient.mk _) (e.commutes x))).symm

/-- The actual coefficient map on special fibres of the Adams pullback. -/
@[expose] public def specialAdams : (R ⧸ m(R,p)) →+* (C ⧸ m(C,p)) :=
  Ideal.quotientMap _ (completedResidue G p) (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast])

private theorem specialAdams_eval (a : A) :
    specialAdams G p (Ideal.Quotient.mk _ (Ideal.Quotient.mk G.I a)) =
      (Ideal.Quotient.mk m(C,p) (π a)) ^ p.val := by
  have h : (p.val : C ⧸ m(C,p)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk m(C,p)), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [specialAdams, Ideal.quotientMap_mk, completedResidue_mk, GlobalPrism.phi,
    G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special]
  simp only [RingHom.comp_apply, map_add, map_mul, map_natCast, h, zero_mul, add_zero, map_pow]


/-- The characteristic-p Adams map is surjective up to one Frobenius. -/
public theorem specialAdams_pow (N : Normalization G) (y : C ⧸ m(C,p)) :
    y ^ p.val ∈ (specialAdams G p).range := by
  obtain ⟨e, he⟩ := completedIso G p N
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, hr⟩ := complete_surj p e x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [he a] at hr
  refine ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk G.I a), ?_⟩
  rw [specialAdams_eval, Ideal.Quotient.eq.mpr hr]

/-- The only elements killed by the special-fibre Adams map are nilpotent. -/
public theorem specialAdams_ker (N : Normalization G) :
    RingHom.ker (specialAdams G p) ≤ nilradical (R ⧸ m(R,p)) := by
  obtain ⟨e, he⟩ := completedIso G p N
  intro z hz
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [RingHom.mem_ker, specialAdams_eval, ← map_pow, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem, ← he, complete_mem, res_mem] at hz
  have ha : a ∈ (m(A,p) ⊔ G.I).radical := by
    rw [G.radical_eq]
    exact Ideal.mem_radical_iff.mpr ⟨p.val, hz⟩
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
  refine show IsNilpotent _ from ⟨n, ?_⟩
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, res_mem]
  exact hn

end Masullo.ADIV.PrimeComparison.HodgeTateCup
