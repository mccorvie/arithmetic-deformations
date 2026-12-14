module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Complete
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete

/-! §II.3.7.1. Passage from residue equations to the marked point on a completed
algebra. The presentation here is over B, before p-adic completion of the pullback.
Its coefficient map can in particular factor through the Adams residue embedding. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open TauCeti MvPolynomial

section

variable (p : ℕ) {B Y T : Type*} [CommRing B] [CommRing Y] [CommRing T]
    [Algebra B T] {V E : Type*} (ε : MvPolynomial V B →+* Y)
local notation "H" => Ideal.span {(p : Y)}
local notation "W" => AdicCompletion H Y
local notation "j" => algebraMap Y W

/-- Equality on the presentation determines a ring map out of the p-completion. -/
theorem completedMark_ext (hε : Function.Surjective ε)
    [IsHausdorff (Ideal.span {(p : T)}) T] {u v : W →+* T}
    (h : ∀ z, u (j (ε z)) = v (j (ε z))) : u = v := by
  have le (m : W →+* T) :
      (H).map (j) ≤ (Ideal.span {(p : T)}).comap m := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      map_natCast]
  apply AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (le u) (le v)
  exact RingHom.ext fun y => by obtain ⟨z,rfl⟩ := hε y; exact h z

/-- A lift of the polynomial coordinates defines a unique point on the completed
pullback modulo K exactly when it takes the chosen equations into K. -/
theorem completedMark_iff (hε : Function.Surjective ε) (g : E → MvPolynomial V B)
    (hg : RingHom.ker ε = Ideal.span (Set.range g)) (t : V → T) (K : Ideal T)
    [IsAdicComplete (Ideal.span {(p : T ⧸ K)}) (T ⧸ K)] :
    (∀ e, aeval t (g e) ∈ K) ↔
      ∃! μ : W →+* T ⧸ K, ∀ z, μ (j (ε z)) = Ideal.Quotient.mk K (aeval t z) := by
  constructor
  · intro ht
    let f := (Ideal.Quotient.mk K).comp (aeval t : MvPolynomial V B →ₐ[B] T).toRingHom
    have hk : RingHom.ker ε ≤ RingHom.ker f := by
      rw [hg]
      apply Ideal.span_le.mpr
      rintro _ ⟨e, rfl⟩
      exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (ht e))
    let q := Ideal.Quotient.lift (RingHom.ker ε) f (fun _ hz => hk hz)
    let r := q.comp (ε.quotientKerEquivOfSurjective hε).symm.toRingHom
    have hr : (H).map r ≤ Ideal.span {(p : T ⧸ K)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    let μ := AdicCompletion.liftOfComplete r hr
    have hm (z) : μ (j (ε z)) = Ideal.Quotient.mk K (aeval t z) :=
      (AdicCompletion.liftOfComplete_algebraMap r hr _).trans
        ((congrArg q (RingHom.quotientKerEquivOfSurjective_symm_apply hε z)).trans
          (Ideal.Quotient.lift_mk _ _ _))
    exact ⟨μ, hm, fun ν hν => completedMark_ext p ε hε fun z => (hν z).trans (hm z).symm⟩
  · rintro ⟨μ, hm, _⟩ e
    have he : ε (g e) = 0 := RingHom.mem_ker.mp (hg.symm ▸ Ideal.subset_span (Set.mem_range_self e))
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hm, he, map_zero, map_zero]

/-- The base and generator formulas for a marking extend to all polynomials. -/
theorem completedMark_formula (t : V → T) (K : Ideal T) (μ : W →+* T ⧸ K)
    (hb : ∀ b, μ (j (ε (MvPolynomial.C b))) = Ideal.Quotient.mk K (algebraMap B T b))
    (hx : ∀ i, μ (j (ε (MvPolynomial.X i))) = Ideal.Quotient.mk K (t i)) :
    ∀ z, μ (j (ε z)) = Ideal.Quotient.mk K (aeval t z) := by
  have h : (μ.comp (j)).comp ε =
      (Ideal.Quotient.mk K).comp (aeval t : MvPolynomial V B →ₐ[B] T).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        aeval_C, hb]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        aeval_X, hx]
  exact RingHom.congr_fun h

/-- Preservation of the chosen lifts implies preservation of the entire marking,
including values represented only in the completion. -/
theorem completedMark_preserves {S : Type*} [CommRing S] [Algebra B S]
    (hε : Function.Surjective ε) {K : Ideal S} {L : Ideal T}
    [IsHausdorff (Ideal.span {(p : T ⧸ L)}) (T ⧸ L)]
    {s : V → S} {t : V → T} {μ : W →+* S ⧸ K} {ν : W →+* T ⧸ L}
    (hμ : ∀ z, μ (j (ε z)) = Ideal.Quotient.mk K (aeval s z))
    (hν : ∀ z, ν (j (ε z)) = Ideal.Quotient.mk L (aeval t z))
    (f : S →ₐ[B] T) (hK : K ≤ L.comap f.toRingHom) (hf : ∀ i, f (s i) = t i) :
    ∀ w a, μ w = Ideal.Quotient.mk K a → ν w = Ideal.Quotient.mk L (f a) := by
  let q := Ideal.quotientMap L f.toRingHom hK
  have he : ν = q.comp μ := by
    apply completedMark_ext p ε hε
    intro z
    rw [RingHom.comp_apply, hμ, hν]
    have ha : f (aeval s z) = aeval t z := by
      rw [MvPolynomial.comp_aeval_apply]
      simp only [hf]
    exact (congrArg (Ideal.Quotient.mk L) ha.symm).trans Ideal.quotientMap_mk.symm
  intro w a ha
  rw [he, RingHom.comp_apply, ha]
  exact Ideal.quotientMap_mk

end

section

open DeltaRing

universe u

variable (p : ℕ) [Fact p.Prime] {B Y : Type*} [CommRing B] [DeltaRing p B] [CommRing Y]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B) (ε : MvPolynomial V B →+* Y)

local notation "W" => AdicCompletion (Ideal.span {(p : Y)}) Y
local notation "j" => algebraMap Y W
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "J" => divisionRelations p d g
local notation "I" => deltaSaturation p (algebraMap B P d) J
local notation "U" => P ⧸ I
local notation "H" => Ideal.span {(p : U)} ⊔ Ideal.span {algebraMap B U d}
local notation "C" => AdicCompletion H U
local notation "x" => fun i : V => algebraMap U C
  (Ideal.Quotient.mk I (FreeDeltaAlgebra.X (Sum.inl i) 0))

/-- Degreewise representability for Theorem II.3.7.1.2 once the completed presentation
is a bounded prism. The equations present the uncompleted pullback over B.
The conclusion includes the marking, its compatibility on every representative,
and uniqueness for arbitrary chosen lifts in the test prism. -/
theorem completedDivision_marked (hε : Function.Surjective ε)
    (hg : RingHom.ker ε = Ideal.span (Set.range g)) :
    letI := quotient I (delta_mem_deltaSaturation p _ J)
    letI := DeltaRing.adicCompletion (show (p : U) ∈ H from
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    ∀ (D : Prism p C), D.IsBounded → D.ideal = Ideal.span {algebraMap B C d} →
    ∃ μ : W →+* C ⧸ D.ideal,
      (∀ z, μ (j (ε z)) = Ideal.Quotient.mk D.ideal (aeval (x) z)) ∧
      ∀ {T : Type u} [CommRing T] [Algebra B T] [DeltaRing p T] (Q : Prism p T),
        Q.IsBounded → Q.ideal = Ideal.span {algebraMap B T d} →
        IsDeltaMap p (algebraMap B T) → ∀ (ν : W →+* T ⧸ Q.ideal) (t : V → T),
        (∀ z, ν (j (ε z)) = Ideal.Quotient.mk Q.ideal (aeval t z)) →
        ∃! f : C →ₐ[B] T, IsDeltaMap p f.toRingHom ∧
          (∀ w a, μ w = Ideal.Quotient.mk D.ideal a → ν w = Ideal.Quotient.mk Q.ideal (f a)) ∧
          ∀ i, f (x i) = t i := by
  let := quotient I (delta_mem_deltaSaturation p _ J)
  let := DeltaRing.adicCompletion (show (p : U) ∈ H from
    Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  intro D hD he
  have hd := boundedPrism_residue_complete D hD ⟨_, he⟩
  have hmem (e) : aeval (x) (g e) ∈ D.ideal := by
    rw [he, Ideal.mem_span_singleton]
    exact (completedDivision_spec p d g).2 e
  obtain ⟨μ, hμ, _⟩ := (completedMark_iff p ε hε g hg (x) D.ideal).mp hmem
  refine ⟨μ, hμ, ?_⟩
  intro T _ _ _ Q hb hQ hT ν t hν
  have hq := boundedPrism_residue_complete Q hb ⟨_, hQ⟩
  have ht (e) : aeval t (g e) ∈ Q.ideal := by
    have hz : ε (g e) = 0 :=
      RingHom.mem_ker.mp (hg.symm ▸ Ideal.subset_span (Set.mem_range_self e))
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hν, hz, map_zero, map_zero]
  obtain ⟨f, ⟨hf, hx⟩, hu⟩ := completedDivision_lift p d g Q hb hQ hT t ht
  have hK : D.ideal ≤ Q.ideal.comap f.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, he, hQ, Ideal.map_span, Set.image_singleton,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact ⟨f, ⟨hf, completedMark_preserves p ε hε hμ hν f hK hx, hx⟩,
    fun k hk => hu k ⟨hk.1, hk.2.2⟩⟩

end

end Masullo.ADIV.PrimeComparison
