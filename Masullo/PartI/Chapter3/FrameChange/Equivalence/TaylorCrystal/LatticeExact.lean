module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Overlap
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian

/-! Complete I.3.5.7. Successive h-truncations of the p-adic lattices
are exact, including the reduction to the first order. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti MixedTest

local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "Q(" a "," m ")" => (Ideal.span {a}) ^ m
local notation "L(" A "," a "," m "," p ")" => pc(p, A ⧸ Q(a,m))
local notation "π(" A "," a "," m "," p ")" =>
  RingHom.comp (algebraMap (A ⧸ Q(a,m)) L(A,a,m,p)) (Ideal.Quotient.mk (Q(a,m)))

variable {A B : Type} [CommRing A] [CommRing B] {p m n : ℕ} {a : A}

private theorem extend_truncated [IsAdicComplete (pI(p, B)) B] (b : A →+* B)
    (hb : b (a ^ m) = 0) :
    ∃ f : L(A,a,m,p) →+* B, f.comp π(A,a,m,p) = b := by
  have hq : ∀ z ∈ Q(a,m), b z = 0 := by
    rw [Ideal.span_singleton_pow]
    intro z hz
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul,hb,zero_mul]
  let f := Ideal.Quotient.lift _ b hq
  have hf : (pI(p, A ⧸ Q(a,m))).map f ≤ pI(p, B) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  refine ⟨AdicCompletion.liftOfComplete f hf, RingHom.ext fun x => ?_⟩
  exact AdicCompletion.liftOfComplete_algebraMap f hf (Ideal.Quotient.mk (Q(a,m)) x)

private theorem lattice_ext [IsAdicComplete (pI(p, B)) B]
    {f g : L(A,a,m,p) →+* B} (he : f.comp π(A,a,m,p) = g.comp π(A,a,m,p)) :
    f = g := by
  apply AdicCompletion.ringHom_ext (J := pI(p, B)) (Submodule.fg_span_singleton _)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  exact Ideal.Quotient.ringHom_ext he

private theorem complete_quotient [IsNoetherianRing A] [IsAdicComplete (pI(p, A)) A]
    (I : Ideal A) : IsAdicComplete (pI(p, A ⧸ I)) (A ⧸ I) := by
  have h : IsAdicComplete ((pI(p, A)).map (algebraMap A (A ⧸ I))) (A ⧸ I) :=
    (IsAdicComplete.map_algebraMap_iff (pI(p, A)) (A ⧸ I)).mpr
      (IsAdicComplete.of_finite (pI(p, A)) _)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

/-- A transition of the completed lattices is a quotient by the given power. -/
theorem lattice_exact [IsNoetherianRing L(A,a,n,p)] (t : L(A,a,n,p) →+* L(A,a,m,p))
    (ht : t.comp π(A,a,n,p) = π(A,a,m,p)) :
    Function.Surjective t ∧ ∀ x, t x = 0 → ∃ y, x = π(A,a,n,p) (a ^ m) * y := by
  let j := π(A,a,n,p)
  let k := π(A,a,m,p)
  let I := Ideal.span {j (a ^ m)}
  let q := Ideal.Quotient.mk I
  have := complete_p p (A ⧸ Q(a,n))
  have := complete_p p (A ⧸ Q(a,m))
  have := complete_quotient (p := p) I
  have h0 : (q.comp j) (a ^ m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨s,hs⟩ := extend_truncated (p := p) _ h0
  have st : s.comp t = q := by
    apply lattice_ext
    rw [RingHom.comp_assoc,ht,hs]
  have ht0 : ∀ x ∈ I, t x = 0 := by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    have hk : k (a ^ m) = 0 := by
      have hq : Ideal.Quotient.mk (Q(a,m)) (a ^ m) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)
      exact (congrArg (algebraMap _ L(A,a,m,p)) hq).trans (map_zero _)
    have h : t (j (a ^ m)) = k (a ^ m) := RingHom.congr_fun ht _
    rw [map_mul,h,hk,zero_mul]
  let r := Ideal.Quotient.lift I t ht0
  have rs : r.comp s = RingHom.id _ := by
    apply lattice_ext
    rw [RingHom.comp_assoc,hs,← RingHom.comp_assoc]
    exact ht
  constructor
  · intro z
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (s z)
    exact ⟨y,(congrArg r hy).trans (RingHom.congr_fun rs z)⟩
  · intro x hx
    have hz : q x = 0 := (RingHom.congr_fun st x).symm.trans ((congrArg s hx).trans (map_zero _))
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

end Masullo.ADII.Scholze.TaylorCrystal
