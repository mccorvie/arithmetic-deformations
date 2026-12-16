module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Diagonal
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.7, pp. 111–112. A map out of the completed
single frame respecting the toric coordinates is a δ-map. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing
local notation "S" => Polynomial ℤ
local notation "P(" d ")" => MvPolynomial (Fin d) S
local notation "A(" p "," B ")" => Ideal.span {(p : B), algebraMap S B h}
local notation "D(" p "," B ")" => AdicCompletion (A(p,B)) B
variable {d p : ℕ} [Fact p.Prime] {B : Type} [CommRing B] [Algebra S B]
  (E : EtaleFrame d B) (U : PDTest p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

private theorem int_ext (a b : B →+* U.B)
    (hq : a (algebraMap S B Polynomial.X) = b (algebraMap S B Polynomial.X))
    (ht : ∀ i, a (E.g (MvPolynomial.X i)) = b (E.g (MvPolynomial.X i)))
    (hd : ∀ x, a x - b x ∈ I(U)) : a = b := by
  have : IsAdicComplete (I(U)) U.B := U.complete
  apply sec9h_etale_ext _ E.etale _ _ _ (fun x => IsAdicComplete.le_jacobson _ (hd x))
  have hS : a.comp (algebraMap S B) = b.comp (algebraMap S B) := by
    apply Polynomial.ringHom_ext
    · intro n
      rw [show (Polynomial.C n : S) = (n : S) from map_intCast Polynomial.C n,
        map_intCast, map_intCast]
    · exact hq
  refine MvPolynomial.ringHom_ext (fun s => ?_) ht
  change a (E.g (algebraMap S P(d) s)) = b (E.g (algebraMap S P(d) s))
  rw [E.g.commutes]
  exact RingHom.congr_fun hS s

theorem single_delta [DeltaRing p (D(p,B))] (f : D(p,B) →+* U.B)
    (hq : delta p (algebraMap B (D(p,B)) (algebraMap S B Polynomial.X)) = 0)
    (ht : ∀ i, delta p (algebraMap B (D(p,B)) (E.g (MvPolynomial.X i))) = 0)
    (hfq : f (algebraMap B (D(p,B)) (algebraMap S B Polynomial.X)) = U.q)
    (hft : ∀ i, delta p (f (algebraMap B (D(p,B)) (E.g (MvPolynomial.X i)))) = 0) :
    IsDeltaMap p f := by
  let := U.complete
  let a := algebraMap B (D(p,B))
  let g := f.comp (DeltaRing.frobenius p _)
  let r := (DeltaRing.frobenius p _).comp f
  let q := algebraMap S B Polynomial.X
  have he (x : D(p,B)) (hx : delta p x = 0) (hy : delta p (f x) = 0) : g x = r x := by
    rw [RingHom.comp_apply, RingHom.comp_apply, DeltaRing.frobenius_apply_of_delta_eq_zero hx,
      DeltaRing.frobenius_apply_of_delta_eq_zero hy,map_pow]
  have hg : g (a q) = r (a q) := he _ hq (hfq.symm ▸ U.toric)
  have hr : r (a q) = DeltaRing.frobenius p _ U.q :=
    congrArg (DeltaRing.frobenius p _) hfq
  have hm (u : D(p,B) →+* U.B) (hu : u (a q) = DeltaRing.frobenius p _ U.q) :
      (A(p,B)).map a ≤ (I(U)).comap u := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_map,Ideal.map_span,Set.image_pair,map_natCast,
      Ideal.span_le,Set.pair_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert ..),?_⟩
    change u (a (algebraMap S B (Polynomial.X - 1))) ∈ I(U)
    rw [map_sub,map_one,map_sub,map_one,map_sub,map_one,hu]
    have hx := QCrys.frobenius_sub_one_of_delta_eq_zero U.toric
    rw [map_sub,map_one] at hx
    rw [hx]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  apply (isDeltaMap_iff_comp_frobenius U.preg _).mpr
  apply AdicCompletion.ringHom_ext (Submodule.fg_span ((Set.finite_singleton _).insert _))
    (hm g (hg.trans hr)) (hm r hr)
  apply int_ext E U _ _ hg (fun i => he _ (ht i) (hft i))
  intro x
  change f (DeltaRing.frobenius p _ (a x)) - DeltaRing.frobenius p _ (f (a x)) ∈ I(U)
  rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add,map_pow,map_mul,
    map_natCast,add_sub_add_left_eq_sub,← mul_sub]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert ..))

end Masullo.ADII.Scholze.TaylorCrystal.Relative
