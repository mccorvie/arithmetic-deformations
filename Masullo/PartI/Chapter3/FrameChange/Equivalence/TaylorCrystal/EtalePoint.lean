module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Cover
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Lifts
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.AdicCompletion.Pow
import Mathlib.RingTheory.Finiteness.Ideal

/-! Complete I.3.5.7, pp. 111–112. Étale lift of a labelled point
with prescribed toric coordinates agreeing modulo the test ideal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti MixedTest
open scoped TensorProduct
variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  (F : ZFrame d R) (T : PDTest p)
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

private theorem test_radical : T.J ≤ (I(T)).radical := by
  intro x hx
  obtain ⟨y,hy⟩ := QCrys.mem_frobeniusPreimageIdeal.mp (T.pre hx)
  let a := Ideal.Quotient.mk (I(T))
  have hp : (p : T.B ⧸ I(T)) = 0 := by
    rw [← map_natCast a]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert ..))
  have hq : a T.q = 1 := by
    rw [← sub_eq_zero, ← map_one a, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have h := congrArg a hy
  rw [DeltaRing.frobenius_apply, map_add, map_mul, map_natCast, hp, zero_mul, add_zero,
    map_mul, QCrys.map_qInteger, hq, QCrys.qInteger_one_left, hp, zero_mul] at h
  exact ⟨p, Ideal.Quotient.eq_zero_iff_mem.mp h⟩

private theorem agree (a b : R →+* T.B) (M : Ideal T.B)
    (hM : M ≤ (I(T)).radical) (hfg : M.FG)
    (ht : ∀ i, a (F.x (MvPolynomial.X i)) - b (F.x (MvPolynomial.X i)) ∈ T.J)
    (he : ∀ x, a x - b x ∈ M) (x : R) : a x - b x ∈ T.J := by
  rw [← T.closed]
  apply Ideal.mem_iInf.mpr
  intro n
  let J := T.J ⊔ I(T) ^ n
  let π := Ideal.Quotient.mk J
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hM hfg
  have hn : IsNilpotent (M.map π) := by
    refine ⟨k*n, ?_⟩
    rw [← Ideal.map_pow, pow_mul, Ideal.zero_eq_bot]
    apply le_bot_iff.mp
    refine (Ideal.map_mono ((Ideal.pow_right_mono hk n).trans (show I(T) ^ n ≤ J from
      le_sup_right))).trans ?_
    exact (Ideal.map_quotient_self J).le
  let P := MvPolynomial (Fin d) ℤ
  let f := π.comp a
  let g := π.comp b
  have hab : f.comp F.x.toRingHom = g.comp F.x.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [show (MvPolynomial.C z : P) = (z : P) from map_intCast MvPolynomial.C z,
        map_intCast,map_intCast]
    · intro i
      exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_left (ht i))
  let : Algebra P R := F.x.toRingHom.toAlgebra
  let : Algebra P (T.B ⧸ J) := (f.comp F.x.toRingHom).toAlgebra
  have : Algebra.Etale P R := F.etale
  let f' : R →ₐ[P] T.B ⧸ J := { f with commutes' := fun _ => rfl }
  let g' : R →ₐ[P] T.B ⧸ J := { g with commutes' := fun y => (RingHom.congr_fun hab y).symm }
  have hfg' : f' = g' := by
    apply Algebra.FormallyUnramified.ext _ hn
    intro y
    apply Ideal.Quotient.eq.mpr
    change π (a y) - π (b y) ∈ M.map π
    rw [← map_sub]
    exact Ideal.mem_map_of_mem _ (he y)
  exact Ideal.Quotient.eq.mp (AlgHom.congr_fun hfg' x)

private theorem coordinate_lift (b : R →+* T.B) (t : Fin d → T.B)
    (ht : ∀ i, t i - b (F.x (MvPolynomial.X i)) ∈ T.J) :
    ∃ f : R →+* T.B, (∀ i, f (F.x (MvPolynomial.X i)) = t i) ∧
      ∀ x, f x - b x ∈ T.J := by
  let K := Ideal.span (Set.range fun i => t i - b (F.x (MvPolynomial.X i)))
  have hk : K ≤ T.J := Ideal.span_le.mpr (Set.range_subset_iff.mpr ht)
  have hf : K.FG := Submodule.fg_span (Set.finite_range _)
  let M := I(T) ⊔ K
  obtain ⟨k,hk'⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hk.trans (test_radical T)) hf
  have : IsAdicComplete (I(T)) T.B := T.complete
  have : IsAdicComplete M T.B := IsAdicComplete.sup_of_pow_le hk'
  let P := MvPolynomial (Fin d) ℤ
  let c : P →+* T.B := (MvPolynomial.aeval t).toRingHom
  let π := Ideal.Quotient.mk M
  have he : π.comp c = (π.comp b).comp F.x.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [show (MvPolynomial.C z : P) = (z : P) from map_intCast MvPolynomial.C z,
        map_intCast,map_intCast]
    · intro i
      change π (MvPolynomial.aeval t (MvPolynomial.X i)) = π (b (F.x (MvPolynomial.X i)))
      rw [MvPolynomial.aeval_X]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (Ideal.subset_span ⟨i,rfl⟩))
  let : Algebra P R := F.x.toRingHom.toAlgebra
  let : Algebra P T.B := c.toAlgebra
  have : Algebra.Etale P R := F.etale
  let s : R →ₐ[P] T.B ⧸ M := { π.comp b with commutes' := fun z => (RingHom.congr_fun he z).symm }
  obtain ⟨f, h⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete s
  have hft (i) : f (F.x (MvPolynomial.X i)) = t i :=
    (f.commutes (MvPolynomial.X i)).trans (MvPolynomial.aeval_X t i)
  refine ⟨f.toRingHom,hft,agree F T _ _ M (sup_le Ideal.le_radical (hk.trans (test_radical T)))
    (Submodule.FG.sup (Submodule.fg_span ((Set.finite_singleton _).insert _)) hf) ?_ ?_⟩
  · intro i
    change f _ - _ ∈ _
    rw [hft]
    exact ht i
  · exact fun x => Ideal.Quotient.eq.mp (AlgHom.congr_fun h x)

/-- The requested coordinates determine a new étale point with the
same label modulo the closed q-PD ideal. -/
theorem point_lift (b : Ah(R) →+* T.B)
    (hb : b (algebraMap S Ah(R) Polynomial.X) = T.q)
    (t : Fin d → T.B) (ht : ∀ i, t i - b (F.lift.t i) ∈ T.J) :
    ∃ l : Ah(R) →+* T.B, l (algebraMap S Ah(R) Polynomial.X) = T.q ∧
      (∀ i, l (F.lift.t i) = t i) ∧ ∀ x, l x - b x ∈ T.J := by
  have he (i) : F.lift.t i = constIncl R (F.x (MvPolynomial.X i)) :=
    congrArg (algebraMap (S ⊗[ℤ] R) Ah(R)) (F.lift_g_X i)
  obtain ⟨a,ha,hπ⟩ := coordinate_lift F T (b.comp (constIncl R)) t
    (fun i => by rw [RingHom.comp_apply, ← he]; exact ht i)
  have : IsAdicComplete (I(T)) T.B := T.complete
  obtain ⟨l,hl,hl'⟩ := lift_exists (I(T)) a T.q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  refine ⟨l,hl,fun i => ?_,?_⟩
  · rw [he,hl',ha]
  · let π := Ideal.Quotient.mk T.J
    have eq : π.comp l = π.comp b := by
      apply lift_ext (⊥ : Ideal (T.B ⧸ T.J))
      · rw [RingHom.comp_apply, hl, ← map_one π, ← map_sub, Ideal.mem_bot,
          Ideal.Quotient.eq_zero_iff_mem]
        exact T.base
      · rw [RingHom.comp_apply, RingHom.comp_apply, hl, hb]
      · intro x
        rw [RingHom.comp_apply, RingHom.comp_apply, hl']
        exact Ideal.Quotient.eq.mpr (hπ x)
    exact fun x => Ideal.Quotient.eq.mp (RingHom.congr_fun eq x)

end Masullo.ADII.Scholze.TaylorCrystal.Relative
