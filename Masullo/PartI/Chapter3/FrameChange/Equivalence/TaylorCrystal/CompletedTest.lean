module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.BoundTransfer
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PrismIdeal
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.DeltaRing.Quotient

/-! Complete I.3.5.7, pp. 111–112. Adjoin toric coordinates to a
q-PD test with a division bound for [p]. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {d p : ℕ} [Fact p.Prime] (T : PDTest p) (c : Fin d → T.B)
local notation "L(" T "," c ")" => integral (PDTest.preg T) (PDTest.q T) c
local notation "P(" T ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T)
local notation "Q(" T "," c ")" => P(T) ⧸ L(T,c)
local notation "D(" T "," c ")" => AdicCompletion (joint T c) (Q(T,c))
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

theorem stable_integral :
    letI := structureMap (Fin d) T.preg
    ∀ x ∈ L(T,c), delta p x ∈ L(T,c) := by
  let := structureMap (Fin d) T.preg
  apply forall_delta_mem_span_iff.mpr
  rintro _ ⟨⟨i,n⟩,rfl⟩
  apply Ideal.subset_span
  refine ⟨(i,n+1), ?_⟩
  simp only [reduced, MvPolynomial.map_id, relation, Function.iterate_succ_apply']

theorem p_joint : (p : Q(T,c)) ∈ joint T c := by
  rw [← map_natCast (Ideal.Quotient.mk (L(T,c)))]
  apply Ideal.mem_map_of_mem
  rw [← map_natCast (C (σ := Fin d × ℕ) (R := T.B))]
  exact Ideal.mem_map_of_mem C (Ideal.subset_span (Set.mem_insert ..))

/-- Quotient and adic completion of the relative polynomial δ-ring. -/
@[expose, instance_reducible] def completedDelta : DeltaRing p (D(T,c)) :=
  letI := structureMap (Fin d) T.preg
  letI := DeltaRing.quotient _ (stable_integral T c)
  DeltaRing.adicCompletion (p_joint T c)

theorem poly_delta :
    letI := structureMap (Fin d) T.preg
    letI := completedDelta T c
    IsDeltaMap p (poly T c) := by
  let := structureMap (Fin d) T.preg
  let := DeltaRing.quotient _ (stable_integral T c)
  let := completedDelta T c
  have hf : IsDeltaMap p (algebraMap (Q(T,c)) (D(T,c))) :=
    ⟨fun x => (delta_adicCompletion_algebraMap (p_joint T c) x).symm⟩
  exact hf.comp (isDeltaMap_quotient_mk (stable_integral T c))

theorem base_delta :
    letI := completedDelta T c
    IsDeltaMap p (base T c) := by
  let := structureMap (Fin d) T.preg
  let := completedDelta T c
  exact (poly_delta T c).comp (coeff _ T.preg)

theorem base_toric :
    letI := completedDelta T c
    delta p (base T c T.q) = 0 := by
  let := completedDelta T c
  rw [← (base_delta T c).map_delta,T.toric,map_zero]

theorem new_toric (i : Fin d) :
    letI := completedDelta T c
    delta p (poly T c (X (i,0))) = 0 := by
  let := structureMap (Fin d) T.preg
  let := completedDelta T c
  rw [← (poly_delta T c).map_delta, variable_delta _ T.preg, next, ite_eq_left rfl, map_zero]

theorem poly_zero (i : Fin d) (n : ℕ) :
    poly T c (relation _ T.preg T.q c i n) = 0 := by
  have h : relation _ T.preg T.q c i n ∈ L(T,c) :=
    Ideal.subset_span ⟨(i,n), MvPolynomial.map_id _⟩
  rw [poly, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

theorem new_relation (i : Fin d) :
    letI := completedDelta T c
    QCrys.qInteger (base T c T.q) p * poly T c (X (i,1)) =
      DeltaRing.frobenius p _ (poly T c (X (i,0)) - base T c (c i)) := by
  let := structureMap (Fin d) T.preg
  let := completedDelta T c
  have he := poly_zero T c i 0
  rw [relation,Function.iterate_zero_apply,map_sub,map_mul,QCrys.map_qInteger,
    (poly_delta T c).map_frobenius,map_sub] at he
  exact sub_eq_zero.mp he

/-- The completed relative presentation with the Frobenius preimage ideal. -/
@[expose] def test (h : DivisionBound (I(T)) (QCrys.qInteger T.q p)) : PDTest p :=
  letI := completedDelta T c
  letI := complete T c
  { B := D(T,c)
    q := base T c T.q
    J := QCrys.frobeniusPreimageIdeal p (base T c T.q)
    toric := base_toric T c
    base := QCrys.sub_one_mem_frobeniusPreimageIdeal (base_toric T c)
    complete := complete T c
    closed := preimage_closed (base_toric T c) (divisionBound_qInteger T c h)
    preg := regular_natCast T c
    regular := regular_qInteger T c
    pre := le_rfl
    gamma := fun _ hx => gamma_preimage (base_toric T c) hx }

end Masullo.ADII.Scholze.TaylorCrystal.Relative
