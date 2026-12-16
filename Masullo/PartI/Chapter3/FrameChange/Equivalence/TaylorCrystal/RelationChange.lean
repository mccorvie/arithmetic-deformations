module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CompletedTest

/-! Complete I.3.5.7, p. 112. The relative equations and their
δ-iterates commute with changing the labelled base test. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {d p : ℕ} [Fact p.Prime] {T U : PDTest p}
  (a : T.B →+* U.B) (c : Fin d → T.B)
local notation "P(" T ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T)

theorem map_delta (d : ℕ) (ha : IsDeltaMap p a) :
    letI := structureMap (Fin d) T.preg
    letI := structureMap (Fin d) U.preg
    IsDeltaMap p (MvPolynomial.map (σ := Fin d × ℕ) a) := by
  let := structureMap (Fin d) T.preg
  let := structureMap (Fin d) U.preg
  apply (isDeltaMap_iff_comp_frobenius (regular _ U.preg) _).mpr
  rw [frob _ T.preg,frob _ U.preg,shift,shift]
  apply ringHom_ext
  · intro b
    simp only [RingHom.comp_apply,eval₂Hom_C,map_C,ha.map_frobenius]
  · intro i
    by_cases hi : i.2 = 0 <;> simp only [RingHom.comp_apply,eval₂Hom_X',map_X,map_add,map_mul,map_pow,map_natCast,
      next,hi,↓reduceIte,map_zero]

theorem relation_map (ha : IsDeltaMap p a) (hq : a T.q = U.q) (i : Fin d) (n : ℕ) :
    MvPolynomial.map a (relation _ T.preg T.q c i n) =
      relation _ U.preg U.q (a ∘ c) i n := by
  let := structureMap (Fin d) T.preg
  let := structureMap (Fin d) U.preg
  induction n with
  | zero =>
    rw [relation,relation,Function.iterate_zero_apply,Function.iterate_zero_apply,
      map_sub,map_mul,QCrys.map_qInteger,map_C,hq,map_X,(map_delta a d ha).map_frobenius,
      map_sub,map_X,map_C]
    rfl
  | succ n ih =>
    rw [relation,relation,Function.iterate_succ_apply',Function.iterate_succ_apply',
      (map_delta a d ha).map_delta]
    exact congrArg (delta p) ih

theorem integral_map (ha : IsDeltaMap p a) (hq : a T.q = U.q) :
    (integral T.preg T.q c).map (MvPolynomial.map a) =
      integral U.preg U.q (a ∘ c) := by
  rw [map_integral,integral]
  congr 2
  funext i
  rw [reduced,reduced,MvPolynomial.map_id,relation_map a c ha hq]

/-- The toric coordinates and the base determine evaluation of every
relative polynomial, including the positive jets. -/
theorem polynomial_unique (g h : P(T) →+* U.B)
    (gd : letI := structureMap (Fin d) T.preg; IsDeltaMap p g)
    (hd : letI := structureMap (Fin d) T.preg; IsDeltaMap p h)
    (hq : g (C T.q) = U.q) (hb : ∀ x, g (C x) = h (C x))
    (hx : ∀ i, g (X (i,0)) = h (X (i,0)))
    (hg : ∀ i, g (relation _ T.preg T.q c i 0) = 0)
    (hh : ∀ i, h (relation _ T.preg T.q c i 0) = 0) : g = h := by
  let := structureMap (Fin d) T.preg
  apply ringHom_ext hb
  rintro ⟨i,_|n⟩
  · exact hx i
  induction n with
  | zero =>
    have u := hg i
    have v := hh i
    rw [relation,Function.iterate_zero_apply,map_sub,map_mul,QCrys.map_qInteger,hq,
      gd.map_frobenius,map_sub,hx,hb,sub_eq_zero] at u
    rw [relation,Function.iterate_zero_apply,map_sub,map_mul,QCrys.map_qInteger,← hb T.q,hq,
      hd.map_frobenius,map_sub,sub_eq_zero] at v
    exact U.regular.left (u.trans v.symm)
  | succ n ih =>
    have he : delta p (X (i,n+1) : P(T)) = X (i,n+2) := by
      rw [variable_delta _ T.preg,next,ite_eq_right (Nat.succ_ne_zero _)]
    rw [← he,gd.map_delta,hd.map_delta,ih]

end Masullo.ADII.Scholze.TaylorCrystal.Relative
