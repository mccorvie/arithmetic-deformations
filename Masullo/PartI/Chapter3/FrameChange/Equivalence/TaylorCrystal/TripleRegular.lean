module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TranslateRegular
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ScalarDescent

/-! Complete I.3.5.7. Regularity on the threefold envelope, including
the denominator of the moving left coordinate. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing Relative MixedTest
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R} {T U : PDTest p}
  (A : MixedTest G H p) (E : MixedTriple F G H p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

theorem bound_restrict (f : T.B →+* U.B) (g : U.B →+* T.B)
    (hq : f T.q = U.q) (he : g.comp f = RingHom.id _)
    (a : T.B) (ha : DivisionBound (I(U)) (f a)) : DivisionBound (I(T)) a := by
  obtain ⟨k,hk⟩ := ha
  refine ⟨k,fun n x hx => ?_⟩
  have h := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_pow,test_ideal_map f hq,map_mul] at h
  have hg : g U.q = T.q := hq ▸ RingHom.congr_fun he T.q
  have h' := Ideal.mem_map_of_mem g (hk n _ h)
  rw [Ideal.map_pow,test_ideal_map g hg,← RingHom.comp_apply,he,RingHom.id_apply] at h'
  exact h'

theorem regular_bound (a : T.B) (ha : DivisionBound (I(T)) a) : IsRegular a := by
  let := T.complete
  obtain ⟨k,hk⟩ := ha
  apply isLeftRegular_iff_isRegular.mp
  intro x y he
  apply (IsHausdorff.eq_iff_smodEq (I := I(T))).mpr
  intro n
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top]
  apply hk
  rw [mul_sub,show a*x = a*y from he,sub_self]
  exact Ideal.zero_mem _

theorem triple_translates : RegularTranslates E.test := by
  let B := mixedTest G H p
  apply (pair_translates B).transfer (B.toTest E.bc) (includePair B E).toric
  intro x hx
  obtain ⟨e,he⟩ := triple_iso B E
  let c := fun i => B.left (F.lift.t i)
  have h : e (base B.test c x) = B.toTest E.bc x :=
    (RingHom.congr_fun he (MvPolynomial.C x)).trans (evaluate_coeff _ _ _ _)
  rw [← h]
  exact regular_equiv _ (regular_base B.test c x hx)

theorem triple_bound_base (a : A.test.B) (ha : DivisionBound (I(A.test)) a) :
    DivisionBound (I(E.test)) (A.toTest E.bc a) := by
  let c := fun i => A.left (F.lift.t i)
  let V := test A.test c (pair_bound A)
  obtain ⟨e,he⟩ := triple_iso A E
  have hb (x) : e (base A.test c x) = A.toTest E.bc x :=
    (RingHom.congr_fun he (MvPolynomial.C x)).trans (evaluate_coeff _ _ _ _)
  have hq : e V.q = E.test.q := (hb _).trans (includePair A E).toric
  apply bound_restrict (T := E.test) (U := V) e.symm.toRingHom e.toRingHom
    (e.symm_apply_eq.mpr hq.symm) (RingHom.ext e.apply_symm_apply)
  have hh : e.symm.toRingHom (A.toTest E.bc a) = base A.test c a :=
    e.symm_apply_eq.mpr (hb _).symm
  erw [hh]
  exact divisionBound_base A.test c a ha

theorem middle_bound (i : Fin e) :
    DivisionBound (I(E.test)) ((E.test.q-1) * E.middle (G.lift.t i)) := by
  let B := mixedTest G H p
  have hb : DivisionBound (I(B.test)) ((B.test.q-1) * B.left (G.lift.t i)) :=
    (right_coordinate (reversePair B) i).2
  have h := triple_bound_base B E _ hb
  have hq : B.toTest E.bc B.test.q = E.test.q := (includePair B E).toric
  rw [map_mul,map_sub,map_one,hq,← RingHom.comp_apply,(B.toTest_spec E.bc).2.2.1] at h
  exact h

theorem first_bound (i : Fin d) :
    DivisionBound (I(E.test)) ((E.test.q-1) * E.left (F.lift.t i)) := by
  let Z := mixedTriple G F H p
  have ab : Endpoints Z.test F G Z.middle Z.left :=
    ⟨Z.ab.second,Z.ab.first,fun x => by rw [← neg_sub]; exact neg_mem (Z.ab.agree x),
      Z.ab.y,Z.ab.x⟩
  have ba : Endpoints E.test G F E.middle E.left :=
    ⟨E.ab.second,E.ab.first,fun x => by rw [← neg_sub]; exact neg_mem (E.ab.agree x),
      E.ab.y,E.ab.x⟩
  obtain ⟨f,⟨fd,fi,fl,fm,fr⟩,_⟩ := E.universal _ _ _ _ ab Z.ac
  obtain ⟨g,⟨gd,gi,gl,gm,gr⟩,_⟩ := Z.universal _ _ _ _ ba E.ac
  have hq : f E.test.q = Z.test.q :=
    (congrArg f E.ab.first.symm).trans ((RingHom.congr_fun fl _).trans Z.ab.second)
  have he : g.comp f = RingHom.id _ := by
    apply (E.universal _ _ _ _ E.ab E.bc).unique
    · refine ⟨gd.comp fd, fun _ h => gi (fi h),?_,?_,?_⟩
      · rw [RingHom.comp_assoc,fl,gm]
      · rw [RingHom.comp_assoc,fm,gl]
      · rw [RingHom.comp_assoc,fr,gr]
    · exact ⟨⟨fun _ => rfl⟩,le_rfl,rfl,rfl,rfl⟩
  apply bound_restrict f g hq he
  rw [map_mul,map_sub,map_one,hq,← RingHom.comp_apply,fl]
  exact middle_bound Z i

end Masullo.ADII.Scholze.TaylorCrystal
