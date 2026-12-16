module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Truncation

/-! ADII Lemma 9.5.1, pp. 29–30, Complete Lemma I.3.5.7.1, pp. 112–113.
Factor compatibility for the ordinary jets. On a selected pair the
restriction is the unique bounded jet with those two substitutions.
A change of triple induces the ordinary map on both jet lattices.
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedTriple
open TauCeti
open scoped TensorProduct

-- Use the tensor algebra's ℤ-module on the inner tensor product.
attribute [local instance 2000] Algebra.TensorProduct.instAlgebra Algebra.toModule
attribute [local instance 2100] Semiring.toModule

local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "P₃(" p "," R ")" => pc(p, (R ⊗[ℤ] R) ⊗[ℤ] R)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}

local notation "I(" p "," R ")" => RingHom.ker (multiply p R)
local notation "Js(" p "," R "," s ")" => P₃(p, R) ⧸ (I(p, R) ^ ((s : ℕ) + 1))
local notation "cut(" A "," m ")" =>
  Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ (m : ℕ)}
local notation "Jm(" p "," R "," s "," m ")" => cut(Js(p, R, s), m)
local notation "Cjm(" p "," R "," s "," m ")" =>
  Localization.Away (p : Jm(p, R, s, m))
local notation "ιjm(" p "," R "," s "," m ")" =>
  algebraMap Jm(p, R, s, m) Cjm(p, R, s, m)

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Q(" R ")" => algebraMap S Ah(R) Polynomial.X

private theorem nil_image {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {m : ℕ} {t : A} (ht : t ^ m = 0) : (1 + f t - 1) ^ m = 0 := by
  rw [add_sub_cancel_left, ← map_pow, ht, map_zero]

variable {i j l : ℕ} {U : ZFrame i R} {V : ZFrame j R} {W : ZFrame l R}

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Along any pair leg,
including a repeated slot, the restriction of the triple jet is the
unique bounded evaluation on the two specified factors. -/
public theorem jet_pair (E : MixedTriple F G H p) (s m : ℕ) (A : MixedTest U V p)
    {a b : Ah(R) →+* E.test.B} (ab : Endpoints E.test U V a b)
    (g : A.test.B →+* Cjm(p, R, s, m))
    (hq : g A.test.q = 1 + ιjm(p, R, s, m) (jetH p R s m))
    (ha : ∀ x, g (A.left (constIncl R x)) = E.jet s m (a (constIncl R x)))
    (hb : ∀ x, g (A.right (constIncl R x)) = E.jet s m (b (constIncl R x)))
    {N : ℕ} (hn : ∀ z, ∃ y, (p : Cjm(p, R, s, m)) ^ N * g z = ιjm(p, R, s, m) y) :
    g = (E.jet s m).comp (A.toTest ab) := by
  obtain ⟨hN, hC⟩ := jet_lattice F p s m
  have hp : IsUnit (p : Cjm(p, R, s, m)) := by
    rw [← map_natCast ιjm(p, R, s, m)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨_, _, ha', hb'⟩ := A.toTest_spec ab
  have he : A.toTest ab A.test.q = E.test.q :=
    (congrArg (A.toTest ab) A.endpoints.first.symm).trans
      ((RingHom.congr_fun ha' Q(R)).trans ab.first)
  refine A.bounded_ext hp ?_ ⟨m, ?_⟩ (fun x => ?_) (fun x => ?_) hn
    (fun z => (E.jet_spec s m).2.2.2.2 (A.toTest ab z))
  · rw [RingHom.comp_apply, he, hq, (E.jet_spec s m).1]
  · rw [hq]
    exact nil_image _ (jet_nil p R s m).2
  · exact (ha x).trans (congrArg (E.jet s m) (RingHom.congr_fun ha' _).symm)
  · exact (hb x).trans (congrArg (E.jet s m) (RingHom.congr_fun hb' _).symm)

/-- Three ordinary slot assignments over the same diagonal determine
a substitution on the completed tensor preserving multiplication. -/
public theorem slot_map (p : ℕ) (a b c : R →+* P₃(p, R))
    (ha : ∀ x, multiply p R (a x) = algebraMap R pc(p, R) x)
    (hb : ∀ x, multiply p R (b x) = algebraMap R pc(p, R) x)
    (hc : ∀ x, multiply p R (c x) = algebraMap R pc(p, R) x) :
    ∃ w : P₃(p, R) →+* P₃(p, R), (multiply p R).comp w = multiply p R ∧
      w.comp (first p R) = a ∧ w.comp (second p R) = b ∧ w.comp (third p R) = c := by
  have := MixedTest.complete_p p ((R ⊗[ℤ] R) ⊗[ℤ] R)
  have := MixedTest.complete_p p R
  refine ⟨join p a b c, joint_ext p ?_ ?_ ?_, RingHom.ext (join_first p a b c),
    RingHom.ext (join_second p a b c), RingHom.ext (join_third p a b c)⟩
  · intro x
    rw [RingHom.comp_apply, join_first, ha, (multiply_spec p x).1]
  · intro x
    rw [RingHom.comp_apply, join_second, hb, (multiply_spec p x).2.1]
  · intro x
    rw [RingHom.comp_apply, join_third, hc, (multiply_spec p x).2.2]

private theorem preserves {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    {w : A →+* A} {f : A →+* B} (hw : f.comp w = f) {g : A →+* D} {n : ℕ}
    (hg : RingHom.ker f ^ n ≤ RingHom.ker g) : RingHom.ker f ^ n ≤ RingHom.ker (g.comp w) := by
  have h : (RingHom.ker f).map w ≤ RingHom.ker f := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun hw x).trans (RingHom.mem_ker.mp hx))
  have h' : (RingHom.ker f ^ n).map w ≤ RingHom.ker g := by
    rw [Ideal.map_pow]
    exact (Ideal.pow_right_mono h n).trans hg
  intro x hx
  exact h' (Ideal.mem_map_of_mem w hx)

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Reindexing the three
slots, allowing repetitions and omissions, commutes with the ordinary
jet. The two vertical maps are induced by w and send h to h. -/
public theorem jet_change (E : MixedTriple F G H p) (D : MixedTriple U V W p)
    (s m : ℕ) {a b c : Ah(R) →+* D.test.B} (ab : Endpoints D.test F G a b)
    (bc : Endpoints D.test G H b c) (w : P₃(p, R) →+* P₃(p, R))
    (hw : (multiply p R).comp w = multiply p R)
    (ha : ∀ x, D.jet s m (a (constIncl R x)) =
      ιjm(p, R, s, m) (jetCoeff p R s m (w (first p R x))))
    (hb : ∀ x, D.jet s m (b (constIncl R x)) =
      ιjm(p, R, s, m) (jetCoeff p R s m (w (second p R x))))
    (hc : ∀ x, D.jet s m (c (constIncl R x)) =
      ιjm(p, R, s, m) (jetCoeff p R s m (w (third p R x)))) :
    ∃ (v : Jm(p, R, s, m) →+* Jm(p, R, s, m)) (u : Cjm(p, R, s, m) →+* Cjm(p, R, s, m)),
      v.comp (jetCoeff p R s m) = (jetCoeff p R s m).comp w ∧
      v (jetH p R s m) = jetH p R s m ∧
      u.comp ιjm(p, R, s, m) = (ιjm(p, R, s, m)).comp v ∧
      u.comp (E.jet s m) = (D.jet s m).comp (E.toTest ab bc) := by
  obtain ⟨hN, hC⟩ := jet_lattice F p s m
  have hp : IsUnit (p : Cjm(p, R, s, m)) := by
    rw [← map_natCast ιjm(p, R, s, m)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨hI, hH⟩ := jet_nil p R s m
  obtain ⟨v, u, hv, ht, hu, hq, hl, hm, hr, h⟩ :=
    E.jet_specialize s m hp _ (preserves hw hI) _ hH
  obtain ⟨_, _, ha', hb', hc'⟩ := E.toTest_spec ab bc
  have he : E.toTest ab bc E.test.q = D.test.q :=
    (congrArg (E.toTest ab bc) E.ab.first.symm).trans
      ((RingHom.congr_fun ha' Q(R)).trans ab.first)
  refine ⟨v, u, hv, ht, hu, E.bounded_ext hp ?_ ⟨m, ?_⟩ (fun x => ?_) (fun x => ?_)
    (fun x => ?_) h (fun z => (D.jet_spec s m).2.2.2.2 (E.toTest ab bc z))⟩
  · rw [hq, RingHom.comp_apply, he, (D.jet_spec s m).1]
  · rw [hq]
    exact nil_image _ hH
  · exact ((hl x).trans (ha x).symm).trans (congrArg (D.jet s m) (RingHom.congr_fun ha' _).symm)
  · exact ((hm x).trans (hb x).symm).trans (congrArg (D.jet s m) (RingHom.congr_fun hb' _).symm)
  · exact ((hr x).trans (hc x).symm).trans (congrArg (D.jet s m) (RingHom.congr_fun hc' _).symm)

end Masullo.ADII.Scholze.MixedTriple
