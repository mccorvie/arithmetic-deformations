module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Right
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Integral
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Overlap
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Reindex
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection

/-! ADII v1 Theorem 9.4.1, pp. 28–32, Complete I.3.5.6.1 and §I.3.5.7,
pp. 110–115. Use the mixed triple envelope to reduce integral composition
to a scalar descent problem for the two auxiliary frames. The envelope,
the three restriction maps, the comparison on the triple and its overlap
identity are constructed independently of this descent condition.
-/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct


local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}


namespace MixedTriple

variable (E : MixedTriple F G H p)

/-- Scalar descent holds unconditionally at good primes. -/
public theorem descends_of_lt {m : ℕ} (hm : m < p) : E.Descends m :=
  fun z _ => E.diagonal_integral hm z

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H) (T : CanonicalFrameChange F H)

/-- Paper: Complete (I.3.5.7.1)–(I.3.5.7.2), p. 112. If the three
restricted comparisons are expressed by restriction to a common module,
the comparison at c is precisely the identification of its two restrictions.
The modules at c need not be definitionally equal. -/
public theorem comparison_of_restrictions (X : QObj F) (N : ModuleCat.{0} E.test.B)
    (ca : (extendScalars E.left).obj X.M ≅ N)
    (cb : (extendScalars E.middle).obj (P.equiv.functor.obj X).M ≅ N)
    (cc : (extendScalars E.right).obj (Q.equiv.functor.obj (P.equiv.functor.obj X)).M ≅ N)
    (cc' : (extendScalars E.right).obj (T.equiv.functor.obj X).M ≅ N)
    (hab : (P.tested E.ab).app X = cb ≪≫ ca.symm)
    (hbc : (Q.tested E.bc).app (P.equiv.functor.obj X) = cc ≪≫ cb.symm)
    (hac : (T.tested E.ac).app X = cc' ≪≫ ca.symm) :
    (E.comparison P Q T).app X = cc ≪≫ cc'.symm := by
  change (Q.tested E.bc).app (P.equiv.functor.obj X) ≪≫ (P.tested E.ab).app X ≪≫
    ((T.tested E.ac).app X).symm = _
  rw [hab, hbc, hac]
  apply Iso.ext
  change (cc.hom ≫ cb.inv) ≫ (cb.hom ≫ ca.inv) ≫ ca.hom ≫ cc'.inv = cc.hom ≫ cc'.inv
  rw [Category.assoc, Category.assoc cb.hom, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

/-- Paper: ADII (9.5.1)–(9.5.2), pp. 30–31. The completed lattice
condition at one prime is exactly integral diagonal evaluation of
the coefficients of the comparison on this triple test. -/
public theorem completed_iff (X : QObj F) {m : ℕ} (hm : 0 < m)
    (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    let Z := T.equiv.functor.obj X
    let x := (T.precIso m X).symm (P.precIso m X
      (Q.precIso m (P.equiv.functor.obj X) (QObj.precOf m v)))
    (∃ (k : Bm(R, m) →ₐ[Ah(R)] C(R, m, p)) (y : L(R, m, p) ⊗[Ah(R)] Z.M),
      k.toLinearMap.rTensor Z.M x =
        (IsScalarTower.toAlgHom Ah(R) L(R, m, p) C(R, m, p)).toLinearMap.rTensor Z.M y) ↔
    ∀ l : Z.M →ₗ[Ah(R)] Ah(R), ∃ y, E.diagonal m (E.coefficient P Q T X v l) = ι(R, m, p) y := by
  intro Z x
  have := Z.finite
  have := Z.projective
  let z := (E.comparison P Q T).hom.app X
    (gen E.right (Q.equiv.functor.obj (P.equiv.functor.obj X)).M v)
  have h := lattice_iff E.right Z.M (E.diagonal m) _ (E.diagonal_spec m).2.2.1
    (structure_eq R m p) (IsScalarTower.toAlgHom Ah(R) L(R, m, p) C(R, m, p))
    z ((E.openAlg m).toLinearMap.rTensor Z.M x) (E.comparison_diagonal P Q T hm X v)
  constructor
  · rintro ⟨k, y, hy⟩
    rw [E.openAlg_unique m k] at hy
    exact h.mp ⟨y, hy⟩
  · exact fun hc => ⟨E.openAlg m, h.mpr hc⟩

end MixedTriple

namespace CanonicalFrameChange
open QObj

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H) (T : CanonicalFrameChange F H)

/-- Paper: ADII Theorem 9.4.1, pp. 31–32. Exact integral descent
criterion on the canonical mixed triple. Only scalar coefficients
fixed by both auxiliary dilations are tested, at primes at most m. -/
public theorem comp_integral_iff_mixed (X : QObj F) (m : ℕ)
    (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    (∃ w : (T.equiv.functor.obj X).M, T.precIso m X (precOf m w) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v))) ↔
    2 ≤ m → ∀ (p : ℕ) [Fact p.Prime], p ≤ m →
      let E := mixedTriple F G H p
      ∀ l : (T.equiv.functor.obj X).M →ₗ[Ah(R)] Ah(R),
        ∃ y, E.diagonal m (E.coefficient P Q T X v l) = ι(R, m, p) y := by
  rw [comp_integral_iff_completed]
  constructor
  · intro h hm p hp hd
    exact ((mixedTriple F G H p).completed_iff P Q T X (by omega : 0 < m) v).mp
      (h hm p hp.out (Nat.dvd_factorial hp.out.pos (Nat.le.step hd)))
  · intro h hm Z x p hp _
    have : Fact p.Prime := ⟨hp⟩
    apply ((mixedTriple F G H p).completed_iff P Q T X (by omega : 0 < m) v).mpr
    by_cases hd : p ≤ m
    · exact h hm p hd
    · exact fun _ => (mixedTriple F G H p).diagonal_integral (Nat.lt_of_not_ge hd) _

/-- A finite integral sufficient condition on just the coefficients
of one comparison vector. The precision in p is determined by the
denominator bound, including when p is two. -/
public theorem comp_integral_of_coeff_congr (X : QObj F) (m : ℕ)
    (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M)
    (hc : 2 ≤ m → ∀ (p : ℕ) [Fact p.Prime], p ≤ m →
      let E := mixedTriple F G H p
      ∀ l : (T.equiv.functor.obj X).M →ₗ[Ah(R)] Ah(R), ∃ a : Ah(R),
        E.coefficient P Q T X v l - E.right a ∈
          pI(p, E.test.B) ^ (2 * (m - 1)) ⊔ Ideal.span {E.test.q - 1} ^ m) :
    ∃ w : (T.equiv.functor.obj X).M, T.precIso m X (precOf m w) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)) := by
  apply (comp_integral_iff_mixed P Q T X m v).mpr
  intro hm p hp hpm E l
  obtain ⟨a, ha⟩ := hc hm p hpm l
  exact E.integral_of_congr a ha

/-- Paper: Complete §I.3.5.7, pp. 112–115. Integral preimages in the
completed third module imply the exact input to precision detection.
For a given m they are needed only at primes at most m. -/
public theorem comp_integral_of_right
    (hd : ∀ (p : ℕ) [Fact p.Prime], (mixedTriple F G H p).RightDescent P Q T)
    (X : QObj F) (m : ℕ) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    ∃ w : (T.equiv.functor.obj X).M, T.precIso m X (precOf m w) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)) := by
  apply comp_integral_of_coeff_congr P Q T X m v
  intro _ p hp _ E l
  obtain ⟨a, ha⟩ := E.coefficient_approx P Q T (hd p) X v l (2 * (m - 1))
  exact ⟨a, Ideal.mem_sup_left ha⟩

/-- The integral input of the coherence theorem follows from scalar
descent on the triple envelopes. No compatible choices of representatives
at different precisions or primes are required. -/
public theorem comp_integral_of_mixed
    (hd : ∀ (m : ℕ), 2 ≤ m → ∀ (p : ℕ) [Fact p.Prime], p ≤ m →
      (mixedTriple F G H p).Descends m)
    (X : QObj F) (m : ℕ) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    ∃ w : (T.equiv.functor.obj X).M, T.precIso m X (precOf m w) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)) := by
  apply (comp_integral_iff_mixed P Q T X m v).mpr
  intro hm p hp hpm E l
  exact hd m hm p hpm _ (E.coefficient_fixed P Q T X v l)

/-- Paper: ADII Theorem 9.4.1, pp. 28, 32. For fixed changes of frames, the
scalar descent condition suffices for a unique composition isomorphism
realizing the prescribed open comparisons at every precision. -/
public theorem existsUnique_comp_iso_of_mixed
    (hd : ∀ (m : ℕ), 2 ≤ m → ∀ (p : ℕ) [Fact p.Prime], p ≤ m →
      (mixedTriple F G H p).Descends m) :
    ∃! c : P.equiv.functor ⋙ Q.equiv.functor ≅ T.equiv.functor,
      ∀ (m : ℕ) (X : QObj F) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M),
        T.precIso m X (precOf m ((c.hom.app X).f v)) =
          P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)) :=
  existsUnique_comp_iso P Q T (comp_integral_of_mixed P Q T hd)

end CanonicalFrameChange

namespace MixedTriple

section Higher

-- Use the tensor algebra's ℤ-module on the inner tensor product.
attribute [local instance 2000] Algebra.TensorProduct.instAlgebra Algebra.toModule
attribute [local instance 2100] Semiring.toModule
local notation "P₃(" p "," R ")" => pc(p, (R ⊗[ℤ] R) ⊗[ℤ] R)

local notation "I(" p "," R ")" => RingHom.ker (multiply p R)
local notation "Js(" p "," R "," s ")" => P₃(p, R) ⧸ (I(p, R) ^ ((s : ℕ) + 1))
local notation "cut(" A "," m ")" =>
  Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ (m : ℕ)}
local notation "Jm(" p "," R "," s "," m ")" => cut(Js(p, R, s), m)
local notation "Cjm(" p "," R "," s "," m ")" =>
  Localization.Away (p : Jm(p, R, s, m))

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. One and the same
specialization from every higher jet recovers all three pair diagonals. -/
public theorem jet_legs (E : MixedTriple F G H p) (s m : ℕ) :
    ∃ u : Cjm(p, R, s, m) →+* C(R, m, p),
      u.comp (E.jet s m) = E.diagonal m ∧
      u.comp ((E.jet s m).comp E.legAB) = (mixedTest F G p).diagonal m ∧
      u.comp ((E.jet s m).comp E.legBC) = (mixedTest G H p).diagonal m ∧
      u.comp ((E.jet s m).comp E.legAC) = (mixedTest F H p).diagonal m := by
  obtain ⟨_, u, _, _, _, _, hu⟩ := E.jet_diagonal s m
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hu, E.legAB_spec.2.2.2.2 m]
  · rw [← RingHom.comp_assoc, hu, E.legBC_spec.2.2.2.2 m]
  · rw [← RingHom.comp_assoc, hu, E.legAC_spec.2.2.2.2 m]

end Higher
end MixedTriple

open MonoidalCategory

/-- Paper: ADII Theorem 9.4.1, pp. 31–32, Complete I.3.5.6.1,
pp. 114–115. For a family of canonical frame changes, preimages for
the integral restriction triangles suffice for the monoidal composition
maps, fibre and precision formulas, and coherence over four frames. -/
public theorem exists_frameChange_cocycle_of_mixed
    (Φ : ∀ {d₁ d₂ : ℕ} (G₁ : ZFrame d₁ R) (G₂ : ZFrame d₂ R), CanonicalFrameChange G₁ G₂)
    (hd : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
      (p : ℕ) [Fact p.Prime],
      (mixedTriple F₁ F₂ F₃ p).RightDescent (Φ F₁ F₂) (Φ F₂ F₃) (Φ F₁ F₃)) :
    ∃ (c : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        (Φ F₁ F₂).equiv.functor ⋙ (Φ F₂ F₃).equiv.functor ≅ (Φ F₁ F₃).equiv.functor),
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        letI := (Φ F₁ F₂).braided
        letI := (Φ F₂ F₃).braided
        letI := (Φ F₁ F₃).braided
        NatTrans.IsMonoidal (c F₁ F₂ F₃).hom) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
          (X : QObj F₁) (v : ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
        (Φ F₁ F₃).fiberIso X (((c F₁ F₂ F₃).hom.app X).f v) -
            (Φ F₁ F₂).fiberIso X ((Φ F₂ F₃).fiberIso ((Φ F₁ F₂).equiv.functor.obj X) v) ∈
          (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) X.M)) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R) (m : ℕ)
          (X : QObj F₁)
          (w : QObj.precTensor R m
            ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
        (Φ F₁ F₃).precIso m X (QObj.precTensorMap m ((c F₁ F₂ F₃).hom.app X).f w) =
          (Φ F₁ F₂).precIso m X ((Φ F₂ F₃).precIso m ((Φ F₁ F₂).equiv.functor.obj X) w)) ∧
      ∀ {d₁ d₂ d₃ d₄ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (F₄ : ZFrame d₄ R) (X : QObj F₁),
        ((Φ F₃ F₄).equiv.functor.map ((c F₁ F₂ F₃).hom.app X) ≫ (c F₁ F₃ F₄).hom.app X :
          (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
            (Φ F₁ F₄).equiv.functor.obj X) =
          ((c F₂ F₃ F₄).hom.app ((Φ F₁ F₂).equiv.functor.obj X) ≫ (c F₁ F₂ F₄).hom.app X :
            (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
              (Φ F₁ F₄).equiv.functor.obj X) := by
  apply exists_frameChange_cocycle_of_integral Φ
  intro _ _ _ F₁ F₂ F₃
  exact CanonicalFrameChange.comp_integral_of_right (Φ F₁ F₂) (Φ F₂ F₃) (Φ F₁ F₃)
    (hd F₁ F₂ F₃)

end Masullo.ADII.Scholze
