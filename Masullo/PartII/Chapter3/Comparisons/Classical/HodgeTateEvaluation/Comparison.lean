module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Envelope

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The comparison from the reduced crystalline envelopes to exterior powers
on the root algebra. An arbitrary reduced one-cocycle supplies a PD path
by evaluating the alternating relation on triples. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open Crystalline HodgeTateForms HodgeTateCartier MvPolynomial

universe u

section Pair

variable {Z R : Type u} [CommRing Z] [CommRing R] [Algebra Z R]
local notation "b" => algebraMap Z R

private theorem refl_near (M : DividedPowerRing.{u}) (f : R →+* M) : Near (b) M f f :=
  ⟨fun _ => rfl,fun _ => by rw [sub_self]; exact M.ideal.zero_mem⟩

private theorem symm_near {M : DividedPowerRing.{u}} {f g : R →+* M}
    (h : Near (b) M f g) : Near (b) M g f :=
  ⟨fun _ => (h.1 _).symm, fun _ => by rw [← neg_sub]; exact M.ideal.neg_mem (h.2 _)⟩

private def pair (M : DividedPowerRing.{u}) (f g : R →+* M) (h : Near (b) M f g) :
    Points Z R 1 M where
  pt := ![f,g]
  near i j := by
    fin_cases i <;> fin_cases j
    · exact refl_near M f
    · exact h
    · exact symm_near h
    · exact refl_near M g

private def triple (M : DividedPowerRing.{u}) (f g l : R →+* M)
    (h : Near (b) M f g) (k : Near (b) M g l) : Points Z R 2 M where
  pt := ![f,g,l]
  near i j := by
    have e (t : Fin 3) : Near (b) M f (![f,g,l] t) := by
      fin_cases t
      · exact refl_near M f
      · exact h
      · exact near_trans _ h k
    exact near_trans _ (symm_near (e i)) (e j)

/-- Regard a degree-one cochain as a function on pairs, extending by
zero off the near pairs. Only near pairs enter the formulas. -/
def asPath (F : (M : DividedPowerRing.{u}) → Points Z R 1 M → M)
    (M : DividedPowerRing.{u}) (f g : R →+* M) : M := by
  classical
  exact if h : Near (b) M f g then F M (pair M f g h) else 0

theorem asPath_apply (F : (M : DividedPowerRing.{u}) → Points Z R 1 M → M)
    (M : DividedPowerRing.{u}) (f : Points Z R 1 M) :
    asPath F M (f.pt 0) (f.pt 1) = F M f := by
  rw [asPath, dite_eq_left (f.near 0 1)]
  apply congrArg (F M)
  apply Points.ext
  funext i
  fin_cases i <;> rfl

theorem asPath_cocycle {F : (M : DividedPowerRing.{u}) → Points Z R 1 M → M}
    (hF : Natural F) (h : coboundary F = 0) :
    IsPDPath (b) (asPath F) := by
  constructor
  · intro M f g l hn hk
    let x := triple M f g l hn hk
    have he := congrFun (congrFun h M) x
    rw [coboundary, Fin.sum_univ_three] at he
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl,
      pow_zero, pow_one, neg_one_sq, one_zsmul, neg_one_zsmul, Pi.zero_apply,
      ← asPath_apply F] at he
    change asPath F M g l + -asPath F M f l + asPath F M f g = 0 at he
    linear_combination he
  intro M N t ht f g hn
  let a := pair M f g hn
  exact (congrArg t (asPath_apply F M a)).trans
    ((hF _ ht a).trans (asPath_apply F N (a.map t ht)).symm)

end Pair

namespace Frame

variable {S : DividedPowerRing.{u}} {V Z W : Type u} [CommRing Z] [LinearOrder W] [Fintype W]
    (p : ℕ) [Fact p.Prime] (y : W → Z) {n : ℕ}

local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "Ω" j:arg => (⋀[U]^j (KaehlerDifferential Z U))
local notation:max "pI" p:arg T:arg => Ideal.span {(p : T)}
local notation:max "obj" E:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object E)
local notation:max "bar" p:arg E:arg => (obj E ⧸ pI p (obj E))
local notation:max "q" p:arg E:arg => Ideal.Quotient.mk (pI p (obj E))

variable (B : Frame S V Z (MvPolynomial W Z ⧸ rootIdeal p y))
    {I : Ideal (MvPolynomial (Fin (n+1) × V) S)}
    {J : Ideal (MvPolynomial (Fin (n+2) × V) S)}

/-- Degreewise additive comparison on the actual polynomial envelopes modulo p. -/
def compare
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (hz : (p : Z) = 0) (h : B.Valid I) : bar p E →+ Ω n :=
  (evaluateForm p y hz n).comp (B.pull E h p hz).toAddMonoidHom

theorem compare_apply
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (hz : (p : Z) = 0) (h : B.Valid I) (w : bar p E) :
    B.compare p y E hz h w = evaluateForm p y hz n (B.pull E h p hz w) := by
  unfold compare
  rfl

/-- The de Rham differential agrees with the alternating sum of the
cofaces from `rename_pd`, after reduction. -/
theorem compare_coboundary
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (hz : (p : Z) = 0) (h : B.Valid I) (k : B.Valid J)
    (e : Fin (n+2) → E.object →+* H.object)
    (he : ∀ i, Reindex E H i.succAbove (e i)) (w : bar p E) :
    B.compare p y H hz k (∑ i, (-1 : ℤ)^i.val • modMap E H p (e i) w) =
      formDTo p y (partials p y hz) hz (n+1) (B.compare p y E hz h w) := by
  rw [compare_apply, compare_apply, B.pull_coboundary E H h k p hz e he,
    evaluateForm_coboundary _ _ _ (B.pull_natural E h p hz w)]

variable {I₁ : Ideal (MvPolynomial (Fin 2 × V) S)}
    {I₂ : Ideal (MvPolynomial (Fin 3 × V) S)}

/-- The triple equation in the reduced envelope gives the cocycle
on all near points of the root algebra. -/
theorem path_of_closed
    {h₁ : S.ideal.map C ≤ I₁} (L : DividedPowerEnvelope S C I₁ h₁)
    {h₂ : S.ideal.map C ≤ I₂} (T : DividedPowerEnvelope S C I₂ h₂)
    (hz : (p : Z) = 0) (l : B.Valid I₁) (t : B.Valid I₂)
    (e : Fin 3 → L.object →+* T.object)
    (he : ∀ i, Reindex L T i.succAbove (e i)) (w : bar p L)
    (hw : ∑ i, (-1 : ℤ)^i.val • modMap L T p (e i) w = 0) :
    IsPDPath (algebraMap Z U) (asPath (B.pull L l p hz w)) := by
  apply asPath_cocycle (B.pull_natural L l p hz w)
  rw [← B.pull_coboundary L T l t p hz e he, hw, map_zero]

/-- The consecutive edge `[i,i+1]` of the n-simplex. -/
@[expose] def adjacent (i : Fin n) : Fin 2 → Fin (n+1) := ![i.castSucc, i.succ]

/-- On consecutive edges of the reduced envelope, pullback is the
pointwise product of the pulled-back paths. -/
theorem pull_edges
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {h₁ : S.ideal.map C ≤ I₁} (L : DividedPowerEnvelope S C I₁ h₁)
    (hz : (p : Z) = 0) (h : B.Valid I) (l : B.Valid I₁)
    (e : Fin n → L.object →+* E.object) (he : ∀ i, Reindex L E (adjacent i) (e i))
    (w : Fin n → bar p L) (a : bar p E) (r : U)
    (ha : ∀ (M : DividedPowerRing.{u}) (f : Points Z U n M), B.pull E h p hz a M f = f.pt 0 r) :
    B.pull E h p hz (a * ∏ i, modMap L E p (e i) (w i)) =
      edges r (fun i => asPath (B.pull L l p hz (w i))) := by
  rw [map_mul, map_prod]
  funext M f
  simp only [Pi.mul_apply, Finset.prod_apply, ha, edges]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [B.pull_reindex L E l h p hz _ (he i)]
  exact (asPath_apply _ _ (f.reindex (adjacent i))).symm

/-- The comparison sends the successive product of arbitrary reduced
one-cocycles to their exterior product, with initial coefficient. -/
theorem compare_edges
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {h₁ : S.ideal.map C ≤ I₁} (L : DividedPowerEnvelope S C I₁ h₁)
    {h₂ : S.ideal.map C ≤ I₂} (T : DividedPowerEnvelope S C I₂ h₂)
    (hz : (p : Z) = 0) (h : B.Valid I) (l : B.Valid I₁) (t : B.Valid I₂)
    (e : Fin n → L.object →+* E.object) (he : ∀ i, Reindex L E (adjacent i) (e i))
    (d : Fin 3 → L.object →+* T.object) (hd : ∀ i, Reindex L T i.succAbove (d i))
    (w : Fin n → bar p L) (hw : ∀ j, ∑ i, (-1 : ℤ)^i.val • modMap L T p (d i) (w j) = 0)
    (a : bar p E) (r : U)
    (ha : ∀ (M : DividedPowerRing.{u}) (f : Points Z U n M), B.pull E h p hz a M f = f.pt 0 r) :
    B.compare p y E hz h (a * ∏ i, modMap L E p (e i) (w i)) =
      r • exteriorPower.ιMulti U n
        (fun i => edgeForm p y hz (asPath (B.pull L l p hz (w i)))) := by
  rw [compare_apply, B.pull_edges p y E L hz h l e he w a r ha]
  exact evaluateForm_edges p y hz r
    (fun i => B.path_of_closed p y L T hz l t d hd (w i) (hw i))

/-- The signed cofaces of an Alexander–Whitney monomial compare to
the wedge with the differential of its coefficient placed first. -/
theorem compare_edges_coboundary
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    {h₁ : S.ideal.map C ≤ I₁} (L : DividedPowerEnvelope S C I₁ h₁)
    {h₂ : S.ideal.map C ≤ I₂} (T : DividedPowerEnvelope S C I₂ h₂)
    (hz : (p : Z) = 0)
    (h : B.Valid I) (k : B.Valid J) (l : B.Valid I₁) (t : B.Valid I₂)
    (g : Fin (n+2) → E.object →+* H.object) (hg : ∀ i, Reindex E H i.succAbove (g i))
    (e : Fin n → L.object →+* E.object) (he : ∀ i, Reindex L E (adjacent i) (e i))
    (d : Fin 3 → L.object →+* T.object) (hd : ∀ i, Reindex L T i.succAbove (d i))
    (w : Fin n → bar p L) (hw : ∀ j, ∑ i, (-1 : ℤ)^i.val • modMap L T p (d i) (w j) = 0)
    (a : bar p E) (r : U)
    (ha : ∀ (M : DividedPowerRing.{u}) (f : Points Z U n M), B.pull E h p hz a M f = f.pt 0 r) :
    B.compare p y H hz k (∑ i, (-1 : ℤ)^i.val • modMap E H p (g i)
      (a * ∏ j, modMap L E p (e j) (w j))) =
      exteriorPower.ιMulti U (n+1) (Fin.cons (KaehlerDifferential.D Z U r)
        (fun i => edgeForm p y hz (asPath (B.pull L l p hz (w i))))) := by
  rw [compare_apply, B.pull_coboundary E H h k p hz g hg, B.pull_edges p y E L hz h l e he w a r ha]
  exact evaluateForm_edges_boundary p y hz r
    (fun i => B.path_of_closed p y L T hz l t d hd (w i) (hw i))

end Frame

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
