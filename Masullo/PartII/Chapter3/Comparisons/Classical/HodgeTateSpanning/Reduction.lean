module

public import Masullo.PartII.Chapter3.PrimewiseComparison
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre
import Masullo.PartII.Chapter3.PrimewiseComparison.Evaluation

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1. Transport all cofaces, including the three
cofaces of a one-cochain, to the uncompleted PD envelopes modulo p. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory
open scoped Simplicial

universe u

open Crystalline HodgeTateZero

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "dₚ" => algebraMap A B (N.d p)
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "j" => RingHom.comp (π) (algebraMap A B)
local notation "ι" => RingHom.comp (algebraMap C Y) (j)
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "Q" n:arg => (U n) ⧸ Ideal.map (algebraMap B (U n)) J
local notation:max "face" i:arg => CommAlgCat.Hom.hom (D.algebras.map (SimplexCategory.δ i))

variable (W : CrystallineFibre G R p)
local notation "I" n:arg => Ideal.map (algebraMap B (U n)) IB
local notation:max "pr" n:arg => Ideal.Quotient.mk (I n)
local notation:max "c" n:arg => algebraMap B (U n)
local notation "E" n:arg => CrystallineFibre.envelope W (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "P" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "q" n:arg => Ideal.Quotient.mk (pI (P n))
local notation:max "hat" Z:arg => AdicCompletion (pI Z) Z
local notation:max "ev" Z:arg => AlgHom.toRingHom (AdicCompletion.evalOneₐ (pI Z))
local notation:max "inc" Z:arg => algebraMap Z (hat Z)
local notation:max "varD" proof:arg n:arg =>
  fun i => MarkedDiagram.polynomialMap D proof ⦋n⦌ (MvPolynomial.X i)

local notation:max "xp" n:arg i:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (E n)) (MvPolynomial.X i)
local notation:max "cp" n:arg => DividedPowers.DPMorphism.toRingHom
  (DividedPowerEnvelope.structureMap (E n))
local notation:max "bar" n:arg => (P n) ⧸ pI (P n)

section Faces

private theorem coface (hD : D.IsAdamsDiagonal) (n : ℕ) (i : Fin (n+2))
    (d : P n →+* P (n+1))
    (hc : d.comp (cp n) = cp (n+1))
    (hx : ∀ a t, d (xp n (a,t)) = xp (n+1) ((SimplexCategory.δ i).toOrderHom a,t))
    (e : ((U n) ⧸ I n) ≃+* hat (P n))
    (e' : ((U (n+1)) ⧸ I (n+1)) ≃+* hat (P (n+1)))
    (eb : ∀ b, e (pr n (c n b)) = inc (P n) (cp n (Ideal.Quotient.mk IB b)))
    (ex : ∀ t, e (pr n (varD hD n t)) = inc (P n) (xp n t))
    (eb' : ∀ b, e' (pr (n+1) (c (n+1) b)) = inc (P (n+1)) (cp (n+1) (Ideal.Quotient.mk IB b)))
    (ex' : ∀ t, e' (pr (n+1) (varD hD (n+1) t)) = inc (P (n+1)) (xp (n+1) t))
    (w : U n) (z : P n) (hw : ev (P n) (e (pr n w)) = q n z) :
    ev (P (n+1)) (e' (pr (n+1) ((face i) w))) = q (n+1) (d z) := by
  obtain ⟨g,hg,hm⟩ := complete_map p.val d
  have hl : I n ≤ (I (n+1)).comap (face i).toRingHom := by
    rw [← Ideal.map_le_iff_le_comap]
    exact (Ideal.map_map _ (face i).toRingHom).trans_le
      (congrArg (fun l => (IB).map l) (face i).comp_algebraMap).le
  let f := Ideal.quotientMap (I (n+1)) (face i).toRingHom hl
  have hcomp : IsAdicComplete (pI (hat (P (n+1)))) (hat (P (n+1))) := complete_hat p.val _
  have hr : IsLeftRegular (p.val : hat (P (n+1))) := (crystalline_toric_equiv W D hD ⦋n+1⦌).1
  have : Fact p.val.Prime := ⟨p.property⟩
  have he : e'.toRingHom.comp f = g.comp e.toRingHom := by
    apply completedPD_equiv_ext (E n) hr e (Ideal.Quotient.mk IB) Ideal.Quotient.mk_surjective
      ((pr n).comp (c n)) ((pr n) ∘ (varD hD n)) eb ex
    · intro b
      change e' (pr (n+1) ((face i) (c n b))) = g (e (pr n (c n b)))
      rw [(face i).commutes,eb',eb,hg,show d (cp n _) = _ from
        RingHom.congr_fun hc (Ideal.Quotient.mk IB b)]
    rintro ⟨l,t⟩
    change e' (pr (n+1) ((face i) (varD hD n (l,t)))) = g (e (pr n (varD hD n (l,t))))
    have hv : (face i) (varD hD n (l,t)) =
        varD hD (n+1) ((SimplexCategory.δ i).toOrderHom l,t) :=
      hD.choose_spec.2.2.2.2 (SimplexCategory.δ i) (l,t)
    rw [hv,ex',ex,hg,hx]
  exact (congrArg (ev (P (n+1))) (RingHom.congr_fun he (pr n w))).trans (hm _ _ hw)

end Faces

section Symbols

/-- In degree zero the chosen Adams lift is the p-th power of the
unraised generator. Its two faces are the two corresponding p-th powers. -/
private theorem lift_coordinates (hD : D.IsAdamsDiagonal) (i : V.generators) :
    diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) =
      (varD hD 1 (1,i)) ^ p.val - (varD hD 1 (0,i)) ^ p.val := by
  have hl : D.lift ⦋0⦌ (0,i) = varD hD 0 (0,i) ^ p.val :=
    (hD.choose_spec.2.2.2.1 ⦋0⦌ (0,i)).trans (map_pow (D.polynomialMap hD ⦋0⦌) _ _)
  have hc (l : Fin 2) : (face l) (varD hD 0 (0,i)) =
      varD hD 1 ((SimplexCategory.δ l).toOrderHom 0, i) :=
    hD.choose_spec.2.2.2.2 (SimplexCategory.δ l) (0,i)
  rw [hl, diagonalDifferential_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg, map_pow, hc]
  rfl

/-- A solution of the divided coboundary equation specializes to the
corresponding divided difference of p-th powers in the PD envelope.
Here regularity is used in the p-completion before reducing modulo p. -/
private theorem specialize_symbol (hD : D.IsAdamsDiagonal)
    (e : ((U 1) ⧸ I 1) ≃+* hat (P 1))
    (hr : IsLeftRegular (p.val : hat (P 1)))
    (eb : ∀ b, e (pr 1 (c 1 b)) = inc (P 1) ((E 1).structureMap.toRingHom (Ideal.Quotient.mk IB b)))
    (ex : ∀ t, e (pr 1 (varD hD 1 t)) = inc (P 1) ((E 1).algebraMap.toRingHom (MvPolynomial.X t)))
    (i : V.generators) (w : U 1) (z : P 1)
    (hw : diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) = c 1 dₚ * w)
    (hz : ((E 1).algebraMap.toRingHom (MvPolynomial.X (1,i))) ^ p.val -
      ((E 1).algebraMap.toRingHom (MvPolynomial.X (0,i))) ^ p.val = p.val * z) :
    ev (P 1) (e (pr 1 w)) = q 1 z := by
  have hd : Ideal.Quotient.mk IB dₚ = (p.val : S) := by
    have hm : N.d p - (p.val : A) ∈ G.I := Ideal.Quotient.eq.mp
      ((N.residue p).trans (map_natCast _ _).symm)
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_natCast (algebraMap A B),
      Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_map_of_mem _ hm
  suffices e (pr 1 w) = inc (P 1) z by rw [this]; rfl
  apply hr
  have he := congrArg (fun u => e (pr 1 u)) hw
  dsimp only at he
  rw [lift_coordinates D hD, map_sub, map_mul, map_pow, map_pow, map_sub, map_mul,
    map_pow, map_pow, eb, hd, map_natCast, map_natCast, ex, ex,
    ← map_pow (inc (P 1)), ← map_pow (inc (P 1)),
    ← map_sub (inc (P 1)), hz, map_mul, map_natCast] at he
  exact he.symm

end Symbols

/-- Simultaneous reduction of the diagram. In addition to coface
compatibility this identifies the marked generators and all representatives
of their divided coboundaries. -/
theorem reduced_diagram (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    ∃ k : (n : ℕ) → Q n →+* bar n,
      (∀ n, Function.Surjective (k n)) ∧
      (∀ n, RingHom.ker (k n) = Ideal.span {(m n) (ι h)}) ∧
      (∀ b, k 0 (red 0 (c 0 b)) = q 0 (cp 0 (Ideal.Quotient.mk IB b))) ∧
      (∀ i : V.generators, k 0 ((m 0) (r i.val)) = q 0 (xp 0 (0,i)) ^ p.val) ∧
      (∀ (i : V.generators) (w : U 1) (z : P 1),
        diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) = c 1 dₚ * w →
        (xp 1 (1,i)) ^ p.val - (xp 1 (0,i)) ^ p.val = p.val * z →
        k 1 (red 1 w) = q 1 z) ∧
      ∀ (n : ℕ) (i : Fin (n+2)) (d : P n →+* P (n+1)),
        d.comp (cp n) = cp (n+1) →
        (∀ a t, d (xp n (a,t)) = xp (n+1) ((SimplexCategory.δ i).toOrderHom a,t)) →
        ∀ (w : U n) (z : P n), k n (red n w) = q n z →
          k (n+1) (red (n+1) ((face i) w)) = q (n+1) (d z) := by
  have eq (n : ℕ) : ∃ e : ((U n) ⧸ I n) ≃+* hat (P n),
      (∀ b, e (pr n (c n b)) = inc (P n) (cp n (Ideal.Quotient.mk IB b))) ∧
      ∀ t, e (pr n (varD hD n t)) = inc (P n) (xp n t) :=
    (crystalline_toric_equiv W D hD ⦋n⦌).2.exists
  choose e eb ex using eq
  have red_eq (n : ℕ) : ∃ k : Q n →+* bar n,
      (∀ w, k (red n w) = ev (P n) (e n (pr n w))) ∧
      RingHom.ker k = Ideal.span {(m n) (ι h)} :=
    closed_map W D ⦋n⦌ h hI (e n)
  choose k hk hker using red_eq
  refine ⟨k,?_,hker,?_,?_,?_,?_⟩
  · intro n y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨w,hw⟩ := (e n).surjective (inc (P n) z)
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨red n w,by rw [hk,hw]; rfl⟩
  · intro b
    rw [hk,eb]
    rfl
  · intro i
    have hl : D.lift ⦋0⦌ (0,i) = varD hD 0 (0,i) ^ p.val :=
      (hD.choose_spec.2.2.2.1 ⦋0⦌ (0,i)).trans (map_pow (D.polynomialMap hD ⦋0⦌) _ _)
    rw [← D.residue ⦋0⦌ (0,i),hl,hk,map_pow,map_pow,ex,map_pow]
    rfl
  · intro i w z hw hz
    rw [hk]
    exact specialize_symbol D W hD (e 1) (crystalline_toric_equiv W D hD ⦋1⦌).1
      (eb 1) (ex 1) i w z hw hz
  intro n i d hc hx w z hw
  rw [hk] at hw ⊢
  exact coface D W hD n i d hc hx (e n) (e (n+1)) (eb n) (ex n) (eb (n+1)) (ex (n+1)) w z hw

end Masullo.ADIV.PrimeComparison.HodgeTateForms
