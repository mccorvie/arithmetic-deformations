module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.PD
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.StdBasis
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Detection
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateIndependent.Motion
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateIndependent.Cartier
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Roots

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Detect the symbols on the closed crystalline fibre using arbitrary
tangent vectors. The coefficients are minors over the residue ring. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open HodgeTateEvaluation HodgeTateCartier HodgeTateForms HodgeTateZero Crystalline

universe u

section Detection

variable {S : DividedPowerRing.{u}} {V Z L : Type u} [CommRing Z] [LinearOrder L] [Fintype L]
    {p : ℕ} [Fact p.Prime] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin (n+2) × V) S)}
local notation "y" => (0 : L → Z)
local notation "U" => MvPolynomial L Z ⧸ rootIdeal p y
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (MvPolynomial.X i)
local notation:max "obj" E:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object E)
local notation:max "q" E:arg => Ideal.Quotient.mk (Ideal.span {(p : obj E)})

private theorem read_symbol (F : Frame S V Z U)
    {hI : S.ideal.map MvPolynomial.C ≤ I} (E : DividedPowerEnvelope S MvPolynomial.C I hI)
    (hz : (p : Z) = 0) (h : F.Valid I) (hd : Frame.Diagonal E)
    (aug : U →+* Z) (hb : ∀ a : Z, aug (algebraMap Z U a) = a)
    (hx : ∀ i : L, aug (x i) = 0)
    (v : Fin (n+1) → V) (a : obj E ⧸ Ideal.span {(p : obj E)}) (z : Z)
    (ha : ∀ (M : DividedPowerRing.{u}) (f : Points Z U (n+1) M),
      F.pull E h p hz a M f = f.pt 0 (algebraMap Z U z)) :
    F.detect p y E hz h (a * q E (Frame.symbol p E v)) =
      z • ((Pi.basisFun Z L).exteriorPower (n+1)).equivFun (exteriorPower.ιMulti Z (n+1)
        (fun i k => aug (partials p y hz k (F.coord (v i))) ^ p)) := by
  rw [Frame.detect_apply, F.compare_symbol p y E hz h hd _ _ _ ha, map_smul,
    IsScalarTower.algebraMap_smul, map_smul, residue_functions p hz aug hb hx (fun i => F.coord (v i))]

end Detection

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    (V : Chart G R) {p : Nat.Primes} (W : CrystallineFibre G R p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "T" => R ⧸ pI R
local notation "qr" => Ideal.Quotient.mk (pI R)
local notation "Term" n:arg => B × List V.generators × (Fin n → V.generators)
local notation:max "prodR" l:arg => List.prod (List.map (fun i : V.generators => i.val) l)
local notation "base" => DividedPowerRing.of S (pI S) W.powers
local notation "E" n:arg => CrystallineFibre.envelope W (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "P" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "q" n:arg => Ideal.Quotient.mk (pI (P n))
local notation:max "bar" n:arg => (P n) ⧸ pI (P n)
local notation:max "xp" n:arg i:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (E n)) (MvPolynomial.X i)
local notation:max "cp" n:arg => DividedPowers.DPMorphism.toRingHom
  (DividedPowerEnvelope.structureMap (E n))
local notation "K" n:arg => (Ideal.map (AlgHom.toRingHom (MvPolynomial.rename
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)))
  (RingHom.ker (MvPolynomial.eval₂Hom (CrystallineFibre.residue W)
    (fun i : Fin (n+1) × V.generators => qr (Subtype.val (Prod.snd i))))) ⊔
  Ideal.map MvPolynomial.C (pI S))

variable {L : Type u} [LinearOrder L] [Fintype L]
local notation "y" => (0 : L → T)
local notation "U" => MvPolynomial L T ⧸ rootIdeal p.val y
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p.val y) (MvPolynomial.X i)
local notation "b" => algebraMap T U
local notation "Test" => Frame (base) V.generators T U

private theorem motion_frame [Fact p.val.Prime] (ht : (p.val : T) = 0)
    (aug : U →+* T) (hb : ∀ a : T, aug (b a) = a) (hx : ∀ i : L, aug (x i) = 0)
    (δ : L → Derivation A₀ R R) :
    ∃ F : Test, F.base = W.residue ∧
      (∀ i : V.generators, F.coord i ^ p.val = b (qr i.val ^ p.val)) ∧
      (∀ k i, aug (partials p.val y ht k (F.coord i)) = qr (δ k i.val)) ∧
      ∀ n, F.Valid (K n) := by
  have := V.smooth
  obtain ⟨l,ha,hp,hd⟩ := tangentMotion p.val (qr) Ideal.Quotient.mk_surjective
    Ideal.mk_ker ht aug hb hx δ
  have hu : (p.val : U) = 0 := (map_natCast (b) _).symm.trans (by rw [ht, map_zero])
  have hc : l.comp W.residue = (b).comp W.residue := by
    apply coefficient_ext p hu
    apply RingHom.ext
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk, W.residue_coeff, ha]
  let F : Test := ⟨W.residue,fun i => l (qr i.val)⟩
  refine ⟨F, rfl, fun _ => hp _, fun _ _ => hd _ _, fun n => ?_⟩
  exact F.valid_of_lift W.residue (fun i : V.generators => qr i.val) l
    (RingHom.congr_fun hc) (fun _ => rfl) (toric_ideal V W n)

private theorem cofaces (n : ℕ) :
    ∃ d : Fin (n+2) → P n →+* P (n+1),
      (∀ i, Frame.Reindex (E n) (E (n+1)) i.succAbove (d i)) ∧
      ∀ w, pdDifferential V W n w =
        ∑ i, (-1 : ℤ)^i.val • Frame.modMap (E n) (E (n+1)) p.val (d i) w := by
  choose d hd hc hx hq using pdCoface_spec V W n
  refine ⟨d,fun i => ⟨hd i,hc i,hx i⟩,fun w => ?_⟩
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [pdDifferential_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Frame.modMap_mk, hq]

local notation:max "word" n:arg l:arg =>
  List.prod (List.map (fun t : V.generators => q n (xp n (0,t)) ^ p.val) l)
local notation:max "scalar" s:arg =>
  CrystallineFibre.residue W (Ideal.Quotient.mk IB s.1) * qr (prodR s.2.1) ^ p.val

private theorem pull_word (F : Test) (ht : (p.val : T) = 0)
    (hx : ∀ i : V.generators, F.coord i ^ p.val = b (qr i.val ^ p.val))
    (n : ℕ) (hv : F.Valid (K n)) (l : List V.generators)
    (M : DividedPowerRing.{u}) (f : Points T U n M) :
    F.pull (E n) hv p.val ht (word n l) M f = f.pt 0 (b (qr (prodR l) ^ p.val)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, one_pow]
    rfl
  | cons t l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Pi.mul_apply, Pi.mul_apply, ih, map_pow,
      Pi.pow_apply, Pi.pow_apply, Frame.pull_mk, Frame.tuple_coord, ← map_pow, hx,
      List.map_cons, List.prod_cons, map_mul, mul_pow, map_mul, map_mul]

private theorem pdSymbol_eq (n : ℕ) (s : Term n) :
    pdSymbol V W n s = (q n (cp n (Ideal.Quotient.mk IB s.1)) * word n s.2.1) *
      q n (Frame.symbol p.val (E n) s.2.2) := by
  rw [Frame.symbol, map_prod, mul_assoc]
  rfl

private theorem read_term [Fact p.val.Prime] (F : Test) (ht : (p.val : T) = 0)
    (aug : U →+* T) (hb : ∀ a : T, aug (b a) = a) (hx : ∀ i : L, aug (x i) = 0)
    (δ : L → Derivation A₀ R R) (hF : F.base = W.residue)
    (hp : ∀ i : V.generators, F.coord i ^ p.val = b (qr i.val ^ p.val))
    (hd : ∀ k i, aug (partials p.val y ht k (F.coord i)) = qr (δ k i.val))
    (n : ℕ) (hv : F.Valid (K (n+1))) (s : Term (n+1)) :
    F.detect p.val y (E (n+1)) ht hv (pdSymbol V W (n+1) s) =
      (scalar s) • ((Pi.basisFun T L).exteriorPower (n+1)).equivFun
        (exteriorPower.ιMulti T (n+1) (fun i k => qr (δ k (s.2.2 i).val) ^ p.val)) := by
  let a := q (n+1) (cp (n+1) (Ideal.Quotient.mk IB s.1)) * word (n+1) s.2.1
  have ha (M : DividedPowerRing.{u}) (f : Points T U (n+1) M) :
      F.pull (E (n+1)) hv p.val ht a M f = f.pt 0 (b (scalar s)) := by
    unfold a
    rw [map_mul, Pi.mul_apply, Pi.mul_apply,
      F.pull_base p.val y (E (n+1)) ht hv, pull_word V W F ht hp, hF, map_mul, map_mul]
  have hdiag := Frame.diagonal_of_ker («S» := base) (E (n+1)) W.residue
    (fun i : V.generators => qr i.val) (toric_ideal V W (n+1))
  rw [pdSymbol_eq, read_symbol F (E (n+1)) ht hv hdiag aug hb hx _ _ _ ha]
  simp only [hd]

/-- Evaluate an arbitrary ordered symbol against every minor of a finite
family of derivations. The same additive map vanishes on the incoming PD
differential. The family can be dependent and need not commute. -/
theorem pd_residues (δ : L → Derivation A₀ R R) (n : ℕ) :
    ∃ e : bar (n+1) →+ (Set.powersetCard L (n+1) → T),
      (∀ w, e (pdDifferential V W n w) = 0) ∧
      ∀ s : Term (n+1), e (pdSymbol V W (n+1) s) =
        (scalar s) • ((Pi.basisFun T L).exteriorPower (n+1)).equivFun
          (exteriorPower.ιMulti T (n+1) (fun i k => qr (δ k (s.2.2 i).val) ^ p.val)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  obtain ⟨aug,hb,hx⟩ := substitute p.val y (RingHom.id T) (0 : L → T)
    (fun _ => zero_pow p.property.ne_zero)
  obtain ⟨F,hF,hp,hd,hv⟩ := motion_frame V W ht aug hb hx δ
  obtain ⟨d,hd',he⟩ := cofaces V W n
  refine ⟨F.detect p.val y (E (n+1)) ht (hv _), fun w => ?_,
    read_term V W F ht aug hb hx δ hF hp hd n (hv _)⟩
  rw [he]
  exact F.detect_coboundary p.val y (E n) (E (n+1)) ht (hv _) (hv _) d hd' w

end Masullo.ADIV.PrimeComparison.HodgeTateCup
