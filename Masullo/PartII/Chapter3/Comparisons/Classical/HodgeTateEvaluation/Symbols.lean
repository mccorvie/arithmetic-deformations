module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Comparison

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Products of divided differences in the crystalline envelopes. We check
their cocycle equation in the envelopes and identify their evaluations
on the root algebra. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open Crystalline HodgeTateForms HodgeTateCartier MvPolynomial TrivSqZeroExt

universe u

section Increments

variable {Z R : Type u} [CommRing Z] [CommRing R] [Algebra Z R]
    (p : ℕ) [hp : Fact p.Prime]

/-- The divided difference of the p-th power of a function on two points. -/
@[expose] def dividedEdge (a : R) (M : DividedPowerRing.{u}) (f g : R →+* M) : M :=
  increment p M (f a) (g a)

theorem dividedEdge_path (a : R) : IsPDPath (algebraMap Z R) (dividedEdge p a) := by
  constructor
  · intro M f g l h k
    exact increment_add p M (h.2 a) (k.2 a)
  intro M N t ht f g h
  exact increment_natural p t ht (h.2 a)

theorem dividedEdge_velocity (a : R) (d : Derivation Z R R) :
    velocity (dividedEdge p a) d = a^(p-1) * d a := by
  classical
  have e := increment_snd p (dualPD R).dividedPowers (inlHom R R a) (graph d a) rfl
    (DividedPowers.OfSquareZero.dpow_of_two_le (kerIdeal_sq R R) hp.out.two_le _)
  exact e.trans (congrArg (_ * ·) (sub_zero _))

end Increments

namespace Frame

variable {S : DividedPowerRing.{u}} {V : Type u} (p : ℕ) [Fact p.Prime] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin (n+1) × V) S)}
    {J : Ideal (MvPolynomial (Fin (n+2) × V) S)}

local notation:max "x" E:arg i:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap E) (X i)
local notation:max "pI" p:arg T:arg => Ideal.span {(p : T)}
local notation:max "obj" E:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object E)
local notation:max "bar" p:arg E:arg => (obj E ⧸ pI p (obj E))
local notation:max "q" p:arg E:arg => Ideal.Quotient.mk (pI p (obj E))

/-- All vertices have the same image modulo the PD ideal. -/
@[expose] def Diagonal
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI) : Prop :=
  ∀ (i j : Fin (n+1)) (v : V), x E (j,v) - x E (i,v) ∈ E.object.ideal

theorem diagonal_of_ker
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {T : Type u} [CommRing T] (s : S →+* T) (v : V → T)
    (h : I = RingHom.ker (eval₂Hom s (fun i : Fin (n+1) × V => v i.2))) :
    Diagonal E := by
  intro i j a
  rw [← map_sub]
  apply E.algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  rw [h, RingHom.mem_ker, map_sub, eval₂Hom_X', eval₂Hom_X', sub_self]

/-- A Cartesian symbol before reduction, written on its successive
edges. In degree zero it is the unit. -/
@[expose] def symbol
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (v : Fin n → V) : E.object :=
  ∏ i, increment p E.object (x E (i.castSucc,v i)) (x E (i.succ,v i))

/-- The actual alternating cofaces of the symbol vanish. -/
theorem symbol_closed
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (h : Diagonal E) (k : Diagonal H)
    (e : Fin (n+2) → E.object →+* H.object) (he : ∀ i, Reindex E H i.succAbove (e i))
    (v : Fin n → V) : ∑ i, (-1 : ℤ)^i.val • (e i (symbol p E v)) = 0 := by
  let F (i : Fin n) (a b : Fin (n+2)) :=
    increment p H.object (x H (a,v i)) (x H (b,v i))
  have hc (i j l o) : F i j l + F i l o = F i j o :=
    increment_add p H.object (k j l _) (k l o _)
  have ha := alternating_product F id hc (fun _ => (1 : H.object))
  simp only [id_eq, one_mul, sub_self, zero_mul] at ha
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ)^i.val • ·) ?_) ha
  rw [symbol, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [increment_natural p (e i) (he i).1 (h _ _ _), (he i).2.2, (he i).2.2]

/-- The signed coface sum modulo p vanishes on the same symbols. -/
theorem mod_symbol_closed
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (h : Diagonal E) (k : Diagonal H)
    (e : Fin (n+2) → E.object →+* H.object) (he : ∀ i, Reindex E H i.succAbove (e i))
    (v : Fin n → V) :
    ∑ i, (-1 : ℤ)^i.val • modMap E H p (e i) (q p E (symbol p E v)) = 0 := by
  have ha := congrArg (q p H) (symbol_closed p E H h k e he v)
  simpa only [map_sum, map_zsmul, map_zero, modMap_mk] using ha

/-- The reduced symbol is the product of the degree-one increments
pulled along the consecutive edges. -/
theorem symbol_edges
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {I₁ : Ideal (MvPolynomial (Fin 2 × V) S)} {h₁ : S.ideal.map C ≤ I₁}
    (L : DividedPowerEnvelope S C I₁ h₁) (hl : Diagonal L)
    (e : Fin n → L.object →+* E.object) (he : ∀ i, Reindex L E (adjacent i) (e i))
    (v : Fin n → V) :
    (∏ i, modMap L E p (e i)
      (q p L (increment p L.object (x L (0,v i)) (x L (1,v i))))) = q p E (symbol p E v) := by
  rw [symbol, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [modMap_mk, increment_natural p (e i) (he i).1 (hl _ _ _), (he i).2.2, (he i).2.2]
  rfl

variable {Z W : Type u} [CommRing Z] [LinearOrder W] [Fintype W] (y : W → Z)
    (B : Frame S V Z (MvPolynomial W Z ⧸ rootIdeal p y))
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y

/-- Each divided difference compares to the corresponding Cartier form
for the lifted function, even when this function is not a coordinate. -/
theorem edgeForm_dividedEdge (hz : (p : Z) = 0) (a : U) :
    edgeForm p y hz (dividedEdge p a) = a^(p-1) • KaehlerDifferential.D Z U a := by
  apply (rootKaehlerBasis p y hz).repr.injective
  ext i
  rw [edgeForm_repr, dividedEdge_velocity, map_smul, Finsupp.smul_apply,
    smul_eq_mul, rootKaehlerBasis_repr_D p y hz _ (partials_apply p y hz)]

/-- Pulling a weighted symbol back to the root algebra. -/
theorem pull_symbol
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (hz : (p : Z) = 0) (h : B.Valid I) (hd : Diagonal E)
    (v : Fin n → V) (a : bar p E) (r : U)
    (ha : ∀ (M : DividedPowerRing.{u}) (f : Points Z U n M), B.pull E h p hz a M f = f.pt 0 r) :
    B.pull E h p hz (a * q p E (symbol p E v)) =
      edges r (fun i => dividedEdge p (B.coord (v i))) := by
  rw [map_mul]
  funext M f
  rw [Pi.mul_apply, Pi.mul_apply, ha, pull_mk, symbol, map_prod, edges]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [increment_natural p _ (B.tuple_pd E h M f) (hd _ _ _), tuple_coord, tuple_coord]
  rfl

/-- The product of actual divided differences goes to the wedge of
their Cartier one-forms, including the initial coefficient. -/
theorem compare_symbol
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (hz : (p : Z) = 0) (h : B.Valid I) (hd : Diagonal E)
    (v : Fin n → V) (a : bar p E) (r : U)
    (ha : ∀ (M : DividedPowerRing.{u}) (f : Points Z U n M), B.pull E h p hz a M f = f.pt 0 r) :
    B.compare p y E hz h (a * q p E (symbol p E v)) =
      r • exteriorPower.ιMulti U n (fun i =>
        B.coord (v i) ^ (p-1) • KaehlerDifferential.D Z U (B.coord (v i))) := by
  rw [compare_apply, B.pull_symbol p y E hz h hd v a r ha,
    evaluateForm_edges p y hz r (fun i => dividedEdge_path p (B.coord (v i)))]
  simp only [edgeForm_dividedEdge]

end Frame

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
