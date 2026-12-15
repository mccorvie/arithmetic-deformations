module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FactorialLimit
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FractionEstimate

/-!
# From the reduced prime-power tower to the classical factorial PD completion

Complete (2026-12-13), Theorem II.1.5.3.2, p. 154, lines 12883–12903.
At order r, reduction on F induces the isomorphism from F/(Gᵣ + IF)
to the ordinary PD envelope modulo ρ(Gᵣ). The comparison to the factorial
PD completion uses the upper bound alone. The uniform lower bound supplies
the inverse. The PD system includes level zero, so coordinate n of the
fraction tower has order n+1 and can be used at PD level n.
-/

public section
noncomputable section

namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory Crystalline FactorialLimit

universe u

section

/-- An isomorphism at each quotient induces an isomorphism on compatible
families. The inverses are compatible by injectivity at the smaller level. -/
private theorem limit_bijective {R S : Type*} [CommRing R] [CommRing S]
    (B : Masullo.System R) (H : Masullo.System S) (ρ : R →+* S)
    (h : ∀ n, B.level n ≤ (H.level n).comap ρ)
    (e : ∀ n, Function.Bijective (Ideal.quotientMap _ ρ (h n))) :
    Function.Bijective (B.map H ρ id monotone_id h) := by
  constructor
  · intro x y hxy
    exact Subtype.ext (funext fun n => (e n).1
      (congrArg (fun z : H.limit => z.val n) hxy))
  · intro y
    choose x hx using fun n => (e n).2 (y.val n)
    refine ⟨⟨x, ?_⟩, Subtype.ext (funext hx)⟩
    rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    apply (e n).1
    rw [hx n, ← H.compat y (Nat.le_succ n), ← hx (n+1)]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x (n+1))
    rw [← ha]
    rfl

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

section AtChart

variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G)

local notation "F" => N.fractions (C.polynomialLambda a N) (C.kernel a)
local notation "T" => C.fractionFactorialSystem a N
local notation "B" => Masullo.System.addIdeal T (Ideal.map (algebraMap A F) G.I)
local notation "ρ" => C.fractionReduction a N
local notation "J" => pdSystem (DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (pdEnvelope C a)))

/-- The reduced tower is the base-precision-one slice of the two-parameter
coefficient system on F. Its order is still n+1. -/
theorem fractionReduced_level (n : ℕ) :
    (B).level n = C.fractionPrecisionIdeal a N 1 n.succPNat := by
  rw [Masullo.System.addIdeal_level, fractionPrecisionIdeal, PNat.val_ofNat, pow_one, sup_comm]
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The system of images ρ(Gᵣ) on
the ordinary PD envelope, indexed starting at r = 1. -/
@[expose] def fractionImageSystem [Smooth f] : Masullo.System (C.pdEnvelope a).object :=
  system (fun r => (C.fractionWeightedIdeal a N r).map ρ)
    (fun _ _ h => Ideal.map_mono (C.fractionWeightedIdeal_antitone a N h))

local notation "H" => C.fractionImageSystem a N

/-- The finite isomorphism has source exactly the level of the reduced
system used in the reduction theorem for the factorial limit. -/
theorem fractionReduced_comap [Smooth f] (n : ℕ) :
    (B).level n = ((H).level n).comap ρ :=
  (C.fractionReduced_level a N n).trans (C.fractionPrecisionIdeal_one a N n.succPNat)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Reduction identifies the inverse
limit of the actual finite coefficient rings with the limit modulo ρ(Gᵣ). -/
def fractionImageEquiv [Smooth f] : (B).limit ≃+* (H).limit :=
  let h := fun n => (C.fractionReduced_comap a N n).le
  RingEquiv.ofBijective ((B).map H ρ id monotone_id h)
    (limit_bijective B H ρ h fun n =>
      ⟨Ideal.quotientMap_injective' (C.fractionReduced_comap a N n).ge,
        Ideal.quotientMap_surjective (C.fractionReduction_quotient a N).1⟩)

/-- At a finite order this is the prescribed comparison on F/(IF + Gᵣ). -/
theorem fractionImageEquiv_apply [Smooth f] (x : (B).limit) (n : ℕ) :
    (C.fractionImageEquiv a N x).val n =
      C.fractionPrecisionFibreEquiv a N n.succPNat
        (Ideal.quotEquivOfEq (C.fractionReduced_level a N n) (x.val n)) := by
  change Ideal.quotientMap _ _ (C.fractionReduced_comap a N n).le (x.val n) = _
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotEquivOfEq_mk, fractionPrecisionFibreEquiv_mk]
  rfl

section

private theorem image_le_pd [Smooth f] (n : ℕ) : (H).level n ≤ (J).level n :=
  (C.fractionWeightedIdeal_upper a N n.succPNat).trans ((J).anti (Nat.le_succ n))

private def cofinalEquiv [Smooth f] (hc : G.IsICrystalline) : (H).limit ≃+* (J).limit :=
  (H).cofinal J id (fun n => (fractionCofinalOrder hc n.succPNat).val)
    monotone_id (fun _ _ h => fractionCofinalOrder_mono hc (Nat.succPNat_mono h))
    (image_le_pd C a N) (fun n => (fraction_uniform_order N hc n.succPNat f C a).1)
    (fun _ => le_rfl) (fun n => (Nat.le_succ n).trans (fractionCofinalOrder_spec hc n.succPNat).1)

end

/-- The upper estimate gives a map at each level without choosing a
cofinal sequence. -/
theorem fractionReduced_le_pd [Smooth f] (n : ℕ) :
    (B).level n ≤ ((J).level n).comap ρ :=
  (C.fractionReduced_comap a N n).le.trans (Ideal.comap_mono (image_le_pd C a N n))

/-- The comparison from the reduced tower to the given classical completion
is induced by ρ at every coordinate. -/
@[expose] def fractionReducedToPD [Smooth f] :
    letI := reducedAlgebra T G.I
    (B).limit →ₐ[A ⧸ G.I] C.completedPD a := by
  letI := reducedAlgebra T G.I
  refine { (B).map J ρ id monotone_id (C.fractionReduced_le_pd a N) with commutes' := ?_ }
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ((B).map_of J ρ id monotone_id (C.fractionReduced_le_pd a N) (algebraMap A F x)).trans
    (congrArg (J).of (RingHom.congr_fun (C.fractionReduction_base a N) x))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The upper-bound map is bijective by
the finite quotient identifications and uniform cofinality on the PD side. -/
theorem fractionReducedToPD_bijective [Smooth f] (hc : G.IsICrystalline) :
    Function.Bijective (C.fractionReducedToPD a N) := by
  let e := (C.fractionImageEquiv a N).trans (cofinalEquiv C a N hc)
  have he : ⇑(C.fractionReducedToPD a N) = ⇑e := by
    funext x
    apply Subtype.ext
    funext n
    change Ideal.quotientMap _ ρ (C.fractionReduced_le_pd a N n) (x.val n) =
      Ideal.quotientMap _ (RingHom.id _) (image_le_pd C a N n)
        (Ideal.quotientMap _ ρ (C.fractionReduced_comap a N n).le (x.val n))
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
    rw [← hy]
    rfl
  rw [he]
  exact e.bijective

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The A₀-algebra identification
of the limit of F/(Gᵣ + IF) with the limit modulo r! J^[r]. -/
def fractionReducedEquiv [Smooth f] (hc : G.IsICrystalline) :
    letI := reducedAlgebra T G.I
    (B).limit ≃ₐ[A ⧸ G.I] C.completedPD a :=
  letI := reducedAlgebra T G.I
  AlgEquiv.ofBijective (C.fractionReducedToPD a N) (C.fractionReducedToPD_bijective a N hc)

/-- The forward map is independent of the indices used for cofinality. -/
theorem fractionReducedEquiv_apply [Smooth f] (hc : G.IsICrystalline) (x : (B).limit) (n : ℕ) :
    (C.fractionReducedEquiv a N hc x).val n =
      Ideal.quotientMap _ ρ (C.fractionReduced_le_pd a N n) (x.val n) := by
  rfl

end AtChart

section Naturality

variable {C C' : DiagonalChart f} {a b : SimplexCategory} (N : Normalization G)
local notation "T" => C.fractionFactorialSystem a.len N
local notation "T'" => C'.fractionFactorialSystem b.len N
local notation "F" => N.fractions (C.polynomialLambda a.len N) (C.kernel a.len)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The reduced-tower comparison
commutes with every chart refinement and every simplicial substitution.
The PD arrow is induced by the ordinary divided power morphism. -/
theorem fractionReducedEquiv_natural [Smooth f] (hc : G.IsICrystalline)
    (g : C.Refines C') (θ : a ⟶ b) (x : ((T).addIdeal (G.I.map (algebraMap A F))).limit) :
    C'.fractionReducedEquiv b.len N hc
        (reducedMap T G.I T' (fractionMap N g θ) (fractionFactorialSystem_map N g θ) x) =
      completedPDMap g θ (C.fractionReducedEquiv a.len N hc x) := by
  apply Subtype.ext
  funext n
  change _ = Ideal.quotientMap _ _ (pd_le (pdMap_exists g θ).exists.choose_spec.1 n)
    ((C.fractionReducedEquiv a.len N hc x).val n)
  rw [fractionReducedEquiv_apply, reducedMap_apply, fractionReducedEquiv_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _)
    (RingHom.congr_fun (fractionReduction_natural N g θ) y).symm

end Naturality

end Masullo.ADIV.DiagonalChart
