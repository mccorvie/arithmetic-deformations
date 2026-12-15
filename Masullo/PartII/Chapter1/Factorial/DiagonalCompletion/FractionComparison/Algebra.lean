module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FractionComparison.Diagrams
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# The algebra comparison for the h-factorial completion of F

Complete (2026-12-13), Theorem II.1.5.3.2, p. 154, lines 12883–12903.
First assemble Proposition II.1.5.3.1 on the whole diagram of charts.
Specializing the base ideal to I = I¹ gives the algebra isomorphism,
whose action at positive PD order r uses exactly the F/Gᵣ coordinate.
-/

public section
noncomputable section

namespace Masullo.ADIV

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u

namespace FactorialLimit

variable {A : Type u} [CommRing A]

/-- Reduction of an A-algebra modulo the extension of L, as an algebra
over A/L. The induced arrows act on representatives. -/
@[expose] def quotientFunctor (L : Ideal A) : CommAlgCat.{u} A ⥤ CommAlgCat.{u} (A ⧸ L) where
  obj B := CommAlgCat.of (A ⧸ L) (B ⧸ L.map (algebraMap A B))
  map {B C} φ := by
    have h : L.map (algebraMap A B) ≤ (L.map (algebraMap A C)).comap φ.hom.toRingHom := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, AlgHom.toRingHom_eq_coe,
        φ.hom.comp_algebraMap]
    refine CommAlgCat.ofHom { Ideal.quotientMap _ φ.hom.toRingHom h with commutes' := ?_ }
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (Ideal.Quotient.mk _) (φ.hom.commutes a)
  map_id B := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := L.map (algebraMap A B)) x
    rfl
  map_comp {B C D} φ ψ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := L.map (algebraMap A B)) x
    rfl

end FactorialLimit

namespace DiagonalChart

open FactorialLimit Crystalline

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

section Diagrams

variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

section

/-- Keep L explicit so that specialization to I¹ also transports the
coordinate formula. -/
private def powerQuotientIso [Smooth f] (s : ℕ+) (L : Ideal A) (hL : L = G.I ^ s.val) :
    fractionFactorialDiagram f N ⋙ quotientFunctor L ≅ fractionReducedDiagram f N L := by
  subst L
  refine NatIso.ofComponents (fun i => ?_) ?_
  · letI := limitAlgebra (i.1.fractionFactorialSystem i.2.len N) A
    letI := reducedAlgebra (i.1.fractionFactorialSystem i.2.len N) (G.I ^ s.val)
    exact CommAlgCat.isoMk (i.1.fractionFactorialReduction i.2.len N s)
  · intro i j g
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    let B := i.1.fractionFactorialLimit i.2.len N
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective
      (I := (G.I ^ s.val).map (algebraMap A B)) x
    exact fractionFactorialReduction_natural N (leOfHom g.1) g.2 s y

private theorem powerQuotientIso_apply [Smooth f] (s : ℕ+) (L : Ideal A) (hL : L = G.I ^ s.val)
    (i : DiagonalChart f × SimplexCategory) (x : i.1.fractionFactorialLimit i.2.len N) :
    let T := i.1.fractionFactorialSystem i.2.len N
    let F := N.fractions (i.1.polynomialLambda i.2.len N) (i.1.kernel i.2.len)
    (powerQuotientIso f N s L hL).hom.app i (Ideal.Quotient.mk _ x) =
      T.addIdealMap (L.map (algebraMap A F)) x := by
  subst L
  intro T F
  apply Subtype.ext
  funext n
  exact (i.1.fractionFactorialReduction_apply i.2.len N s x n).trans
    (T.addIdealMap_apply _ x n).symm

end

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The A₀-algebra comparison on
the entire diagram is reduction modulo I followed by uniform cofinality. -/
def fractionQuotientDiagramIso [Smooth f] (hc : G.IsICrystalline) :
    fractionFactorialDiagram f N ⋙ quotientFunctor G.I ≅ completedPDDiagram f :=
  powerQuotientIso f N 1 G.I (pow_one _).symm ≪≫ fractionReducedDiagramIso f N hc

end Diagrams

section AtChart
variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G)
local notation "T" => C.fractionFactorialSystem a N
local notation "F" => N.fractions (C.polynomialLambda a N) (C.kernel a)
local notation "D" => C.fractionFactorialLimit a N
local notation "ρ" => C.fractionReduction a N
local notation "J" => pdSystem (DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (pdEnvelope C a)))

/-- A weighted fraction of order n+1 vanishes at factorial PD order n. -/
theorem fractionFactorial_le_pd [Smooth f] (n : ℕ) :
    (T).level n ≤ ((J).level n).comap ρ :=
  le_sup_left.trans (C.fractionReduced_le_pd a N n)

/-- The comparison map from D(P,K) is induced by the original reduction
on F. Its definition uses no cofinality choice. -/
@[expose] def fractionFactorialToPD [Smooth f] : D →+* C.completedPD a :=
  (T).map J ρ id monotone_id (C.fractionFactorial_le_pd a N)

/-- Constant families of fractions map to their images under ρ in the
classical PD completion. -/
theorem fractionFactorialToPD_of [Smooth f] (x : F) :
    C.fractionFactorialToPD a N ((T).of x) = (J).of ((ρ) x) :=
  (T).map_of J ρ id monotone_id (C.fractionFactorial_le_pd a N) x

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. At positive order r = n+1 one
can reduce any representative of the coordinate in F/Gᵣ directly. -/
theorem fractionFactorialToPD_apply [Smooth f] (x : D) (n : ℕ) (y : F)
    (hy : Ideal.Quotient.mk ((T).level n) y = x.val n) :
    (C.fractionFactorialToPD a N x).val (n+1) = Ideal.Quotient.mk _ ((ρ) y) := by
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  have he := (T).compat x (Nat.le_succ n)
  rw [← hz, ← hy, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at he
  change Ideal.quotientMap _ _ (C.fractionFactorial_le_pd a N (n+1)) (x.val (n+1)) = _
  rw [← hz, Ideal.quotientMap_mk, Ideal.Quotient.eq, ← map_sub]
  exact C.fractionWeightedIdeal_upper a N n.succPNat (Ideal.mem_map_of_mem _ he)

/-- The natural algebra isomorphism on D(P,K)/I D(P,K) in one degree. -/
def fractionQuotientComparison [Smooth f] (hc : G.IsICrystalline) :
    (D ⧸ G.I.map (algebraMap A D)) ≃ₐ[A ⧸ G.I] C.completedPD a :=
  CommAlgCat.algEquivOfIso ((fractionQuotientDiagramIso f N hc).app
    (C, SimplexCategory.mk a))

/-- The quotient isomorphism is induced by the explicit map on D(P,K). -/
theorem fractionQuotientComparison_mk [Smooth f] (hc : G.IsICrystalline) (x : D) :
    C.fractionQuotientComparison a N hc (Ideal.Quotient.mk _ x) =
      C.fractionFactorialToPD a N x := by
  let i := (C, SimplexCategory.mk a)
  let L := G.I.map (algebraMap A F)
  refine (fractionReducedDiagramIso_apply f N hc i
    ((powerQuotientIso f N 1 G.I (pow_one _).symm).hom.app i (Ideal.Quotient.mk _ x))).trans ?_
  refine (congrArg (⇑(C.fractionReducedEquiv a N hc))
    (powerQuotientIso_apply f N 1 G.I (pow_one _).symm i x)).trans ?_
  apply Subtype.ext
  funext n
  refine (C.fractionReducedEquiv_apply a N hc ((T).addIdealMap L x) n).trans ?_
  change _ = Ideal.quotientMap _ ρ (C.fractionFactorial_le_pd a N n) (x.val n)
  refine (congrArg (Ideal.quotientMap _ ρ (C.fractionReduced_le_pd a N n))
    ((T).addIdealMap_apply L x n)).trans ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy]
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The ordinary base change of
the h-factorial completion identifies with the given factorial PD
completion as an A₀-algebra. -/
def fractionTensorComparison [Smooth f] (hc : G.IsICrystalline) :
    ((A ⧸ G.I) ⊗[A] D) ≃ₐ[A ⧸ G.I] C.completedPD a :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor D G.I).symm.trans
    (C.fractionQuotientComparison a N hc)

/-- The tensor comparison on 1 ⊗ x reduces the compatible family x. -/
theorem fractionTensorComparison_one_tmul [Smooth f] (hc : G.IsICrystalline) (x : D) :
    C.fractionTensorComparison a N hc (1 ⊗ₜ[A] x) = C.fractionFactorialToPD a N x := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor D G.I
  exact (congrArg (C.fractionQuotientComparison a N hc)
    (e.symm_apply_apply (Ideal.Quotient.mk _ x))).trans (C.fractionQuotientComparison_mk a N hc x)

end AtChart

section Naturality

variable {C C' : DiagonalChart f} {a b : SimplexCategory} (N : Normalization G)
local notation "D" => C.fractionFactorialLimit a.len N
local notation "D'" => C'.fractionFactorialLimit b.len N

/-- Naturality on quotient classes, including simultaneous restriction of
the open, enlargement of generators, and any simplicial operator. -/
theorem fractionQuotientComparison_natural [Smooth f] (hc : G.IsICrystalline)
    (g : C.Refines C') (θ : a ⟶ b) (x : D) :
    C'.fractionQuotientComparison b.len N hc
        (Ideal.Quotient.mk _ (fractionFactorialMap N g θ x)) =
      completedPDMap g θ (C.fractionQuotientComparison a.len N hc (Ideal.Quotient.mk _ x)) := by
  let t : (C, a) ⟶ (C', b) := (homOfLE g, θ)
  have ht := (fractionQuotientDiagramIso f N hc).hom.naturality t
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ht)
    (Ideal.Quotient.mk (G.I.map (algebraMap A D)) x)

/-- The natural square for the explicit map on compatible families
commutes even before invoking I-crystallinity. -/
theorem fractionFactorialToPD_natural [Smooth f]
    (g : C.Refines C') (θ : a ⟶ b) (x : D) :
    C'.fractionFactorialToPD b.len N (fractionFactorialMap N g θ x) =
      completedPDMap g θ (C.fractionFactorialToPD a.len N x) := by
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ _ (C'.fractionFactorial_le_pd b.len N n)
    ((fractionFactorialMap N g θ x).val n) =
      Ideal.quotientMap _ _ (pd_le (pdMap_exists g θ).exists.choose_spec.1 n)
        (Ideal.quotientMap _ _ (C.fractionFactorial_le_pd a.len N n) (x.val n))
  rw [fractionFactorialMap_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _)
    (RingHom.congr_fun (fractionReduction_natural N g θ) y).symm

/-- Naturality for ordinary scalar extension, with the completed PD
substitution on the right. -/
theorem fractionTensorComparison_natural [Smooth f] (hc : G.IsICrystalline)
    (g : C.Refines C') (θ : a ⟶ b) :
    let E := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk G.I)
    let k : E.obj (ModuleCat.of A D) ⟶ ModuleCat.of (A ⧸ G.I) (C.completedPD a.len) :=
      (C.fractionTensorComparison a.len N hc).toLinearEquiv.toModuleIso.hom
    let k' : E.obj (ModuleCat.of A D') ⟶ ModuleCat.of (A ⧸ G.I) (C'.completedPD b.len) :=
      (C'.fractionTensorComparison b.len N hc).toLinearEquiv.toModuleIso.hom
    E.map (ModuleCat.ofHom (fractionFactorialMap N g θ).toLinearMap) ≫ k' =
      k ≫ ModuleCat.ofHom (completedPDAlgMap g θ).toLinearMap := by
  intro E k k'
  apply ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv
    (ModuleCat.of A D) (ModuleCat.of (A ⧸ G.I) (C'.completedPD b.len))).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  ext x
  change C'.fractionTensorComparison b.len N hc (1 ⊗ₜ[A] fractionFactorialMap N g θ x) =
    completedPDMap g θ (C.fractionTensorComparison a.len N hc (1 ⊗ₜ[A] x))
  rw [fractionTensorComparison_one_tmul, fractionTensorComparison_one_tmul]
  exact fractionFactorialToPD_natural N g θ x

end Naturality

end DiagonalChart
end Masullo.ADIV
