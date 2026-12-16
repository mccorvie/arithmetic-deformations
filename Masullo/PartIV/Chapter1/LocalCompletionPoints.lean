module

public import Masullo.PartIV.Chapter1.LocalCompletionRestriction
import Masullo.PartIV.Chapter1.LocalCompletionPoints_Imports

/-! Complete IV.1.6 (2026-12-13), geometric points and restriction on fundamental groups (pp. 391–394). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V

variable {P Q : Presentation D}

/-- Paper: Complete Theorem IV.1.6.3.1, p. 391. A geometric point on the
atlas, given by a rank-one field test and a separably closed overfield. -/
structure Point (M : IntegralModel c) (Q : Presentation D) where
  x : X M Q.base
  rank : RankOneFieldTest x.toTestOverX
  Ω : Type u
  [field : Field Ω]
  [closed : IsSepClosed Ω]
  [alg : Algebra x.test.carrier Ω]

attribute [instance] Point.field Point.closed Point.alg

/-- Geometric points are carried to geometric points with the same valued
field and the same division coordinates. -/
@[expose] def Point.over (p : Point M P) (i : Map P Q) : Point M Q where
  x := i.onTest p.x
  rank := p.rank
  Ω := p.Ω
  alg := p.alg

/-- Evaluate finite algebras at the given atlas point, in geometric variance. -/
@[expose] def Point.evaluate (p : Point M Q) :
    Cover M Q ⥤ (CommAlgCat.FiniteEtale.{u} p.x.test.carrier)ᵒᵖ where
  obj Y := op (Y.alg p.x)
  map f := (CommAlgCat.FiniteEtale.ofHom (f.app p.x)).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Theorem IV.1.6.3.1, p. 391. The étale fundamental
group is Aut of this functor with the topology of pointwise convergence
on finite fibres. -/
@[expose] def Point.fiber (p : Point M Q) : Cover M Q ⥤ FintypeCat.{u} :=
  p.evaluate ⋙ CommAlgCat.FiniteEtale.fiber p.x.test.carrier p.Ω

section Functors

open scoped CategoryTheory.PreGaloisCategory

variable {J L : Type (u + 1)} [Category.{u+1} J] [Category.{u+1} L]
    (T : J ⥤ L) {Φ : J ⥤ FintypeCat.{u}} {Ψ : L ⥤ FintypeCat.{u}}
    (α : Φ ≅ T ⋙ Ψ)

/-- Conjugating the restriction of automorphisms by a fibre path gives a
unique continuous homomorphism. -/
theorem existsUnique_induced :
    ∃! f : Aut Ψ →ₜ* Aut Φ, ∀ σ, f σ =
      Aut.of (α ≪≫ Functor.isoWhiskerLeft T σ.asIso ≪≫ α.symm) := by
  let restrictAut := ((Functor.whiskeringLeft J L FintypeCat.{u}).obj T).mapAut Ψ
  let conjugate := Aut.autMulEquivOfIso α.symm
  let f : Aut Ψ →ₜ* Aut Φ :=
    { toMonoidHom := conjugate.toMonoidHom.comp restrictAut
      continuous_toFun := by
        refine continuous_induced_rng.mpr (continuous_pi fun X ↦ ?_)
        let conjugateAt (σ : Aut (Ψ.obj (T.obj X))) : Aut (Φ.obj X) :=
          Aut.of (α.app X ≪≫ σ.asIso ≪≫ (α.app X).symm)
        have hc : Continuous conjugateAt := continuous_of_discreteTopology
        have he : Continuous (PreGaloisCategory.autEmbedding Ψ) := continuous_induced_dom
        exact hc.comp ((continuous_apply (T.obj X)).comp he) }
  have hf (σ : Aut Ψ) : f σ =
      Aut.of (α ≪≫ Functor.isoWhiskerLeft T σ.asIso ≪≫ α.symm) := rfl
  refine ⟨f, hf, fun h hh ↦ ?_⟩
  apply ContinuousMonoidHom.ext
  intro σ
  exact (hh σ).trans (hf σ).symm

/-- The continuous homomorphism on fundamental groups induced by a
pullback functor and an identification of fibres. -/
def induced : Aut Ψ →ₜ* Aut Φ := (existsUnique_induced T α).exists.choose

/-- The induced homomorphism acts by restriction and conjugation by the chosen path. -/
theorem induced_apply (σ : Aut Ψ) :
    induced T α σ = Aut.of (α ≪≫ Functor.isoWhiskerLeft T σ.asIso ≪≫ α.symm) :=
  (existsUnique_induced T α).exists.choose_spec σ

end Functors

section RestrictionSquares

private def composeMap {P Q R : Presentation D} (i : Map P Q) (j : Map Q R) : Map P R where
  coeff :=
    { hom := i.coeff.hom.comp j.coeff.hom
      cont := i.coeff.cont.comp j.coeff.cont
      bounded := fun b hb ↦ i.coeff.bounded _ (j.coeff.bounded b hb)
      comm := by rw [RingHom.comp_assoc, j.coeff.comm, i.coeff.comm] }
  le := i.le.trans j.le

private theorem restrict_composeMap {P Q R : Presentation D} (i : Map P Q) (j : Map Q R) :
    (composeMap i j).restrict M = j.restrict M ⋙ i.restrict M := rfl

private theorem map_eq_of_coeff_hom_eq {i j : Map P Q}
    (h : i.coeff.hom = j.coeff.hom) : i = j := by
  rcases i with ⟨⟨f, _, _, _⟩, _⟩
  rcases j with ⟨⟨g, _, _, _⟩, _⟩
  cases h
  rfl

end RestrictionSquares

/-- Paper: Complete IV.1.6.3–4, pp. 392–393. On the generic geometric
fibre both ways of restricting the *same* integral cover agree. -/
theorem generic_square (A : ClosureData D) (M : IntegralModel c) :
    (ηToV D).restrict M ⋙ (cToη A).restrict M =
      (ocToV A).restrict M ⋙ (cToOC A).restrict M := by
  rw [← restrict_composeMap, ← restrict_composeMap]
  congr 1
  exact map_eq_of_coeff_hom_eq A.over.symm

/-- Paper: Complete IV.1.6.4, pp. 393–394. The coefficient square on
the geometric special fibre commutes by compatibility of residue maps. -/
theorem special_square (A : ClosureData D) (M : IntegralModel c) :
    (sToV D).restrict M ⋙ (barToS D).restrict M =
      (ocToV A).restrict M ⋙ (barToOC A).restrict M := by
  rw [← restrict_composeMap, ← restrict_composeMap]
  congr 1
  exact map_eq_of_coeff_hom_eq A.residue.symm

/-- Paper: Complete Theorem IV.1.6.3.1 and Corollary IV.1.6.4.1, pp. 391–394.
Choose points on the two geometric fibres and one path between their images
on the integral quotient over 𝓞_C. All arithmetic points and paths are
images of these choices. -/
structure Points (M : IntegralModel c) (A : ClosureData D) where
  pc : Point M (ZC A)
  pb : Point M (Zbar D)
  path : (barToOC A).restrict M ⋙ pb.fiber ≅ (cToOC A).restrict M ⋙ pc.fiber

/-- The geometric points and a compatible path can be chosen together. -/
theorem points_nonempty (M : IntegralModel c) (A : ClosureData D) :
    Nonempty (Points M A) := by sorry

namespace Points
variable {A : ClosureData D} (p : Points M A)

/-- The arithmetic generic fibre functor. -/
@[expose] def η := (cToη A).restrict M ⋙ p.pc.fiber

/-- The arithmetic special fibre functor. -/
@[expose] def s := (barToS D).restrict M ⋙ p.pb.fiber

/-- The integral fibre functor based at the special point. -/
@[expose] def integralFiber := (sToV D).restrict M ⋙ p.s

/-- The integral fibre functor after base change to 𝓞_C. -/
@[expose] def oc := (barToOC A).restrict M ⋙ p.pb.fiber

/-- Paper: Complete IV.1.6.4, p. 394. The path over V comes from the
geometric path by restriction, using both coefficient squares. -/
@[expose] def integralPath : p.integralFiber ≅ (ηToV D).restrict M ⋙ p.η :=
  Functor.isoWhiskerRight (eqToIso (special_square A M)) p.pb.fiber ≪≫
    Functor.isoWhiskerLeft ((ocToV A).restrict M) p.path ≪≫
      Functor.isoWhiskerRight (eqToIso (generic_square A M).symm) p.pc.fiber

/-- Paper: Complete IV.1.6.3, p. 392. Generic coefficient extension on π₁. -/
@[expose] def fromC : Aut p.pc.fiber →ₜ* Aut p.η :=
  induced ((cToη A).restrict M) (Iso.refl p.η)

/-- Paper: Complete IV.1.6.3, p. 392. The generic-to-integral map on π₁. -/
@[expose] def fromη : Aut p.η →ₜ* Aut p.integralFiber :=
  induced ((ηToV D).restrict M) p.integralPath

/-- Paper: Complete IV.1.6.4, p. 393. Special coefficient extension on π₁. -/
@[expose] def fromBar : Aut p.pb.fiber →ₜ* Aut p.s :=
  induced ((barToS D).restrict M) (Iso.refl p.s)

/-- Paper: Complete IV.1.6.4, p. 393. The special-to-integral map on π₁. -/
@[expose] def fromS : Aut p.s →ₜ* Aut p.integralFiber :=
  induced ((sToV D).restrict M) (Iso.refl p.integralFiber)

/-- Generic open immersion over 𝓞_C, with the chosen path. -/
@[expose] def cToIntegral : Aut p.pc.fiber →ₜ* Aut p.oc :=
  induced ((cToOC A).restrict M) p.path

/-- Geometric special fibre immersion over 𝓞_C. -/
@[expose] def barToIntegral : Aut p.pb.fiber →ₜ* Aut p.oc :=
  induced ((barToOC A).restrict M) (Iso.refl p.oc)

end Points

end Masullo.PartIV.Chapter1.LocalCompletion
