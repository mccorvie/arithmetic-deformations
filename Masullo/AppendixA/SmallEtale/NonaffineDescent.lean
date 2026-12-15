module

public import Masullo.AppendixA.SmallEtale.RoofRestriction
import Masullo.AppendixA.SmallEtale.NonaffineDescent_Imports

/-! Complete, Appendix A.

ADI v1, §3.5. An open equipped with an étale map to affine space can itself
be nonaffine. Its closed fibre has the ordinary small étale topology. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory Limits CochainComplex AlgebraicGeometry
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "hat" => Functor.mapHomologicalComplex ADII.ToricPresentation.hCompletion (ComplexShape.up ℕ)
local notation "siteObj" => Functor.obj (Scheme.AffineEtale.Spec _)

/-- Paper: Complete Proposition A.3.5.3, p. 498. An affine neighborhood of the chart open's
special fibre is étale over the framed base by composition. -/
@[expose] def affineOverChart {X : AffineChart} (B : (fibre X).Etale) (V : B.left.AffineEtale) :=
  (composeEtale B.hom B.prop).obj (siteObj V)

/-- Paper: Complete Proposition A.3.5.3, p. 498. Reduce a lifted coefficient modulo h and
use the marking of the formal lift to read it in the ring of the given affine object. -/
@[expose] def FormalLift.markedReduction {X : AffineChart} {B : (fibre X).Etale}
    (V : B.left.AffineEtale) (T : FormalLift X (affineOverChart B V)) : T.A →+* V.left.unop :=
  (@Spec.preimage _ V.left.unop T.mark.hom).hom.comp (Ideal.Quotient.mk (hIdeal T.A))

/-- Paper: Complete Proposition A.3.5.3, p. 498. On each affine object, a marked lift gives
a cochain identification of its completed Jackson complex with ordinary sections. -/
@[expose] def AffineComparisonsOver {X : AffineChart} (B : (fibre X).Etale) {Ω : OrdinaryForms B.left}
    (K : Over Ω.complex) :=
  ∀ (V : B.left.AffineEtale) (T : FormalLift X (affineOverChart B V)),
    (hat).obj T.complex ≅ (eval (siteObj V)).obj K.left

section
variable {X : AffineChart} (B : (fibre X).Etale) {Ω : OrdinaryForms B.left}

/-- Paper: Complete Proposition A.3.5.3, p. 498. For every affine restriction, the map over
the framed base lifting its marked residue map acts on every exterior coefficient. -/
@[expose] def AgreesOnRestrictionsOver (K : Over Ω.complex) (affine : AffineComparisonsOver B K) : Prop :=
  ∀ {V W : B.left.AffineEtale} (u : V ⟶ W)
      (T : FormalLift X (affineOverChart B W)) (T' : FormalLift X (affineOverChart B V)),
    ∃ φ : T.A →ₐ[S] T'.A,
      (∀ x, φ (T.fromRing x) = T'.fromRing x) ∧
      (∀ b, FormalLift.markedReduction (B := B) V T' (φ b) =
        u.left.unop.hom (FormalLift.markedReduction (B := B) W T b)) ∧
      ∀ r (x : T.complex.X r),
        (K.left.X r).obj.map ((Scheme.AffineEtale.Spec _).map u).op
          ((affine W T).hom.f r (AdicCompletion.of Ih _ x)) =
        (affine V T').hom.f r (AdicCompletion.of Ih (T'.complex.X r) (fun J ↦ φ (x J)))

/-- Paper: Complete Proposition A.3.5.3, p. 498. The augmentation on each affine lift reduces
a coefficient in its marking and wedges the ordinary differentials of the residual parameters. -/
@[expose] def ReducesToFormsOver (K : Over Ω.complex) (affine : AffineComparisonsOver B K) : Prop :=
  ∀ (V : B.left.AffineEtale) (T : FormalLift X (affineOverChart B V))
      (r : ℕ) (J : Fin r ↪o Fin X.dim) (b : T.A),
    let red := FormalLift.markedReduction (B := B) V T
    let aug := (affine V T).hom ≫ (eval (siteObj V)).map K.hom ≫ (Ω.atAffine V).hom
    aug.f r (AdicCompletion.of Ih (T.complex.X r) (fun I ↦ if I = J then b else 0)) =
      red b • exteriorPower.ιMulti V.left.unop r (fun j ↦
        KaehlerDifferential.D ℤ V.left.unop (red (T.fromRing (X.chart.map (MvPolynomial.X (J j))))))

end

/-- Paper: Complete Proposition A.3.5.3, p. 498. Descent on a possibly nonaffine chart open.
The map from the cone of h realizes the specified de Rham augmentation. On affine
étale objects the resolution computes derived sections through the marked cochain
comparisons. For a neighborhood already lifted over S, its chart comparison
agrees with the formal-lift comparison after applying the marked coefficient
identification in every exterior component. -/
theorem open_descent {U : Scheme.{0}} (d : ℕ) (g : U ⟶ Spec (CommRingCat.of P[d])) (_hg : Etale g) :
    let space : AffineChart := ⟨CommAlgCat.of S P[d],d,Graph.identityChart d⟩
    let f := g ≫ Spec.map (CommRingCat.ofHom (algebraMap S P[d]))
    let Z := thickening f 0
    let iU := pullback.fst f (base 0)
    let iP := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal P[d])))
    let emb := ComplexShape.embeddingUpNat
    let Q := DerivedCategory.Q (C := Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh))
    ∃ (g₀ : Z ⟶ fibre space) (hg₀ : Etale g₀),
      let B := @Scheme.Etale.mk _ _ g₀ hg₀
      ∃ (Ω : OrdinaryForms Z) (K : Over Ω.complex) (affine : AffineComparisonsOver B K)
        (I : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
        (j : K.left.extend emb ⟶ I),
        IsPullback iU g₀ g iP ∧ QuasiIso j ∧ I.IsKInjective ∧
        AgreesOnRestrictionsOver B K affine ∧ ReducesToFormsOver B K affine ∧
        (∀ (E : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) (t : E ⟶ E),
          IsHAction E t → IsIso (Q.map t) → ∀ u : Q.obj E ⟶ Q.obj (K.left.extend emb), u = 0) ∧
        (∃ (t : K.left.extend emb ⟶ K.left.extend emb)
            (p : mappingCone t ⟶ Ω.complex.extend emb),
          IsHAction _ t ∧ QuasiIso p ∧
            mappingCone.inr t ≫ p = HomologicalComplex.extendMap K.hom emb) ∧
        (∀ V : Z.AffineEtale,
          let Γ := (sheafSections Z.smallEtaleTopology (ModuleCat.{0} Sh)).obj (Opposite.op (siteObj V))
          Nonempty (FormalLift space (affineOverChart B V)) ∧ QuasiIso ((Γ.mapHomologicalComplex (.up ℤ)).map j)) ∧
        ∀ (R : CommAlgCat.{0} S) (c : Chart S R d) (a : Spec (CommRingCat.of R) ⟶ U),
          Etale a → a ≫ g = Spec.map (CommRingCat.ofHom c.map.toRingHom) →
          let X : AffineChart := ⟨R,d,c⟩
          let iX := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal R)))
          ∃ (a₀ : fibre X ⟶ Z) (ha₀ : Etale a₀), IsPullback iX a₀ a iU ∧
            let V := @Scheme.AffineEtale.mk _ (CommRingCat.of (R ⧸ hIdeal R)) a₀ ha₀
            ∃ (T : FormalLift space (affineOverChart B V))
              (e : AdicCompletion (hIdeal R) R ≃ₐ[S] T.A)
              (k : (hat).obj c.complex ≅ (eval (siteObj V)).obj K.left),
              (∀ x, e (algebraMap R _ (c.map x)) = T.fromRing x) ∧
              (∀ b : R, FormalLift.markedReduction (B := B) V T (e (algebraMap R _ b)) =
                Ideal.Quotient.mk (hIdeal R) b) ∧
              ∀ r (x : c.complex.X r), k.hom.f r (AdicCompletion.of Ih _ x) =
                (affine V T).hom.f r (AdicCompletion.of Ih (T.complex.X r) (fun J ↦ e (x J))) := by sorry

/-- Paper: Complete Proposition A.3.5.3, p. 498. For the identity chart of the polynomial
line the affine comparisons and their restriction and reduction laws coexist
with a nonzero augmentation. The marked coordinate reduces to X and has
nonzero ordinary differential. -/
theorem open_affine_line_witness :
    let X : AffineChart := ⟨CommAlgCat.of S P[1], 1, Graph.identityChart 1⟩
    let B := Scheme.Etale.mk (𝟙 (fibre X))
    let V := @Scheme.AffineEtale.mk (fibre X) (.of (P[1] ⧸ hIdeal P[1])) (𝟙 (fibre X)) B.prop
    ∃ (Ω : OrdinaryForms B.left) (K : Over Ω.complex) (affine : AffineComparisonsOver B K)
      (T : FormalLift X (affineOverChart B V)),
      let x : P[1] := MvPolynomial.X 0
      let x₀ := FormalLift.markedReduction (B := B) V T (T.fromRing x)
      AgreesOnRestrictionsOver B K affine ∧ ReducesToFormsOver B K affine ∧ K.hom ≠ 0 ∧
        x₀ = Ideal.Quotient.mk (hIdeal P[1]) x ∧
        KaehlerDifferential.D ℤ V.left.unop x₀ ≠ 0 := by sorry

end Masullo.ADI.EtaleSite
