module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Total

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`), lines 7844–7850.

A proof of the framed statement of §I.3.5.2 using the integral toric operation
on every presentation. The common action is chosen before the algebra
and frame. The signed total realizes both incoming squares, and the
finite-to-common Čech square comes from relabelling along the lift map.

The constructions use the Taylor completion at q = 1. Compatibility
of the maps with the framed complexes concerns this model. Relating
these maps to the functorial operations on the full Habiro construction
requires a separate comparison. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze
open QPowerCech
open CategoryTheory Masullo.ADII.Affine
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "hat(" B ")" => AdicCompletion (Ideal.span {algebraMap S B h}) B
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Proposition I.3.5.2.2 (Conjecture 6.2), p. 101. Existence of a `QPowerAction b`
whose induced action on `cochains.obj A` intertwines via `framedEquiv` with a `q ↦ q^b`
semilinear cochain map on the Aomoto–Jackson complex `Hh(P.L)` acting in degree zero as
`constantAction A b hb` (fixing `A` and sending `q ↦ q^b`). -/
theorem exists_qPowerAction_framed (b : ℤ) (_ : b ≠ 0) :
    ∃ F : QPowerAction b,
      ∀ (A : SmoothZ) (hb : IsUnit (b : A.obj)) {d k : ℕ}
        (P : FramedPresentation d k (S ⊗[ℤ] A.obj))
        (_ : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a),
        let Rσ := ModuleCat.restrictScalars.{0} (qPow b)
        let extL := ((Hh).obj P.L).extend ComplexShape.embeddingUpNat
        let extC := (cochains.obj A).extend ComplexShape.embeddingUpNat
        let e := framedEquiv P A (fiberEquiv A)
        ∃ (qCoh : extC ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extC)
          (ψ : extL ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extL),
          (∀ (n : ℕ) (x : (cochains.obj A).X n),
            (((cochains.obj A).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
              (qCoh.f (n : ℤ)
                (((cochains.obj A).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x))).val =
              F.s A hb ⦋n⦌ x.val) ∧
          (∀ x : hat(S ⊗[ℤ] A.obj),
            (((Hh).obj P.L).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom
              (ψ.f (0 : ℤ)
                ((((Hh).obj P.L).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).inv
                  (AdicCompletion.of (Ideal.span (Set.singleton h)) _ (fun _ => x)))) =
              AdicCompletion.of (Ideal.span (Set.singleton h)) _ (fun _ => constantAction A b hb x)) ∧
          DerivedCategory.Q.map ψ ≫ Rσ.mapDerivedCategoryFactors.inv.app extL ≫ Rσ.mapDerivedCategory.map e.hom =
            e.hom ≫ DerivedCategory.Q.map qCoh ≫ Rσ.mapDerivedCategoryFactors.inv.app extC := by
  have h₀ : b ≠ 0 := by assumption
  refine ⟨action b h₀, ?_⟩
  intro A hb d k P hc Rσ extL extC e
  let t := totalAction P.presentation b A (fiberEquiv A) h₀ hb (unit A b P hb)
  have ht := totalAction_columns P.presentation b A (fiberEquiv A) h₀ hb (unit A b P hb)
  have hη := eta_square A b h₀ hb P hc t ht
  have hι := iota_square P.presentation b A (fiberEquiv A) h₀ hb (unit A b P hb) t ht
  let ψ := JacksonAction.cochain A b hb P hc
  refine ⟨extended (commonAction (action b h₀) A hb), extended ψ,
    extended_common _ A hb, ?_, ?_⟩
  · intro x
    let y := AdicCompletion.of (Ideal.span {h}) (P.L.X 0) (fun _ => x)
    refine (extended_apply ψ 0 y).trans ?_
    refine (JacksonAction.cochain_apply A b hb P hc 0 y).trans ?_
    exact (framedJacksonAction_apply A b hb P hc 0 y).symm.trans
      (framedJacksonAction_deg0 A b hb P hc x)
  · rw [← Category.assoc]
    exact framedEquiv_of_total A b h₀ hb P hc t hη hι

end Masullo.ADII.Scholze
