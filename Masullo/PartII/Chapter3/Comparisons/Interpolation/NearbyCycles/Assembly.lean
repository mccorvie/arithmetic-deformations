module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Resolutions

/-! Complete II.3.8.4.1. Assemble the finite-level isomorphisms on a fixed terminal chart. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory AlgebraicGeometry CochainComplex PrimeComparison FiniteFixed EtaleCoefficients
open CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Opposite
attribute [local instance] HasDerivedCategory.standard

universe u
variable (Y : Scheme.{u}) (p : ℕ) [NeZero p] {X : CochainComplex AddCommGrpCat.{u} ℤ}
    (c : integralSections Y ⟶ FiniteFixed.lift.{u}.obj X)

local notation "ext" => ComplexShape.embeddingUpNat

private theorem singleStep (r : ℕ) :
    (p^(r+1) • 𝟙 X) ≫ 𝟙 X = (p • 𝟙 X) ≫ (p^r • 𝟙 X) := by
  rw [comp_id, Preadditive.nsmul_comp, id_comp, ← mul_smul, pow_succ']

private theorem cone_projection (r : ℕ) :
    (coefficientMap (adjacent_powers p r)).app X =
      mappingCone.map _ _ _ _ (singleStep (X := X) p r) := by
  simp only [coefficientMap, one_smul]

private theorem paste_square {C : Type*} [Category* C] {A B C' D E F : C}
    {v : A ⟶ B} {x : C' ⟶ D} {w : E ⟶ F} {a : A ⟶ C'} {b : B ⟶ D}
    {d : C' ⟶ E} {e : D ⟶ F} (h : v ≫ b = a ≫ x) (k : x ≫ e = d ≫ w) :
    v ≫ b ≫ e = (a ≫ d) ≫ w := by
  rw [← assoc, h, assoc, k, assoc]

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. All the adjacent reductions
on étale sections and scalar cones, from one morphism invertible modulo p.
The chosen cochain lifts have the prescribed effect on constant sheaves. -/
public theorem compatible_resolutions (one : IsIso ((derivedReduction p).map c)) :
    let m := fun r : ℕ => p ^ (r+1)
    let Z := fun r => AddCommGrpCat.of (ULift.{u+1} (ZMod (m r)))
    let mult := fun r => m r • 𝟙 X
    ∃ (I : ∀ r, InjectiveResolution ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u+1}).obj (Z r))) (O : Y.Etale), Nonempty (IsTerminal O) ∧
      let Γ := sections Y O
      let glob := Γ.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
      ∃ cmp : ∀ r, glob.obj ((I r).cocomplex.extend ext) ≅
          FiniteFixed.lift.{u}.obj (mappingCone (mult r)),
        ∀ r, ∃ (π : Z (r+1) ⟶ Z r) (α : (I (r+1)).cocomplex ⟶ (I r).cocomplex)
          (sq : mult (r+1) ≫ 𝟙 X = (p • 𝟙 X) ≫ mult r),
          (∀ x : ZMod (m (r+1)), (π (ULift.up x)).down =
            ZMod.castHom (show m r ∣ m (r+1) from pow_dvd_pow _ (Nat.le_succ _)) _ x) ∧
          (I (r+1)).ι ≫ α = (CochainComplex.single₀ _).map ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u+1}).map π) ≫ (I r).ι ∧
          glob.map (extendMap α ext) ≫ (cmp r).hom =
            (cmp (r+1)).hom ≫ FiniteFixed.lift.{u}.map (mappingCone.map _ _ _ _ sq) := by
  intro m Z mult
  let I := fun r => coefficientResolution Y (m r)
  let hO := identityTerminal Y
  refine ⟨I, _, ⟨hO⟩, fun r => extendedIso hO (I r) ≪≫ scalarIso Y p c one (r+1), ?_⟩
  intro r
  let π := AddCommGrpCat.uliftFunctor.{u+1,0}.map (reducePower p (Nat.le_succ (r+1)))
  let f := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u+1}).map π
  let α := EtaleCoefficients.lift (I (r+1)) (I r) f
  refine ⟨π, α.hom, singleStep p (r+1), fun _ => rfl,
    InjectiveResolution.desc_commutes f (I r) (I (r+1)), ?_⟩
  have h := scalarIso_transition Y p c one (r+1)
  rw [cone_projection] at h
  have h' : (derivedSections Y).map f ≫ (scalarIso Y p c one (r+1)).hom =
      (scalarIso Y p c one (r+1+1)).hom ≫ _ := h
  exact paste_square (extendedIso_naturality hO α) h'

end Masullo.ADIV.Interpolation.NearbyCycles
