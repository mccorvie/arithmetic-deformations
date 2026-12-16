module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Augmentation

/-! Degree zero of the primitive criterion, Complete I.3.5.5.1, p. 108. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}

local notation "K" => Functor.obj (relativeComplex F) E
local notation "Z" => Functor.obj (relativeModules F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

open RelFrame.Precision (gen gen_induction)
local notation "B[" i "]" => ((A) ⧸ (Ideal.span {hA} ^ i)) ⊗[ℤ] ℚ
local notation "f[" i "]" => ratPrecMap R i
local notation "g[" i "]" => RingHom.comp (f[i]) (constIncl R)
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

open AlgebraicTopology
local notation "SN" => Functor.obj (specialModules F) E
local notation "SX[" i "]" => Functor.obj (SN) ⦋i⦌
local notation "DX[" i "]" => HomologicalComplex.X (W) i
local notation "alts" => alternatingCofaceMapComplex (ModuleCat R)
local notation "raw" => Functor.obj (alts) (SN)
local notation "fo[" i "]" => forms F E (f[1]) (rational R 1) (parameter_nilpotent R 1) i

open CategoryTheory.Limits
local notation "U(" V "," a ")" => Functor.obj (stage F V) a
local notation "J(" D ")" => Ideal.span {algebraMap Habiro (CommAlgCat.carrier D) H}
local notation "Nv" => RelativeNerve.nerve F E
local notation "inV(" V "," a ")" => NatTrans.app (RelativeNerve.inclusion F V) a
local notation "tr(" u "," a ")" => NatTrans.app (Functor.map (stages F E) u) a
local notation "pr(" n ")" => ComplexShape.prev (ComplexShape.up ℕ) n
local notation "nx(" n ")" => ComplexShape.next (ComplexShape.up ℕ) n

open Crystalline DividedPowers Affine.ClassicalCech MvPolynomial
variable (V : generators F E)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "T[" n "]" => MvPolynomial (Fin (n+1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" n "]" => RelativeNerve.ordinary F V ⦋n⦌
local notation "D[" n "]" => DividedPowerEnvelope.object (O[n])
local notation "c[" n "]" => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (O[n]))
local notation "ε[" n "]" => evaluation₀ F V ⦋n⦌
local notation "δ[" i "]" => ordinaryMap F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ (i : Fin 2))

local notation "U₀" => toric F V ⦋0⦌
local notation "γ₀" => MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ))

private theorem cycle_faces (L : Type) [CommRing L] (X : CosimplicialObject (ModuleCat.{0} L))
    (x : X.obj ⦋0⦌) (h : ((alternatingCofaceMapComplex _).obj X).d 0 1 x = 0) :
    X.δ (0 : Fin 2) x = X.δ (1 : Fin 2) x := by
  have he : ((alternatingCofaceMapComplex _).obj X).d 0 1 =
      AlternatingCofaceMapComplex.objD X 0 :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) 0
  rw [he] at h
  change (AlternatingCofaceMapComplex.objD X 0).hom x = 0 at h
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply] at h
  erw [Fin.sum_univ_two] at h
  simpa only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    ← sub_eq_add_neg, sub_eq_zero] using h

private theorem stage_cycle (x : (stageComplex F V).X 0) (h : (stageComplex F V).d 0 1 x = 0) :
    completeMap (δ[0]) (stagePD F V ⦋0⦌ x) = completeMap (δ[1]) (stagePD F V ⦋0⦌ x) := by
  let X : CosimplicialObject (ModuleCat.{0} Habiro) := stage F V ⋙ habiroFibre ⋙ algebraModules Habiro
  have he := cycle_faces Habiro X x h
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
    (show ↥((U₀).habiroEnvelope) ⧸ fibreIdeal (U₀).habiroEnvelope from x)
  have hw (i : Fin 2) :
      completeMap (δ[i]) (stagePD F V ⦋0⦌ x) = stagePD F V ⦋1⦌ (X.δ i x) := by
    erw [← hz]
    exact stageSpecialize_natural F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ i) z
  exact (hw 0).trans ((congrArg (stagePD F V ⦋1⦌) he).trans (hw 1).symm)

/-- Paper: Complete I.3.5.5.1, p. 108. In degree zero the primitive
equation holds already at the given stage, without denominators. -/
theorem stage_zero (x : (stageComplex F V).X 0)
    (hx : stageForm F V 0 x = 0) (hd : (stageComplex F V).d 0 1 x = 0) : x = 0 := by
  obtain ⟨π, hπ⟩ := exists_vertexAug F V
  exact (stagePD F V ⦋0⦌).injective ((vertex_detect F V π hπ _
    ((stageForm_zero_iff F V π hπ x).mp hx) (stage_cycle F V x hd)).trans (map_zero _).symm)

private theorem nx_eq (n : ℕ) : nx(n) = n+1 :=
  (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)

private theorem pr_eq (n : ℕ) : pr(n+1) = n :=
  (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)

/-- The special nerve over all labels has the same degree-zero vanishing. -/
theorem ordered_zero (x : (raw).X 0)
    (hx : ordered F E 0 x = 0) (hd : (raw).d 0 1 x = 0) : x = 0 := by
  have h := represent_cycle F (E := E) 0 x
  rw [nx_eq] at h
  obtain ⟨V, z, rfl, hz⟩ := h hd
  exact (congrArg (represent F V ⦋0⦌) (stage_zero F V z hx hz)).trans (map_zero _)

variable (E)

/-- Remaining primitive equations, confined to strictly positive degrees. -/
@[expose] def PositivePrimitives : Prop :=
  ∀ (V : generators F E) (n : ℕ) (x : (stageComplex F V).X (n+1)),
    stageForm F V (n+1) x = 0 → (stageComplex F V).d (n+1) (n+2) x = 0 →
      ∃ k : ℤ, k ≠ 0 ∧ ∃ (W' : generators F E) (u : V ⟶ W') (y : (stageComplex F W').X n),
        stageForm F W' n y = 0 ∧ (stageComplex F W').d n (n+1) y = k • (enlarge F u).f (n+1) x

/-- The exact criterion with no degree-zero premise. -/
theorem first_iff_positive :
    QuasiIso ((finiteComparison F 1).app E) ↔ PositivePrimitives F E := by
  rw [first_iff_stages]
  constructor
  · intro h V n x hx hd
    have he := h V (n+1) x hx
    rw [nx_eq] at he
    obtain ⟨k, hk, W', u, hy⟩ := he hd
    rw [pr_eq] at hy
    exact ⟨k, hk, W', u, hy⟩
  · intro h V n x hx hd
    rw [nx_eq] at hd
    cases n with
    | zero =>
      obtain rfl := stage_zero F V x hx hd
      refine ⟨1, one_ne_zero, V, 𝟙 _, 0, map_zero _, ?_⟩
      rw [map_zero, map_zero, smul_zero]
    | succ n => rw [pr_eq]; exact h V n x hx hd

end Masullo.ADII.Scholze.RelativeTotal.Precision
