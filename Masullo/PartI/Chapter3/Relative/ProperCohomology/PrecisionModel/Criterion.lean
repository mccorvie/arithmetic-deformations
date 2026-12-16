module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Ordinary
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Stages
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Primitive
import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.FirstRing

/-! A finite presentation criterion for the ordered map on the
special fibre. No fixed choice of generators has to be natural in the algebra. -/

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

theorem enlarge_comp {V W' Z' : generators F E} (u : V ⟶ W') (v : W' ⟶ Z') :
    enlarge F (u ≫ v) = enlarge F u ≫ enlarge F v := by
  simp only [enlarge, CategoryTheory.Functor.map_comp, Functor.whiskerRight_comp]
  exact CategoryTheory.Functor.map_comp _ _ _

/-- Ordered evaluation on a finite presentation of the special fibre. -/
@[expose] def stageForm (V : generators F E) (n : ℕ) :
    (stageComplex F V).X n →+ ↥(M[g[1],DX[n]]) :=
  (ordered F E n).comp (represent F V ⦋n⦌)

theorem stageForm_enlarge {V W' : generators F E} (u : V ⟶ W') (n : ℕ)
    (x : (stageComplex F V).X n) :
    stageForm F W' n ((enlarge F u).f n x) = stageForm F V n x :=
  congrArg (ordered F E n) (represent_enlarge F u n x)

theorem stageForm_mk (V : generators F E) (n : ℕ) (x : (toric F V ⦋n⦌).habiroEnvelope) :
    stageForm F V n (Ideal.Quotient.mk (J(U(V,⦋n⦌))) x) =
      fo[n] (insertStage F V ⦋n⦌ x) := by
  have he : represent F V ⦋n⦌ (Ideal.Quotient.mk (J(U(V,⦋n⦌))) x) =
      specializeAt F E ⦋n⦌ (insertStage F V ⦋n⦌ x) :=
    (specializeAt_expand F E ⦋n⦌ (inV(V,⦋n⦌) x)).symm
  exact (congrArg (ordered F E n) he).trans (ordered_specialize F E n _)

variable (E)

/-- A cycle with zero ordered evaluation becomes a boundary of a cochain
with zero ordered evaluation after enlarging once and multiplying by a
nonzero integer. In degree zero this is a vanishing test. -/
@[expose] def StagePrimitives : Prop :=
  ∀ (V : generators F E) (n : ℕ) (x : (stageComplex F V).X n),
    stageForm F V n x = 0 → (stageComplex F V).d n nx(n) x = 0 →
      ∃ k : ℤ, k ≠ 0 ∧ ∃ (W' : generators F E) (u : V ⟶ W') (y : (stageComplex F W').X pr(n)),
        stageForm F W' pr(n) y = 0 ∧ (stageComplex F W').d pr(n) n y = k • (enlarge F u).f n x

private theorem raw_apply (n : ℕ) (x : (raw).X n) :
    ((ordinary F).app E).f n (gen (g[1]) _ x) = ordered F E n x :=
  ordinaryDegree_gen F E n x

private theorem primitives_of_stages (h : StagePrimitives F E) :
    HasPrimitives (g[1]) (raw) ((ordinary F).app E) := by
  intro n x hx hd
  obtain ⟨V, z, rfl, hz⟩ := represent_cycle F n x hd
  obtain ⟨k, hk, U', u, y, hy, he⟩ := h V n z ((raw_apply F E n _).symm.trans hx) hz
  refine ⟨k, hk, represent F U' ⦋pr(n)⦌ y, (raw_apply F E _ _).trans hy, ?_⟩
  exact (represent_d F U' _ _ y).symm.trans ((congrArg (represent F U' ⦋n⦌) he).trans
    ((map_zsmul _ _ _).trans (congrArg (k • ·) (represent_enlarge F u n z))))

private theorem stages_of_primitives (h : HasPrimitives (g[1]) (raw) ((ordinary F).app E)) :
    StagePrimitives F E := by
  intro V n x hx hd
  obtain ⟨k, hk, y, hy, he⟩ := h n (represent F V ⦋n⦌ x)
    ((raw_apply F E n _).trans hx)
    ((represent_d F V n nx(n) x).symm.trans ((congrArg _ hd).trans (map_zero _)))
  obtain ⟨U', z, rfl⟩ := represent_surjective F ⦋pr(n)⦌ y
  have hz : stageForm F U' pr(n) z = 0 := (raw_apply F E _ _).symm.trans hy
  let := generators_filtered F E
  let W' := IsFiltered.max V U'
  let u : V ⟶ W' := IsFiltered.leftToMax V U'
  let v : U' ⟶ W' := IsFiltered.rightToMax V U'
  let a := (enlarge F v).f pr(n) z
  let b := (enlarge F u).f n x
  have hab : represent F W' ⦋n⦌ ((stageComplex F W').d pr(n) n a - k • b) = 0 := by
    erw [map_sub, map_zsmul, sub_eq_zero]
    exact (represent_d F W' _ _ a).trans ((congrArg ((raw).d pr(n) n)
      (represent_enlarge F v _ z)).trans (he.trans
        (congrArg (k • ·) (represent_enlarge F u n x).symm)))
  obtain ⟨Z', w, hw⟩ := represent_zero F W' n _ hab
  refine ⟨k, hk, Z', u ≫ w, (enlarge F w).f pr(n) a,
    (stageForm_enlarge F w _ a).trans ((stageForm_enlarge F v _ z).trans hz), ?_⟩
  rw [map_sub, map_zsmul, sub_eq_zero] at hw
  rw [enlarge_comp]
  exact (ConcreteCategory.congr_hom ((enlarge F w).comm pr(n) n) a).trans hw

/-- Exact characterization of the remaining first-fibre calculation
by boundary equations over the original integral special stages. -/
theorem first_iff_stages :
    QuasiIso ((finiteComparison F 1).app E) ↔ StagePrimitives F E := by
  rw [ordinary_iff, quasi_iff_kernel _ (ordinary_surjective F E),
    kernel_iff_primitives (g[1]) (raw) (rational R 1) (first_localization R)]
  exact ⟨stages_of_primitives F E, primitives_of_stages F E⟩

end Masullo.ADII.Scholze.RelativeTotal.Precision
