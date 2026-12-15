module

public import Masullo.AppendixA.AffineDiagram.CompletedDiagram
import Masullo.AppendixA.AffineDiagram.PullbackSpans_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.2, pp. 51–53: Definition 4.2.17 (`defn:affcomp-spans`, TeX lines 3263–3305) and
Lemma 4.2.18 (`lem:affcomp-evaluation`, TeX lines 3319–3411), preparing Lemma 4.2.19
(`lem:affcomp-mixed`, TeX lines 3413–3493; stated in `Sec4o2` as `mixed`, after the mixed
coefficient module of Proposition 4.1.10 is exposed in `Sec4o`–`Sec4o2`): the two spans for an
affine pullback and the ordinary evaluation of the graph with its chosen equations.

The reductions `L_{i,m} = L_i ⊗^L_Ŝ S_m` of (4.2.31) are identified with the complexes
`L_m(R_i, g_i)` of (4.2.16) by the canonical comparison `redIso` (derived to termwise reduction,
then `S_m ⊗_Ŝ M̂ = M/hᵐM`); the term comparisons `η_{i,m}` are those of Lemma 4.2.11
(`lastObjectIso`). The evaluation of Lemma 4.2.18 is prescribed (`isEvaluation`): inverse Taylor
followed by the augmentation on polynomial forms, with bounded denominators and continuity after
clearing them; `markedReduction` justifies passing from derived reduction to the termwise model.

Level `m = 0` (the zero ring `S₀`) is an auxiliary extension throughout; printed precisions start
at `m = 1`. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings ZeroObject
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Helpers for the termwise reduction `exists_redCochain` -/

section Sec4pRedExtend

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroObject C]
  [HasZeroMorphisms D] [HasZeroObject D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c)

open scoped Classical in
/-- The termwise identification `ext(F K)ⁿ ≅ F (ext K)ⁿ`. -/
private def sec4p_red_extendMapXIso (i' : ι') :
    (((F.mapHomologicalComplex c).obj K).extend e).X i' ≅
      ((F.mapHomologicalComplex c').obj (K.extend e)).X i' :=
  if h : ∃ i, e.f i = i' then
    (((F.mapHomologicalComplex c).obj K).extendXIso e h.choose_spec) ≪≫
      F.mapIso ((K.extendXIso e h.choose_spec).symm)
  else
    IsZero.iso (HomologicalComplex.isZero_extend_X _ e i' (fun i hi ↦ h ⟨i, hi⟩))
      (F.map_isZero (K.isZero_extend_X e i' (fun i hi ↦ h ⟨i, hi⟩)))

private theorem sec4p_red_extendMapXIso_hom {i : ι} {i' : ι'} (hi : e.f i = i') :
    (sec4p_red_extendMapXIso e F K i').hom =
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
        F.map ((K.extendXIso e hi).inv) := by
  have h : ∃ i, e.f i = i' := ⟨i, hi⟩
  have key : ∀ (j : ι) (hj : e.f j = i'),
      (((F.mapHomologicalComplex c).obj K).extendXIso e hj).hom ≫
          F.map ((K.extendXIso e hj).inv) =
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
          F.map ((K.extendXIso e hi).inv) := by
    intro j hj
    obtain rfl : j = i := e.injective_f (hj.trans hi.symm)
    rfl
  rw [sec4p_red_extendMapXIso, dite_eq_left_of_eq_true (eq_true h)]
  exact key _ _

/-- Extension by zero along an embedding commutes with a termwise functor. -/
private def sec4p_red_extendMapIso :
    ((F.mapHomologicalComplex c).obj K).extend e ≅
      (F.mapHomologicalComplex c').obj (K.extend e) :=
  HomologicalComplex.Hom.isoOfComponents (sec4p_red_extendMapXIso e F K) (by
    intro i' j' _
    by_cases hi : ∃ i, e.f i = i'
    · by_cases hj : ∃ j, e.f j = j'
      · obtain ⟨i, rfl⟩ := hi
        obtain ⟨j, rfl⟩ := hj
        rw [sec4p_red_extendMapXIso_hom e F K rfl, sec4p_red_extendMapXIso_hom e F K rfl,
          HomologicalComplex.extend_d_eq _ e rfl rfl, Functor.mapHomologicalComplex_obj_d,
          Functor.mapHomologicalComplex_obj_d, HomologicalComplex.extend_d_eq K e rfl rfl]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
        rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      · exact (F.map_isZero (K.isZero_extend_X e j' (fun j hj' ↦ hj ⟨j, hj'⟩))).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_extend_X _ e i' (fun i hi' ↦ hi ⟨i, hi'⟩)).eq_of_src _ _)

private theorem sec4p_red_extendMapIso_hom_f {i : ι} {i' : ι'} (hi : e.f i = i') :
    (sec4p_red_extendMapIso e F K).hom.f i' =
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
        F.map ((K.extendXIso e hi).inv) :=
  (HomologicalComplex.Hom.isoOfComponents_hom_f _ _ _).trans (sec4p_red_extendMapXIso_hom e F K hi)

private theorem sec4p_red_extendMapIso_inv_f {i : ι} {i' : ι'} (hi : e.f i = i') :
    (sec4p_red_extendMapIso e F K).inv.f i' =
      F.map ((K.extendXIso e hi).hom) ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).inv := by
  have h1 : (sec4p_red_extendMapIso e F K).inv.f i' ≫ (sec4p_red_extendMapIso e F K).hom.f i' =
      𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  rw [sec4p_red_extendMapIso_hom_f e F K hi] at h1
  have h2 := congrArg (fun t ↦ t ≫ F.map ((K.extendXIso e hi).hom) ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).inv) h1
  simp only [Category.assoc, Category.id_comp] at h2
  rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp, Iso.hom_inv_id,
    Category.comp_id] at h2
  exact h2

end Sec4pRedExtend

section Sec4pRed

variable (m : ℕ)

private theorem sec4p_red_unit_le (M : ModuleCat.{0} S) :
    ((Ideal.span (Set.singleton h)) ^ m • ⊤ : Submodule S M) ≤
      LinearMap.ker ((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0}
        (algebraMap S (Sm m))).unit.app M).hom := by
  refine Submodule.smul_le.2 fun a ha y _ ↦ ?_
  have ha0 : algebraMap S (Sm m) a = 0 := by
    have : a ∈ RingHom.ker (algebraMap S (Sm m)) := by
      rw [ker_algebraMap_Sm, ← Ideal.span_singleton_pow]; exact ha
    exact this
  have key : ∀ u : (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M,
      (0 : Sm m) • u = 0 := fun u ↦ zero_smul _ u
  rw [LinearMap.mem_ker, map_smul, ModuleCat.restrictScalars.smul_def, ha0]
  exact key _

/-- `M/hᵐM → S_m ⊗_S M`. -/
private def sec4p_red_q (M : ModuleCat.{0} S) :
    (M ⧸ ((Ideal.span (Set.singleton h)) ^ m • ⊤ : Submodule S M)) →ₗ[S]
      ((ModuleCat.restrictScalars (algebraMap S (Sm m))).obj
        ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M)) :=
  Submodule.liftQ _ ((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0}
        (algebraMap S (Sm m))).unit.app M).hom (sec4p_red_unit_le m M)

private theorem sec4p_red_q_mk (M : ModuleCat.{0} S) (y : M) :
    sec4p_red_q m M (Submodule.Quotient.mk y) = (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y :=
  rfl

private theorem sec4p_red_eval_smul (M : ModuleCat.{0} S) (a : Sh)
    (x : AdicCompletion (Ideal.span (Set.singleton h)) M) :
    ∃ (s : S) (y : M), shToSm m a = algebraMap S (Sm m) s ∧
      AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x = Submodule.Quotient.mk y ∧
      AdicCompletion.eval (Ideal.span (Set.singleton h)) M m (a • x) =
        Submodule.Quotient.mk (s • y) := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (a.val m)
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val m)
  refine ⟨s, y, ?_, hy.symm, ?_⟩
  · have hle : ((Ideal.span (Set.singleton h)) ^ m • ⊤ : Ideal S) ≤
        (Ideal.span (Set.singleton h)) ^ m := by
      rw [smul_eq_mul, Ideal.mul_top]
    have h1 : AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m a =
        Ideal.Quotient.mk _ s := by
      rw [← AdicCompletion.factor_eval_eq_evalₐ _ a hle, AdicCompletion.eval_apply, ← hs]
      rfl
    change Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m) (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m a) = _
    rw [h1]
    rfl
  · change a.val m • x.val m = _
    rw [← hs, ← hy]
    rfl

/-- `M̂ → S_m ⊗_S M`, `x ↦ 1 ⊗ y` for `y` a lift of `x mod hᵐ`, as an `Ŝ`-linear map. -/
private def sec4p_red_piLin (M : ModuleCat.{0} S) :
    AdicCompletion (Ideal.span (Set.singleton h)) M →ₗ[Sh]
      ((ModuleCat.restrictScalars (shToSm m)).obj
        ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M)) where
  toFun x := sec4p_red_q m M (AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x)
  map_add' x y := by
    rw [map_add, map_add]
    rfl
  map_smul' a x := by
    obtain ⟨s, y, h1, h2, h3⟩ := sec4p_red_eval_smul m M a x
    have e1 : sec4p_red_q m M (AdicCompletion.eval (Ideal.span (Set.singleton h)) M m (a • x)) =
        sec4p_red_q m M (s • Submodule.Quotient.mk y) := by
      rw [h3, Submodule.Quotient.mk_smul]
    have e2 : sec4p_red_q m M (s • Submodule.Quotient.mk y) =
        s • sec4p_red_q m M (Submodule.Quotient.mk y) := map_smul _ _ _
    have e3 : (algebraMap S (Sm m) s) •
          (show (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M from
            sec4p_red_q m M (Submodule.Quotient.mk y)) =
        shToSm m a • (show (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M from
            sec4p_red_q m M (AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x)) := by
      rw [h1, h2]
    exact (e1.trans e2).trans e3

/-- `sec4p_red_piLin` as a morphism of `Ŝ`-modules. -/
private def sec4p_red_pi (M : ModuleCat.{0} S) :
    ADII.ToricPresentation.hCompletion.obj M ⟶
      (ModuleCat.restrictScalars (shToSm m)).obj
        ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M) :=
  ModuleCat.ofHom (X := ADII.ToricPresentation.hCompletion.obj M)
    (Y := (ModuleCat.restrictScalars (shToSm m)).obj
        ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M))
    (sec4p_red_piLin m M)

private theorem sec4p_red_pi_apply (M : ModuleCat.{0} S)
    (x : AdicCompletion (Ideal.span (Set.singleton h)) M) (y : M)
    (hxy : AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x = Submodule.Quotient.mk y) :
    (sec4p_red_pi m M).hom x = (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y := by
  change sec4p_red_q m M (AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x) = _
  rw [hxy]
  rfl

/-- The termwise reduction `S_m ⊗_Ŝ M̂ → S_m ⊗_S M`. -/
private def sec4p_red_map (M : ModuleCat.{0} S) :
    (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).obj (ADII.ToricPresentation.hCompletion.obj M) ⟶
      (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M :=
  ((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (shToSm m)).homEquiv _ _).symm (sec4p_red_pi m M)

private theorem sec4p_red_map_apply (M : ModuleCat.{0} S)
    (x : AdicCompletion (Ideal.span (Set.singleton h)) M) (y : M)
    (hxy : AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x = Submodule.Quotient.mk y) :
    (sec4p_red_map m M).hom ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) =
      (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y := by
  have h1 := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply.{0, 0, 0} (f := shToSm m)
    (sec4p_red_map m M) x
  rw [sec4p_red_map, Equiv.apply_symm_apply] at h1
  exact h1.symm.trans (sec4p_red_pi_apply m M x y hxy)

private theorem sec4p_red_map_naturality {M N : ModuleCat.{0} S} (f : M ⟶ N) :
    (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map (ADII.ToricPresentation.hCompletion.map f) ≫
        sec4p_red_map m N =
      sec4p_red_map m M ≫ (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).map f := by
  refine ModuleCat.ExtendScalars.hom_ext fun (x : AdicCompletion (Ideal.span (Set.singleton h)) M) ↦ ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x)
  have hfy : AdicCompletion.eval (Ideal.span (Set.singleton h)) N m
      (AdicCompletion.map (Ideal.span (Set.singleton h)) f.hom x) =
        Submodule.Quotient.mk (f.hom y) := by
    exact (congrArg (LinearMap.reduceModIdeal ((Ideal.span (Set.singleton h)) ^ m) f.hom) hy).symm
  exact (sec4p_red_map_apply m N _ _ hfy).trans
    (congrArg (fun t ↦ (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).map f t)
      (sec4p_red_map_apply m M x y hy.symm)).symm

/-- The `ℕ`-indexed termwise reduction `S_m ⊗_Ŝ X̂ → S_m ⊗_S X`. -/
private def sec4p_red_psi (X : CochainComplex (ModuleCat.{0} S) ℕ) :
    ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).mapHomologicalComplex (.up ℕ)).obj
        ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X) ⟶
      (toSmC m).obj X where
  f n := sec4p_red_map m (X.X n)
  comm' i j _ := (sec4p_red_map_naturality m (X.d i j)).symm

end Sec4pRed

/-! ### The canonical reduction `L ⊗^L_Ŝ S_m ≃ L/hᵐL` -/

section Reduction

variable (m : ℕ)

/-- Paper: Complete Definition A.4.2.19, p. 521, display (A.4.2.31). The `ℤ`-indexed complex of `Ŝ`-modules
underlying `overHat`: termwise `h`-adic completion, extended by zero. -/
@[expose] def hatZ (X : CochainComplex (ModuleCat.{0} S) ℕ) : CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor _).obj
    ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X)

section Sec4pRedCochain

/-- The `ℤ`-indexed termwise reduction. -/
private def sec4p_red_cochain (X : CochainComplex (ModuleCat.{0} S) ℕ) :
    (extShZ m).obj (hatZ X) ⟶ (extZ m).obj ((toSmC m).obj X) :=
  (sec4p_red_extendMapIso ComplexShape.embeddingUpNat
      (ModuleCat.extendScalars.{0, 0, 0} (shToSm m))
      ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X)).inv ≫
    HomologicalComplex.extendMap (sec4p_red_psi m X) ComplexShape.embeddingUpNat

private theorem sec4p_red_cochain_f (X : CochainComplex (ModuleCat.{0} S) ℕ) (n : ℕ) :
    (sec4p_red_cochain m X).f (n : ℤ) =
      (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          ((((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom) ≫
        sec4p_red_map m (X.X n) ≫
          (((toSmC m).obj X).extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv := by
  have h1 := sec4p_red_extendMapIso_inv_f ComplexShape.embeddingUpNat
    (ModuleCat.extendScalars.{0, 0, 0} (shToSm m))
    ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X)
    (rfl : (n : ℤ) = n)
  have h2 := HomologicalComplex.extendMap_f (sec4p_red_psi m X) ComplexShape.embeddingUpNat
    (rfl : (n : ℤ) = n)
  refine (HomologicalComplex.comp_f _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) h1 h2).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))

end Sec4pRedCochain

/-- Paper: Complete Definition A.4.2.19, p. 521, display (A.4.2.31). The termwise reduction
`S_m ⊗_Ŝ q-Ω^•_{R,g} → q-Ω^•_{R,g}/hᵐ = L_m(R, g)`: in degree `n ≥ 0` it sends `1 ⊗ x` to the
class of any `y` representing `x` modulo `hᵐ`. -/
theorem exists_redCochain {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    ∃! φ : (extShZ m).obj (hatZ g.complex) ⟶ (extZ m).obj (lComplex m g),
      ∀ (n : ℕ) (x : AdicCompletion (Ideal.span (Set.singleton h)) (g.complex.X n))
        (y : g.complex.X n),
        AdicCompletion.eval (Ideal.span (Set.singleton h)) _ m x = Submodule.Quotient.mk y →
        φ.f (n : ℤ) ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
            (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
              ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
            ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x)) =
          ((lComplex m g).extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
            ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y) := by
  have hspec : ∀ (n : ℕ) (x : AdicCompletion (Ideal.span (Set.singleton h)) (g.complex.X n))
      (y : g.complex.X n),
      AdicCompletion.eval (Ideal.span (Set.singleton h)) _ m x = Submodule.Quotient.mk y →
      (sec4p_red_cochain m g.complex).f (n : ℤ) ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
          ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x)) =
        ((lComplex m g).extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
          ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y) := by
    intro n x y hxy
    have h1 : ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom)
        ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
          ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x)) = (1 : Sm m) ⊗ₜ[Sh, shToSm m] x := by
      have e : (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv ≫
          (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      exact congrArg (fun t ↦ (ConcreteCategory.hom t) ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x)) e
    have h3 := congrArg (fun t ↦ (ConcreteCategory.hom t)
      ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
          ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x))) (sec4p_red_cochain_f m g.complex n)
    refine h3.trans ?_
    exact (congrArg (fun z ↦ ((lComplex m g).extendXIso ComplexShape.embeddingUpNat
        (rfl : (n : ℤ) = n)).inv ((sec4p_red_map m (g.complex.X n)).hom z)) h1).trans
      (congrArg (fun z ↦ ((lComplex m g).extendXIso ComplexShape.embeddingUpNat
        (rfl : (n : ℤ) = n)).inv z) (sec4p_red_map_apply m _ x y hxy))
  refine ⟨sec4p_red_cochain m g.complex, hspec, fun φ hφ ↦ ?_⟩
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    have key : (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv ≫ φ.f (n : ℤ) =
        (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv ≫
          (sec4p_red_cochain m g.complex).f (n : ℤ) := by
      refine ModuleCat.ExtendScalars.hom_ext
        fun (x : AdicCompletion (Ideal.span (Set.singleton h)) (g.complex.X n)) ↦ ?_
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _
        (AdicCompletion.eval (Ideal.span (Set.singleton h)) _ m x)
      exact (hφ n x y hy.symm).trans (hspec n x y hy.symm).symm
    exact (cancel_epi ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).mapIso
      ((((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
        ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).symm)).hom).1 key
  · exact (HomologicalComplex.isZero_extend_X _ _ i (fun n hn ↦ hi ⟨n, hn⟩)).eq_of_tgt _ _

/-- Paper: Complete Definition A.4.2.19, p. 521. The termwise reduction `S_m ⊗_Ŝ L → L/hᵐL`. -/
def redCochain {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    (extShZ m).obj (hatZ g.complex) ⟶ (extZ m).obj (lComplex m g) :=
  (exists_redCochain m g).exists.choose

/-- Paper: Complete Definition A.4.2.19, p. 521. The comparison `L ⊗^L_Ŝ S_m → L/hᵐL`: the comparison of
derived with termwise extension of scalars, followed by `redCochain`. -/
@[expose] def redMap {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    (derivedReduction m).obj (overHat.obj g.complex) ⟶ DerivedCategory.Q.obj ((extZ m).obj (lComplex m g)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0} (shToSm m)).comparison.app
      (hatZ g.complex) ≫
    DerivedCategory.Q.map (redCochain m g)

/-- Paper: Complete Proposition A.4.2.18, p. 521 ("reduction of this complex modulo `hᵐ` computes its derived
reduction, using the two-term free resolution of `S_m`"). The comparison is an isomorphism, since
the terms of `q-Ω^•_{R,g}` are `h`-torsion-free and `h`-complete. -/
theorem isIso_redMap {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    IsIso (redMap m g) := by
  sorry

/-- Paper: Complete Definition A.4.2.19, p. 521, displays (A.4.2.31), with (A.4.2.16) on p. 48. The canonical
identification `L ⊗^L_Ŝ S_m ≃ L_m(R, g)`. -/
def redIso {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    (derivedReduction m).obj (overHat.obj g.complex) ≅ DerivedCategory.Q.obj ((extZ m).obj (lComplex m g)) :=
  @asIso _ _ _ _ (redMap m g) (isIso_redMap m g)

end Reduction

/-! ### Definition 4.2.17: the two spans for an affine pullback -/

section Spans

/-- Paper: Complete Definition A.4.2.19, p. 521, display (ADI 4.2.32). The source map of the integral span,
`j^M_1 = k₂ J^•(Φ̂) ℓ₁ : L₁ → K^M`, for framed presentations `T` of `g₁` and `U` of `g₂` and a
parameter lift `l` of `φ` (`K^M` is the complex `U.complex` of the chosen target presentation,
enlarged by the source variables). The target map is `j^M_2 = U.j = k₂ ℓ₂`. -/
@[expose] def jM1 {R₁ R₂ : Type} [CommRing R₁] [Algebra S R₁] [CommRing R₂] [Algebra S R₂]
    {d₁ d₂ : ℕ} {g₁ : Chart S R₁ d₁} {g₂ : Chart S R₂ d₂} {φ : R₁ →ₐ[S] R₂}
    (T : FramedPresentation g₁) (U : FramedPresentation g₂)
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ) :
    g₁.complex ⟶ U.complex :=
  T.ell ≫ l.map ≫ U.k

/-- Paper: Complete Definition A.4.2.19, p. 521, display (ADI 4.2.32). The integral pullback is
`f*_int = (j^M_2)⁻¹ j^M_1` for every choice of presentations and parameter lift. -/
theorem pullback_eq_span {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring)
    (T : FramedPresentation X.chart) (U : FramedPresentation Y.chart)
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ) :
    letI := U.isIso_j
    AffineChart.map (X := X) (Y := Y) φ = overHat.map (jM1 T U l) ≫ inv (overHat.map U.j) :=
  AffineChart.map_of_lift φ T U l

variable (m : ℕ) (Ch : Choices)

/-- Paper: Complete Definition A.4.2.19, p. 521. The term comparison
`η_{R,m} : L_R ⊗^L_Ŝ S_m ≃ L_m(R, g) ≃ F_m((R))` of Lemma 4.2.11 on the singleton string. -/
def etaR (R : AffObj) (hR : SpecialNonempty R) :
    (derivedReduction m).obj (overHat.obj (Ch.chart R).complex) ≅ (arithDiagram m Ch).obj (singleton R) :=
  redIso m (Ch.chart R) ≪≫ lastObjectIso m Ch (singleton R) hR ≪≫
    DerivedCategory.Q.mapIso (eqToIso (fiberFunctor_obj m Ch (singleton R) hR).symm)

/-- Paper: Complete Definition A.4.2.19, p. 521, display (A.4.2.33) on p. 52. The arithmetic pullback
`f*_{ar,m} = (u_{2,m} η_{2,m})⁻¹ u_{1,m} η_{1,m} : L_{1,m} → L_{2,m}`, where `u_{i,m}` is induced by
the inclusion of the `i`th endpoint into `(f)`; the inverse exists since the second endpoint
preserves the last algebra. Here `R₂/hR₂ ≠ 0` (otherwise both targets vanish). -/
def arPullback {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) (h₂ : SpecialNonempty R₂) :
    (derivedReduction m).obj (overHat.obj (Ch.chart R₁).complex) ⟶
      (derivedReduction m).obj (overHat.obj (Ch.chart R₂).complex) :=
  letI := isIso_targetFace m Ch f
  (etaR m Ch R₁ (specialNonempty_of_hom f h₂)).hom ≫ (arithDiagram m Ch).map (sourceFace f) ≫
    inv ((etaR m Ch R₂ h₂).hom ≫ (arithDiagram m Ch).map (targetFace f))

/-- Paper: Complete Definition A.4.2.19, p. 521. Equivalently `f*_{ar,m} = η₂⁻¹ T_{12} η₁` with the edge
pullback of Example 4.2.2. -/
theorem arPullback_eq_edge {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) (h₂ : SpecialNonempty R₂) :
    arPullback m Ch f h₂ = (etaR m Ch R₁ (specialNonempty_of_hom f h₂)).hom ≫
      edgePullback m Ch f ≫ (etaR m Ch R₂ h₂).inv := by
  have := isIso_targetFace m Ch f
  have hinv : inv ((etaR m Ch R₂ h₂).hom ≫ (arithDiagram m Ch).map (targetFace f)) =
      inv ((arithDiagram m Ch).map (targetFace f)) ≫ (etaR m Ch R₂ h₂).inv := by
    rw [IsIso.inv_comp, IsIso.Iso.inv_hom]
  unfold arPullback edgePullback
  rw [hinv, Category.assoc]

/-- Paper: Complete Definition A.4.2.19, p. 521. "By Proposition 4.2.12, (A.4.2.33) is the morphism `𝒬_m(f)`
under the term identifications", for every strict model `K` with a coherent unit `H`. -/
theorem arPullback_eq_qm (K : KanModel Ch) (H : Coherent K) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂)
    (h₂ : SpecialNonempty R₂) :
    arPullback m Ch f h₂ = (etaR m Ch R₁ (specialNonempty_of_hom f h₂)).hom ≫
      (qmUnit K H m).hom.app (singleton R₁) ≫ (qm K m).map f ≫
        (qmUnit K H m).inv.app (singleton R₂) ≫ (etaR m Ch R₂ h₂).inv := by
  rw [arPullback_eq_edge, edgePullback_eq_qm K H m f, eqToHom_refl, Category.id_comp]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

end Spans

/-! ### Helpers for the non-vacuity witness `ordEnvMod_witness` -/

section Sec4pOrdHelpers

/-- A tower limit is nonzero as soon as one of its levels is a proper ideal. -/
private theorem sec4p_ord_limit_nontrivial {R : Type*} [CommRing R] (F : System R)
    (n : ℕ) (hn : F.level n ≠ ⊤) : Nontrivial F.limit := by
  refine ⟨⟨1, 0, fun h10 ↦ hn ?_⟩⟩
  have h1 : (1 : R ⧸ F.level n) = 0 := congrArg (fun x : F.limit ↦ x.val n) h10
  rw [Ideal.eq_top_iff_one]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1

/-- The factorial completion of an ordinary envelope of `J ⊆ B` is nonzero when `B/J` is. -/
private theorem sec4p_ord_env_nontrivial (A : DividedPowerRing.{0}) {B : Type}
    [CommRing B] (f : A →+* B) (J : Ideal B) (hJ : A.ideal.map f ≤ J) [Nontrivial (B ⧸ J)] :
    Nontrivial (pdSystem (ordinaryEnvelope A f J hJ).object.dividedPowers).limit := by
  obtain ⟨-, p, -, -, -, hker, -⟩ :=
    Crystalline.dividedPowerEnvelope_factorization A f J hJ (ordinaryEnvelope A f J hJ)
  refine sec4p_ord_limit_nontrivial _ 1 fun htop ↦ ?_
  have h1 : (1 : (ordinaryEnvelope A f J hJ).object.carrier) ∈
      (pdSystem (ordinaryEnvelope A f J hJ).object.dividedPowers).level 1 :=
    htop ▸ Submodule.mem_top
  obtain ⟨y, hy, hy1⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
  have hy' : y ∈ (ordinaryEnvelope A f J hJ).object.ideal := by
    have := (ordinaryEnvelope A f J hJ).object.dividedPowers.pdFiltration_one
    exact this ▸ hy
  have hpy : p y = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact hy'
  have hp1 : p 1 = 0 := by
    rw [← hy1, smul_eq_mul, map_mul, hpy, mul_zero]
  rw [map_one] at hp1
  exact one_ne_zero hp1

/-- The `h`-adic ideal of the polynomial line is proper (specialize `q ↦ 1`, `x ↦ 0`). -/
private theorem sec4p_ord_hIdeal_line_ne_top : hIdeal P[1] ≠ ⊤ := by
  intro htop
  let φ : P[1] →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
  have hφ : φ (algebraMap S P[1] h) = 0 := by
    simp [φ, Masullo.ADII.h]
  have h1 : (1 : P[1]) ∈ hIdeal P[1] := htop ▸ Submodule.mem_top
  rw [hIdeal, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrArg φ hc
  rw [map_mul, hφ, zero_mul, map_one] at this
  exact one_ne_zero this

/-- The polynomial line with its identity chart. -/
private def sec4p_ord_X : AffineChart := ⟨CommAlgCat.of S P[1], 1, Graph.identityChart 1⟩

/-- The polynomial line presented by itself, with no equations. -/
private def sec4p_ord_pres : Presentation P[1] sec4p_ord_X.ring where
  lambda := (toric_polynomial (Fin 1)).choose
  special := (toric_polynomial (Fin 1)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin 1)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  finiteType := inferInstance
  smooth := (inferInstance : Algebra.Smooth S P[1])
  ε := AlgHom.id S P[1]
  onto := Function.surjective_id
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm

private instance sec4p_ord_instIsEmptyArity : IsEmpty (Fin sec4p_ord_pres.arity) :=
  inferInstanceAs (IsEmpty (Fin 0))

private instance sec4p_ord_instIsEmptyAux :
    IsEmpty {j : Fin 1 // j ∉ Set.range (Function.Embedding.refl (Fin 1))} :=
  ⟨fun j ↦ j.2 ⟨j.1, rfl⟩⟩

private def sec4p_ord_T : FramedPresentation sec4p_ord_X.chart where
  toPolynomialPresentation := ⟨1, sec4p_ord_pres, (toric_polynomial (Fin 1)).choose_spec.2.2⟩
  coord := Function.Embedding.refl _
  auxiliary := @Equiv.equivOfIsEmpty _ _ sec4p_ord_instIsEmptyArity sec4p_ord_instIsEmptyAux
  extendsChart := by
    change (AlgHom.id S P[1]).comp (MvPolynomial.rename id) = (Graph.identityChart 1).map
    rw [MvPolynomial.rename_id, Graph.identityChart_map]
    rfl
  regular := by
    change RingTheory.Sequence.IsRegular P[1] (List.ofFn (Fin.elim0 : Fin 0 → P[1]))
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil P[1] P[1]
  jacobian := by
    rw [Matrix.det_isEmpty]
    exact isUnit_one

private theorem sec4p_ord_quot_nontrivial :
    Nontrivial (Rm P[1] 1 ⧸ (RingHom.ker (AlgHom.id S P[1]).toRingHom).map (rmMk P[1] 1)) := by
  have hker : RingHom.ker (AlgHom.id S P[1]).toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  rw [hker, Ideal.map_bot, Ideal.Quotient.nontrivial_iff]
  intro hbt
  have hsub : Subsingleton (Rm P[1] 1) := by
    refine ⟨fun a b ↦ ?_⟩
    have ha : a ∈ (⊥ : Ideal (Rm P[1] 1)) := hbt ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Ideal (Rm P[1] 1)) := hbt ▸ Submodule.mem_top
    rw [Ideal.mem_bot.mp ha, Ideal.mem_bot.mp hb]
  have h1 : (Ideal.Quotient.mk (hIdeal P[1] ^ 1) (1 : P[1])) = 0 :=
    @Subsingleton.elim (Rm P[1] 1) hsub _ _
  rw [Ideal.Quotient.eq_zero_iff_mem, pow_one] at h1
  exact sec4p_ord_hIdeal_line_ne_top ((Ideal.eq_top_iff_one _).mpr h1)

end Sec4pOrdHelpers

/-! ### Lemma 4.2.18: ordinary evaluation of the graph with its chosen equations -/

section Evaluation

variable (m : ℕ)

/-- Paper: Complete Lemma A.4.2.20, p. 522. Inverting `m!` on complexes of `S_m`-modules,
`M ↦ S_m[1/m!] ⊗_{S_m} M` (exact). -/
@[expose] def locCC :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ ⥤ CochainComplex (ModuleCat.{0} (SmLoc m)) ℕ :=
  (ModuleCat.extendScalars.{0, 0, 0} (algebraMap (Sm m) (SmLoc m))).mapHomologicalComplex (.up ℕ)

open scoped Classical in
/-- Paper: Complete Lemma A.4.2.20, p. 522, display (A.4.2.35). The inverse Taylor map
`T_g⁻¹ : L_m(R, g)[1/m!] → D_m(R)[1/m!]`: the form `b dx_I` goes to
`T_I⁻¹(b̄) dg(x_{I₁}) ∧ ⋯ ∧ dg(x_{I_r})`; with `T_I⁻¹(b̄) = c_m⁻¹ y` (`taylorDenom_clears`), this is
`c_m · T_g⁻¹(b dx_I) = y dg(x_I)`. -/
theorem exists_taylorEvalLoc {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    ∃! φ : (locCC m).obj (lComplex m g) ⟶ (locCC m).obj (dComplex m R),
      ∀ (r : ℕ) (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (y : Rm R m),
        rmLocOf R m y = (taylorDenom m : RmLoc R m) *
            taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m)) →
          (taylorDenom m : SmLoc m) • φ.f r ((1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
              ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
                (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R) :
                (lComplex m g).X r)) =
            (1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
              ((y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ KaehlerDifferential.D (Sm m) (Rm R m)
                (rmMk R m (g.map (MvPolynomial.X (I k))))) : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) :
                (dComplex m R).X r) := by
  sorry

/-- Paper: Complete Lemma A.4.2.20, p. 522. The inverse Taylor map after inverting `m!`. -/
def taylorEvalLoc {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    (locCC m).obj (lComplex m g) ⟶ (locCC m).obj (dComplex m R) :=
  (exists_taylorEvalLoc m g).exists.choose

open scoped Classical in
/-- Paper: Complete Lemma A.4.2.20, p. 522, displays (A.4.2.34)–(A.4.2.37). `e` is the ordinary evaluation of the
presentation complex `K^M_m[1/m!] → D_m(R₂)[1/m!]` prescribed on page 52:
* on the polynomial form `b dx_I` (coefficient `b ∈ P` of the presentation entering through the
  unit symbol), it is inverse Taylor `T_I⁻¹` in the identity chart of the polynomial ring
  followed by the augmentation `ε : P → R₂` (so graph equations go to `0`);
* integrally, `m!ᵏ e` is the localization of a cochain map `e'` defined before inverting `m!`,
  continuous in the factorial topology: in each degree, a cochain all of whose coefficients vanish
  at some factorial level `n` is sent to `0`.
(The two endpoint equations alone leave the value on graph equations free.) -/
@[expose] def isEvaluation {Y : AffineChart} (U : FramedPresentation Y.chart)
    (e : (locCC m).obj ((toSmC m).obj U.complex) ⟶ (locCC m).obj (dComplex m Y.ring)) : Prop :=
  (∀ (r : ℕ) (I : Fin r ↪o Fin U.vars) (b : P[U.vars]),
    let g := Graph.identityChart U.vars
    let x : U.complex.X r := fun J ↦ if J = I then U.coeff b else 0
    let y : g.complex.X r := fun J ↦ if J = I then algebraMap P[U.vars] _ b else 0
    e.f r ((1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
        ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x : ((toSmC m).obj U.complex).X r)) =
      (taylorEvalLoc m g ≫ (locCC m).map (dMap m U.data.ε)).f r
        ((1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
          ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y : (lComplex m g).X r))) ∧
  ∃ (k : ℕ) (e' : (toSmC m).obj U.complex ⟶ dComplex m Y.ring),
    (locCC m).map e' = ((m.factorial ^ k : ℕ) : ℤ) • e ∧
    ∀ r, ∃ n, ∀ x : U.complex.X r, (∀ I, (x I).val n = 0) →
      e'.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x) = 0

/-- Paper: Complete Lemma A.4.2.20, p. 522, `lem:affcomp-evaluation`, displays (A.4.2.34)–(A.4.2.35). For
`m ≥ 1`, after inverting `m!` the graph with its chosen equations has the prescribed ordinary
evaluation `e^M_m : K^M_m[1/m!] → D_m(R₂)[1/m!]` (`isEvaluation`), and it satisfies
`e^M_m j^M_{1,m} = f*_dR T_{g₁}⁻¹` and `e^M_m j^M_{2,m} = T_{g₂}⁻¹`. Here `K^M_m` is the termwise
reduction `S_m ⊗_S K^M`, which computes `K^M ⊗^L_Ŝ S_m` by `markedReduction`. -/
theorem marked (hm : 1 ≤ m) {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring)
    (T : FramedPresentation X.chart) (U : FramedPresentation Y.chart)
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ) :
    ∃ e, isEvaluation m U e ∧
      (locCC m).map ((toSmC m).map (jM1 T U l)) ≫ e =
        taylorEvalLoc m X.chart ≫ (locCC m).map (dMap m φ) ∧
      (locCC m).map ((toSmC m).map U.j) ≫ e = taylorEvalLoc m Y.chart := by sorry

/-- Paper: Complete Lemma A.4.2.20, p. 522 ("we use the termwise model of `K^M ⊗^L_Ŝ S_m`"), with
Proposition 4.2.16, p. 51. Derived reduction of the presentation complex is computed termwise:
there is a cochain map `u : S_m ⊗_Ŝ K̂^M → S_m ⊗_S K^M` compatible, through `U.j`, with the
termwise reduction `redCochain` of the chart complex, and the comparison of derived with
termwise extension of scalars followed by `u` is an isomorphism in `D(S_m)`. (`isIso_redMap`
covers the chart complexes only.) -/
theorem markedReduction (m : ℕ) (hm : 1 ≤ m) {Y : AffineChart} (U : FramedPresentation Y.chart) :
    ∃ u : (extShZ m).obj (hatZ U.complex) ⟶ (extZ m).obj ((toSmC m).obj U.complex),
      (extShZ m).map ((ComplexShape.embeddingUpNat.extendFunctor _).map
          ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).map U.j)) ≫ u =
        redCochain m Y.chart ≫ (extZ m).map ((toSmC m).map U.j) ∧
      IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
          (shToSm m)).comparison.app (hatZ U.complex) ≫ DerivedCategory.Q.map u) := by sorry

/-- Paper: Complete Lemma A.4.2.20, p. 522. Joint non-vacuity for `isEvaluation` and `marked` at precision
`h²` (where the denominator `2` is genuinely inverted): an affine chart with a framed
presentation having at least one chosen equation, a parameter lift of the identity, and a
prescribed evaluation satisfying both endpoint equations, with `taylorEvalLoc` nonzero. -/
theorem markedJoint :
    ∃ (X : AffineChart) (T : FramedPresentation X.chart)
      (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
      (e : (locCC 2).obj ((toSmC 2).obj T.complex) ⟶ (locCC 2).obj (dComplex 2 X.ring)),
      0 < T.data.arity ∧ taylorEvalLoc 2 X.chart ≠ 0 ∧ isEvaluation 2 T e ∧
      (locCC 2).map ((toSmC 2).map (jM1 T T l)) ≫ e = taylorEvalLoc 2 X.chart ∧
      (locCC 2).map ((toSmC 2).map T.j) ≫ e = taylorEvalLoc 2 X.chart := by sorry

/-- Paper: Complete Lemma A.4.2.20, p. 522. Ordinary divided-power envelope of the reduced kernel modulo `hᵐ`,
`ker(ε) · A/hᵐA ⊆ A/hᵐA`, with zero base PD ideal (as in `Presentation.classicalEnvelope` for
`m = 1`). -/
@[expose] def ordEnvMod {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : ADI.Presentation A R) (m : ℕ) :=
  ordinaryEnvelope (Crystalline.botDPRing (Rm A m)) (RingHom.id (Rm A m))
    ((RingHom.ker U.ε.toRingHom).map (rmMk A m))
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

/-- Paper: Complete Lemma A.4.2.20, p. 522. The structure map `A → A/hᵐA → D_ord → D_ord^∧` into the
factorial completion (GB 2.1.4) of the ordinary envelope modulo `hᵐ`. -/
@[expose] def ordEnvModOf {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : ADI.Presentation A R) (m : ℕ) :
    A →+* (pdSystem (ordEnvMod U m).object.dividedPowers).limit :=
  (pdSystem (ordEnvMod U m).object.dividedPowers).of.comp
    ((ordEnvMod U m).algebraMap.toRingHom.comp (rmMk A m).toRingHom)

/-- Paper: Complete Lemma A.4.2.20, p. 522. Non-vacuity of `ordEnvMod`: for the polynomial line presented by
itself (no equations) at precision `h`, the factorial completion of the ordinary envelope is
nonzero. -/
theorem ordEnvMod_witness : ∃ (X : AffineChart) (U : FramedPresentation X.chart),
    Nontrivial (pdSystem (ordEnvMod U.data 1).object.dividedPowers).limit := by
  refine ⟨sec4p_ord_X, sec4p_ord_T, ?_⟩
  have := sec4p_ord_quot_nontrivial
  exact sec4p_ord_env_nontrivial (Crystalline.botDPRing (Rm P[1] 1)) (RingHom.id (Rm P[1] 1))
    ((RingHom.ker (AlgHom.id S P[1]).toRingHom).map (rmMk P[1] 1))
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

open scoped Pointwise in
/-- Paper: Complete Lemma A.4.2.20, p. 522, final sentence. The comparison of coefficient modules used in
(4.2.34): after inverting `m!`, the factorially completed `q`-divided power module modulo `hᵐ`,
`S_m ⊗_S M̂ = M̂/hᵐM̂` (`M̂ = U.data.completedModule`), is identified with the factorially
completed ordinary divided power envelope `D_ord^∧` modulo `hᵐ` (`ordEnvMod`), and the comparison
and its inverse have denominators bounded by a power of `m!` on the entire factorially completed
module. Encoded integrally: `f = m!ᵃ φ` and `g = m!ᵇ φ⁻¹`, so `g ∘ f` and `f ∘ g` are
multiplication by `m!^{a+b}`; both are `P`-semilinear along `P → D_ord^∧`, and `φ` preserves the
unit symbol `[1]` (the mixed symbol of index `0`).

The explicit formula (4.2.36) for `φ` on the higher mixed symbols is not recorded here. -/
theorem exists_markedCoeffComparison (m : ℕ) {Y : AffineChart} (U : FramedPresentation Y.chart) :
    ∃ (a b : ℕ)
      (f : (U.data.completedModule ⧸ (algebraMap S (MvPolynomial (Fin U.vars) S) h ^ m) •
          (⊤ : Submodule (MvPolynomial (Fin U.vars) S) U.data.completedModule)) →ₛₗ[ordEnvModOf U.data m]
        (pdSystem (ordEnvMod U.data m).object.dividedPowers).limit)
      (g : (pdSystem (ordEnvMod U.data m).object.dividedPowers).limit →+
        (U.data.completedModule ⧸ (algebraMap S (MvPolynomial (Fin U.vars) S) h ^ m) •
          (⊤ : Submodule (MvPolynomial (Fin U.vars) S) U.data.completedModule))),
      (∀ (c : MvPolynomial (Fin U.vars) S) y, g (ordEnvModOf U.data m c * y) = c • g y) ∧
      (∀ x, g (f x) = (m.factorial ^ (a + b)) • x) ∧
      (∀ y, f (g y) = (m.factorial ^ (a + b)) • y) ∧
      f (Submodule.Quotient.mk (U.data.toCompleted (U.data.generator 0))) =
        ((m.factorial ^ a : ℕ) : (pdSystem (ordEnvMod U.data m).object.dividedPowers).limit) := by
  sorry

end Evaluation

end Masullo.ADI.AffineDiagram
