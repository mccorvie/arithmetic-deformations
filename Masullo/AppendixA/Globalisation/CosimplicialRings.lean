module

public import Masullo.AppendixA.GlobalSite.SpecialFibreTest
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Masullo.AppendixA.Globalisation.CosimplicialRings_Imports

/-! Complete, Appendix A.

ADI v1, §5.8, pp. 70–72 (TeX lines 4795–4811 and 4907–4934): the coefficient rings of the site
of resolutions, Definition 5.8.1 (`def:i46-resolution-rings`, p. 70, TeX 4800–4805), and the
cosimplicial algebra of Definition 5.8.7 (`def:i46-normal-cochains`, TeX 4907–4911) and Lemma 5.8.8
(`lem:i46-codegeneracies`, TeX 4912–4934).

The local sequences, their towers and the roof (Definitions 5.8.2–5.8.5, Lemmas 5.8.4 and 5.8.6)
are in `Sec5q`; the site of resolutions (Definitions 5.8.9–5.8.12, Lemma 5.8.10, Proposition
5.8.13) in `Sec5r`.

Conventions (whole file).
* `Δ_inj` is `DeltaInj` (`Sec5e`, the sequences in one letter, `[n] = DeltaInj.mk n`), `Δ` is
  Mathlib's `SimplexCategory`, a semicosimplicial object is a functor `DeltaInj ⥤ C`, and a
  cosimplicial object is a `CosimplicialObject C = SimplexCategory ⥤ C`.
* The normalized cochain complex `N(E)` is characterized by its universal property: a map
  `ι : L → Alt(E)` exhibits `L` as `N(E)` when `ι⁰` is an isomorphism and each `ιⁿ⁺¹` is a kernel of
  the family of all codegeneracies out of degree `n + 1` (`IsNormalization`). Dold–Kan
  denormalization `Γ(L)` is then any cosimplicial object `E` with such an `ι`; by the Dold–Kan
  equivalence this determines `E` up to unique isomorphism (`exists_normalization`). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### Definition 5.8.1: the coefficient rings -/

section ResolutionRings

/-- Paper: Complete Definition A.5.8.1, p. 549. The element `h = q − 1` of `A = Ŝ = ℤ[[h]]`. -/
@[expose] def hSh : Sh := algebraMap S Sh h

/-- Paper: Complete Definition A.5.8.1, p. 549, display (A.5.8.1). The ideal `(hᵐ)` of `A = Ŝ`. -/
@[expose] def resIdeal (m : ℕ) : Ideal Sh := Ideal.span {hSh} ^ m

/-- Paper: Complete Definition A.5.8.1, p. 549, `def:i46-resolution-rings`, display (A.5.8.1), TeX lines
4800–4805. The coefficient ring `A_m = A/(hᵐ)` for `m ≥ 1`. -/
@[expose] def resRing (m : ℕ+) : Type := Sh ⧸ resIdeal m

/-- Paper: Complete Definition A.5.8.1, p. 549. `A_m` is a commutative ring. -/
instance instCommRingResRingSec5p (m : ℕ+) : CommRing (resRing m) :=
  inferInstanceAs (CommRing (Sh ⧸ resIdeal m))

/-- Paper: Complete Definition A.5.8.1, p. 549, display (A.5.8.1) ("`A₁ = ℤ`"). The ring `A₁ = Ŝ/(h)` is `ℤ`. -/
theorem resRing_one : Nonempty (resRing 1 ≃+* ℤ) := by
  let I : Ideal S := Ideal.span {h}
  let e := (AdicCompletion.evalOneₐ I).toRingHom
  have hk : RingHom.ker e = resIdeal 1 := by
    change RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom = resIdeal 1
    rw [AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton h)]
    rw [Ideal.map_span, Set.image_singleton, resIdeal, pow_one]
    rfl
  have hp : I = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} := by
    rw [Polynomial.C_1]
    rfl
  exact ⟨(Ideal.quotientEquivAlgOfEq Sh hk.symm).toRingEquiv.trans
    ((RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective I)).trans
      (((Ideal.quotientEquivAlgOfEq ℤ hp).trans
        (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ))).toRingEquiv))⟩

/-- Paper: Complete Definition A.5.8.1, p. 549 (non-vacuity). Every `A_m` is a nonzero ring. -/
theorem resRing_nontrivial (m : ℕ+) : Nontrivial (resRing m) := by
  obtain ⟨e⟩ := resRing_one
  have hle : resIdeal m ≤ resIdeal 1 := by
    simp only [resIdeal, pow_one]
    exact Ideal.pow_le_self m.ne_zero
  let f : resRing m →+* ℤ := e.toRingHom.comp (Ideal.Quotient.factor hle)
  exact ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := ℤ) (by
    simpa only [map_zero, map_one] using congrArg f h01)⟩⟩

end ResolutionRings

/-! ### Semicosimplicial objects and their alternating complexes -/

section Semicosimplicial

/-- Paper: Complete Definition A.5.8.7, p. 551. The inclusion `j : Δ_inj ↪ Δ` of the strictly increasing maps
into all weakly increasing maps of finite nonempty ordinals. -/
@[expose] def deltaJ : DeltaInj ⥤ SimplexCategory where
  obj w := SimplexCategory.mk (Word.len w)
  map e := SimplexCategory.Hom.mk ⟨Word.Hom.emb e, (Word.Hom.emb e).monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

section CofaceIdentities

private theorem sec5p_deltaJ_map_injective {x y : DeltaInj} {f g : x ⟶ y}
    (eq : deltaJ.map f = deltaJ.map g) : f = g := by
  apply Word.Hom.ext
  apply RelEmbedding.ext
  intro i
  exact congrArg (fun k : deltaJ.obj x ⟶ deltaJ.obj y ↦ k.toOrderHom i) eq

private def sec5p_face {n : ℕ} (i : Fin (n + 2)) : DeltaInj.mk n ⟶ DeltaInj.mk (n + 1) :=
  faceHom (fun _ ↦ ()) i

private theorem sec5p_face_comp {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3))
    (hji : (j : ℕ) ≤ i) :
    sec5p_face i ≫ sec5p_face j =
      sec5p_face (j.castLT (hji.trans_lt i.is_lt)) ≫ sec5p_face i.succ := by
  apply sec5p_deltaJ_map_injective
  rw [Functor.map_comp, Functor.map_comp]
  exact (SimplexCategory.δ_comp_δ'' (Fin.le_iff_val_le_val.mpr hji)).symm

end CofaceIdentities

variable {C : Type*} [Category* C] [Preadditive C]

/-- Paper: Complete Definition A.5.8.3, p. 550, display (A.5.8.4) ("`d = Σ_{a=0}^{n+1} (−1)ᵃ ∂ᵃ`"). The
alternating coface differential `V([n]) → V([n+1])` of a semicosimplicial object, `∂ᵃ` induced by
the injection omitting position `a`. -/
@[expose] def semiAltD (V : DeltaInj ⥤ C) (n : ℕ) :
    V.obj (DeltaInj.mk n) ⟶ V.obj (DeltaInj.mk (n + 1)) :=
  ∑ a : Fin (n + 2), ((-1 : ℤ) ^ (a : ℕ)) • V.map (faceHom (fun _ ↦ ()) a)

/-- Paper: Complete Definition A.5.8.3, p. 550. The alternating coface differential squares to zero. -/
theorem semiAltD_comp (V : DeltaInj ⥤ C) (n : ℕ) : semiAltD V n ≫ semiAltD V (n + 1) = 0 := by
  classical
  have hd (k : ℕ) : semiAltD V k =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) • V.map (sec5p_face i) := rfl
  rw [hd n, hd (n + 1), Preadditive.sum_comp]
  simp only [Preadditive.comp_sum, ← Finset.sum_product', Finset.univ_product_univ]
  let P := Fin (n + 2) × Fin (n + 3)
  let lower : Finset P := {p : P | (p.2 : ℕ) ≤ p.1}
  rw [← Finset.sum_add_sum_compl lower, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let swap : ∀ p : P, p ∈ lower → P := fun p hp ↦
    (p.2.castLT ((Finset.mem_filter.mp hp).2.trans_lt p.1.is_lt), p.1.succ)
  apply Finset.sum_bij swap
  · intro p hp
    have hji := (Finset.mem_filter.mp hp).2
    simp only [swap, lower, Finset.mem_compl, Finset.mem_filter_univ, Fin.val_castLT,
      Fin.val_succ, not_le]
    exact Nat.lt_succ_of_le hji
  · intro p hp q hq heq
    apply Prod.ext
    · exact Fin.succ_injective _ (congrArg Prod.snd heq)
    · exact Fin.ext (congrArg (fun x : P ↦ (x.1 : ℕ)) heq)
  · rintro ⟨i, j⟩ hij
    simp only [lower, Finset.mem_compl, Finset.mem_filter_univ, not_le] at hij
    have hj : j ≠ 0 := by
      rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij
    refine ⟨(j.pred hj, i.castSucc), ?_, ?_⟩
    · simp only [lower, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp only [swap, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    have hji := (Finset.mem_filter.mp hij).2
    simp only [swap, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← neg_smul,
      ← V.map_comp, Fin.val_succ, Fin.val_castLT, pow_succ, Int.reduceNeg, mul_neg, mul_one,
      neg_mul, neg_neg]
    rw [sec5p_face_comp i j hji, mul_comm]

/-- Paper: Complete Definition A.5.8.3, p. 550, display (A.5.8.4). The alternating complex `Alt(V)` of a
semicosimplicial object: `V([n])` in degree `n` with differential `Σₐ (−1)ᵃ ∂ᵃ`. -/
@[expose] def semiAlt (V : DeltaInj ⥤ C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n ↦ V.obj (DeltaInj.mk n)) (semiAltD V) (semiAltD_comp V)

/-- Paper: Complete Definition A.5.8.3, p. 550. A map of semicosimplicial objects commutes with the alternating
differentials. -/
theorem semiAltMap_comm {V W : DeltaInj ⥤ C} (α : V ⟶ W) (i j : ℕ)
    (_hij : (ComplexShape.up ℕ).Rel i j) :
    α.app (DeltaInj.mk i) ≫ (semiAlt W).d i j = (semiAlt V).d i j ≫ α.app (DeltaInj.mk j) := by
  obtain rfl : i + 1 = j := _hij
  let d (F : DeltaInj ⥤ C) : F.obj (DeltaInj.mk i) ⟶ F.obj (DeltaInj.mk (i + 1)) :=
    ∑ a : Fin (i + 2), ((-1 : ℤ) ^ (a : ℕ)) • F.map (sec5p_face a)
  have hd (F : DeltaInj ⥤ C) : (semiAlt F).d i (i + 1) =
      d F := CochainComplex.of_d (fun n ↦ F.obj (DeltaInj.mk n)) (semiAltD F) i
  have hn : α.app (DeltaInj.mk i) ≫ d W = d V ≫ α.app (DeltaInj.mk (i + 1)) := by
    simp only [d, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp]
    exact Finset.sum_congr rfl fun a _ ↦
      congrArg (((-1 : ℤ) ^ (a : ℕ)) • ·) (α.naturality (sec5p_face a)).symm
  rw [hd W, hd V]
  exact hn

/-- Paper: Complete Definition A.5.8.3, p. 550. The componentwise map `Alt(α) : Alt(V) → Alt(W)`. -/
@[expose] def semiAltMap {V W : DeltaInj ⥤ C} (α : V ⟶ W) : semiAlt V ⟶ semiAlt W where
  f n := α.app (DeltaInj.mk n)
  comm' := semiAltMap_comm α

/-- Paper: Complete Definition A.5.8.3, p. 550. `Alt` as a functor on semicosimplicial objects. -/
@[expose] def semiAltFunctor : (DeltaInj ⥤ C) ⥤ CochainComplex C ℕ where
  obj := semiAlt
  map := semiAltMap
  map_id _ := rfl
  map_comp _ _ := rfl

end Semicosimplicial

/-! ### Definition 5.8.7: normalized cochains and denormalization -/

section Normalization

variable {C : Type*} [Category* C] [Abelian C]

/-- Paper: Complete Definition A.5.8.7, p. 551, `def:i46-normal-cochains`, ADI TeX lines 4907–4911. A map
`ι : L → Alt(j^*E)` of cochain complexes exhibits `L` as the normalized cochain complex `N(E)` of the
cosimplicial object `E` ("in degree `n` the intersection of the kernels of all codegeneracies out of
degree `n`"): `ι⁰` is an isomorphism (there are no codegeneracies out of degree `0`), and for every
`n` the map `ιⁿ⁺¹` is killed by every codegeneracy `σⁱ : E([n+1]) → E([n])` and is universal with
this property. Equivalently, `E` is a Dold–Kan denormalization `Γ(L)`. -/
@[expose] def IsNormalization {L : CochainComplex C ℕ} (E : CosimplicialObject C)
    (ι : L ⟶ semiAlt (deltaJ ⋙ E)) : Prop :=
  IsIso (ι.f 0) ∧ ∀ n : ℕ,
    (∀ i : Fin (n + 1), ι.f (n + 1) ≫ E.σ i = 0) ∧
    ∀ (Z : C) (g : Z ⟶ E.obj (SimplexCategory.mk (n + 1))), (∀ i : Fin (n + 1), g ≫ E.σ i = 0) →
      ∃! k : Z ⟶ L.X (n + 1), k ≫ ι.f (n + 1) = g

section NormalizationProjector

open AlgebraicTopology AlgebraicTopology.DoldKan

@[reducible] private def sec5p_simplicialOf (E : CosimplicialObject C) : SimplicialObject Cᵒᵖ :=
  (cosimplicialSimplicialEquiv C).functor.obj (op E)

private def sec5p_altDualIso (E : CosimplicialObject C) :
    (AlternatingFaceMapComplex.obj (sec5p_simplicialOf E)).unop ≅ semiAlt (deltaJ ⋙ E) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    have hd : (semiAlt (deltaJ ⋙ E)).d i (i + 1) =
        ∑ a : Fin (i + 2), ((-1 : ℤ) ^ (a : ℕ)) • E.δ a :=
      CochainComplex.of_d (fun n ↦ (deltaJ ⋙ E).obj (DeltaInj.mk n)) (semiAltD (deltaJ ⋙ E)) i
    have hs : (AlternatingFaceMapComplex.obj (sec5p_simplicialOf E)).d (i + 1) i =
        ∑ a : Fin (i + 2), ((-1 : ℤ) ^ (a : ℕ)) • (E.δ a).op :=
      AlternatingFaceMapComplex.obj_d_eq _ _
    have ht : (∑ a : Fin (i + 2), ((-1 : ℤ) ^ (a : ℕ)) • (E.δ a).op).unop =
        ∑ a : Fin (i + 2), ((-1 : ℤ) ^ (a : ℕ)) • E.δ a := by
      simp only [unop_sum, unop_zsmul, Quiver.Hom.unop_op]
    have hd' : ((AlternatingFaceMapComplex.obj (sec5p_simplicialOf E)).unop).d i (i + 1) =
        ∑ a : Fin (i + 2), ((-1 : ℤ) ^ (a : ℕ)) • E.δ a :=
      (congrArg Quiver.Hom.unop hs).trans ht
    exact (Category.id_comp _).trans (hd.trans (hd'.symm.trans (Category.comp_id _).symm)))

private def sec5p_projector (E : CosimplicialObject C) :
    semiAlt (deltaJ ⋙ E) ⟶ semiAlt (deltaJ ⋙ E) :=
  (sec5p_altDualIso E).inv ≫ (HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).map
    (PInfty (X := sec5p_simplicialOf E)).op ≫ (sec5p_altDualIso E).hom

private theorem sec5p_projector_f (E : CosimplicialObject C) (n : ℕ) :
    (sec5p_projector E).f n = ((PInfty (X := sec5p_simplicialOf E)).f n).unop := by
  let p : E.obj (SimplexCategory.mk n) ⟶ E.obj (SimplexCategory.mk n) :=
    ((PInfty (X := sec5p_simplicialOf E)).f n).unop
  exact (Category.id_comp (p ≫ 𝟙 _)).trans (Category.comp_id p)

private theorem sec5p_projector_zero (E : CosimplicialObject C) :
    (sec5p_projector E).f 0 = 𝟙 _ :=
  (sec5p_projector_f E 0).trans (congrArg Quiver.Hom.unop PInfty_f_0)

private theorem sec5p_projector_kills (E : CosimplicialObject C) (n : ℕ) (i : Fin (n + 1)) :
    (sec5p_projector E).f (n + 1) ≫ E.σ i = 0 := by
  let s : E.obj (SimplexCategory.mk (n + 1)) ⟶ E.obj (SimplexCategory.mk n) := E.σ i
  exact (congrArg (· ≫ s) (sec5p_projector_f E (n + 1))).trans
    ((congrArg Quiver.Hom.unop (σ_comp_PInfty (sec5p_simplicialOf E) i)).trans (unop_zero _ _))

private theorem sec5p_projector_fixed (E : CosimplicialObject C) (n : ℕ) {Z : C}
    (g : Z ⟶ E.obj (SimplexCategory.mk (n + 1))) :
    g ≫ (sec5p_projector E).f (n + 1) = g ↔ ∀ i : Fin (n + 1), g ≫ E.σ i = 0 := by
  let p : E.obj (SimplexCategory.mk (n + 1)) ⟶ E.obj (SimplexCategory.mk (n + 1)) :=
    ((PInfty (X := sec5p_simplicialOf E)).f (n + 1)).unop
  have hp : (sec5p_projector E).f (n + 1) = p := sec5p_projector_f E (n + 1)
  rw [hp]
  constructor
  · intro hg i
    let s : E.obj (SimplexCategory.mk (n + 1)) ⟶ E.obj (SimplexCategory.mk n) := E.σ i
    exact (congrArg (· ≫ s) hg.symm).trans ((Category.assoc g p s).trans
      ((congrArg (g ≫ ·) ((congrArg (· ≫ s) hp.symm).trans
        (sec5p_projector_kills E n i))).trans comp_zero))
  · intro hg
    let X := sec5p_simplicialOf E
    let z : (AlternatingFaceMapComplex.obj X).X (n + 1) ⟶ op Z := g.op
    have hg' := (degeneraciesVanish_succ_iff (X := X) (f := z)).mpr fun i ↦
      (congrArg Quiver.Hom.op (hg i)).trans (op_zero _ _)
    have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X) (n := n + 1) z).mp hg'
    have he := congrArg (· ≫ z) (PInfty_f_add_QInfty_f (X := X) (n + 1))
    rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
    exact congrArg Quiver.Hom.unop he

private theorem sec5p_projector_quasiIso (E : CosimplicialObject C) :
    QuasiIso (sec5p_projector E) := by
  let X := sec5p_simplicialOf E
  let U := HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)
  let B := (AlternatingFaceMapComplex.obj X).unop
  let q : B ⟶ B := U.map (PInfty (X := X)).op
  have hq : QuasiIso q := by
    refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap q n).mpr ?_⟩
    have hh := (homotopyPInftyToId X).unop.homologyMap_eq n
    have hi : U.map (𝟙 (AlternatingFaceMapComplex.obj X)).op = 𝟙 B := U.map_id _
    have he := hh.trans ((congrArg (fun f : B ⟶ B ↦ HomologicalComplex.homologyMap f n) hi).trans
      (HomologicalComplex.homologyMap_id B n))
    rw [show HomologicalComplex.homologyMap q n = 𝟙 _ from he]
    infer_instance
  exact (inferInstance :
    QuasiIso ((sec5p_altDualIso E).inv ≫ q ≫ (sec5p_altDualIso E).hom))

end NormalizationProjector

section DenormalizationComparison

open AlgebraicTopology AlgebraicTopology.DoldKan

@[implicit_reducible] private def sec5p_normalEquiv (C : Type*) [Category* C] [Abelian C] :
    CosimplicialObject C ≌ CochainComplex C ℕ :=
  (opOpEquivalence (CosimplicialObject C)).symm.trans
    (((cosimplicialSimplicialEquiv C).trans
      (CategoryTheory.Abelian.DoldKan.equivalence (A := Cᵒᵖ))).op.trans
        (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)))

private def sec5p_normalInclusion (E : CosimplicialObject C) :
    (sec5p_normalEquiv C).functor.obj E ⟶ semiAlt (deltaJ ⋙ E) :=
  (HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).map
    (PInftyToNormalizedMooreComplex (sec5p_simplicialOf E)).op ≫ (sec5p_altDualIso E).hom

private def sec5p_normalRetraction (E : CosimplicialObject C) :
    semiAlt (deltaJ ⋙ E) ⟶ (sec5p_normalEquiv C).functor.obj E :=
  (sec5p_altDualIso E).inv ≫ (HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).map
    (inclusionOfMooreComplexMap (sec5p_simplicialOf E)).op

private theorem sec5p_normal_relations (E : CosimplicialObject C) :
    sec5p_normalInclusion E ≫ sec5p_normalRetraction E = 𝟙 _ ∧
      sec5p_normalRetraction E ≫ sec5p_normalInclusion E = sec5p_projector E := by
  let U := HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)
  let X := sec5p_simplicialOf E
  let B := (AlternatingFaceMapComplex.obj X).unop
  let N := (sec5p_normalEquiv C).functor.obj E
  let i := inclusionOfMooreComplexMap X
  let p := PInftyToNormalizedMooreComplex X
  let e : B ≅ semiAlt (deltaJ ⋙ E) := sec5p_altDualIso E
  let f : N ⟶ B := U.map p.op
  let g : B ⟶ N := U.map i.op
  have hfg : f ≫ g = 𝟙 N :=
    (U.map_comp _ _).symm.trans ((congrArg (fun k ↦ U.map k.op)
      (show i ≫ p = 𝟙 _ from (splitMonoInclusionOfMooreComplexMap X).id)).trans (U.map_id _))
  have hgf : g ≫ f = U.map (PInfty (X := X)).op :=
    (U.map_comp _ _).symm.trans (congrArg (fun k ↦ U.map k.op)
      (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X))
  constructor
  · show (f ≫ e.hom) ≫ (e.inv ≫ g) = 𝟙 N
    rw [Category.assoc, e.hom_inv_id_assoc, hfg]
  · show (e.inv ≫ g) ≫ (f ≫ e.hom) = e.inv ≫ U.map (PInfty (X := X)).op ≫ e.hom
    rw [Category.assoc, ← Category.assoc g, hgf]

private theorem sec5p_normal_naturality {E E' : CosimplicialObject C} (Φ : E ⟶ E') :
    (sec5p_normalEquiv C).functor.map Φ ≫ sec5p_normalInclusion E' =
      sec5p_normalInclusion E ≫ semiAltMap (Functor.whiskerLeft deltaJ Φ) := by
  ext n
  let ψ := (cosimplicialSimplicialEquiv C).functor.map Φ.op
  let p := PInftyToNormalizedMooreComplex (sec5p_simplicialOf E)
  let p' := PInftyToNormalizedMooreComplex (sec5p_simplicialOf E')
  have h (F : CosimplicialObject C) :
      (sec5p_normalInclusion F).f n =
        ((PInftyToNormalizedMooreComplex (sec5p_simplicialOf F)).f n).unop := Category.comp_id _
  have hn := HomologicalComplex.congr_hom (PInftyToNormalizedMooreComplex_naturality ψ) n
  have hn' : (AlternatingFaceMapComplex.map ψ).f n ≫ p.f n =
      p'.f n ≫ (NormalizedMooreComplex.map ψ).f n := hn
  exact ((congrArg (fun t ↦ ((sec5p_normalEquiv C).functor.map Φ).f n ≫ t) (h E')).trans
    ((congrArg Quiver.Hom.unop hn').symm.trans
      (congrArg (fun t ↦ t ≫ (semiAltMap (Functor.whiskerLeft deltaJ Φ)).f n) (h E)).symm))

private theorem sec5p_canonical_normalization (E : CosimplicialObject C) :
    IsNormalization E (sec5p_normalInclusion E) := by
  let i := sec5p_normalInclusion E
  let r := sec5p_normalRetraction E
  let P := sec5p_projector E
  obtain ⟨hs, hp⟩ := sec5p_normal_relations E
  have hs' (n : ℕ) : i.f n ≫ r.f n = 𝟙 _ := HomologicalComplex.congr_hom hs n
  have hp' (n : ℕ) : r.f n ≫ i.f n = P.f n := HomologicalComplex.congr_hom hp n
  have hf : i ≫ P = i := by
    have he : i ≫ P = (i ≫ r) ≫ i :=
      (congrArg (i ≫ ·) hp.symm).trans (Category.assoc _ _ _).symm
    exact he.trans ((congrArg (· ≫ i) hs).trans (Category.id_comp _))
  refine ⟨⟨⟨r.f 0, hs' 0, (hp' 0).trans (sec5p_projector_zero E)⟩⟩, ?_⟩
  intro n
  refine ⟨(sec5p_projector_fixed E n (i.f (n + 1))).mp (HomologicalComplex.congr_hom hf _), ?_⟩
  intro Z g hg
  have he := (sec5p_projector_fixed E n g).mpr hg
  have hm : Mono (i.f (n + 1)) := mono_of_mono_fac (hs' (n + 1))
  have hk : (g ≫ r.f (n + 1)) ≫ i.f (n + 1) = g :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (hp' (n + 1))).trans he)
  exact ⟨g ≫ r.f (n + 1), hk, fun k h ↦ (cancel_mono (i.f (n + 1))).mp (h.trans hk.symm)⟩

private theorem sec5p_precompose_normalization {L M : CochainComplex C ℕ} (E : CosimplicialObject C)
    (ι : M ⟶ semiAlt (deltaJ ⋙ E)) (e : L ⟶ M) [IsIso e] (h : IsNormalization E ι) :
    IsNormalization E (e ≫ ι) := by
  have h0 : IsIso (ι.f 0) := h.1
  refine ⟨(inferInstance : IsIso (e.f 0 ≫ ι.f 0)), ?_⟩
  intro n
  let a := e.f (n + 1)
  let b := ι.f (n + 1)
  have ha : IsIso a := (inferInstance : IsIso (e.f (n + 1)))
  refine ⟨?_, ?_⟩
  · intro j
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) ((h.2 n).1 j)).trans comp_zero)
  · intro Z g hg
    obtain ⟨k, hk, hu⟩ := (h.2 n).2 Z g hg
    refine ⟨k ≫ inv a, ?_, ?_⟩
    · show (k ≫ inv a) ≫ (a ≫ b) = g
      rw [Category.assoc, IsIso.inv_hom_id_assoc, hk]
    · intro t ht
      have hta : t ≫ a = k := hu _ ((Category.assoc t a b).trans ht)
      exact ((Category.assoc t a (inv a)).trans
        ((congrArg (t ≫ ·) (IsIso.hom_inv_id a)).trans (Category.comp_id _))).symm.trans
        (congrArg (· ≫ inv a) hta)

private theorem sec5p_normalization_mono {L : CochainComplex C ℕ} (E : CosimplicialObject C)
    (ι : L ⟶ semiAlt (deltaJ ⋙ E)) (h : IsNormalization E ι) (n : ℕ) : Mono (ι.f n) := by
  cases n with
  | zero =>
    have h0 : IsIso (ι.f 0) := h.1
    infer_instance
  | succ n =>
    refine ⟨fun {Z} f g he ↦ ?_⟩
    have hg (i : Fin (n + 1)) : (g ≫ ι.f (n + 1)) ≫ E.σ i = 0 :=
      (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) ((h.2 n).1 i)).trans comp_zero)
    obtain ⟨k, _, hu⟩ := (h.2 n).2 Z _ hg
    exact (hu f he).trans (hu g rfl).symm

private theorem sec5p_normalization_compare {L : CochainComplex C ℕ} (E : CosimplicialObject C)
    (ι : L ⟶ semiAlt (deltaJ ⋙ E)) (h : IsNormalization E ι) :
    IsIso (ι ≫ sec5p_normalRetraction E) ∧ (ι ≫ sec5p_normalRetraction E) ≫ sec5p_normalInclusion E = ι := by
  let t := ι ≫ sec5p_normalRetraction E
  let i := sec5p_normalInclusion E
  have hi := sec5p_canonical_normalization E
  have ht : t ≫ i = ι := by
    have hp : ι ≫ sec5p_projector E = ι := by
      ext (_ | n)
      · exact (congrArg (ι.f 0 ≫ ·) (sec5p_projector_zero E)).trans (Category.comp_id _)
      · exact (sec5p_projector_fixed E n (ι.f (n + 1))).mpr (h.2 n).1
    exact (Category.assoc _ _ _).trans
      ((congrArg (ι ≫ ·) (sec5p_normal_relations E).2).trans hp)
  refine ⟨?_, ht⟩
  have htf (n : ℕ) : t.f n ≫ i.f n = ι.f n := HomologicalComplex.congr_hom ht n
  have hex (n : ℕ) : ∃ k, k ≫ ι.f n = i.f n := by
    cases n with
    | zero =>
      have h0 : IsIso (ι.f 0) := h.1
      exact ⟨i.f 0 ≫ inv (ι.f 0), (Category.assoc _ _ _).trans
        ((congrArg (i.f 0 ≫ ·) (IsIso.inv_hom_id (ι.f 0))).trans (Category.comp_id _))⟩
    | succ n =>
      obtain ⟨k, hk, _⟩ := (h.2 n).2 _ (i.f (n + 1)) (hi.2 n).1
      exact ⟨k, hk⟩
  have hf (n : ℕ) : IsIso (t.f n) := by
    obtain ⟨k, hk⟩ := hex n
    have hmi := sec5p_normalization_mono E i hi n
    have hmι := sec5p_normalization_mono E ι h n
    refine ⟨⟨k, (cancel_mono (ι.f n)).mp ?_, (cancel_mono (i.f n)).mp ?_⟩⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (t.f n ≫ ·) hk).trans
        ((htf n).trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) (htf n)).trans
        (hk.trans (Category.id_comp _).symm))
  exact HomologicalComplex.Hom.isIso_of_components t

end DenormalizationComparison

/-- Paper: Complete Definition A.5.8.7, p. 551 ("we write `Γ` for denormalization under Dold–Kan"). Every
nonnegative cochain complex `L` is the normalized complex of a cosimplicial object `Γ(L)`, and a map
`L → L'` is induced by a unique map `Γ(L) → Γ(L')` compatible with chosen normalizations.

This is an ordinary project theorem (not a literature assumption): it is to be derived from
Mathlib's Dold–Kan equivalence `CategoryTheory.Abelian.DoldKan.equivalence (A := Cᵒᵖ)`
(simplicial normalized Moore chains in `Cᵒᵖ`), proving locally that dualizing the kernels of the
faces gives the intersection of the codegeneracy kernels (`IsNormalization`, using the splitting
including the differential) and the unique lift for arbitrary chosen normalizations. -/
theorem exists_normalization (L : CochainComplex C ℕ) :
    (∃ (E : CosimplicialObject C) (ι : L ⟶ semiAlt (deltaJ ⋙ E)), IsNormalization E ι) ∧
      ∀ {L' : CochainComplex C ℕ} (φ : L ⟶ L') (E : CosimplicialObject C)
        (ι : L ⟶ semiAlt (deltaJ ⋙ E)) (E' : CosimplicialObject C) (ι' : L' ⟶ semiAlt (deltaJ ⋙ E')),
        IsNormalization E ι → IsNormalization E' ι' →
          ∃! Φ : E ⟶ E', ι ≫ semiAltMap (Functor.whiskerLeft deltaJ Φ) = φ ≫ ι' := by
  let Q := sec5p_normalEquiv C
  constructor
  · let E := Q.inverse.obj L
    let e := Q.counitIso.app L
    exact ⟨E, e.inv ≫ sec5p_normalInclusion E,
      sec5p_precompose_normalization E _ e.inv (sec5p_canonical_normalization E)⟩
  · intro L' φ E ι E' ι' h h'
    let a := ι ≫ sec5p_normalRetraction E
    let b := ι' ≫ sec5p_normalRetraction E'
    let i := sec5p_normalInclusion E
    let i' := sec5p_normalInclusion E'
    obtain ⟨ha, fa⟩ := sec5p_normalization_compare E ι h
    obtain ⟨_, fb⟩ := sec5p_normalization_compare E' ι' h'
    have ha' : IsIso a := ha
    have hm : Mono i' := mono_of_mono_fac (sec5p_normal_relations E').1
    let k := inv a ≫ φ ≫ b
    let Ψ := Q.functor.preimage k
    have hcompat (Ω : E ⟶ E') :
        ι ≫ semiAltMap (Functor.whiskerLeft deltaJ Ω) = (a ≫ Q.functor.map Ω) ≫ i' := by
      let v := semiAltMap (Functor.whiskerLeft deltaJ Ω)
      have hn : Q.functor.map Ω ≫ i' = i ≫ v := sec5p_normal_naturality Ω
      calc
        ι ≫ v = (a ≫ i) ≫ v := congrArg (· ≫ v) fa.symm
        _ = a ≫ (i ≫ v) := Category.assoc _ _ _
        _ = a ≫ (Q.functor.map Ω ≫ i') := congrArg (a ≫ ·) hn.symm
        _ = (a ≫ Q.functor.map Ω) ≫ i' := (Category.assoc _ _ _).symm
    have hmap : a ≫ Q.functor.map Ψ = φ ≫ b := by
      exact (congrArg (a ≫ ·) (Q.functor.map_preimage k)).trans (IsIso.hom_inv_id_assoc _ _)
    have hΨ : (a ≫ Q.functor.map Ψ) ≫ i' = φ ≫ ι' :=
      (congrArg (· ≫ i') hmap).trans ((Category.assoc _ _ _).trans (congrArg (φ ≫ ·) fb))
    refine ⟨Ψ, (hcompat Ψ).trans hΨ, ?_⟩
    intro Ω hΩ
    exact Q.functor.map_injective ((cancel_epi a).mp ((cancel_mono i').mp
      ((hcompat Ω).symm.trans (hΩ.trans hΨ.symm))))

/-- Paper: Complete Definition A.5.8.7, p. 551 (non-vacuity). For abelian groups, the constant cosimplicial
object `E = ℤ` has the complex `L = ℤ[0]` (`ℤ` in degree zero) as normalized complex, and this
complex is nonzero. -/
theorem normalization_witness :
    let E := (Functor.const SimplexCategory).obj (ModuleCat.of ℤ ℤ)
    let L := (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℕ) 0).obj (ModuleCat.of ℤ ℤ)
    ∃ ι : L ⟶ semiAlt (deltaJ ⋙ E), IsNormalization E ι ∧ ¬ IsZero (L.X 0) := by
  let A := ModuleCat.of ℤ ℤ
  let E : CosimplicialObject (ModuleCat.{0} ℤ) := (Functor.const SimplexCategory).obj A
  let K := semiAlt (deltaJ ⋙ E)
  have hsum : (∑ a : Fin 2, ((-1 : ℤ) ^ (a : ℕ)) • (𝟙 A)) = 0 := by
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
      neg_smul, add_neg_cancel]
  have hd : K.d 0 1 = 0 :=
    (CochainComplex.of_d (fun n ↦ (deltaJ ⋙ E).obj (DeltaInj.mk n)) (semiAltD (deltaJ ⋙ E)) 0).trans
      hsum
  have hid : (𝟙 A) ≫ K.d 0 1 = 0 := (Category.id_comp _).trans hd
  let ι := (CochainComplex.fromSingle₀Equiv K A).symm ⟨𝟙 A, hid⟩
  refine ⟨ι, ⟨?_, ?_⟩, ?_⟩
  · have hf : ι.f 0 = 𝟙 A := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
    rw [hf]
    exact (inferInstance : IsIso (𝟙 A))
  · intro n
    have hz := HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 A (n + 1) (Nat.succ_ne_zero n)
    refine ⟨fun i ↦ hz.eq_of_src _ _, ?_⟩
    intro Z g hg
    have hσ : E.σ (0 : Fin (n + 1)) = 𝟙 A := rfl
    have hg0 : g = 0 := (Category.comp_id _).symm.trans
      ((congrArg (g ≫ ·) hσ.symm).trans (hg 0))
    exact ⟨0, zero_comp.trans hg0.symm, fun k _ ↦ hz.eq_of_tgt k 0⟩
  · intro hz
    have hs : Subsingleton ℤ := ModuleCat.isZero_iff_subsingleton.mp hz
    exact zero_ne_one (hs.allEq 0 1)

end Normalization

/-! ### Lemma 5.8.8: adding the codegeneracies -/

section Codegeneracies

variable {C : Type*} [Category* C] [Abelian C]

/-- Paper: Complete Lemma A.5.8.8, p. 551, display (A.5.8.7). The surjections `[n] ↠ [r]` of `Δ` (necessarily
`r ≤ n`), indexing the factors of `(j_*V)ⁿ`. -/
@[expose] def Surj (n : ℕ) : Type :=
  Σ r : Fin (n + 1), {s : SimplexCategory.mk n ⟶ SimplexCategory.mk (r : ℕ) // Epi s}

section SurjectionFactorization

private def sec5p_liftMono {x y : DeltaInj} (f : deltaJ.obj x ⟶ deltaJ.obj y) [Mono f] :
    x ⟶ y :=
  (⟨OrderEmbedding.ofStrictMono f.toOrderHom
      (f.toOrderHom.monotone.strictMono_iff_injective.mpr (SimplexCategory.mono_iff_injective.mp
        inferInstance)),
    fun _ ↦ Subsingleton.elim _ _⟩ : Word.Hom x y)

private theorem sec5p_map_liftMono {x y : DeltaInj} (f : deltaJ.obj x ⟶ deltaJ.obj y) [Mono f] :
    deltaJ.map (sec5p_liftMono f) = f := by
  ext : 2
  rfl

private theorem sec5p_map_mono {x y : DeltaInj} (f : x ⟶ y) : Mono (deltaJ.map f) :=
  SimplexCategory.mono_iff_injective.mpr (Word.Hom.emb f).injective

@[implicit_reducible] private def sec5p_surjArrow {n : ℕ} (s : Surj n) :
    StructuredArrow (SimplexCategory.mk n) deltaJ :=
  StructuredArrow.mk (Y := DeltaInj.mk s.1) s.2.1

private theorem sec5p_surj_factor {n : ℕ} (g : StructuredArrow (SimplexCategory.mk n) deltaJ) :
    ∃ s : Surj n, Nonempty (sec5p_surjArrow s ⟶ g) := by
  let r := (image g.hom).len
  let e : SimplexCategory.mk n ⟶ SimplexCategory.mk r := factorThruImage g.hom
  let he : Epi e := (inferInstance : Epi (factorThruImage g.hom))
  let s : Surj n := ⟨⟨r, Nat.lt_succ_of_le (SimplexCategory.len_le_of_epi e)⟩, e, inferInstance⟩
  let m : deltaJ.obj (DeltaInj.mk r) ⟶ deltaJ.obj g.right := image.ι g.hom
  let hm : Mono m := (inferInstance : Mono (image.ι g.hom))
  refine ⟨s, ⟨StructuredArrow.homMk (sec5p_liftMono m) ?_⟩⟩
  exact (congrArg (e ≫ ·) (sec5p_map_liftMono m)).trans (image.fac g.hom)

private theorem sec5p_surj_factor_unique {n : ℕ} {s t : Surj n}
    {g : StructuredArrow (SimplexCategory.mk n) deltaJ}
    (f : sec5p_surjArrow s ⟶ g) (k : sec5p_surjArrow t ⟶ g) : s = t := by
  rcases s with ⟨i, s, hs⟩
  rcases t with ⟨j, t, ht⟩
  have hmf := sec5p_map_mono f.right
  have hmk := sec5p_map_mono k.right
  have hf : s ≫ deltaJ.map f.right = g.hom := f.w
  have hk : t ≫ deltaJ.map k.right = g.hom := k.w
  have hi := @SimplexCategory.image_eq _ _ _ _ _ hs _ hmf hf
  have hj := @SimplexCategory.image_eq _ _ _ _ _ ht _ hmk hk
  obtain rfl : i = j := Fin.ext (congrArg SimplexCategory.len (hi.symm.trans hj))
  have same {r : SimplexCategory} (he : image g.hom = r)
      (a b : SimplexCategory.mk n ⟶ r) [Epi a] [Epi b]
      (p q : r ⟶ deltaJ.obj g.right) [Mono p] [Mono q]
      (ha : a ≫ p = g.hom) (hb : b ≫ q = g.hom) : a = b := by
    subst r
    exact (SimplexCategory.factorThruImage_eq ha).symm.trans
      (SimplexCategory.factorThruImage_eq hb)
  obtain rfl : s = t := @same _ hi s t hs ht _ _ hmf hmk hf hk
  rfl

@[implicit_reducible] private def sec5p_surjDiagram (n : ℕ) :
    Discrete (Surj n) ⥤ StructuredArrow (SimplexCategory.mk n) deltaJ :=
  Discrete.functor sec5p_surjArrow

private theorem sec5p_surj_initial (n : ℕ) : (sec5p_surjDiagram n).Initial := by
  classical
  constructor
  intro g
  obtain ⟨s, ⟨f⟩⟩ := sec5p_surj_factor g
  let f' : (sec5p_surjDiagram n).obj (Discrete.mk s) ⟶ g := f
  let x := CostructuredArrow.mk f'
  apply isConnected_of_isInitial _ (x := x)
  have lift (y : CostructuredArrow (sec5p_surjDiagram n) g) : x ⟶ y := by
    have ht : s = y.left.as := sec5p_surj_factor_unique f y.hom
    refine CostructuredArrow.homMk (Discrete.eqToHom ht) ?_
    apply CommaMorphism.ext
    · apply Subsingleton.elim
    · have he : Epi s.2.1 := s.2.2
      apply sec5p_deltaJ_map_injective
      apply (cancel_epi s.2.1).mp
      have hx : s.2.1 ≫ deltaJ.map x.hom.right = g.hom := f.w
      exact (StructuredArrow.w ((sec5p_surjDiagram n).map (Discrete.eqToHom ht) ≫ y.hom)).trans hx.symm
  exact IsInitial.ofUniqueHom lift fun y k ↦ by
    apply CommaMorphism.ext <;> apply Subsingleton.elim

end SurjectionFactorization

section PointwiseKanExtension

private theorem sec5p_pointwise (V : DeltaInj ⥤ C) :
    deltaJ.HasPointwiseRightKanExtension V := by
  intro Y
  rcases Y with ⟨n⟩
  let hfinite : Finite (Surj n) := (inferInstance :
    Finite (Σ r : Fin (n + 1), {s : SimplexCategory.mk n ⟶ SimplexCategory.mk (r : ℕ) // Epi s}))
  let hinit := sec5p_surj_initial n
  exact Functor.Initial.hasLimit_of_comp (sec5p_surjDiagram n)

end PointwiseKanExtension

/-- Paper: Complete Lemma A.5.8.8, p. 551 (existence of `j_*V`). Every semicosimplicial object `V` in an
abelian category has a right Kan extension `(j_*V, j^*j_*V → V)` along `j : Δ_inj ↪ Δ` (the
relevant limits are finite products, display (5.8.7)). -/
theorem ranJ_exists (V : DeltaInj ⥤ C) :
    ∃ (E : CosimplicialObject C) (α : deltaJ ⋙ E ⟶ V), E.IsRightKanExtension α := by
  let hpointwise := sec5p_pointwise V
  exact ⟨deltaJ.pointwiseRightKanExtension V, deltaJ.pointwiseRightKanExtensionCounit V,
    inferInstance⟩

/-- Paper: Complete Lemma A.5.8.8, p. 551, `lem:i46-codegeneracies`, display (A.5.8.7), first formula, TeX lines
4912–4934. For a right Kan extension `(E, α)` of `V` along `j`, `(j_*V)ⁿ = ∏_{[n] ↠ [r]} Vʳ`: the
maps `E([n]) → E([r]) → V([r])` given by `E(s)` followed by the counit, over all surjections
`s : [n] ↠ [r]`, form a product cone. -/
theorem ranJ_product (V : DeltaInj ⥤ C) (E : CosimplicialObject C) (α : deltaJ ⋙ E ⟶ V)
    [E.IsRightKanExtension α] (n : ℕ) :
    Nonempty (IsLimit (Fan.mk (E.obj (SimplexCategory.mk n))
      (fun x : Surj n ↦ E.map x.2.1 ≫ α.app (DeltaInj.mk (x.1 : ℕ))))) := by
  let hpointwise := sec5p_pointwise V
  let hinit := sec5p_surj_initial n
  let F := sec5p_surjDiagram n
  let G := StructuredArrow.proj (SimplexCategory.mk n) deltaJ ⋙ V
  let c := (Functor.RightExtension.mk E α).coneAt (SimplexCategory.mk n)
  let hc : IsLimit (c.whisker F) :=
    (Functor.Initial.isLimitWhiskerEquiv F c).symm
      (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension E α (SimplexCategory.mk n))
  let toCone (s : Fan fun x : Surj n ↦ V.obj (DeltaInj.mk (x.1 : ℕ))) : Cone (F ⋙ G) :=
    { pt := s.pt
      π := Discrete.natTrans (fun i ↦ s.proj i.as) }
  refine ⟨Fan.IsLimit.mk _ (fun s ↦ hc.lift (toCone s)) ?_ ?_⟩
  · intro s i
    exact hc.fac (toCone s) (Discrete.mk i)
  · intro s m hm
    exact hc.uniq (toCone s) m (fun i ↦ hm i.as)

section IdentityFactor

@[reducible] private def sec5p_surjId (n : ℕ) : Surj n :=
  ⟨Fin.last n, 𝟙 _, inferInstance⟩

private theorem sec5p_surj_eq_id {n : ℕ} (s : Surj n) (h : (s.1 : ℕ) = n) :
    s = sec5p_surjId n := by
  rcases s with ⟨r, s, hs⟩
  obtain rfl : r = Fin.last n := Fin.ext h
  have he : s = 𝟙 (SimplexCategory.mk n) := SimplexCategory.eq_id_of_epi s
  subst s
  rfl

private theorem sec5p_surj_not_mono {n : ℕ} {s : Surj n} (h : s ≠ sec5p_surjId n) :
    ¬ Mono s.2.1 := fun hm ↦ h (sec5p_surj_eq_id s
      (le_antisymm (Nat.le_of_lt_succ s.1.is_lt) (@SimplexCategory.len_le_of_mono _ _ _ hm)))

private theorem sec5p_identity_projection (V : DeltaInj ⥤ C) (E : CosimplicialObject C)
    (α : deltaJ ⋙ E ⟶ V) (n : ℕ) :
    E.map (sec5p_surjId n).2.1 ≫ α.app (DeltaInj.mk n) = α.app (DeltaInj.mk n) :=
  (congrArg (· ≫ α.app (DeltaInj.mk n)) (E.map_id _)).trans (Category.id_comp _)

private theorem sec5p_kernel_iff (V : DeltaInj ⥤ C) (E : CosimplicialObject C)
    (α : deltaJ ⋙ E ⟶ V) (n : ℕ)
    (hc : IsLimit (Fan.mk (E.obj (SimplexCategory.mk n))
      (fun x : Surj n ↦ E.map x.2.1 ≫ α.app (DeltaInj.mk (x.1 : ℕ))))) {Z : C}
    (g : Z ⟶ E.obj (SimplexCategory.mk (n + 1))) :
    (∀ i : Fin (n + 1), g ≫ E.σ i = 0) ↔
    ∀ s : Surj (n + 1), s ≠ sec5p_surjId (n + 1) →
      g ≫ E.map s.2.1 ≫ α.app (DeltaInj.mk s.1) = 0 := by
  constructor
  · intro hg s hs
    have hn := sec5p_surj_not_mono hs
    rw [SimplexCategory.mono_iff_injective] at hn
    obtain ⟨i, t, ht⟩ := SimplexCategory.eq_σ_comp_of_not_injective _ hn
    let a := α.app (DeltaInj.mk s.1)
    have he : E.map s.2.1 = E.σ i ≫ E.map t :=
      (congrArg E.map ht).trans (E.map_comp _ _)
    calc
      g ≫ E.map s.2.1 ≫ a = g ≫ (E.σ i ≫ E.map t) ≫ a :=
        congrArg (fun b ↦ g ≫ b ≫ a) he
      _ = (g ≫ E.σ i) ≫ E.map t ≫ a :=
        (congrArg (g ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = 0 := (congrArg (· ≫ E.map t ≫ a) (hg i)).trans zero_comp
  · intro hg i
    apply Fan.IsLimit.hom_ext hc
    intro s
    let t : Surj (n + 1) :=
      ⟨⟨s.1, s.1.is_lt.trans (Nat.lt_succ_self _)⟩, SimplexCategory.σ i ≫ s.2.1,
        epi_comp' (inferInstance : Epi (SimplexCategory.σ i)) s.2.2⟩
    have ht : t ≠ sec5p_surjId (n + 1) := by
      intro he
      have hv : (s.1 : ℕ) = n + 1 := congrArg (fun x : Surj (n + 1) ↦ x.1.val) he
      exact s.1.is_lt.ne hv
    have he : E.map t.2.1 = E.σ i ≫ E.map s.2.1 :=
      E.map_comp (SimplexCategory.σ i) s.2.1
    calc
      (g ≫ E.σ i) ≫ (E.map s.2.1 ≫ α.app (DeltaInj.mk s.1)) =
          g ≫ E.map t.2.1 ≫ α.app (DeltaInj.mk t.1) :=
        (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (Category.assoc _ _ _).symm).trans
          (congrArg (fun b ↦ g ≫ b ≫ α.app (DeltaInj.mk s.1)) he.symm))
      _ = 0 := hg t ht
      _ = 0 ≫ (E.map s.2.1 ≫ α.app (DeltaInj.mk s.1)) := zero_comp.symm

end IdentityFactor

section IdentitySection

private def sec5p_identityLeg (V : DeltaInj ⥤ C) (n : ℕ) (s : Surj n) :
    V.obj (DeltaInj.mk n) ⟶ V.obj (DeltaInj.mk s.1) := by
  classical
  exact if h : s = sec5p_surjId n then
    eqToHom (congrArg (fun t : Surj n ↦ V.obj (DeltaInj.mk t.1)) h.symm)
  else 0

private def sec5p_identitySection (V : DeltaInj ⥤ C) (E : CosimplicialObject C)
    (α : deltaJ ⋙ E ⟶ V) [E.IsRightKanExtension α] (n : ℕ) :
    V.obj (DeltaInj.mk n) ⟶ E.obj (SimplexCategory.mk n) :=
  Fan.IsLimit.lift (ranJ_product V E α n).some (sec5p_identityLeg V n)

private theorem sec5p_identitySection_split (V : DeltaInj ⥤ C) (E : CosimplicialObject C)
    (α : deltaJ ⋙ E ⟶ V) [E.IsRightKanExtension α] (n : ℕ) :
    sec5p_identitySection V E α n ≫ α.app (DeltaInj.mk n) = 𝟙 _ := by
  refine (congrArg (sec5p_identitySection V E α n ≫ ·)
    (sec5p_identity_projection V E α n).symm).trans
      ((Fan.IsLimit.fac (ranJ_product V E α n).some _ (sec5p_surjId n)).trans ?_)
  simp only [sec5p_identityLeg, dite_eq_left rfl, eqToHom_refl]

private theorem sec5p_identitySection_offId (V : DeltaInj ⥤ C) (E : CosimplicialObject C)
    (α : deltaJ ⋙ E ⟶ V) [E.IsRightKanExtension α] (n : ℕ) (s : Surj n)
    (hs : s ≠ sec5p_surjId n) :
    sec5p_identitySection V E α n ≫ E.map s.2.1 ≫ α.app (DeltaInj.mk s.1) = 0 := by
  refine (Fan.IsLimit.fac (ranJ_product V E α n).some _ s).trans ?_
  simp only [sec5p_identityLeg, dite_eq_right hs]

private theorem sec5p_identitySection_killed (V : DeltaInj ⥤ C) (E : CosimplicialObject C)
    (α : deltaJ ⋙ E ⟶ V) [E.IsRightKanExtension α] (n : ℕ) (i : Fin (n + 1)) :
    sec5p_identitySection V E α (n + 1) ≫ E.σ i = 0 :=
  (sec5p_kernel_iff V E α n (ranJ_product V E α n).some (sec5p_identitySection V E α (n + 1))).mpr
    (sec5p_identitySection_offId V E α (n + 1)) i

private theorem sec5p_identityFactor_hom_ext (V : DeltaInj ⥤ C) (E : CosimplicialObject C)
    (α : deltaJ ⋙ E ⟶ V) [E.IsRightKanExtension α] (n : ℕ)
    {Z : C} (g g' : Z ⟶ E.obj (SimplexCategory.mk n))
    (hg : ∀ s : Surj n, s ≠ sec5p_surjId n → g ≫ E.map s.2.1 ≫ α.app (DeltaInj.mk s.1) = 0)
    (hg' : ∀ s : Surj n, s ≠ sec5p_surjId n → g' ≫ E.map s.2.1 ≫ α.app (DeltaInj.mk s.1) = 0)
    (hα : g ≫ α.app (DeltaInj.mk n) = g' ≫ α.app (DeltaInj.mk n)) : g = g' := by
  apply Fan.IsLimit.hom_ext (ranJ_product V E α n).some
  intro s
  by_cases hs : s = sec5p_surjId n
  · subst s
    have hp := sec5p_identity_projection V E α n
    exact (congrArg (g ≫ ·) hp).trans (hα.trans (congrArg (g' ≫ ·) hp).symm)
  · exact (hg s hs).trans (hg' s hs).symm

private theorem sec5p_identitySection_comm (V : DeltaInj ⥤ C) (E : CosimplicialObject C)
    (α : deltaJ ⋙ E ⟶ V) [E.IsRightKanExtension α] (n : ℕ) :
    sec5p_identitySection V E α n ≫ (semiAlt (deltaJ ⋙ E)).d n (n + 1) =
      (semiAlt V).d n (n + 1) ≫ sec5p_identitySection V E α (n + 1) := by
  let K := semiAlt (deltaJ ⋙ E)
  let P := sec5p_projector E
  let u := sec5p_identitySection V E α
  have huα := sec5p_identitySection_split V E α
  have hu0 := sec5p_identitySection_offId V E α
  have hfix (n : ℕ) : u n ≫ P.f n = u n := by
    cases n with
    | zero => exact (congrArg (u 0 ≫ ·) (sec5p_projector_zero E)).trans (Category.comp_id _)
    | succ n => exact (sec5p_projector_fixed E n (u (n + 1))).mpr (sec5p_identitySection_killed V E α n)
  let d : E.obj (SimplexCategory.mk n) ⟶ E.obj (SimplexCategory.mk (n + 1)) := K.d n (n + 1)
  let d' : V.obj (DeltaInj.mk n) ⟶ V.obj (DeltaInj.mk (n + 1)) := (semiAlt V).d n (n + 1)
  let pr (j : ℕ) : E.obj (SimplexCategory.mk j) ⟶ E.obj (SimplexCategory.mk j) := P.f j
  have hpd : d ≫ pr (n + 1) = pr n ≫ d := (P.comm' n (n + 1) rfl).symm
  have hgd : (u n ≫ d) ≫ pr (n + 1) = u n ≫ d := by
    calc
      (u n ≫ d) ≫ pr (n + 1) = u n ≫ (d ≫ pr (n + 1)) := Category.assoc _ _ _
      _ = u n ≫ (pr n ≫ d) := congrArg (u n ≫ ·) hpd
      _ = (u n ≫ pr n) ≫ d := (Category.assoc _ _ _).symm
      _ = u n ≫ d := congrArg (· ≫ d) (hfix n)
  apply sec5p_identityFactor_hom_ext V E α (n + 1)
  · exact (sec5p_kernel_iff V E α n (ranJ_product V E α n).some (u n ≫ d)).mp
      ((sec5p_projector_fixed E n (u n ≫ d)).mp hgd)
  · intro s hs
    exact (Category.assoc _ _ _).trans ((congrArg (d' ≫ ·) (hu0 (n + 1) s hs)).trans comp_zero)
  · let a (j : ℕ) : E.obj (SimplexCategory.mk j) ⟶ V.obj (DeltaInj.mk j) :=
      α.app (DeltaInj.mk j)
    have hd : d ≫ a (n + 1) = a n ≫ d' := (semiAltMap_comm α n (n + 1) rfl).symm
    calc
      (u n ≫ d) ≫ a (n + 1) = u n ≫ (d ≫ a (n + 1)) := Category.assoc _ _ _
      _ = u n ≫ (a n ≫ d') := congrArg (u n ≫ ·) hd
      _ = (u n ≫ a n) ≫ d' := (Category.assoc _ _ _).symm
      _ = d' := (congrArg (· ≫ d') (huα n)).trans (Category.id_comp _)
      _ = (d' ≫ u (n + 1)) ≫ a (n + 1) :=
        ((Category.assoc _ _ _).trans
          ((congrArg (d' ≫ ·) (huα (n + 1))).trans (Category.comp_id _))).symm

end IdentitySection

/-- Paper: Complete Lemma A.5.8.8, p. 551, display (A.5.8.7), second formula ("`N(j_*V) = Alt(V)`"), with the
proof ("the common kernel is the component for the identity"). For a right Kan extension `(E, α)`
of `V` along `j` there is an inclusion `ι : Alt(V) → Alt(j^*E)` exhibiting `Alt(V)` as the
normalized complex of `E` (`IsNormalization`), split by the counit: `ι ≫ Alt(α) = 1`. Hence
`j_*V = Γ(Alt V)`. -/
theorem ranJ_normalized (V : DeltaInj ⥤ C) (E : CosimplicialObject C) (α : deltaJ ⋙ E ⟶ V)
    [E.IsRightKanExtension α] :
    ∃ ι : semiAlt V ⟶ semiAlt (deltaJ ⋙ E), IsNormalization E ι ∧ ι ≫ semiAltMap α = 𝟙 _ := by
  let K := semiAlt (deltaJ ⋙ E)
  let u := sec5p_identitySection V E α
  have huα := sec5p_identitySection_split V E α
  have hu0 := sec5p_identitySection_offId V E α
  let ι : semiAlt V ⟶ K := CochainComplex.ofHom u
    (fun n ↦ (sec5p_identitySection_comm V E α n).symm)
  refine ⟨ι, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨⟨α.app (DeltaInj.mk 0), huα 0, ?_⟩⟩
    apply sec5p_identityFactor_hom_ext V E α 0
    · intro s hs
      exact (hs (sec5p_surj_eq_id s (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ s.1.is_lt)))).elim
    · intro s hs
      exact (hs (sec5p_surj_eq_id s (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ s.1.is_lt)))).elim
    · exact (Category.assoc _ _ _).trans
        ((congrArg (α.app (DeltaInj.mk 0) ≫ ·) (huα 0)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm))
  · intro n
    refine ⟨sec5p_identitySection_killed V E α n, ?_⟩
    intro Z g hg
    let f := g ≫ α.app (DeltaInj.mk (n + 1))
    refine ⟨f, ?_, ?_⟩
    · apply sec5p_identityFactor_hom_ext V E α (n + 1)
      · intro s hs
        exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (hu0 (n + 1) s hs)).trans comp_zero)
      · exact (sec5p_kernel_iff V E α n (ranJ_product V E α n).some g).mp hg
      · exact (Category.assoc _ _ _).trans
          ((congrArg (f ≫ ·) (huα (n + 1))).trans (Category.comp_id _))
    · intro k hk
      exact ((Category.assoc _ _ _).trans
        ((congrArg (k ≫ ·) (huα (n + 1))).trans (Category.comp_id _))).symm.trans
        (congrArg (· ≫ α.app (DeltaInj.mk (n + 1))) hk)
  · ext n
    exact huα n

/-- Paper: Complete Lemma A.5.8.8, p. 551, last assertion, ADI TeX lines 4912–4934. The counit `j^*j_*V → V` is a
quasi-isomorphism on alternating complexes. -/
theorem ranJ_counit_quasiIso (V : DeltaInj ⥤ C) (E : CosimplicialObject C) (α : deltaJ ⋙ E ⟶ V)
    [E.IsRightKanExtension α] : QuasiIso (semiAltMap α) := by
  obtain ⟨ι, hnorm, hsplit⟩ := ranJ_normalized V E α
  let a := semiAltMap α
  let P := sec5p_projector E
  let r := P ≫ a
  have hfactor (n : ℕ) : ∃ k : (semiAlt (deltaJ ⋙ E)).X n ⟶ (semiAlt V).X n, k ≫ ι.f n = P.f n := by
    cases n with
    | zero =>
      have hi := hnorm.1
      exact ⟨P.f 0 ≫ inv (ι.f 0), by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
    | succ n =>
      obtain ⟨k, hk, _⟩ := (hnorm.2 n).2 _ (P.f (n + 1)) (sec5p_projector_kills E n)
      exact ⟨k, hk⟩
  have hproj : r ≫ ι = P := by
    ext n
    obtain ⟨k, hk⟩ := hfactor n
    have hsa : ι.f n ≫ a.f n = 𝟙 _ := HomologicalComplex.congr_hom hsplit n
    calc
      (P.f n ≫ a.f n) ≫ ι.f n = ((k ≫ ι.f n) ≫ a.f n) ≫ ι.f n :=
        congrArg (fun g ↦ (g ≫ a.f n) ≫ ι.f n) hk.symm
      _ = k ≫ ι.f n :=
        congrArg (· ≫ ι.f n) ((Category.assoc _ _ _).trans
          ((congrArg (k ≫ ·) hsa).trans (Category.comp_id _)))
      _ = P.f n := hk
  have hP : QuasiIso P := sec5p_projector_quasiIso E
  have hι : QuasiIso ι := by
    refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap ι n).mpr ?_⟩
    let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) n
    have hm : H.map ι ≫ H.map a = 𝟙 _ :=
      (H.map_comp _ _).symm.trans ((congrArg H.map hsplit).trans (H.map_id _))
    have he : H.map r ≫ H.map ι = H.map P :=
      (H.map_comp _ _).symm.trans (congrArg H.map hproj)
    have hi : IsIso (H.map P) :=
      (quasiIsoAt_iff_isIso_homologyMap P n).mp (hP.quasiIsoAt n)
    have hmono := mono_of_mono_fac hm
    have hepi := epi_of_epi_fac he
    exact isIso_of_mono_of_epi (H.map ι)
  have hcomp : QuasiIso (ι ≫ semiAltMap α) :=
    hsplit.symm ▸ (inferInstance : QuasiIso (𝟙 (semiAlt V)))
  exact quasiIso_of_comp_left ι (semiAltMap α)

/-- Paper: Complete Lemma A.5.8.8, p. 551 (joint non-vacuity). For the constant semicosimplicial abelian group
`ℤ` there is a right Kan extension along `j`, the index set of the product formula in degree `1`
is nonempty, and the alternating complex is nonzero in degree zero. -/
theorem ranJ_witness :
    let V := (Functor.const DeltaInj).obj (ModuleCat.of ℤ ℤ)
    ∃ (E : CosimplicialObject (ModuleCat.{0} ℤ)) (α : deltaJ ⋙ E ⟶ V),
      E.IsRightKanExtension α ∧ Nonempty (Surj 1) ∧ ¬ IsZero ((semiAlt V).X 0) := by
  let V := (Functor.const DeltaInj).obj (ModuleCat.of ℤ ℤ)
  obtain ⟨E, α, hα⟩ := ranJ_exists V
  refine ⟨E, α, hα, ⟨sec5p_surjId 1⟩, ?_⟩
  intro hz
  have hs : Subsingleton ℤ := ModuleCat.isZero_iff_subsingleton.mp hz
  exact zero_ne_one (hs.allEq 0 1)

end Codegeneracies

end Masullo.ADI.Globalization
