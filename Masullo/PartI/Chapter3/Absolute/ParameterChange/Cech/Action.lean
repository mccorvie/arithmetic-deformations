module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange
public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Integral
import Mathlib.RingTheory.AdicCompletion.Functoriality
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`).

The integral change of parameter on finite toric presentations and their common
colimit. We keep the action on the stages in the specification of the chosen
action, so the lift and the last arrow of (I.3.2.4.1) can be compared on coefficients.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech

open CategoryTheory Limits Masullo.ADII.Affine
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)

section Toric

private theorem bijective {T : Type} [CommRing T] (t : T)
    [IsAdicComplete (Ideal.span {t}) T] (f : T →+* T) (u : Tˣ)
    (hf : f t = t * u) (hm : ∀ x, t ∣ f x - x) : Function.Bijective f := by
  have hi : Ideal.map f (Ideal.span {t}) = Ideal.span {t} := by
    rw [Ideal.map_span, Set.image_singleton, hf, Ideal.span_singleton_mul_right_unit u.isUnit]
  constructor
  · refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
    apply IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {t}) T)
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    induction n with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      obtain ⟨a, rfl⟩ := ih
      rw [map_mul, map_pow, hf, mul_pow, mul_right_comm] at hx
      have hz : t ^ n * f a = 0 := (u.isUnit.pow n).mul_left_eq_zero.mp hx
      have hd := mul_dvd_mul_left (t ^ n) (hm a)
      rwa [mul_sub, hz, zero_sub, dvd_neg, ← pow_succ] at hd
  · have : IsHausdorff (Ideal.map f (Ideal.span {t})) T := hi.symm ▸
      (inferInstance : IsHausdorff (Ideal.span {t}) T)
    apply surjective_of_mk_map_comp_surjective (I := Ideal.span {t})
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨a, Ideal.Quotient.eq.mpr ?_⟩
    rw [hi]
    exact Ideal.mem_span_singleton.mpr (hm a)

variable {l k : ℕ} {R T : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra S T]
  (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

-- Pick one preimage of each distinct label to transport units back to the
-- presentation. This includes possible repetitions among the extra coordinates.
include φ in
private theorem units (s : S) (hs : s ∈ Parameter.scalars A.obj) :
    IsUnit (U.polynomial (algebraMap S _ s)) := by
  obtain ⟨W, v, hv, hsurj, -, -⟩ := exists_liftStage U A φ
  choose w hw using hsurj
  let f := φ.trans (fiberEquiv A).symm
  have he (i) : f.symm.toRingHom (Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (U.ε (MvPolynomial.X (w i))) := by
    have hval := hv (w i)
    rw [hw] at hval
    exact f.symm_apply_eq.mpr hval.symm
  let g := (substitution (stage A W) U f.symm.toRingHom w he).app ⦋0⦌
  have hu : IsUnit (algebraMap Sh ((finiteCech (stage A W)).obj ⦋0⦌) (algebraMap S Sh s)) :=
    (congrArg IsUnit (Parameter.scalar_poly ((stage A W).blocks 0) s)).mpr
      (Parameter.stage_units A W ⦋0⦌ s hs)
  have h := hu.map g.hom
  rw [AlgHom.commutes] at h
  have ht : IsUnit (algebraMap S (U.blocks 0).coeff s) :=
    (congrArg IsUnit (Parameter.scalar_poly (U.blocks 0) s)).mp h
  let collapse := (U.blocks 0).rename U (fun t => (finProdFinEquiv.symm t).2)
    (fun t => by simp only [ToricPresentation.blocks_eval, ToricPresentation.blockEval,
      MvPolynomial.aeval_X])
  exact (congrArg IsUnit (collapse.commutes s)).mp (ht.map collapse)

variable (b : ℤ)

/-- Paper: Proposition I.3.5.2.2, p. 101. The integral change of parameter on
the actual toric coefficients of a lift. It fixes all presentation variables
and preserves the kernels of the mixed quotient maps in both indices. -/
def toric (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) :
    IntegralOp U (qPow b) := by
  apply Classical.choice
  let t : U.coeff := U.polynomial (algebraMap S _ h)
  obtain ⟨f, hc, hm, ⟨u, hu⟩, hx, hq⟩ := extendLoc U A.obj (units U A φ) b h₀ hb
  have : IsAdicComplete (Ideal.span {t}) U.coeff := Parameter.complete U
  exact ⟨⟨RingEquiv.ofBijective f (bijective t f u hu hm), hc, hx,
    Parameter.semilinear U f _ b (qPow_X b) hq ⟨u, hu⟩, hm⟩⟩

/-- Integral substitution commutes with any relabelling over the lift,
including inclusions of distinguished blocks and folds. -/
theorem rename (V : ToricPresentation k R) (r : Fin l → Fin k)
    (hr : ∀ i, V.ε (MvPolynomial.X (r i)) = U.ε (MvPolynomial.X i))
    (u : IntegralOp U (qPow b)) (v : IntegralOp V (qPow b))
    (x : U.coeff) :
    v.s (U.rename V r hr x) = U.rename V r hr (u.s x) :=
  naturalToric U V u v (U.exists_rename V r hr).choose r
    (U.exists_rename V r hr).choose_spec x

/-- The two operations may be chosen independently, including at the same
simplex. The substitution need only respect the labels on the special fibre. -/
theorem substitution_apply (V : ToricPresentation k T)
    (f : red(R) →+* red(T)) (v : Fin l → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i))))
    (n : SimplexCategory) (u : IntegralOp (U.blocks n.len) (qPow b))
    (w : IntegralOp (V.blocks n.len) (qPow b)) (x : (finiteCech U).obj n) :
    w.s ((substitution U V f v hv).app n x) =
      (substitution U V f v hv).app n (u.s x) := by
  obtain ⟨g, hg, he⟩ := substitution_spec U V f v hv n
  let B := U.blocks n.len
  let C := V.blocks n.len
  let m := B.localCompletedMap C.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ g
  have hp (y : B.coeff) : (substitution U V f v hv).app n y = m y := RingHom.congr_fun he y
  exact (congrArg w.s (hp x)).trans
    ((naturalToric B C u w g _ hg x).trans (hp _).symm)

/-- Paper: Proposition I.3.5.2.2, p. 101. All maps of the finite Čech nerve
intertwine the chosen toric operations, even when labels are identified. -/
theorem simplex (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj))
    {n m : SimplexCategory} (g : n ⟶ m) (x : (finiteCech U).obj n) :
    (toric (U.blocks m.len) A φ b h₀ hb).s ((finiteCech U).map g x) =
      (finiteCech U).map g ((toric (U.blocks n.len) A φ b h₀ hb).s x) :=
  rename (U.blocks n.len) b (U.blocks m.len) _ (U.blockIndex_eval g.toOrderHom)
    (toric _ A φ b h₀ hb) (toric _ A φ b h₀ hb) x

/-- Paper: Proposition I.3.5.2.2, p. 101. The finite Čech action as a morphism
with target scalars restricted along q ↦ q^b. -/
def finiteAction (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) :
    finiteCech U ⟶ finiteCech U ⋙ restrictAlg (qPow b) where
  app n := CommAlgCat.ofHom (R := Sh)
    (X := ((finiteCech U).obj n : Type))
    (Y := ((restrictAlg (qPow b)).obj ((finiteCech U).obj n) : Type))
    { toRingHom := (toric (U.blocks n.len) A φ b h₀ hb).s.toRingHom
      commutes' := (toric (U.blocks n.len) A φ b h₀ hb).scalar }
  naturality _ _ g := CommAlgCat.hom_ext (AlgHom.ext (simplex U A φ b h₀ hb g))

/-- The finite operation on coefficients is the specified filtered equivalence. -/
theorem finiteAction_apply (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj))
    (n : SimplexCategory) (x : (finiteCech U).obj n) :
    (finiteAction U A φ b h₀ hb).app n x = (toric (U.blocks n.len) A φ b h₀ hb).s x := by rfl

end Toric

section Common

variable (b : ℤ)

/- The witness in the parameter change module is private and its public existence theorem forgets
the maps on representatives. Descend the finite actions above along the same
colimit, keeping that equation. -/
private def stageAction (h₀ : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (V : generatingSets A.obj) :=
  finiteAction (stage A V) A (fiberEquiv A) b h₀ ha

private def stageOp (h₀ : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (V : generatingSets A.obj) (n : SimplexCategory) :=
  toric ((stage A V).blocks n.len) A (fiberEquiv A) b h₀ ha

private theorem stage_natural (h₀ : b ≠ 0) {A B : SmoothZ}
    (ha : IsUnit (b : A.obj)) (hb : IsUnit (b : B.obj))
    (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    stageMap f V W hw ≫ stageAction b h₀ B hb W =
      stageAction b h₀ A ha V ≫ Functor.whiskerRight (stageMap f V W hw) (restrictAlg (qPow b)) := by
  apply NatTrans.ext
  funext n
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  exact substitution_apply (stage A V) b (stage B W) _ (labelMap f V W hw)
    (labelMap_eval f V W hw) n (stageOp b h₀ A ha V n) (stageOp b h₀ B hb W n)

private def cocone (h₀ : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj)) :
    Cocone (stages A) where
  pt := common A ⋙ restrictAlg (qPow b)
  ι :=
    { app := fun V => stageAction b h₀ A ha V ≫
        Functor.whiskerRight (colimit.ι (stages A) V) (restrictAlg (qPow b))
      naturality := by
        intro V W i
        erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc]
        have he : (stages A).map i ≫ stageAction b h₀ A ha W =
            stageAction b h₀ A ha V ≫ Functor.whiskerRight ((stages A).map i) (restrictAlg (qPow b)) :=
          stage_natural b h₀ ha ha (𝟙 A) V W (fun _ hx => leOfHom i hx)
        erw [he, Category.assoc, ← Functor.whiskerRight_comp, colimit.w] }

private def descend (h₀ : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj)) :
    common A ⟶ common A ⋙ restrictAlg (qPow b) :=
  colimit.desc (stages A) (cocone b h₀ A ha)

private theorem descend_natural (h₀ : b ≠ 0) {A B : SmoothZ} (f : A ⟶ B)
    (ha : IsUnit (b : A.obj)) (hb : IsUnit (b : B.obj)) :
    commonMap f ≫ descend b h₀ B hb =
      descend b h₀ A ha ≫ Functor.whiskerRight (commonMap f) (restrictAlg (qPow b)) := by
  apply colimit.hom_ext
  intro V
  obtain ⟨W, hw⟩ := exists_targetStage f V
  erw [← Category.assoc, ι_commonMap f V W hw, Category.assoc, ← Category.assoc _ (descend _ _ A _)]
  dsimp only [descend]
  erw [colimit.ι_desc, colimit.ι_desc]
  dsimp only [cocone]
  erw [← Category.assoc, stage_natural b h₀ ha hb, Category.assoc, Category.assoc,
    ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, ι_commonMap f V W hw]
  rfl

private def onCommon (h₀ : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (n : SimplexCategory) : (common A).obj n →+* (common A).obj n :=
  ((descend b h₀ A ha).app n).hom.toRingHom

private theorem onCommon_ι (h₀ : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (V : generatingSets A.obj) (n : SimplexCategory) (x : ((stages A).obj V).obj n) :
    onCommon b h₀ A ha n ((colimit.ι (stages A) V).app n x) =
      (colimit.ι (stages A) V).app n ((stageOp b h₀ A ha V n).s x) := by
  have he : colimit.ι (stages A) V ≫ descend b h₀ A ha = (cocone b h₀ A ha).ι.app V :=
    colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he n) x

-- Check bijectivity on representatives. This does not assume h-completeness
-- of the filtered colimit or preservation of colimits by restriction of scalars.
private theorem onCommon_bijective (h₀ : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (n : SimplexCategory) : Function.Bijective (onCommon b h₀ A ha n) := by
  let := generatingSets_filtered A
  let E := (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj n
  let D := stages A ⋙ E
  let c : Cocone D := E.mapCocone (colimit.cocone (stages A))
  let hc : IsColimit c := isColimitOfPreserves E (colimit.isColimit (stages A))
  let f : c.pt →+* c.pt := onCommon b h₀ A ha n
  let s (V) : D.obj V ≃+* D.obj V := (stageOp b h₀ A ha V n).s
  have ht (V) (x : D.obj V) : f (c.ι.app V x) = c.ι.app V (s V x) := onCommon_ι b h₀ A ha V n x
  have hd {V W : generatingSets A.obj} (i : V ⟶ W) (x : D.obj V) :
      s W (D.map i x) = D.map i (s V x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (stage_natural b h₀ ha ha (𝟙 A) V W (fun _ hx => leOfHom i hx)) n) x
  change Function.Bijective f
  constructor
  · intro x y hxy
    obtain ⟨V, u, rfl⟩ := Concrete.isColimit_exists_rep D hc x
    obtain ⟨W, v, rfl⟩ := Concrete.isColimit_exists_rep D hc y
    rw [ht, ht] at hxy
    obtain ⟨Z, i, j, he⟩ := Concrete.isColimit_exists_of_rep_eq D hc _ _ hxy
    exact Concrete.isColimit_rep_eq_of_exists D u v
      ⟨Z, i, j, (s Z).injective ((hd i u).trans (he.trans (hd j v).symm))⟩
  · intro y
    obtain ⟨V, u, rfl⟩ := Concrete.isColimit_exists_rep D hc y
    exact ⟨c.ι.app V ((s V).symm u),
      (ht _ _).trans (congrArg (c.ι.app V) ((s V).apply_symm_apply u))⟩

private theorem onCommon_mod_h (h₀ : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (n : SimplexCategory) (x : (common A).obj n) :
    onCommon b h₀ A ha n x - x ∈ Ideal.span {algebraMap Sh ((common A).obj n) (algebraMap S Sh h)} := by
  let := generatingSets_filtered A
  let E := (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj n
  let D := stages A ⋙ E
  let c : Cocone D := E.mapCocone (colimit.cocone (stages A))
  let hc : IsColimit c := isColimitOfPreserves E (colimit.isColimit (stages A))
  obtain ⟨V, y, rfl⟩ := Concrete.isColimit_exists_rep D hc x
  let U := (stage A V).blocks n.len
  let t : D.obj V ≃+* D.obj V := (stageOp b h₀ A ha V n).s
  have hs : algebraMap Sh (D.obj V) (algebraMap S Sh h) = U.polynomial (algebraMap S _ h) :=
    Parameter.scalar_poly U h
  have hd : algebraMap Sh (D.obj V) (algebraMap S Sh h) ∣ t y - y :=
    (congrArg (fun a : D.obj V => a ∣ t y - y) hs).mpr ((stageOp b h₀ A ha V n).mod_h y)
  have he := map_dvd (c.ι.app V).hom hd
  rw [map_sub, AlgHom.commutes] at he
  apply Ideal.mem_span_singleton.mpr
  have ht : onCommon b h₀ A ha n (c.ι.app V y) = c.ι.app V (t y) := onCommon_ι b h₀ A ha V n y
  rw [ht]
  exact he

/-- Paper: Proposition I.3.5.2.2, p. 101. A single natural integral action
for the given exponent, obtained from toric actions at all finite stages. -/
def action (h₀ : b ≠ 0) : QPowerAction b := by
  let F : QPowerData b := ⟨fun A ha n =>
    RingEquiv.ofBijective (onCommon b h₀ A ha n) (onCommon_bijective b h₀ A ha n)⟩
  refine ⟨F, ?_⟩
  constructor
  · intro A ha n m g x
    exact ConcreteCategory.congr_hom ((descend b h₀ A ha).naturality g) x
  · intro A B f ha hb n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (descend_natural b h₀ f ha hb) n) x
  · intro A ha n s
    exact ((descend b h₀ A ha).app n).hom.commutes s
  · exact onCommon_mod_h b h₀

/-- The common action on a representative in a given generating set. -/
theorem action_ι (h₀ : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (V : generatingSets A.obj) (n : SimplexCategory) (x : ((stages A).obj V).obj n) :
    (action b h₀).s A ha n ((colimit.ι (stages A) V).app n x) =
      (colimit.ι (stages A) V).app n
        ((toric ((stage A V).blocks n.len) A (fiberEquiv A) b h₀ ha).s x) := by
  exact onCommon_ι b h₀ A ha V n x

end Common

section Lift

variable {l : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation l R)
  (A : SmoothZ) (φ : red(R) ≃+* A.obj) (b : ℤ)

/-- Paper: Proposition I.3.5.2.2, p. 101. The same common action intertwines
the lift from every presentation with *any* filtered toric operation on
the corresponding block. No constancy of the auxiliary labels is required. -/
theorem liftMap_apply (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (n : SimplexCategory)
    (u : IntegralOp (U.blocks n.len) (qPow b)) (x : (finiteCech U).obj n) :
    (action b h₀).s A hb n ((liftMap U A φ).app n x) =
      (liftMap U A φ).app n (u.s x) := by
  obtain ⟨W, v, hv, -, hl, -⟩ := exists_liftStage U A φ
  rw [hl]
  let g := substitution U (stage A W) _ v hv
  exact (action_ι b h₀ A hb W n (g.app n x)).trans
    (congrArg ((colimit.ι (stages A) W).app n)
      (substitution_apply U b (stage A W) _ v hv n u (stageOp b h₀ A hb W n) x))

/-- Paper: Proposition I.3.5.2.2, p. 101. The lift square in cosimplicial algebras
before normalization, with the integral scalar twist on the bottom edge. -/
theorem liftMap_square (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) :
    liftMap U A φ ≫ (action b h₀).toCosimplicialHom A hb =
      finiteAction U A φ b h₀ hb ≫ Functor.whiskerRight (liftMap U A φ) (restrictAlg (qPow b)) := by
  apply NatTrans.ext
  funext n
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  exact liftMap_apply U A φ b h₀ hb n (toric (U.blocks n.len) A φ b h₀ hb)

end Lift

end Masullo.ADII.Scholze.QPowerCech
