module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGroups
import Masullo.PartIV.Chapter1.IntermediateQuotientSpecialization_Imports

/-! Complete §IV.1.8 (2026-12-13), specialization with discrete scalars, p. 400. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)

variable {A : ClosureData D} (p : Points M A)

section MatchingMaps

variable {P P' Q R : Type*} [Group P] [Group P'] [Group Q] [Group R]
  [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace Q]
  {f : P →* R} {f' : P' →* R} {h : Q →* R}

/-- A map respecting the first character acts on matching pairs with the second coordinate fixed. -/
private def mapMatching (a : P →ₜ* P') (ha : ∀ x, f' (a x) = f x) :
    matching f h →ₜ* matching f' h where
  toFun x := ⟨(a x.val.1, x.val.2), (mem_matching _ _ _).2
    ((ha x.val.1).trans ((mem_matching _ _ _).1 x.property))⟩
  map_one' := Subtype.ext (Prod.ext (map_one a) rfl)
  map_mul' x y := Subtype.ext (Prod.ext (map_mul a x.val.1 y.val.1) rfl)
  continuous_toFun :=
    ((a.continuous.comp continuous_subtypeVal.fst).prodMk
      continuous_subtypeVal.snd).subtype_mk _

private theorem mapMatching_apply (a : P →ₜ* P') (ha : ∀ x, f' (a x) = f x)
    (x : matching f h) : (mapMatching a ha x).val = (a x.val.1, x.val.2) := rfl

private theorem mapMatching_surjective (a : P →ₜ* P') (ha : ∀ x, f' (a x) = f x)
    (hs : Function.Surjective a) : Function.Surjective (mapMatching (h := h) a ha) := by
  intro x
  obtain ⟨y, hy⟩ := hs x.val.1
  have hm := (mem_matching f' h x.val).1 x.property
  rw [← hy, ha] at hm
  refine ⟨⟨(y, x.val.2), (mem_matching f h _).2 hm⟩, Subtype.ext ?_⟩
  exact Prod.ext hy rfl

private theorem mapMatching_bijective (a : P →ₜ* P') (ha : ∀ x, f' (a x) = f x)
    (hb : Function.Bijective a) : Function.Bijective (mapMatching (h := h) a ha) := by
  refine ⟨?_, mapMatching_surjective a ha hb.surjective⟩
  intro x y he
  apply Subtype.ext
  exact Prod.ext (hb.injective (congrArg (fun t ↦ t.val.1) he))
    (congrArg (fun t ↦ t.val.2) he)

end MatchingMaps

section SpecializationCharacters

private theorem theta_specialize (x : Aut p.η) :
    thetaY p .closed (p.specialize x) = thetaY p .arith x := by
  exact congrArg (theta p) (p.specialize_spec x)

private theorem theta_geometricSpecialize (x : Aut p.pc.fiber) :
    thetaY p .bar (p.geometricSpecialize x) = thetaY p .geom x := by
  have hx := DFunLike.congr_fun p.specialization_square x
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply] at hx
  exact congrArg (theta p) ((congrArg p.fromS hx.symm).trans (p.specialize_spec _))

private theorem geometricCharacter_overBar (e : Coordinates p) (x : Aut p.pb.fiber) :
    geometricCharacter e (e.overBar x) = thetaY p .bar x := by
  obtain ⟨y, rfl⟩ := p.geometricSpecialize_bijective.surjective x
  rw [e.left, geometricCharacter, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMulEquiv.coe_toContinuousMonoidHom, e.overC.symm_apply_apply]
  exact (theta_geometricSpecialize p y).symm

end SpecializationCharacters

/-- Paper: Complete Remark IV.1.8.4.2 (iv:interspec), p. 400. The
geometric special fibre has the same matching group as (IV.1.8.1.3). -/
theorem interspecial (e : Coordinates p) :
    ∃! t : Aut (fiber p.pb) ≃ₜ* geometricGroup e, ∀ γ,
      (t γ).val = (e.overBar (rightPi p.pb γ), scalar p.pb γ) := by
  let a : middle p .bar →ₜ* geometricGroup e :=
    mapMatching e.overBar.toContinuousMonoidHom (geometricCharacter_overBar p e)
  let m := intergroup p .bar
  let f := a.comp m.toContinuousMonoidHom
  have hf : Function.Bijective f :=
    (mapMatching_bijective _ (geometricCharacter_overBar p e) e.overBar.bijective).comp
      m.bijective
  let t := ContinuousMulEquiv.ofBijectiveOfCompact f f.continuous hf
  have ht (γ : Aut (fiber p.pb)) :
      (t γ).val = (e.overBar (rightPi p.pb γ), scalar p.pb γ) := by
    rw [show ⇑t = ⇑f from ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _]
    exact (mapMatching_apply _ (geometricCharacter_overBar p e) (m γ)).trans
      (congrArg (fun x ↦ (e.overBar x.1, x.2)) (intergroup_apply p .bar γ))
  refine ⟨t, ht, fun s hs ↦ ?_⟩
  apply DFunLike.ext
  intro γ
  exact Subtype.ext ((hs γ).trans (ht γ).symm)

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Change of generic coefficients on discrete covers. -/
@[expose] def fromC : Aut (fiber p.pc) →ₜ* Aut (fiber (point p .arith)) :=
  induced (restrict M (extendGeneric A)) (Iso.refl (fiber (point p .arith)))

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Change of residue coefficients on discrete covers. -/
@[expose] def fromBar : Aut (fiber p.pb) →ₜ* Aut (fiber (point p .closed)) :=
  induced (restrict M (extendSpecial D)) (Iso.refl (fiber (point p .closed)))

section CoefficientChange

private theorem induced_refl_apply {J L : Type 1} [Category.{1} J] [Category.{1} L]
    (T : J ⥤ L) (Φ : L ⥤ FintypeCat.{0}) (γ : Aut Φ) :
    induced T (Iso.refl (T ⋙ Φ)) γ = Aut.of (Functor.isoWhiskerLeft T γ.asIso) := by
  rw [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]

private theorem induced_refl_comp_apply {J L C : Type 1}
    [Category.{1} J] [Category.{1} L] [Category.{1} C]
    (S : J ⥤ L) (T : L ⥤ C) (Φ : C ⥤ FintypeCat.{0}) (γ : Aut Φ) :
    induced S (Iso.refl (S ⋙ T ⋙ Φ)) (induced T (Iso.refl (T ⋙ Φ)) γ) =
      Aut.of (Functor.isoWhiskerLeft S (Functor.isoWhiskerLeft T γ.asIso)) := by
  rw [induced_refl_apply, induced_refl_apply]

variable {B B' : Base D} (i : Change B B')
  (z : Point M (⟨B', ⊤⟩ : Presentation D))

private def coefficientMap : Map (⟨B', ⊤⟩ : Presentation D) ⟨B, ⊤⟩ :=
  ⟨i, le_rfl⟩

local notation "z₀" => z.over (coefficientMap i)

/-- The regular torsor after coefficient restriction has the original sheet labels. -/
private def restrictRegular {N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)}
    (R : Regular M B N) : Regular M B' N where
  Y := (restrict M i).obj R.Y
  split U := R.split ((⟨i, le_rfl⟩ : Map (Zv B') (Zv B)).onTest U)
  diagonal := by
    intro U T a d hd t r
    let q : Map (Zv B') (Zv B) := ⟨i, le_rfl⟩
    let d' : DiscreteArrow (q.onTest U) (q.onTest T) :=
      ⟨d.d, d.φ, congrArg (fun k ↦ k.comp i.hom) d.coeff, d.point⟩
    have ha : d'.right = (denseMap B).onArrow (q.onArrow a) := by
      cases a with
      | mk a allowed φ coeff pt =>
        have hd₁ := congrArg LocalCompletion.Arrow.a hd
        have hd₂ := congrArg LocalCompletion.Arrow.φ hd
        cases hd₁
        cases hd₂
        rfl
    exact R.diagonal (q.onArrow a) d' ha t r

private theorem scalar_restrict (γ : Aut (fiber z)) :
    scalar z₀ (induced (restrict M i) (Iso.refl (fiber z₀)) γ) = scalar z γ := by
  apply Subtype.ext
  funext N
  obtain ⟨R⟩ := regular_nonempty M B N
  obtain ⟨x, hx, _⟩ := sheet_unique z₀ R 1
  let δ := induced (restrict M i) (Iso.refl (fiber z₀)) γ
  let y := γ.asIso.hom.app ((restrict M i).obj R.Y) x
  have hy : δ.asIso.hom.app R.Y x = y :=
    congrArg (fun a : Aut (fiber z₀) ↦ a.asIso.hom.app R.Y x)
      (induced_refl_apply (restrict M i) (fiber z) γ)
  let r : Fˣ ⧸ N.toSubgroup := (scalar z₀ δ).val N
  let s : Fˣ ⧸ N.toSubgroup := (scalar z γ).val N
  have hr : Sheet z₀ R y r := by
    have h : Sheet z₀ R (δ.asIso.hom.app R.Y x) (r * 1) :=
      scalar_apply z₀ R δ x 1 hx
    rwa [hy, mul_one] at h
  have hs : Sheet z₀ R y s := by
    have h : Sheet z₀ R y (s * 1) :=
      scalar_apply z (restrictRegular i R) γ x 1 hx
    rwa [mul_one] at h
  classical
  by_contra h
  let t := (R.split (z₀).x).symm (fun u ↦ if u = r then 1 else 0)
  have he := (hr t).symm.trans (hs t)
  have hsr : s ≠ r := Ne.symm (show r ≠ s from h)
  simp only [t, AlgEquiv.apply_symm_apply, eq_self, ite_true, ite_eq_right hsr,
    map_one, map_zero, one_ne_zero] at he

private theorem rightPi_restrict (γ : Aut (fiber z)) :
    rightPi z₀ (induced (restrict M i) (Iso.refl (fiber z₀)) γ) =
      induced ((coefficientMap i).restrict M) (Iso.refl (z₀).fiber) (rightPi z γ) := by
  refine (induced_refl_comp_apply (right M B) (restrict M i) (fiber z) γ).trans ?_
  exact (induced_refl_comp_apply ((coefficientMap i).restrict M) (right M B')
    (fiber z) γ).symm

end CoefficientChange

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Top horizontal map in
the pullback of (IV.1.6.4.1). -/
theorem generic_horizontal (γ : Aut (fiber p.pc)) :
    (intergroup p .arith (fromC p γ)).val =
      (p.fromC (rightPi p.pc γ), scalar p.pc γ) := by
  rw [intergroup_apply]
  exact Prod.ext (rightPi_restrict (extendGeneric A) p.pc γ)
    (scalar_restrict (extendGeneric A) p.pc γ)

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Bottom horizontal map in
the pullback of (IV.1.6.4.1). -/
theorem special_horizontal (γ : Aut (fiber p.pb)) :
    (intergroup p .closed (fromBar p γ)).val =
      (p.fromBar (rightPi p.pb γ), scalar p.pb γ) := by
  rw [intergroup_apply]
  exact Prod.ext (rightPi_restrict (extendSpecial D) p.pb γ)
    (scalar_restrict (extendSpecial D) p.pb γ)

section LiftSpecialization

variable {i j : Locus}

private def liftMatching (a : Aut (point p i).fiber →ₜ* Aut (point p j).fiber)
    (ha : ∀ x, thetaY p j (a x) = thetaY p i x) :
    Aut (fiber (point p i)) →ₜ* Aut (fiber (point p j)) :=
  (intergroup p j).symm.toContinuousMonoidHom.comp
    ((mapMatching a ha).comp (intergroup p i).toContinuousMonoidHom)

private theorem liftMatching_apply (a : Aut (point p i).fiber →ₜ* Aut (point p j).fiber)
    (ha : ∀ x, thetaY p j (a x) = thetaY p i x) (γ : Aut (fiber (point p i))) :
    (intergroup p j (liftMatching p a ha γ)).val =
      (a (rightPi (point p i) γ), scalar (point p i) γ) := by
  have h : intergroup p j (liftMatching p a ha γ) = mapMatching a ha (intergroup p i γ) :=
    (intergroup p j).apply_symm_apply _
  exact (congrArg Subtype.val h).trans ((mapMatching_apply a ha (intergroup p i γ)).trans
    (congrArg (fun x ↦ (a x.1, x.2)) (intergroup_apply p i γ)))

private theorem intergroup_val_injective (i : Locus) :
    Function.Injective (fun γ ↦ (intergroup p i γ).val) :=
  Subtype.val_injective.comp (intergroup p i).injective

end LiftSpecialization

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Left vertical isomorphism,
given by geometric specialization and the identical discrete scalar coordinate. -/
theorem geometric_specialization :
    ∃! s : Aut (fiber p.pc) ≃ₜ* Aut (fiber p.pb), ∀ γ,
      (intergroup p .bar (s γ)).val = (p.geometricSpecialize (rightPi p.pc γ), scalar p.pc γ) :=
  by
    let f := liftMatching (i := .geom) (j := .bar) p p.geometricSpecialize
      (theta_geometricSpecialize p)
    have hf : Function.Bijective f :=
      (intergroup p .bar).symm.bijective.comp
        ((mapMatching_bijective _ (theta_geometricSpecialize p)
          p.geometricSpecialize_bijective).comp (intergroup p .geom).bijective)
    let s := ContinuousMulEquiv.ofBijectiveOfCompact f f.continuous hf
    have hs (γ : Aut (fiber p.pc)) :
        (intergroup p .bar (s γ)).val = (p.geometricSpecialize (rightPi p.pc γ), scalar p.pc γ) := by
      rw [show ⇑s = ⇑f from ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _]
      exact liftMatching_apply (i := .geom) (j := .bar) p p.geometricSpecialize
        (theta_geometricSpecialize p) γ
    refine ⟨s, hs, fun t ht ↦ ?_⟩
    apply DFunLike.ext
    intro γ
    exact intergroup_val_injective p .bar ((ht γ).trans (hs γ).symm)

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Right vertical homomorphism,
given by arithmetic specialization and the identical discrete scalar coordinate. -/
theorem arithmetic_specialization :
    ∃! s : Aut (fiber (point p .arith)) →ₜ* Aut (fiber (point p .closed)), ∀ γ,
      (intergroup p .closed (s γ)).val =
        (p.specialize (rightPi (point p .arith) γ), scalar (point p .arith) γ) := by
  let s := liftMatching (i := .arith) (j := .closed) p p.specialize (theta_specialize p)
  have hs := liftMatching_apply (i := .arith) (j := .closed) p p.specialize (theta_specialize p)
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  apply ContinuousMonoidHom.ext
  intro γ
  exact intergroup_val_injective p .closed ((ht γ).trans (hs γ).symm)

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Specialization over C. -/
def geomSpec : Aut (fiber p.pc) ≃ₜ* Aut (fiber p.pb) :=
  (geometric_specialization p).exists.choose

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Specialization over K. -/
def arithSpec : Aut (fiber (point p .arith)) →ₜ* Aut (fiber (point p .closed)) :=
  (arithmetic_specialization p).exists.choose

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Realize both vertical
maps by restriction through the completed integral discs with compatible
paths. In particular the geometric source is the completed generic disc. -/
theorem specialization_paths :
    ∃ (b : restrict M (reduceGeometric A) ⋙ fiber p.pb ≅
          restrict M (invertGeometric A) ⋙ fiber p.pc)
      (r : restrict M (reduce D) ⋙ fiber (point p .closed) ≅
          restrict M (invert D) ⋙ fiber (point p .arith)),
      Functor.isoWhiskerLeft (right M (geometricIntegral A)) b = p.path ∧
      Functor.isoWhiskerLeft (right M (integral D)) r = p.integralPath ∧
      (∀ γ, induced (restrict M (reduceGeometric A)) (Iso.refl _) (geomSpec p γ) =
        induced (restrict M (invertGeometric A)) b γ) ∧
      (∀ γ, induced (restrict M (reduce D)) (Iso.refl _) (arithSpec p γ) =
        induced (restrict M (invert D)) r γ) := by sorry

section ChosenSpecializations

private theorem geomSpec_intergroup (γ : Aut (fiber p.pc)) :
    (intergroup p .bar (geomSpec p γ)).val =
      (p.geometricSpecialize (rightPi p.pc γ), scalar p.pc γ) :=
  (geometric_specialization p).exists.choose_spec γ

private theorem arithSpec_intergroup (γ : Aut (fiber (point p .arith))) :
    (intergroup p .closed (arithSpec p γ)).val =
      (p.specialize (rightPi (point p .arith) γ), scalar (point p .arith) γ) :=
  (arithmetic_specialization p).exists.choose_spec γ

end ChosenSpecializations

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. The discrete specialization square commutes. -/
theorem interspec :
    (arithSpec p).comp (fromC p) = (fromBar p).comp (geomSpec p).toContinuousMonoidHom := by
  apply ContinuousMonoidHom.ext
  intro γ
  apply intergroup_val_injective p .closed
  have hg := (intergroup_apply p .arith (fromC p γ)).symm.trans (generic_horizontal p γ)
  have hb := (intergroup_apply p .bar (geomSpec p γ)).symm.trans (geomSpec_intergroup p γ)
  have h₁ := (arithSpec_intergroup p (fromC p γ)).trans
    (congrArg (fun x : Aut p.η × Dhat ↦ (p.specialize x.1, x.2)) hg)
  have h₂ := (special_horizontal p (geomSpec p γ)).trans
    (congrArg (fun x : Aut p.pb.fiber × Dhat ↦ (p.fromBar x.1, x.2)) hb)
  have h := DFunLike.congr_fun p.specialization_square (rightPi p.pc γ)
  exact h₁.trans ((congrArg (fun x : Aut p.s ↦ (x, scalar p.pc γ)) h).trans h₂.symm)

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Geometric specialization is the identity in coordinates. -/
theorem geomSpec_apply (e : Coordinates p) (γ : Aut (fiber p.pc)) :
    (e.overBar (rightPi p.pb (geomSpec p γ)), scalar p.pb (geomSpec p γ)) =
      (e.overC (rightPi p.pc γ), scalar p.pc γ) := by
  have h := (intergroup_apply p .bar (geomSpec p γ)).symm.trans (geomSpec_intergroup p γ)
  exact (congrArg (fun x : Aut p.pb.fiber × Dhat ↦ (e.overBar x.1, x.2)) h).trans
    (congrArg (fun x ↦ (x, scalar p.pc γ)) (e.left (rightPi p.pc γ)))

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. Arithmetic specialization
restricts just the coefficient coordinate. -/
theorem arithSpec_apply (e : Coordinates p) (γ : Aut (fiber (point p .arith))) :
    let x := e.overK (rightPi (point p .arith) γ)
    (e.overSpecial (rightPi (point p .closed) (arithSpec p γ)),
      scalar (point p .closed) (arithSpec p γ)) = ((x.1, res A x.2), scalar (point p .arith) γ) :=
  by
    have h := (intergroup_apply p .closed (arithSpec p γ)).symm.trans
      (arithSpec_intergroup p γ)
    exact (congrArg (fun x : Aut p.s × Dhat ↦ (e.overSpecial x.1, x.2)) h).trans
      (congrArg (fun x ↦ (x, scalar (point p .arith) γ)) (e.right (rightPi (point p .arith) γ)))

/-- Paper: Complete IV.1.8.4, p. 400. Arithmetic specialization remains onto. -/
theorem arithSpec_surjective : Function.Surjective (arithSpec p) := by
  have h := (arithmetic_specialization p).unique (arithSpec_intergroup p)
    (liftMatching_apply (i := .arith) (j := .closed) p p.specialize (theta_specialize p))
  rw [h]
  exact (intergroup p .closed).symm.surjective.comp
    ((mapMatching_surjective _ (theta_specialize p) p.specialize_surjective).comp
      (intergroup p .arith).surjective)

/-- Paper: Complete Remark IV.1.8.4.2, p. 400. The kernel is the embedded
copy of inertia s ↦ ((1,s),1), with every inertial element occurring. -/
theorem arithSpec_kernel (e : Coordinates p) :
    Set.range (fun γ : (arithSpec p).toMonoidHom.ker ↦
      (e.overK (rightPi (point p .arith) γ.val), scalar (point p .arith) γ.val)) =
    Set.range (fun s : inertia A ↦ (((1 : GE), s.val), (1 : Dhat))) := by
  have hker (γ : Aut (fiber (point p .arith))) :
      arithSpec p γ = 1 ↔
        p.specialize (rightPi (point p .arith) γ) = 1 ∧ scalar (point p .arith) γ = 1 := by
    have hone : (intergroup p .closed 1).val = (1, 1) :=
      congrArg Subtype.val (map_one (intergroup p .closed))
    refine (intergroup_val_injective p .closed).eq_iff.symm.trans ?_
    rw [arithSpec_intergroup, hone]
    exact ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun ⟨h₁, h₂⟩ ↦ Prod.ext h₁ h₂⟩
  ext y
  constructor
  · rintro ⟨γ, rfl⟩
    have hγ := (hker γ.val).1 (MonoidHom.mem_ker.mp γ.property)
    have hx : e.overK (rightPi (point p .arith) γ.val) ∈ (⊥ : Subgroup GE).prod (inertia A) := by
      rw [← e.specialization_kernel]
      exact Subgroup.mem_map.mpr ⟨_, MonoidHom.mem_ker.mpr hγ.1, rfl⟩
    obtain ⟨hgeom, hinertia⟩ := Subgroup.mem_prod.mp hx
    exact ⟨⟨_, hinertia⟩, Prod.ext (Prod.ext (Subgroup.mem_bot.mp hgeom).symm rfl) hγ.2.symm⟩
  · rintro ⟨s, rfl⟩
    have hx : ((1 : GE), s.val) ∈ (⊥ : Subgroup GE).prod (inertia A) :=
      Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, s.property⟩
    rw [← e.specialization_kernel] at hx
    obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp hx
    have hs : p.specialize x = 1 := MonoidHom.mem_ker.mp hx
    have hm : (x, (1 : Dhat)) ∈ middle p .arith := (mem_middle p .arith _).2
      ((theta_specialize p x).symm.trans ((congrArg (thetaY p .closed) hs).trans
        ((map_one (thetaY p .closed)).trans (map_one (lambdaV F D.v)).symm)))
    let pair : middle p .arith := ⟨(x, 1), hm⟩
    let γ := (intergroup p .arith).symm pair
    have hγ := (intergroup_apply p .arith γ).symm.trans
      (congrArg Subtype.val ((intergroup p .arith).apply_symm_apply pair))
    have hright : rightPi (point p .arith) γ = x := congrArg Prod.fst hγ
    have hscalar : scalar (point p .arith) γ = 1 := congrArg Prod.snd hγ
    have hspec := (hker γ).2 ⟨(congrArg p.specialize hright).trans hs, hscalar⟩
    exact ⟨⟨γ, MonoidHom.mem_ker.mpr hspec⟩,
      Prod.ext ((congrArg e.overK hright).trans he) hscalar⟩

end Masullo.PartIV.Chapter1.IntermediateQuotient
