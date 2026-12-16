module

public import Masullo.PartIV.Chapter1.IntermediateQuotientCovers
import Masullo.PartIV.Chapter1.IntermediateQuotientGroups_Imports

/-! Complete §IV.1.8 (2026-12-13), the two actions on the same disc, pp. 397–398. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "Ehat" => Hat Eˣ

section Pullback

variable {P Q R : Type*} [Group P] [Group Q] [Group R]

/-- Paper: Complete (IV.1.8.1.2), p. 398. The subgroup of matching pairs.
It carries the subspace topology of the product whenever the factors are topological. -/
@[expose] def matching (f : P →* R) (h : Q →* R) : Subgroup (P × Q) :=
  (f.comp (MonoidHom.fst P Q)).eqLocus (h.comp (MonoidHom.snd P Q))

/-- Paper: Complete (IV.1.8.1.2), p. 398. Membership tests equality of the two images. -/
theorem mem_matching (f : P →* R) (h : Q →* R) (x : P × Q) :
    x ∈ matching f h ↔ f x.1 = h x.2 := Iff.rfl

end Pullback

/-- Paper: Complete (IV.1.8.1.1), p. 397, and Remark IV.1.8.4.2, p. 400.
The four bases in printed order, followed by the geometric closed base. -/
inductive Locus
  | geom
  | arith
  | disc
  | closed
  | bar

variable {A : ClosureData D} (p : Points M A)

/-- Paper: Complete (IV.1.8.1.1), p. 397. Y uses the chosen completed
coefficient rings, including the characteristic-p puncture on the special bases. -/
@[expose] def base (A : ClosureData D) : Locus → Base D
  | .geom => geometric A
  | .arith => generic D
  | .disc => integral D
  | .closed => special D
  | .bar => geometricSpecial D

/-- Paper: Complete Theorem IV.1.8.1.1, p. 398. Compatible base points for
Z(Y), used on W(Y) by forgetting continuity at that identical test. -/
@[expose] def point : (i : Locus) → Point M ⟨base A i, ⊤⟩
  | .geom => p.pc
  | .arith => p.pc.over (cToη A)
  | .disc => closedPoint p
  | .closed => p.pb.over (barToS D)
  | .bar => p.pb

/-- Paper: Complete IV.1.8.1, p. 397. Restriction of a local loop to
the integral quotient, including the path in Points for generic fibres. -/
@[expose] def toIntegral : (i : Locus) → Aut (point p i).fiber →ₜ* Aut p.integralFiber
  | .geom => p.fromη.comp p.fromC
  | .arith => p.fromη
  | .disc => ContinuousMonoidHom.id _
  | .closed => p.fromS
  | .bar => p.fromS.comp p.fromBar

variable (i : Locus)

/-- Paper: Complete IV.1.8.1, p. 397. θ_Y on P(Y) = Aut of the continuous
fibre functor, by the integral scalar torsors of §IV.1.7. -/
@[expose] def thetaY : Aut (point p i).fiber →ₜ* Ehat :=
  (theta p).comp (toIntegral p i)

/-- Paper: Complete (IV.1.8.1.2) (iv:intergroup), p. 398. Exactly the
pairs agreeing on every continuous finite quotient of Eˣ. -/
@[expose] def middle : Subgroup (Aut (point p i).fiber × Dhat) :=
  matching (thetaY p i).toMonoidHom (lambdaV F D.v).toMonoidHom

/-- Paper: Complete (IV.1.8.1.2), p. 398. The single compatibility equation on pairs. -/
theorem mem_middle (x : Aut (point p i).fiber × Dhat) :
    x ∈ middle p i ↔ thetaY p i x.1 = lambdaV F D.v x.2 :=
  mem_matching _ _ x

section

open ProfiniteGrp.ProfiniteCompletion

local notation "LocalIndex" => {N : OpenNormalSubgroup Eˣ // N.toSubgroup.FiniteIndex}
local notation "GlobalIndex" => FiniteIndexNormalSubgroup (GrpCat.of Fˣ)
local notation "incl" => (Units.map (algebraMap F E) : Fˣ →* Eˣ)

-- Density identifies a finite continuous quotient with the quotient by
-- the kernel of the same permutation action on the global scalars.
private def scalarIndex (N : LocalIndex) : GlobalIndex := by
  letI := N.property
  let f := (QuotientGroup.mk' N.val.toSubgroup).comp incl
  exact ⟨f.ker, inferInstance, Subgroup.finiteIndex_ker f⟩

private def scalarQuotient (N : LocalIndex) :
    (Fˣ ⧸ (scalarIndex N).toSubgroup) ≃* (Eˣ ⧸ N.val.toSubgroup) := by
  letI := QuotientGroup.discreteTopology N.val.isOpen'
  have hι : DenseRange incl := D.density.1
  let q := QuotientGroup.mk' N.val.toSubgroup
  have hd : DenseRange (q ∘ incl) :=
    (QuotientGroup.mk'_surjective _).denseRange.comp hι QuotientGroup.continuous_mk
  refine QuotientGroup.quotientKerEquivOfSurjective (φ := q.comp incl) (fun x ↦ ?_)
  obtain ⟨d, hd⟩ := hd.exists_mem_open (isOpen_discrete {x}) (Set.singleton_nonempty x)
  exact ⟨d, Set.mem_singleton_iff.mp hd⟩

private theorem scalarQuotient_mk (N : LocalIndex) (d : Fˣ) :
    scalarQuotient N (QuotientGroup.mk d) = QuotientGroup.mk (incl d) := rfl

private theorem lambdaV_coordinate (N : LocalIndex) (x : Dhat) :
    (lambdaV F D.v x).val N = scalarQuotient N (x.val (scalarIndex N)) := by
  let := QuotientGroup.discreteTopology N.val.isOpen'
  let instQuotient : TopologicalSpace (Fˣ ⧸ (scalarIndex N).toSubgroup) := ⊥
  let : DiscreteTopology (Fˣ ⧸ (scalarIndex N).toSubgroup) := ⟨rfl⟩
  have hc : Continuous (fun x : Ehat ↦ x.val N) :=
    (continuous_apply N).comp continuous_subtypeVal
  have he := (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Fˣ)).equalizer
    (hc.comp (lambdaV F D.v).continuous)
    ((continuous_of_discreteTopology (f := scalarQuotient N)).comp
      (TauCeti.ProfiniteCompletion.continuous_coordinateHom Fˣ (scalarIndex N)))
    (funext fun d ↦ by
      show (lambdaV F D.v (etaFn (GrpCat.of Fˣ) d)).val N =
        scalarQuotient N (TauCeti.ProfiniteCompletion.coordinateHom Fˣ (scalarIndex N)
          (etaFn (GrpCat.of Fˣ) d))
      rw [lambdaV_apply, TauCeti.ProfiniteCompletion.coordinateHom_etaFn, scalarQuotient_mk]
      rfl)
  exact (congrFun he x).trans
    (congrArg (scalarQuotient N) (TauCeti.ProfiniteCompletion.coordinateHom_apply Fˣ _ x))

-- Reindex before changing the coefficient test, so both function algebras
-- are constructed over the same test ring.
private def scalarSplit {N : LocalIndex} (R : ScalarCover M N) (T : X M (integral D)) :
    (R.Y.alg T).obj ≃ₐ[T.test.carrier] (Fˣ ⧸ (scalarIndex N).toSubgroup → T.test.carrier) :=
  (R.split T).trans (AlgEquiv.piCongrLeft' T.test.carrier
    (fun _ : Eˣ ⧸ N.val.toSubgroup ↦ T.test.carrier) (scalarQuotient N).symm.toEquiv)

private def restrictScalar {B : Base D} (j : Map ⟨B, ⊤⟩ (Z D)) {N : LocalIndex}
    (R : ScalarCover M N) : Regular M B (scalarIndex N) where
  Y := ((j.restrict M) ⋙ right M B).obj R.Y
  split U := scalarSplit R (j.onTest ((denseMap B).onTest U))
  diagonal := by
    intro U T a d hd t r
    have ha : incl d.d = a.a := congrArg LocalCompletion.Arrow.a hd
    show R.split _ (R.Y.pull (j.onArrow ((denseMap B).onArrow a)) t) (scalarQuotient N r) =
      a.φ.toRingHom (R.split _ t (scalarQuotient N (QuotientGroup.mk d.d * r)))
    rw [map_mul, scalarQuotient_mk, ha]
    exact R.diagonal (j.onArrow ((denseMap B).onArrow a)) t (scalarQuotient N r)

-- Right translations commute with the left diagonal action on the sheets.
private def scalarTranslation {N : LocalIndex} (R : ScalarCover M N)
    (a : Eˣ ⧸ N.val.toSubgroup) : R.Y ⟶ R.Y := by
  let app (U : X M (integral D)) :=
    (R.split U).symm.toAlgHom.comp (AlgHom.pi fun r ↦
      (Pi.evalAlgHom U.test.carrier (fun _ ↦ U.test.carrier) (r * a)).comp (R.split U).toAlgHom)
  have he (U : X M (integral D)) (t : (R.Y.alg U).obj) (r : Eˣ ⧸ N.val.toSubgroup) :
      R.split U (app U t) r = R.split U t (r * a) :=
    congrFun ((R.split U).apply_symm_apply _) r
  refine ⟨app, fun {U T} f t ↦ ?_⟩
  apply (R.split T).injective
  funext r
  calc
    _ = R.split T (R.Y.pull f t) (r * a) := he T _ r
    _ = f.φ.toRingHom (R.split U t (QuotientGroup.mk f.a * (r * a))) := R.diagonal f t _
    _ = f.φ.toRingHom (R.split U (app U t) (QuotientGroup.mk f.a * r)) := by
      rw [he U, mul_assoc]
    _ = _ := (R.diagonal f (app U t) r).symm

private theorem scalarTranslation_split {N : LocalIndex} (R : ScalarCover M N)
    (a r : Eˣ ⧸ N.val.toSubgroup) (U : X M (integral D)) (t : (R.Y.alg U).obj) :
    R.split U ((scalarTranslation R a).app U t) r = R.split U t (r * a) :=
  calc
    _ = R.split U ((R.split U).symm (fun s ↦ R.split U t (s * a))) r := rfl
    _ = _ := congrFun ((R.split U).apply_symm_apply _) r

private theorem has_sheet {B : Base D} (z : Point M ⟨B, ⊤⟩) {N : GlobalIndex}
    (R : Regular M B N) (x : (fiber z).obj R.Y) : ∃ r, Sheet z R x r := by
  let f : (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω := x
  let h := f.comp (R.split z.x).symm.toAlgHom
  let P : PrimeSpectrum (Fˣ ⧸ N.toSubgroup → z.x.test.carrier) :=
    ⟨RingHom.ker h, RingHom.ker_isPrime h⟩
  obtain ⟨r, Q, hQ⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq P
  refine ⟨r, fun t ↦ ?_⟩
  let v := R.split z.x t
  have hv : v - algebraMap z.x.test.carrier _ (v r) ∈ P.asIdeal := by
    rw [← hQ]
    show (Pi.evalRingHom (fun _ ↦ z.x.test.carrier) r)
      (v - algebraMap z.x.test.carrier _ (v r)) ∈ Q.asIdeal
    rw [map_sub]
    exact (sub_self (v r)).symm ▸ Q.asIdeal.zero_mem
  have hh : h (v - algebraMap z.x.test.carrier _ (v r)) = 0 := hv
  simp only [map_sub, h.commutes, sub_eq_zero] at hh
  simpa only [h, v, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply] using hh

private theorem sheet_label_injective {B : Base D} (z : Point M ⟨B, ⊤⟩)
    {N : GlobalIndex} (R : Regular M B N) {x : (fiber z).obj R.Y}
    {r s : Fˣ ⧸ N.toSubgroup} (hr : Sheet z R x r) (hs : Sheet z R x s) : r = s := by
  classical
  by_contra h
  let t := (R.split z.x).symm (Pi.single r 1)
  have he := (hr t).symm.trans (hs t)
  simp only [t, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h),
    map_one, map_zero] at he
  exact one_ne_zero he

private theorem induced_through_path {J L : Type 1} [Category.{1} J] [Category.{1} L]
    {Φ : J ⥤ FintypeCat.{0}} {Ψ : L ⥤ FintypeCat.{0}} (T : J ⥤ L)
    (α : Φ ≅ T ⋙ Ψ) (γ : Aut Ψ) (Y : J) (x : Φ.obj Y) :
    α.hom.app Y ((induced T α γ).asIso.hom.app Y x) =
      γ.asIso.hom.app (T.obj Y) (α.hom.app Y x) := by
  have he : (induced T α γ).asIso.hom ≫ α.hom =
      α.hom ≫ (Functor.isoWhiskerLeft T γ.asIso).hom := by
    rw [induced_apply]
    show (α.hom ≫ (Functor.isoWhiskerLeft T γ.asIso).hom ≫ α.inv) ≫ α.hom = _
    simp only [Category.assoc, α.inv_hom_id, Category.comp_id]
  simpa only [NatTrans.comp_app, FintypeCat.comp_apply, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app] using congrArg (fun f : Φ ⟶ T ⋙ Ψ ↦ f.app Y x) he

private theorem compatibility_through_path {B : Base D} (j : Map ⟨B, ⊤⟩ (Z D))
    (z : Point M ⟨B, ⊤⟩) (α : p.integralFiber ≅ j.restrict M ⋙ z.fiber)
    (γ : Aut (fiber z)) :
    theta p (induced (j.restrict M) α (rightPi z γ)) = lambdaV F D.v (scalar z γ) := by
  apply Subtype.ext
  funext N
  let R : ScalarCover M N := (scalarCover_nonempty M N).some
  let S := restrictScalar j R
  let δ := induced (j.restrict M) α (rightPi z γ)
  let a := (theta p δ).val N
  -- The path can send the identity sheet to any sheet r. Naturality
  -- transports its translation by a, and we cancel r at the end.
  obtain ⟨x, hx, -⟩ := sheet_existsUnique p R 1
  let y : (fiber z).obj S.Y := α.hom.app R.Y x
  obtain ⟨r, hr⟩ := has_sheet z S y
  let m := scalarTranslation R a
  have hm : IsSheet p R (p.integralFiber.map m x) a := fun t ↦ by
    have h := (hx (m.app (closedPoint p).x t)).trans
      (congrArg (algebraMap _ _) (scalarTranslation_split R a 1 _ t))
    show (closedPoint p).value R.Y x (m.app (closedPoint p).x t) = _
    simpa only [one_mul] using h
  have hh : δ.asIso.hom.app R.Y x = p.integralFiber.map m x := by
    obtain ⟨w, -, hw⟩ := sheet_existsUnique p R a
    exact (hw _ (by simpa only [mul_one] using theta_apply p R δ x 1 hx)).trans (hw _ hm).symm
  have hs : γ.asIso.hom.app S.Y y = (fiber z).map ((right M B).map ((j.restrict M).map m)) y := by
    calc
      _ = α.hom.app R.Y (δ.asIso.hom.app R.Y x) := by
        have h₁ := induced_through_path (j.restrict M) α (rightPi z γ) R.Y x
        have h₂ := induced_through_path (right M B) (Iso.refl z.fiber) γ
          ((j.restrict M).obj R.Y) y
        exact h₂.symm.trans h₁.symm
      _ = _ := by
        rw [hh]
        exact α.hom.naturality_apply m x
  have hlabel : Sheet z S (γ.asIso.hom.app S.Y y) (r * (scalarQuotient N).symm a) := by
    rw [hs]
    intro t
    have h := hr (((right M B).map ((j.restrict M).map m)).app z.x t)
    refine h.trans (congrArg (algebraMap _ _) ?_)
    let T := j.onTest ((denseMap B).onTest z.x)
    show R.split T (m.app T t) (scalarQuotient N r) =
      R.split T t (scalarQuotient N (r * (scalarQuotient N).symm a))
    rw [map_mul, MulEquiv.apply_symm_apply]
    exact scalarTranslation_split R a (scalarQuotient N r) T t
  have he := sheet_label_injective z S hlabel (scalar_apply z S γ y r hr)
  have he' : (scalarQuotient N).symm a = (scalar z γ).val (scalarIndex N) :=
    mul_right_cancel ((mul_comm _ _).trans he)
  exact ((scalarQuotient N).apply_symm_apply a).symm.trans
    ((congrArg (scalarQuotient N) he').trans (lambdaV_coordinate N _).symm)

private def composeScalarMap {P Q R : Presentation D} (j : Map P Q) (l : Map Q R) :
    Map P R where
  coeff :=
    { hom := j.coeff.hom.comp l.coeff.hom
      cont := j.coeff.cont.comp l.coeff.cont
      bounded := fun b hb ↦ j.coeff.bounded _ (l.coeff.bounded b hb)
      comm := by rw [RingHom.comp_assoc, l.coeff.comm, j.coeff.comm] }
  le := j.le.trans l.le

private theorem induced_restrict_twice {J L C : Type 1}
    [Category.{1} J] [Category.{1} L] [Category.{1} C]
    {Φ : J ⥤ FintypeCat.{0}} {Ψ : C ⥤ FintypeCat.{0}}
    (T : J ⥤ L) (U : L ⥤ C) (α : Φ ≅ T ⋙ U ⋙ Ψ) (γ : Aut Ψ) :
    induced T α (induced U (Iso.refl _) γ) = induced (T ⋙ U) α γ := by
  rw [induced_apply, induced_apply, induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  rfl

end

/-- Paper: Complete IV.1.8.1, p. 397. Pullback to the discrete quotient
allows the two readings of the scalar permutation. -/
theorem compatibility (γ : Aut (fiber (point p i))) :
    thetaY p i (rightPi (point p i) γ) = lambdaV F D.v (scalar (point p i) γ) := by
  cases i
  · calc
      _ = theta p (induced ((ηToV D).restrict M ⋙ (cToη A).restrict M)
          p.integralPath (rightPi p.pc γ)) :=
        congrArg (theta p) (induced_restrict_twice ((ηToV D).restrict M) ((cToη A).restrict M)
          p.integralPath (rightPi p.pc γ))
      _ = _ :=
        compatibility_through_path p (composeScalarMap (cToη A) (ηToV D)) p.pc p.integralPath γ
  · exact compatibility_through_path p (ηToV D) (p.pc.over (cToη A)) p.integralPath γ
  · let j : Map (Z D) (Z D) := ⟨Change.refl _, le_rfl⟩
    have h (σ : Aut p.integralFiber) :
        induced (j.restrict M) (Iso.refl p.integralFiber) σ = σ := by
      apply Aut.ext
      apply Iso.ext
      apply NatTrans.ext
      funext Y
      exact FintypeCat.hom_ext _ _ (induced_through_path (j.restrict M)
        (Iso.refl p.integralFiber) σ Y)
    exact (congrArg (theta p) (h (rightPi (closedPoint p) γ))).symm.trans
      (compatibility_through_path p j (closedPoint p) (Iso.refl p.integralFiber) γ)
  · exact compatibility_through_path p (sToV D) (p.pb.over (barToS D)) (Iso.refl _) γ
  · calc
      _ = theta p (induced ((sToV D).restrict M ⋙ (barToS D).restrict M)
          (Iso.refl p.integralFiber) (rightPi p.pb γ)) :=
        congrArg (theta p) (induced_restrict_twice ((sToV D).restrict M) ((barToS D).restrict M)
          (Iso.refl p.integralFiber) (rightPi p.pb γ))
      _ = _ :=
        compatibility_through_path p (composeScalarMap (barToS D) (sToV D)) p.pb (Iso.refl _) γ

/-- Paper: Complete Theorem IV.1.8.1.1 (iv:intermediate), p. 398,
and Remark IV.1.8.4.2, p. 400. The two specified maps induce a canonical
topological group isomorphism, independent of any choice of uniformizer. -/
theorem intermediate :
    ∃! e : Aut (fiber (point p i)) ≃ₜ* middle p i, ∀ γ,
      (e γ).val = (rightPi (point p i) γ, scalar (point p i) γ) := by sorry

/-- Paper: Complete (IV.1.8.1.2), p. 398. Coordinates of a discrete loop. -/
def intergroup : Aut (fiber (point p i)) ≃ₜ* middle p i :=
  (intermediate p i).exists.choose

/-- Paper: Complete (IV.1.8.1.2), p. 398. Components of the canonical identification. -/
theorem intergroup_apply (γ : Aut (fiber (point p i))) :
    (intergroup p i γ).val = (rightPi (point p i) γ, scalar (point p i) γ) :=
  (intermediate p i).exists.choose_spec γ

/-- Paper: Complete Theorem IV.1.8.1.1, p. 398. Simultaneous identifications
of P(Y) in printed order. The fourth is induced by restriction to S. -/
theorem four_groups :
    ∃ (e : Coordinates p)
      (a : Aut (point p .geom).fiber ≃ₜ* GE)
      (b : Aut (point p .arith).fiber ≃ₜ* GE × GK)
      (d : Aut (point p .disc).fiber ≃ₜ* GE × Gk)
      (s : Aut (point p .closed).fiber ≃ₜ* GE × Gk),
      a = e.overC ∧ b = e.overK ∧ d = e.overV ∧ s = e.overSpecial := by
  obtain ⟨e⟩ := localComparison p
  exact ⟨e, e.overC, e.overK, e.overV, e.overSpecial, rfl, rfl, rfl, rfl⟩

variable {p} (e : Coordinates p)

/-- Paper: Complete (IV.1.8.1.3) (iv:intergeom), p. 398. The geometric
character is the topological abelianization followed by (IV.1.7.1.5). -/
@[expose] def geometricCharacter : GE →ₜ* Ehat :=
  (thetaC p).comp e.overC.symm.toContinuousMonoidHom

/-- Paper: Complete (IV.1.8.1.3), p. 398. The geometric map factors through the scalar torsor. -/
theorem geometricCharacter_apply (σ : GE) :
    geometricCharacter e σ = thetaAb e (ab σ) := by
  calc
    geometricCharacter e σ = thetaC p (e.overC.symm σ) := rfl
    _ = thetaAb e (ab (e.overC (e.overC.symm σ))) := (thetaAb_apply e _).symm
    _ = thetaAb e (ab σ) := congrArg (fun τ ↦ thetaAb e (ab τ)) (e.overC.apply_symm_apply σ)

/-- Paper: Complete (IV.1.8.1.3), p. 398. The geometric fibre product. -/
@[expose] def geometricGroup : Subgroup (GE × Dhat) :=
  matching (geometricCharacter e).toMonoidHom (lambdaV F D.v).toMonoidHom

/-- Paper: Complete (IV.1.8.1.3), p. 398. Matching pairs on the geometric generic fibre. -/
theorem mem_geometricGroup (x : GE × Dhat) :
    x ∈ geometricGroup e ↔ thetaAb e (ab x.1) = lambdaV F D.v x.2 := by
  calc
    x ∈ geometricGroup e ↔ geometricCharacter e x.1 = lambdaV F D.v x.2 :=
      mem_matching _ _ x
    _ ↔ _ := by rw [geometricCharacter_apply]

/-- Paper: Complete (IV.1.8.1.3), p. 398. Geometric generic case, with
both coordinates fixed by the continuous quotient and the finite D-sets. -/
theorem intergeom :
    ∃! t : Aut (fiber p.pc) ≃ₜ* geometricGroup e, ∀ γ,
      (t γ).val = (e.overC (rightPi p.pc γ), scalar p.pc γ) := by
  let h := e.overC.toHomeomorph.prodCongr (Homeomorph.refl Dhat)
  have hm (x : Aut p.pc.fiber × Dhat) : x ∈ middle p .geom ↔ h x ∈ geometricGroup e := by
    calc
      x ∈ middle p .geom ↔ thetaC p x.1 = lambdaV F D.v x.2 := mem_middle p .geom x
      _ ↔ thetaAb e (ab (e.overC x.1)) = lambdaV F D.v x.2 := by rw [thetaAb_apply]
      _ ↔ h x ∈ geometricGroup e := (mem_geometricGroup e (h x)).symm
  let q : middle p .geom ≃ₜ* geometricGroup e :=
    ContinuousMulEquiv.mk' (h.subtype hm) fun x y ↦
      Subtype.ext (Prod.ext (map_mul e.overC x.val.1 y.val.1) rfl)
  let t := (intergroup p .geom).trans q
  have ht (γ : Aut (fiber p.pc)) : (t γ).val = (e.overC (rightPi p.pc γ), scalar p.pc γ) :=
    congrArg h (intergroup_apply p .geom γ)
  exact ⟨t, ht, fun s hs ↦ ContinuousMulEquiv.ext fun γ ↦
    Subtype.ext ((hs γ).trans (ht γ).symm)⟩

end Masullo.PartIV.Chapter1.IntermediateQuotient
