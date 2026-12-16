module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericFunctor
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpSections
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcClopens

/-! Complete II.3.8.4.1, p. 211. From descent of idempotents on
punctured completions to arc descent of locally constant functions. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
open CategoryTheory Limits TopologicalSpace PrimeSpectrum Completed

universe u v

private theorem lift_fibres {A B : Type u} [CommRing A] [CommRing B]
    (g : A →+* B) {L : Type v} [AddCommGroup L] (s : LocallyConstant (PrimeSpectrum B) L)
    (h : ∀ c : L, ∃ U : Clopens (PrimeSpectrum A), ∀ y, comap g y ∈ U ↔ s y = c) :
    ∃ t : LocallyConstant (PrimeSpectrum A) L, LocallyConstant.comap (Sharp.pull g) t = s := by
  classical
  choose U hU using h
  let a := fun c : L ↦ (LocallyConstant.const _ c).indicator (U c).isClopen'
  refine ⟨∑ c ∈ s.range_finite.toFinset, a c, ?_⟩
  ext y
  let e : LocallyConstant (PrimeSpectrum A) L →+ L :=
    LocallyConstant.evalAddMonoidHom (comap g y)
  change e (∑ c ∈ s.range_finite.toFinset, a c) = s y
  rw [map_sum, Finset.sum_eq_single (s y)]
  · exact Set.indicator_of_mem ((hU _ y).mpr rfl) (LocallyConstant.const _ (s y))
  · intro c _ hc
    exact Set.indicator_of_notMem (mt (hU c y).mp (Ne.symm hc)) _
  · exact fun h ↦ False.elim (h (s.range_finite.mem_toFinset.mpr ⟨y, rfl⟩))

section

variable (p : ℕ) (L : Type (u+1)) [AddCommGroup L]
local notation "G" => Big.punctured p
local notation "M" => unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions L

private theorem of_categorical (hd : ∀ {R S : CommRingCat.{u}} (f : R ⟶ S),
    IsArcAt p f.hom → ∀ z : (G).obj S, IsIdempotentElem z →
    (∀ {T : CommRingCat.{u}} (a b : S ⟶ T), f ≫ a = f ≫ b →
      ((G).map a).hom z = ((G).map b).hom z) →
    ∃ w : (G).obj R, IsIdempotentElem w ∧ ((G).map f).hom w = z) :
    Presheaf.IsSheaf (topology.{u} p) M := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  obtain ⟨Y, f, hf, ha⟩ := hS
  let s : LocallyConstant (PrimeSpectrum ((G).obj Y.unop)) L := x f hf
  -- Equal pullbacks of a section give equal pullbacks of every fibre idempotent.
  have h : ∀ c : L, ∃ U : Clopens (PrimeSpectrum ((G).obj X.unop)),
      ∀ y, comap ((G).map f.unop).hom y ∈ U ↔ s y = c := by
    intro c
    let V : Clopens (PrimeSpectrum ((G).obj Y.unop)) :=
      ⟨_, s.isLocallyConstant.isClopen_fiber c⟩
    obtain ⟨z, hz⟩ := isIdempotentElemEquivClopens.surjective V
    obtain ⟨w, hw, he⟩ := hd f.unop ha z.val z.property (by
      intro T a b hab
      let i := ((G).map a).hom
      let j := ((G).map b).hom
      have eq : (⟨i z.val, z.property.map i⟩ : {r : (G).obj T // IsIdempotentElem r}) =
          ⟨j z.val, z.property.map j⟩ := by
        apply isIdempotentElemEquivClopens.injective
        refine SetLike.ext fun y ↦ ?_
        change comap i y ∈ isIdempotentElemEquivClopens z ↔
          comap j y ∈ isIdempotentElemEquivClopens z
        rw [hz]
        have e : s (comap i y) = s (comap j y) :=
          congrArg (fun t : LocallyConstant (PrimeSpectrum ((G).obj T)) L ↦ t y)
            (hx a.op b.op hf hf (congrArg Quiver.Hom.op hab))
        exact iff_of_eq (congrArg (· = c) e)
      exact congrArg Subtype.val eq)
    refine ⟨isIdempotentElemEquivClopens ⟨w, hw⟩, fun y ↦ ?_⟩
    have e : (⟨((G).map f.unop).hom w, hw.map _⟩ : {r : (G).obj Y.unop // IsIdempotentElem r}) =
        z := Subtype.ext he
    exact SetLike.ext_iff.mp ((congrArg isIdempotentElemEquivClopens e).trans hz) y
  obtain ⟨t, ht⟩ := lift_fibres _ s h
  refine ⟨t, ?_, ?_⟩
  -- Test the remaining arrows of the sieve after base change of the chosen cover.
  · intro Z g hg
    let P := RingHom.toMorphismProperty (IsArcAt.{u} p)
    have : P.IsStableUnderCobaseChange :=
      RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr (IsArcAt.baseChange p)
    let a := pushout.inl g.unop f.unop
    let b := pushout.inr g.unop f.unop
    have he : g.unop ≫ a = f.unop ≫ b := pushout.condition
    apply injective a (P.pushout_inl _ _ ha) L
    have eq := hx a.op b.op hg hf (congrArg Quiver.Hom.op he)
    refine Eq.trans ?_ eq.symm
    change (M).map a.op.op ((M).map g.op t) = (M).map b.op.op (x f hf)
    have ht' : (M).map f.op t = x f hf := ht
    rw [← ht']
    refine ((M).map_comp_apply g.op a.op.op t).symm.trans ?_
    refine Eq.trans ?_ ((M).map_comp_apply f.op b.op.op t)
    exact congrArg (fun k : X.unop ⟶ pushout g.unop f.unop ↦ (M).map k.op.op t) he
  · intro t' ht'
    exact injective f.unop ha L ((ht' f hf).trans ht.symm)

end

/-- If matching idempotents descend on punctured completions, then
locally constant sections with any additive coefficients form an arc
sheaf at p. Compactness gives a finite sum of lifted fibre indicators. -/
public theorem sheaf (p : ℕ) (L : Type (u+1)) [AddCommGroup L]
    (hd : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S),
      IsArcAt p f → ∀ z : puncture (p : S), IsIdempotentElem z →
      (∀ {T : Type u} [CommRing T] (a b : S →+* T), a.comp f = b.comp f →
        punctureMap a (map_natCast a p) z = punctureMap b (map_natCast b p) z) →
      ∃ w : puncture (p : R), IsIdempotentElem w ∧ punctureMap f (map_natCast f p) w = z) :
    Presheaf.IsSheaf (topology.{u} p)
      (unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions L) := by
  obtain ⟨i, hi⟩ := Big.punctured_natural.{u} p
  apply of_categorical
  intro R S f ha z hz hm
  obtain ⟨w, hw, he⟩ := hd f.hom ha (i S z) (hz.map (i S)) (by
    intro T _ a b hab
    let c : S ⟶ CommRingCat.of T := CommRingCat.ofHom a
    let d : S ⟶ CommRingCat.of T := CommRingCat.ofHom b
    exact (hi c z).symm.trans ((congrArg (i _) (hm c d (CommRingCat.hom_ext hab))).trans
      (hi d z)))
  refine ⟨(i R).symm w, hw.map (i R).symm, (i S).injective ?_⟩
  rw [hi, RingEquiv.apply_symm_apply, he]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
