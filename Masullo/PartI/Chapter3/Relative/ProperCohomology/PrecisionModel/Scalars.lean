module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Evaluation
import StacksFrontier.RingTheory.AdicCompletion.KerEval

/-! The scalar condition in Complete I.3.5.5.1, p. 108. On a nilpotent
thickening the lifted section agrees with the specified constant scalars
by unramifiedness over the one common polynomial block. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

section

variable {d k : ℕ} {L D : Type} [CommRing L] [Algebra S L] [CommRing D]
    (G : FramedPresentation d k L)
local notation "U" => G.presentation
local notation "T" => AdicCompletion (Ideal.span {algebraMap S L h}) L
local notation "B" => AdicCompletion G.presentation.a P[d+k]

private theorem lift_mod (u : (B) →+* D) (v : L →+* D)
    (hu : ∀ p, u (algebraMap P[d+k] (B) p) = v ((U).ε p)) (x : L) :
    let I := Ideal.span {v (algebraMap S L h)}
    Ideal.Quotient.mk I (u (G.sectionMap x)) = Ideal.Quotient.mk I (v x) := by
  intro I
  have hle : (U).a.map (algebraMap P[d+k] (B)) ≤ I.comap u := by
    apply Ideal.map_le_iff_le_comap.mpr
    refine sup_le (fun p hp => ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · change u (algebraMap P[d+k] (B) p) ∈ I
      rw [hu, show (U).ε p = 0 from hp, map_zero]
      exact Ideal.zero_mem _
    · change u (algebraMap P[d+k] (B) (algebraMap S P[d+k] h)) ∈ I
      rw [hu, AlgHom.commutes]
      exact Ideal.mem_span_singleton_self _
  obtain ⟨p, rfl⟩ := (U).onto x
  have hx : G.sectionMap ((U).ε p) - algebraMap P[d+k] (B) p ∈
      RingHom.ker (AdicCompletion.evalOneₐ (U).a).toRingHom := by
    apply RingHom.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr ((G.exists_section.exists.choose_spec.2 p).trans
      (AdicCompletion.evalOneₐ_of _ _).symm)
  rw [AdicCompletion.ker_evalOneₐ_eq_map _ (U).a.fg_of_isNoetherianRing] at hx
  rw [← hu, Ideal.Quotient.eq, ← map_sub]
  exact hle hx

private theorem lift_unique (u : (B) →+* D) (v : L →+* D)
    (hu : ∀ p, u (algebraMap P[d+k] (B) p) = v ((U).ε p))
    (hv : IsNilpotent (v (algebraMap S L h))) (x : L) :
    u (G.sectionMap x) = v x := by
  let a := u.comp G.sectionMap.toRingHom
  have he : a.comp G.g.toRingHom = v.comp G.g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change u (G.sectionMap (G.g (algebraMap S _ s))) = v (G.g (algebraMap S _ s))
      rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply S P[d+k] (B),
        hu, AlgHom.commutes]
    · intro i
      change u (G.sectionMap (G.g (MvPolynomial.X i))) = v (G.g (MvPolynomial.X i))
      erw [G.exists_section.exists.choose_spec.1, hu, G.coord]
  let := G.g.toRingHom.toAlgebra
  let := (v.comp G.g.toRingHom).toAlgebra
  let : Algebra.Etale P[d] L := G.etale
  let a' : L →ₐ[P[d]] D := { a with commutes' := RingHom.congr_fun he }
  let v' : L →ₐ[P[d]] D := { v with commutes' := fun _ => rfl }
  have hn : IsNilpotent (Ideal.span {v (algebraMap S L h)}) := by
    obtain ⟨m, hm⟩ := hv
    exact ⟨m, by rw [Ideal.span_singleton_pow, hm, Ideal.span_singleton_zero]; rfl⟩
  exact AlgHom.congr_fun (Algebra.FormallyUnramified.ext _ hn (g₁ := a') (g₂ := v')
    (lift_mod G u v hu)) x


private theorem adic_ext (f g : (T) →+* D) (hn : IsNilpotent (g (algebraMap S (T) h)))
    (he : ∀ x : L, f (algebraMap L (T) x) = g (algebraMap L (T) x)) :
    f = g := by
  let I := Ideal.span {algebraMap S L h}
  obtain ⟨m, hm⟩ := hn
  ext x
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I m x)
  have hz : x - algebraMap L (T) p ∈ RingHom.ker (AdicCompletion.evalₐ I m).toRingHom :=
    RingHom.mem_ker.mpr ((map_sub _ _ _).trans (sub_eq_zero.mpr hp.symm))
  rw [AdicCompletion.ker_evalₐ_eq_map_pow _ (Submodule.fg_span_singleton _),
    Ideal.map_pow, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow] at hz
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hz
  rw [IsScalarTower.algebraMap_apply S L (T)] at hm
  rw [sub_eq_iff_eq_add.mp hz, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
    he, he, hm, zero_mul, zero_mul]

/-- Evaluation on the completed section of a framed stage. -/
theorem stageLift_eval (f : (T) →+* D) (hf : IsNilpotent (f (algebraMap S (T) h)))
    (g : completeAlgebra.obj (U).habiroEnvelope →+* D)
    (hg : ∀ p, g (expand.app (U).habiroEnvelope ((U).toHabiroEnvelope (algebraMap P[d+k] _ p))) =
      f (algebraMap L (T) ((U).ε p))) (r : T) : g (stageLift G r) = f r := by
  suffices g.comp (stageLift G) = f from RingHom.congr_fun this r
  apply adic_ext _ _ hf
  intro x
  refine (congrArg g (stageLift_of G x)).trans ?_
  refine lift_unique G (g.comp (ordinaryLift G)) (f.comp (algebraMap L (T))) ?_ ?_ x
  · intro p
    exact (congrArg g (ordinaryLift_of G p)).trans (hg p)
  · rwa [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]

end

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "p(" V "," a ")" => P[d + (SimplexCategory.len a+1)*Finset.card (Subtype.val V)]

variable {D : Type} [CommRing D] [Algebra ℚ D] (w : Points E a D)

private theorem poly_base_change (f : (A) →+* D)
    (hs : ∀ s, w.s s = f (algebraMap S (A) s))
    (hv : ∀ r, w.v 0 (algebraMap R E.obj r) = f (constIncl R r))
    (V : generators F (baseObject R)) (W : generators F E)
    (hw : ∀ v ∈ V.val, (fromBase E).hom.hom v ∈ W.val) (p : p(V,a)) :
    poly F w W ((substitution F (fromBase E) V W hw (𝟙 a)).toRingHom p) =
      f (algebraMap (RQ) (A) ((toric F V a).ε p)) := by
  let φ := substitution F (fromBase E) V W hw (𝟙 a)
  let g := f.comp (algebraMap (RQ) (A))
  rw [toric_eval]
  suffices (poly F w W).comp φ.toRingHom =
      g.comp (RelativeNerve.evaluation F V a).toRingHom from RingHom.congr_fun this _
  apply MvPolynomial.ringHom_ext
  · intro s
    change poly F w W (MvPolynomial.rename (reindex F (fromBase E) V W hw (𝟙 a))
      (MvPolynomial.C s)) = f (algebraMap (RQ) (A)
        (RelativeNerve.evaluation F V a (algebraMap S _ s)))
    rw [MvPolynomial.rename_C, AlgHom.commutes]
    exact (MvPolynomial.eval₂Hom_C _ _ _).trans ((hs s).trans
      (congrArg f (IsScalarTower.algebraMap_apply S (RQ) (A) s)))
  · intro k
    obtain ⟨i, rfl⟩ := (indices F V a).surjective k
    rcases i with i | ⟨j,x⟩
    · have h₁ := substitution_base F (fromBase E) V W hw (𝟙 a) (MvPolynomial.X i)
      have h₂ := poly_base F w W i
      have h₃ := evaluation_base F V a i
      simp only [basePolynomial, MvPolynomial.rename_X] at h₁ h₂ h₃
      exact (congrArg (poly F w W) h₁).trans (h₂.trans
        ((hv _).trans (congrArg g h₃).symm))
    · refine (congrArg (poly F w W) (substitution_Y F (fromBase E) V W hw (𝟙 a) j x)).trans ?_
      exact (poly_Y F w W _ _).trans ((w.over j x.val).trans
        ((hv _).trans (congrArg g (evaluation_Y F V a j x)).symm))


/-- Paper: Complete, equation (I.3.5.5.2), p. 108. Evaluation respects
the actual scalar action through the étale lift from the base object. -/
theorem evaluation_scalars (f : (A) →+* D)
    (hs : ∀ s, w.s s = f (algebraMap S (A) s))
    (hv : ∀ r, w.v 0 (algebraMap R E.obj r) = f (constIncl R r))
    (g : ((expandedNerve F).obj E).obj a →+* D)
    (hg : ∀ (V : generators F E) p, g (insertStage F V a (coefficient F V a p)) = poly F w V p)
    (r : A) : g (scalars F E a r) = f r := by
  let := generators_filtered F (baseObject R)
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F (baseObject R))
  obtain ⟨W, hw⟩ := exists_target F (fromBase E) V
  let i := (RelativeNerve.inclusion F V).app a
  let u := (nerveMap F (fromBase E)).app a
  let k := g.comp (((completeAlgebra.map i) ≫ (completeAlgebra.map u)).hom.toRingHom)
  rw [scalars_apply F E a V]
  refine stageLift_eval (framed F V a) f ((hs h) ▸ w.nil) k ?_ r
  intro p
  have he (x : (toric F V a).habiroEnvelope) :
      k (expand.app _ x) = g (insertStage F W a ((stageMap F (fromBase E) V W hw).app a x)) := by
    apply congrArg g
    exact (congrArg (completeAlgebra.map u)
      (ConcreteCategory.congr_hom (expand.naturality i).symm x)).trans
      ((ConcreteCategory.congr_hom (expand.naturality u).symm _).trans
        (congrArg (expand.app _) (nerveMap_inclusion_apply F (fromBase E) V W hw a x)))
  refine (he (coefficient F V a p)).trans ?_
  refine (congrArg (fun z => g (insertStage F W a z))
    (envelopeMap_coefficient F (fromBase E) V W hw (𝟙 a) p)).trans ?_
  exact (hg W _).trans (poly_base_change F w f hs hv V W hw p)

end Masullo.ADII.Scholze.RelativeTotal.Precision
