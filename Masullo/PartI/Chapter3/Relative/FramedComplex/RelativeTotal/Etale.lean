module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Mixed
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Functoriality of the formally étale section under substitutions that
fix the base block. ADII v1, Propositions 6.2.1 and Theorem 9.3.1,
pp. 12, 26. Complete, proof of Theorem I.3.5.5.1, pp. 107–108. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Hab ToricPresentation RelativeNerve
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "J(" A ")" => Ideal.span {algebraMap Habiro A H}
local notation "T(" U ")" => AdicCompletion (J(habiroEnvelope U)) (habiroEnvelope U)

section

private theorem jet_ext {A B : Type} [CommRing A] [CommRing B]
    (I : Ideal A) (f g : AdicCompletion I A →+* B)
    (hp : ∀ p : A, f (AdicCompletion.of I A p) = g (AdicCompletion.of I A p))
    (hf : ∃ m, ∀ z, AdicCompletion.evalₐ I m z = 0 → f z = 0)
    (hg : ∃ m, ∀ z, AdicCompletion.evalₐ I m z = 0 → g z = 0) :
    f = g := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  apply RingHom.ext
  intro z
  obtain ⟨p, hp'⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (max m n) z)
  let y := AdicCompletion.of I A p
  have hz (j : ℕ) (hj : j ≤ max m n) : AdicCompletion.evalₐ I j (z - y) = 0 := by
    rw [← AdicCompletion.factorPow_evalₐ I hj, map_sub, ← hp', AdicCompletion.evalₐ_of,
      sub_self, map_zero]
  have h₁ := hm (z - y) (hz m (le_max_left _ _))
  have h₂ := hn (z - y) (hz n (le_max_right _ _))
  rw [map_sub, sub_eq_zero] at h₁ h₂
  exact h₁.trans ((hp p).trans h₂.symm)

private theorem evalOne_map {A B : Type} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] {I : Ideal A} {K : Ideal B}
    (u : A →ₐ[S] B) (hu : I ≤ K.comap u) (x : AdicCompletion I A) :
    AdicCompletion.evalOneₐ K (AdicCompletion.mapₐ u hu x) =
      Ideal.quotientMap K u.toRingHom hu (AdicCompletion.evalOneₐ I x) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 x)
  rw [AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one hp.symm]
  change _ = Ideal.Quotient.mk K (u p)
  apply AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one
  rw [AdicCompletion.evalₐ_mapₐ, ← hp, Ideal.quotientMap_mk]
  rfl

end

variable {d k l : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (G : FramedPresentation d k R) (G' : FramedPresentation d l R)

section
variable (g : PresentationMap G.presentation.toAmbient G.presentation.J
  G'.presentation.toAmbient G'.presentation.J)
  (u : P[d+k] →ₐ[S] P[d+l])

private theorem image_jet (i : ℕ × ℕ)
    (x : AdicCompletion G.presentation.a P[d+k])
    (hx : (mixed G.presentation (ordinaryLift G x)).val i = 0) :
    (mixed G'.presentation (completeAlgebra.map (habiroEnvelopeMap g)
      (ordinaryLift G x))).val i = 0 := by
  rw [mixed_map, hx, map_zero]

/-- Naturality of the map out of the ordinary completion, tested separately
at every pair of precisions. -/
theorem ordinaryLift_map (hu : G.presentation.a ≤ G'.presentation.a.comap u)
    (hg : ∀ p, g.toRingHom p = u p) (x : AdicCompletion G.presentation.a P[d+k]) :
    completeAlgebra.map (habiroEnvelopeMap g) (ordinaryLift G x) =
      ordinaryLift G' (AdicCompletion.mapₐ u hu x) := by
  apply (mixed G'.presentation).injective
  apply Subtype.ext
  funext i
  let ev := (Pi.evalRingHom (fun j => _ ⧸ G'.presentation.fractional.mixedIdeal j) i).comp
    (G'.presentation.fractional.mixedLimit.val.toRingHom.comp
      (mixed G'.presentation).toRingHom)
  let f := ev.comp ((completeAlgebra.map (habiroEnvelopeMap g)).hom.toRingHom.comp
    (ordinaryLift G))
  let f' := ev.comp ((ordinaryLift G').comp (AdicCompletion.mapₐ u hu).toRingHom)
  suffices f = f' from RingHom.congr_fun this x
  apply jet_ext G.presentation.a
  · intro p
    apply congrArg ev
    change completeAlgebra.map (habiroEnvelopeMap g)
      (ordinaryLift G (AdicCompletion.of _ _ p)) =
        ordinaryLift G' (AdicCompletion.mapₐ u hu (AdicCompletion.of _ _ p))
    rw [ordinaryLift_of, AdicCompletion.mapₐ_of, ordinaryLift_of]
    refine (ConcreteCategory.congr_hom (expand.naturality (habiroEnvelopeMap g)).symm _).trans ?_
    apply congrArg (expand.app G'.presentation.habiroEnvelope)
    refine (habiroEnvelopeMap_apply g _).trans ?_
    apply congrArg G'.presentation.toHabiroEnvelope
    exact (fractional_coeff g p).trans (congrArg (algebraMap _ _) (hg p))
  · obtain ⟨m, hm⟩ := ordinaryLift_continuous G i
    exact ⟨m, fun z hz => image_jet G G' g i z (hm z hz)⟩
  · obtain ⟨m, hm⟩ := ordinaryLift_continuous G' i
    refine ⟨m, fun z hz => hm (AdicCompletion.mapₐ u hu z) ?_⟩
    rw [AdicCompletion.evalₐ_mapₐ, hz, map_zero]

/-- A substitution over the same framed algebra preserves the ordinary
formally étale section. This uses uniqueness on the nilpotent thickenings. -/
theorem sectionMap_map (hu : G.presentation.a ≤ G'.presentation.a.comap u)
    (hc : ∀ i : Fin d, u (MvPolynomial.X (Fin.castAdd k i)) =
      MvPolynomial.X (Fin.castAdd l i))
    (hε : ∀ p, G'.presentation.ε (u p) = G.presentation.ε p)
    (hb : G.g = G'.g) (x : R) :
    AdicCompletion.mapₐ u hu (G.sectionMap x) = G'.sectionMap x := by
  let t := (AdicCompletion.mapₐ u hu).comp G.sectionMap
  suffices t = G'.sectionMap from AlgHom.congr_fun this x
  apply G'.exists_section.unique _ G'.exists_section.exists.choose_spec
  constructor
  · intro i
    rw [← hb, AlgHom.comp_apply]
    have he : G.sectionMap (G.g (MvPolynomial.X i)) =
        AdicCompletion.of _ _ (MvPolynomial.X (Fin.castAdd k i)) :=
      G.exists_section.exists.choose_spec.1 i
    rw [he, AdicCompletion.mapₐ_of, hc]
    rfl
  · intro p
    obtain ⟨q, hq⟩ := G.presentation.onto (G'.presentation.ε p)
    rw [← hq, AlgHom.comp_apply, evalOne_map]
    have he : AdicCompletion.evalOneₐ _ (G.sectionMap (G.presentation.ε q)) =
        Ideal.Quotient.mk _ q := G.exists_section.exists.choose_spec.2 q
    rw [he]
    change Ideal.Quotient.mk G'.presentation.a (u q) = _
    apply Ideal.Quotient.eq.mpr
    apply (show G'.presentation.J ≤ G'.presentation.a from le_sup_left)
    exact RingHom.mem_ker.mpr ((map_sub G'.presentation.ε _ _).trans
      (sub_eq_zero.mpr ((hε q).trans hq)))

end

local notation "Sh(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. The completed formally
étale section, in the Taylor completion of the Habiro stage. -/
def stageLift : Sh(R) →+* T(G.presentation) :=
  (mixed G.presentation).symm.toRingHom.comp
    ((CompletionPair.localPolynomial G.presentation.toPresentation
      ⟨d+k, ⟨AlgEquiv.refl⟩⟩).mixedEquiv.toRingHom.comp G.sectionQ.toRingHom)

/-- The polynomial restriction of the completed section. -/
theorem stageLift_of (x : R) :
    stageLift G (algebraMap R (Sh(R)) x) = ordinaryLift G (G.sectionMap x) := by
  let c := CompletionPair.localPolynomial G.presentation.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  exact congrArg (fun y : G.presentation.coeff => (mixed G.presentation).symm (c.mixedEquiv y))
    (G.exists_sectionQ.exists.choose_spec x)

theorem stageLift_parameter (s : S) :
    stageLift G (algebraMap R (Sh(R)) (algebraMap S R s)) =
      algebraMap Habiro (T(G.presentation)) (algebraMap S Habiro s) := by
  rw [stageLift_of, AlgHom.commutes]
  let U := G.presentation
  have he : algebraMap S (AdicCompletion U.a P[d+k]) s =
      AdicCompletion.of U.a _ (algebraMap S P[d+k] s) :=
    IsScalarTower.algebraMap_apply S P[d+k] _ s
  refine (congrArg (ordinaryLift G) he).trans ((ordinaryLift_of G _).trans ?_)
  rw [toHabiroEnvelope_algebraMap]
  exact (expand.app U.habiroEnvelope).hom.commutes _

theorem stageLift_coord (i : Fin d) :
    stageLift G (algebraMap R (Sh(R)) (G.g (MvPolynomial.X i))) =
      expand.app G.presentation.habiroEnvelope
        (G.presentation.toHabiroEnvelope (algebraMap P[d+k] _ (MvPolynomial.X (Fin.castAdd k i)))) := by
  rw [stageLift_of]
  exact (congrArg (ordinaryLift G) (G.exists_section.exists.choose_spec.1 i)).trans
    (ordinaryLift_of G _)

section

private theorem adic_ext (B : CommAlgCat.{0} Habiro)
    (f g : Sh(R) →+* completeAlgebra.obj B)
    (hf : f (algebraMap R _ (algebraMap S R h)) = algebraMap Habiro (completeAlgebra.obj B) H)
    (he : ∀ x, f (algebraMap R _ x) = g (algebraMap R _ x)) : f = g := by
  let K := J(completeAlgebra.obj B)
  have : IsAdicComplete K (completeAlgebra.obj B) := by
    have ht := completeAlgebra_complete B
    have hmap : K = (Ideal.span {H}).map (algebraMap Habiro (completeAlgebra.obj B)) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [hmap, IsAdicComplete.map_algebraMap_iff]
    exact ht
  apply AdicCompletion.ringHom_ext (J := K) (Submodule.fg_span_singleton _)
  · rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    change f (algebraMap R _ (algebraMap S R h)) ∈ K
    rw [hf]
    exact Ideal.mem_span_singleton_self _
  · rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    change g (algebraMap R _ (algebraMap S R h)) ∈ K
    rw [← he, hf]
    exact Ideal.mem_span_singleton_self _
  · exact RingHom.ext he

end

/-- After completing, substitutions over the framed ring still preserve the
section. No lift is required to the unexpanded Habiro envelope. -/
theorem stageLift_map (g : PresentationMap G.presentation.toAmbient G.presentation.J
      G'.presentation.toAmbient G'.presentation.J)
    (u : P[d+k] →ₐ[S] P[d+l]) (hu : G.presentation.a ≤ G'.presentation.a.comap u)
    (hg : ∀ p, g.toRingHom p = u p)
    (hc : ∀ i : Fin d, u (MvPolynomial.X (Fin.castAdd k i)) =
      MvPolynomial.X (Fin.castAdd l i))
    (hε : ∀ p, G'.presentation.ε (u p) = G.presentation.ε p)
    (hb : G.g = G'.g) (x : Sh(R)) :
    completeAlgebra.map (habiroEnvelopeMap g) (stageLift G x) = stageLift G' x := by
  let f := (completeAlgebra.map (habiroEnvelopeMap g)).hom
  refine RingHom.congr_fun (adic_ext G'.presentation.habiroEnvelope
    (f.toRingHom.comp (stageLift G)) (stageLift G') ?_ ?_) x
  · exact (congrArg f (stageLift_parameter G h)).trans (f.commutes H)
  · intro y
    refine (congrArg f (stageLift_of G y)).trans (Eq.trans ?_ (stageLift_of G' y).symm)
    exact (ordinaryLift_map G G' g u hu hg _).trans
      (congrArg (ordinaryLift G') (sectionMap_map G G' u hu hc hε hb y))

end Masullo.ADII.Scholze.RelativeTotal
