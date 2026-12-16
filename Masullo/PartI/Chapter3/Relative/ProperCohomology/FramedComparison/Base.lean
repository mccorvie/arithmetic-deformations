module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Section
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.5.1. The completed section agrees with the base
action. Compare lifts over the common polynomial ring on each finite
mixed neighbourhood, before passing to the colimit. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" T ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] T) h}) (S ⊗[ℤ] T)
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable (E : (smoothAlgebras R).FullSubcategory)
variable (G : CompatibleFrame F E)

section
open ToricPresentation
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "J(" A ")" => Ideal.span {algebraMap Habiro A H}
local notation "Sh(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "HEnv(" V ")" => habiroEnvelope (FramedPresentation.presentation V)
local notation "T(" V ")" => AdicCompletion J(HEnv(V)) HEnv(V)
variable {B C : Type} [CommRing B] [Algebra S B] [CommRing C] [Algebra S C]
  {k l d' : ℕ} (U : FramedPresentation d k B) (W : FramedPresentation d' l C)

private def poly : P[d+k] →+* T(U) :=
  (ordinaryLift U).comp (algebraMap _ _)

private theorem poly_apply (p : P[d+k]) :
    poly U p = expand.app U.presentation.habiroEnvelope
      (U.presentation.toHabiroEnvelope (algebraMap _ _ p)) :=
  ordinaryLift_of U p

private theorem separated :
    (⨅ m : ℕ, (W.presentation.a.map (poly W))^m) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro z hz
  apply Ideal.mem_bot.mpr
  apply (mixed W.presentation).injective
  erw [map_zero]
  apply Subtype.ext
  funext i
  let r := (Pi.evalRingHom (fun j => _ ⧸ W.presentation.fractional.mixedIdeal j) i).comp
    (W.presentation.fractional.mixedLimit.val.toRingHom.comp (mixed W.presentation).toRingHom)
  obtain ⟨m,hm⟩ := ordinaryLift_continuous W i
  have hk : (W.presentation.a.map (poly W))^m ≤ RingHom.ker r := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro p hp
    apply RingHom.mem_ker.mpr
    apply hm
    exact (AdicCompletion.evalₐ_of _ _ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  exact RingHom.mem_ker.mp (hk ((Ideal.mem_iInf.mp hz) m))

private theorem modulo (p : P[d+k]) :
    stageLift U (algebraMap B Sh(B) (U.presentation.ε p)) - poly U p ∈
      U.presentation.a.map (poly U) := by
  let I := U.presentation.a
  have hx : U.sectionMap (U.presentation.ε p) - AdicCompletion.of I _ p ∈
      RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom := by
    apply RingHom.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr ((U.exists_section.exists.choose_spec.2 p).trans
      (AdicCompletion.evalOneₐ_of _ _).symm)
  rw [AdicCompletion.ker_evalOneₐ_eq_map I I.fg_of_isNoetherianRing] at hx
  have hm := Ideal.mem_map_of_mem (ordinaryLift U) hx
  rw [Ideal.map_map, map_sub] at hm
  rw [stageLift_of]
  exact hm

private theorem congruence (f : B →ₐ[S] C) (v : P[d+k] →ₐ[S] P[d'+l]) (g : T(U) →+* T(W))
    (he : ∀ p, W.presentation.ε (v p) = f (U.presentation.ε p))
    (hg : ∀ p, g (poly U p) = poly W (v p)) (x : B) :
    let I := W.presentation.a.map (poly W)
    Ideal.Quotient.mk I (g (stageLift U (algebraMap B Sh(B) x))) =
      Ideal.Quotient.mk I (stageLift W (algebraMap C Sh(C) (f x))) := by
  intro I
  obtain ⟨p,rfl⟩ := U.presentation.onto x
  have hv : U.presentation.a ≤ W.presentation.a.comap v := by
    refine sup_le ?_ ?_
    · intro b hb
      apply Ideal.mem_comap.mpr
      apply Ideal.mem_sup_left
      apply RingHom.mem_ker.mpr
      exact (he _).trans ((congrArg f (RingHom.mem_ker.mp hb)).trans (map_zero f))
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, AlgHom.commutes]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hk : U.presentation.a.map (poly U) ≤ I.comap g := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change g (poly U b) ∈ I
    rw [hg]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.mp (hv hb))
  have ht : g (stageLift U (algebraMap B Sh(B) (U.presentation.ε p)) - poly U p) ∈ I :=
    hk (modulo U p)
  rw [map_sub, hg] at ht
  rw [← he]
  exact (Ideal.Quotient.eq.mpr ht).trans (Ideal.Quotient.eq.mpr (modulo W (v p))).symm

private theorem over_block (ι : Fin d → Fin d') (g : T(U) →+* T(W))
    (hg : ∀ s : S, g (algebraMap Habiro T(U) (algebraMap S Habiro s)) =
      algebraMap Habiro T(W) (algebraMap S Habiro s))
    (hc : ∀ i, g (poly U (MvPolynomial.X (Fin.castAdd k i))) =
      poly W (MvPolynomial.X (Fin.castAdd l (ι i)))) (p : P[d]) :
    g (stageLift U (algebraMap B Sh(B) (U.g p))) =
      stageLift W (algebraMap C Sh(C) (W.g (MvPolynomial.rename ι p))) := by
  let u := (stageLift U).comp ((algebraMap B Sh(B)).comp U.g.toRingHom)
  let w := (stageLift W).comp ((algebraMap C Sh(C)).comp W.g.toRingHom)
  suffices g.comp u = w.comp (MvPolynomial.rename ι (R := S)).toRingHom from RingHom.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro s
    have hm := (MvPolynomial.rename ι (R := S)).commutes s
    change g (stageLift U (algebraMap B Sh(B) (U.g (algebraMap S _ s)))) =
      stageLift W (algebraMap C Sh(C) (W.g (MvPolynomial.rename ι (algebraMap S _ s))))
    rw [hm, AlgHom.commutes, AlgHom.commutes, stageLift_parameter, stageLift_parameter, hg]
  · intro i
    change g (stageLift U (algebraMap B Sh(B) (U.g (MvPolynomial.X i)))) =
      stageLift W (algebraMap C Sh(C) (W.g (MvPolynomial.rename ι (MvPolynomial.X i))))
    rw [MvPolynomial.rename_X]
    refine (congrArg g (stageLift_coord U i)).trans (Eq.trans ?_ (stageLift_coord W (ι i)).symm)
    exact (congrArg g (poly_apply U _).symm).trans ((hc i).trans (poly_apply W _))

private theorem uniqueness {T : Type} [CommRing T] (I : Ideal T) (hI : (⨅ m : ℕ, I^m) = ⊥)
    (r s : B →+* T) (hc : ∀ p, r (U.g p) = s (U.g p))
    (hm : ∀ b, Ideal.Quotient.mk I (r b) = Ideal.Quotient.mk I (s b)) :
    r = s := by
  let := U.g.toRingHom.toAlgebra
  let := (s.comp U.g.toRingHom).toAlgebra
  let : Algebra.Etale P[d] B := U.etale
  let r' : B →ₐ[P[d]] T := { r with commutes' := hc }
  let s' : B →ₐ[P[d]] T := { s with commutes' := fun _ => rfl }
  have h := Algebra.FormallyUnramified.ext_of_iInf I hI (g₁ := r') (g₂ := s') hm
  exact RingHom.ext fun x => AlgHom.congr_fun h x

private theorem adic_ext {R : Type} [CommRing R] [Algebra S R] (B : CommAlgCat.{0} Habiro)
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

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Any realization of the
coefficient algebra in the Taylor completion extending the polynomial
map gives the same completed section. -/
theorem stageLift_eq (e : U.presentation.coeff →+* T(U))
    (he : ∀ p : P[d+k], e (U.presentation.polynomial p) =
      expand.app U.presentation.habiroEnvelope (U.presentation.toHabiroEnvelope (algebraMap _ _ p)))
    (z : Sh(B)) : stageLift U z = e (U.sectionQ z) := by
  let I := U.presentation.a
  let K := I.map (poly U)
  have : IsHausdorff K T(U) := by
    rw [isHausdorff_iff]
    intro x hx
    apply Ideal.mem_bot.mp
    rw [← separated U]
    apply Ideal.mem_iInf.mpr
    intro n
    simpa only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] using hx n
  let m := e.comp U.fromAdic.toRingHom
  have hm : m.comp (algebraMap _ _) = poly U := by
    refine RingHom.ext fun p => ?_
    exact (congrArg e (U.exists_fromAdic.exists.choose_spec.1 p)).trans
      ((he p).trans (poly_apply U p).symm)
  have hme : ordinaryLift U = m := by
    apply AdicCompletion.ringHom_ext (J := K) I.fg_of_isNoetherianRing
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hm]
    · exact hm.symm
  refine RingHom.congr_fun (adic_ext U.presentation.habiroEnvelope (stageLift U)
    (e.comp U.sectionQ.toRingHom) (stageLift_parameter U h) ?_) z
  intro b
  exact (stageLift_of U b).trans ((RingHom.congr_fun hme _).trans
    (congrArg e (U.exists_sectionQ.exists.choose_spec b).symm))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The completed étale
sections commute with maps of presentations that enlarge the common
coordinate block. -/
theorem stageLift_natural (ι : Fin d → Fin d') (f : B →ₐ[S] C) (v : P[d+k] →ₐ[S] P[d'+l])
    (g : completeAlgebra.obj HEnv(U) ⟶ completeAlgebra.obj HEnv(W))
    (he : ∀ p, W.presentation.ε (v p) = f (U.presentation.ε p))
    (hpoly : ∀ p, g (expand.app U.presentation.habiroEnvelope
      (U.presentation.toHabiroEnvelope (algebraMap _ _ p))) = expand.app W.presentation.habiroEnvelope
      (W.presentation.toHabiroEnvelope (algebraMap _ _ (v p))))
    (hc : ∀ i, v (MvPolynomial.X (Fin.castAdd k i)) = MvPolynomial.X (Fin.castAdd l (ι i)))
    (hb : ∀ p, f (U.g p) = W.g (MvPolynomial.rename ι p))
    (a : Sh(B) →ₐ[S] Sh(C)) (ha : ∀ b, a (algebraMap B Sh(B) b) = algebraMap C Sh(C) (f b))
    (x : Sh(B)) : g (stageLift U x) = stageLift W (a x) := by
  have hg (p) : g (poly U p) = poly W (v p) := by rw [poly_apply, poly_apply, hpoly]
  let r := g.hom.toRingHom.comp (stageLift U)
  let s := (stageLift W).comp a.toRingHom
  refine RingHom.congr_fun (adic_ext W.presentation.habiroEnvelope r s ?_ ?_) x
  · exact (congrArg g (stageLift_parameter U h)).trans (g.hom.commutes _)
  · let r' := r.comp (algebraMap B Sh(B))
    let s' := (stageLift W).comp ((algebraMap C Sh(C)).comp f.toRingHom)
    have h' : r' = s' := by
      refine uniqueness U _ (separated W) r' s' ?_ (congruence U W f v g.hom.toRingHom he hg)
      intro p
      exact (over_block U W ι g.hom.toRingHom (fun s => g.hom.commutes _)
        (fun i => (hg _).trans (congrArg (poly W) (hc i))) p).trans
          (congrArg (fun y => stageLift W (algebraMap C Sh(C) y)) (hb p).symm)
    intro b
    exact (RingHom.congr_fun h' b).trans (congrArg (stageLift W) (ha b).symm)
end

section
variable (V : generators F (baseObject R)) (W : generators F E)
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. On every common finite
presentation, the two lifts of completed base scalars agree. -/
theorem lift_base (hw : ∀ v ∈ V.val, (fromBase E).hom.hom v ∈ W.val)
    (a : SimplexCategory) (x : Ah(R)) :
    completeAlgebra.map (envelopeMap F (fromBase E) V W hw (𝟙 a))
        (stageLift (framed F V a) x) =
      stageLift (chart F E G W a) (baseMap R E.obj x) := by
  let m := fromBase E
  let f := Algebra.TensorProduct.map (AlgHom.id S S) m.hom.hom.toRingHom.toIntAlgHom
  let v : P[d+(a.len+1)*V.val.card] →ₐ[S] P[d+(a.len+1)*W.val.card] :=
    MvPolynomial.rename (reindex F m V W hw (𝟙 a))
  let j := envelopeMap F m V W hw (𝟙 a)
  refine stageLift_natural (framed F V a) (chart F E G W a) id f v (completeAlgebra.map j)
    ?_ ?_ ?_ ?_ (baseMap R E.obj) ?_ x
  · intro p
    change (toric F W a).ε (v p) = f ((toric F V a).ε p)
    rw [toric_eval, toric_eval]
    exact AlgHom.congr_fun (evaluation_substitution F m V W hw (𝟙 a)) p
  · intro p
    refine (ConcreteCategory.congr_hom (expand.naturality j).symm _).trans ?_
    apply congrArg (expand.app (toric F W a).habiroEnvelope)
    exact envelopeMap_coefficient F m V W hw (𝟙 a) p
  · intro i
    dsimp only [v]
    rw [MvPolynomial.rename_X]
    exact congrArg MvPolynomial.X (reindex_base F m V W hw (𝟙 a) i)
  · intro p
    rw [MvPolynomial.rename_id, AlgHom.id_apply]
    suffices he : f.comp F.lift.g = G.val.lift.g from AlgHom.congr_fun he p
    apply MvPolynomial.algHom_ext
    intro i
    erw [AlgHom.comp_apply, ZFrame.lift_g_X, ZFrame.lift_g_X, G.property]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  · intro b
    exact AdicCompletion.mapₐ_of _ _ b

end
local notation "A" => Ah(R)
local notation "C" => Ah(E.obj)
local notation "N(" a ")" => (Functor.obj (Functor.obj (relativeNerve F) E) a : CommAlgCat A)

section
variable (V W : generators F E)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The section on completed
coefficients with values in the actual Taylor-expanded relative nerve. -/
def lift (a : SimplexCategory) : (C) →+* N(a) :=
  (completeAlgebra.map ((RelativeNerve.inclusion F V).app a)).hom.toRingHom.comp
    (stageLift (chart F E G V a))

/-- Each lift factors through the h-adic expansion of its chosen stage. -/
theorem lift_apply (a : SimplexCategory) (x : C) :
    lift F E G V a x = completeAlgebra.map ((RelativeNerve.inclusion F V).app a)
      (stageLift (chart F E G V a) x) := by rfl

private theorem map_comp {X Y Z : CommAlgCat.{0} Habiro}
    (g : X ⟶ Y) (h : Y ⟶ Z) (f : X ⟶ Z) (he : g ≫ h = f) (x : completeAlgebra.obj X) :
    completeAlgebra.map h (completeAlgebra.map g x) = completeAlgebra.map f x :=
  ConcreteCategory.congr_hom ((completeAlgebra.map_comp g h).symm.trans
    (congrArg completeAlgebra.map he)) x

private theorem transition_lift (u : V ⟶ W) (a : SimplexCategory) (x : C) :
    lift F E G W a x = lift F E G V a x := by
  let t := stageMap F (𝟙 E) V W (fun _ hv => leOfHom u hv)
  refine (congrArg (completeAlgebra.map ((RelativeNerve.inclusion F W).app a))
    (chart_map F E G V W u (𝟙 a) x).symm).trans ?_
  exact map_comp (t.app a) _ _ (NatTrans.congr_app (transition_inclusion F u) a) _

/-- Independence of the generating subset in every degree. -/
theorem lift_independent (a : SimplexCategory) : lift F E G V a = lift F E G W a := by
  let := generators_filtered F E
  apply RingHom.ext
  intro x
  exact (transition_lift F E G V _ (IsFiltered.leftToMax V W) a x).symm.trans
    (transition_lift F E G W _ (IsFiltered.rightToMax V W) a x)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The lifted coefficients
form a constant subdiagram. -/
theorem lift_simplex {a b : SimplexCategory} (θ : a ⟶ b) (x : C) :
    ((relativeNerve F).obj E).map θ (lift F E G V a x) = lift F E G V b x := by
  let i := RelativeNerve.inclusion F V
  have he := congrArg completeAlgebra.map (i.naturality θ).symm
  rw [completeAlgebra.map_comp, completeAlgebra.map_comp] at he
  exact (ConcreteCategory.congr_hom he (stageLift (chart F E G V a) x)).trans
    (congrArg (completeAlgebra.map (i.app b)) (chart_map F E G V V (𝟙 V) θ x))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The section is a map
over the specified completed base, with no change in scalar action. -/
theorem lift_scalars (a : SimplexCategory) (x : A) :
    lift F E G V a (baseMap R E.obj x) = algebraMap (A) N(a) x := by
  let := generators_filtered F (baseObject R)
  obtain ⟨U⟩ : Nonempty (generators F (baseObject R)) := IsFiltered.nonempty
  obtain ⟨Z,hz⟩ := exists_target F (fromBase E) U
  rw [lift_independent F E G V Z, relativeNerve_algebraMap, scalars_apply F E a U]
  have he := congrArg completeAlgebra.map (NatTrans.congr_app
    (inclusion_nerveMap F (fromBase E) U Z hz) a)
  rw [NatTrans.comp_app, NatTrans.comp_app, completeAlgebra.map_comp, completeAlgebra.map_comp] at he
  exact (congrArg (completeAlgebra.map ((RelativeNerve.inclusion F Z).app a))
    (lift_base F E G U Z hz a x).symm).trans
      (ConcreteCategory.congr_hom he.symm (stageLift (framed F U a) x))

end
end Masullo.ADII.Scholze.RelativeTotal.Framed
