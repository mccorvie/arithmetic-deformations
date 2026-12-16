module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Taylor
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Fractions
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! Complete I.3.5.3.1, p. 102. The comparison to the completed Taylor
coefficients is natural in the original maps of presentations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory TauCeti TauCeti.DeltaRing
local notation "S" => Polynomial ℤ
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
local notation "Y(" D ")" => OrderRing.localD (ToricPresentation.toPresentation (Chart.pres D)) poly
local notation "T(" D ")" => Affine.coefficient (Chart.pres D)
variable (p : Nat.Primes)
local notation "Env(" D ")" => CommAlgCat.of P[D] (Setup.E (Chart.setup D) p)
local notation "F(" D ")" => primeCompletion p Env(D)
local notation "frac(" D ")" =>
  Classical.choose (ExistsUnique.exists (Setup.exists_factorComparison (Chart.setup D) p))
local notation "H(" D ")" => primeCompletion p T(D)
local notation "j(" D ")" => algebraMap T(D) (AdicCompletion (primeIdeal p T(D)) T(D))

/-- The comparison to the actual joint completion of the Taylor coefficients. -/
def taylorEquiv (D : Chart) : F(D) ≃+* H(D) := (exists_taylorEquiv p D).choose

/-- Formula on the dense image of the free delta envelope. -/
theorem taylorEquiv_of (D : Chart) (x : Env(D)) :
    taylorEquiv p D (inclusion p D.setup x) = j(D) (taylorEval p D x) :=
  (exists_taylorEquiv p D).choose_spec x

variable {D E : Chart} (f : D ⟶ E)

private theorem natural_eval (g : D.setup.E p →+* E.setup.E p) (hg : IsDeltaMap p.val g)
    (hc : g.comp (algebraMap P[D] (D.setup.E p)) =
      (algebraMap P[E] (E.setup.E p)).comp f.toRingHom) (x : Env(D)) :
    D.pres.localCompletedMap E.pres.toPresentation poly poly f (taylorEval p D x) =
      taylorEval p E (g x) := by
  let u : D.pres.Ef D.pres.J p := frac(D) x
  have he : (⟨f.localized p u, f.maps_fraction p u⟩ : E.pres.Ef E.pres.J p) =
      frac(E) (g x) := Subtype.ext (lift_fraction p D.setup E.setup f g hg hc x)
  exact ((Y(D)).HSystem.map_of (Y(E)).HSystem f.completedMap id monotone_id
    (D.pres.local_map_H E.pres.toPresentation poly poly f) _).trans
    (congrArg (Y(E)).HSystem.of ((f.completedMap_apply p u).trans
      (congrArg (fun y => toCompletion _ (E.pres.includeFraction E.pres.J p y)) he)))

private theorem dense_ring {A B : Type} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (hi : I.FG) (hj : J.FG)
    (a : A →+* B) (ha : I.map a ≤ J)
    (f g : AdicCompletion I A →+* AdicCompletion J B)
    (hf : ∀ x, f (algebraMap A _ x) = algebraMap B _ (a x))
    (hg : ∀ x, g (algebraMap A _ x) = algebraMap B _ (a x)) : f = g := by
  let K := J.map (algebraMap B (AdicCompletion J B))
  have : IsAdicComplete K (AdicCompletion J B) := AdicCompletion.isAdicComplete_self J hj
  have hm : I.map ((algebraMap B (AdicCompletion J B)).comp a) ≤ K := by
    rw [← Ideal.map_map]
    exact Ideal.map_mono ha
  have he : f.comp (algebraMap A _) = (algebraMap B _).comp a := RingHom.ext hf
  have he' : g.comp (algebraMap A _) = (algebraMap B _).comp a := RingHom.ext hg
  refine AdicCompletion.ringHom_ext (J := K) hi ?_ ?_ (he.trans he'.symm)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, he]
    exact hm
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, he']
    exact hm

/-- Every labelled substitution induces the same map as the corresponding
Taylor substitution after joint completion. -/
theorem taylorEquiv_natural (a : T(D) ⟶ T(E))
    (ha : a.hom.toRingHom = D.pres.localCompletedMap E.pres.toPresentation poly poly f) :
    (taylorEquiv p E).toRingHom.comp (primeMap p f) =
      (primeCompletionMap p a.hom).toRingHom.comp (taylorEquiv p D).toRingHom := by
  obtain ⟨g, hg, hc⟩ := exists_lift p D.setup E.setup f
  let k : Env(D) →+* T(E) := a.hom.toRingHom.comp (taylorEval p D)
  have hk : k (parameter Env(D)) = parameter T(E) :=
    (congrArg a.hom (taylorEval_scalar p D h)).trans (a.hom.commutes _)
  have hm : (primeIdeal p Env(D)).map k ≤ primeIdeal p T(E) := by
    rw [primeIdeal, Ideal.map_span, Set.image_pair, map_natCast, hk]
    exact le_rfl
  refine dense_ring _ _ (Submodule.fg_span (Set.toFinite _)) (Submodule.fg_span (Set.toFinite _))
    k hm _ _ ?_ ?_
  · intro x
    have h₁ := RingHom.congr_fun (lift_complete p D.setup E.setup D.equations.finite
      E.equations.finite f g hg hc) x
    have h₂ : k x = taylorEval p E (g x) := by
      unfold k
      rw [ha]
      exact natural_eval p f g hg hc x
    exact (congrArg (taylorEquiv p E) h₁).trans
      ((taylorEquiv_of p E (g x)).trans (congrArg j(E) h₂.symm))
  · intro x
    exact (congrArg (primeCompletionMap p a.hom) (taylorEquiv_of p D x)).trans
      (AdicCompletion.mapₐ_of _ _ _)

end Masullo.ADII.Scholze.ToricNerve
