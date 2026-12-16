module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Complete II.3.8.4.1. Functoriality of the punctured completion.
The level maps follow the construction used in Relative.MixedDiagonal. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed

private theorem adic_factor {R : Type*} [CommRing R] (J : Ideal R) {m n : ℕ} (hmn : m ≤ n)
    (x : AdicCompletion J R) :
    Ideal.Quotient.factorPow J hmn (AdicCompletion.evalₐ J n x) = AdicCompletion.evalₐ J m x := by
  induction x using AdicCompletion.induction_on with
  | _ x =>
    simpa only [AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk] using
      AdicCompletion.Ideal.mk_eq_mk J hmn x

private theorem adicMap_pow {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    (s : R →+* T) (hs : J.map s ≤ H) (n : ℕ) : J ^ n ≤ (H ^ n).comap s := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono hs n

private theorem adicMap_compat {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    (s : R →+* T) (hs : J.map s ≤ H) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow H hmn).comp
      ((Ideal.quotientMap _ s (adicMap_pow s hs n)).comp (AdicCompletion.evalₐ J n).toRingHom) =
    (Ideal.quotientMap _ s (adicMap_pow s hs m)).comp (AdicCompletion.evalₐ J m).toRingHom := by
  ext x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)
  have hb := adic_factor J hmn x
  rw [← ha, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk] at hb
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← ha, ← hb,
    Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]

private def adicMap {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    (s : R →+* T) (hs : J.map s ≤ H) : AdicCompletion J R →+* AdicCompletion H T :=
  AdicCompletion.liftRingHom H
    (fun n => (Ideal.quotientMap _ s (adicMap_pow s hs n)).comp (AdicCompletion.evalₐ J n).toRingHom)
    (adicMap_compat s hs)

private theorem adicMap_eval {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    (s : R →+* T) (hs : J.map s ≤ H) (n : ℕ) (x : AdicCompletion J R) :
    AdicCompletion.evalₐ H n (adicMap s hs x) =
      Ideal.quotientMap (H ^ n) s (adicMap_pow s hs n) (AdicCompletion.evalₐ J n x) :=
  AdicCompletion.evalₐ_liftRingHom H _ (adicMap_compat s hs) n x

private theorem adicMap_of {R T : Type*} [CommRing R] [CommRing T] {J : Ideal R} {H : Ideal T}
    (s : R →+* T) (hs : J.map s ≤ H) (x : R) :
    adicMap s hs (AdicCompletion.of J R x) = AdicCompletion.of H T (s x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [adicMap_eval, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {t : R} {s : S} {r : T}

local notation:max "I" a:arg => Ideal.span (singleton a)


private theorem maps {f : R →+* S} (h : f t = s) :
    (I t).map f ≤ I s := by rw [Ideal.map_span, Set.image_singleton, h]

private theorem adic_id (h : RingHom.id R t = t) (x : AdicCompletion (I t) R) :
    adicMap (RingHom.id R) (maps h) x = x := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [adicMap_eval]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (I t) n x)
  rw [← ha, Ideal.quotientMap_mk]
  rfl

private theorem adic_comp {f : R →+* S} {g : S →+* T} (hf : f t = s) (hg : g s = r)
    (h : g.comp f t = r) (x : AdicCompletion (I t) R) :
    adicMap (g.comp f) (maps h) x = adicMap g (maps hg) (adicMap f (maps hf) x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [adicMap_eval, adicMap_eval, adicMap_eval]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (I t) n x)
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  rfl

/-- The t-adic completion with t inverted. -/
@[expose] public def puncture (t : R) : CommRingCat :=
  CommRingCat.of (Localization.Away (algebraMap R (AdicCompletion (I t) R) t))

/-- The induced morphism of completions. -/
public def adicHom (f : R →+* S) (h : f t = s) :
    AdicCompletion (I t) R →+* AdicCompletion (I s) S :=
  adicMap f (maps h)

/-- Evaluation on the dense subring. -/
public theorem adicHom_of (f : R →+* S) (h : f t = s) (x : R) :
    adicHom f h (algebraMap R (AdicCompletion (I t) R) x) =
    algebraMap S (AdicCompletion (I s) S) (f x) :=
  adicMap_of f (maps h) x

local notation:max "C(" A "," a ")" => AdicCompletion (I a) A
local notation:max "p₀(" A "," a ")" => algebraMap A (C(A,a)) a
local notation:max "L(" A "," a ")" => Localization.Away (p₀(A,a))
local notation:max "j(" A "," a ")" => algebraMap (C(A,a)) (L(A,a))

/-- The canonical map from the original ring to the punctured completion. -/
@[expose] public def into (t : R) : R →+* L(R,t) :=
  (j(R,t)).comp (algebraMap R (C(R,t)))

/-- The parameter becomes a unit. -/
public theorem unit_into (t : R) : IsUnit (into t t) :=
  IsLocalization.Away.algebraMap_isUnit (S := L(R,t)) (p₀(R,t))

private theorem local_unit (f : R →+* S) (hf : f t = s) :
    IsUnit (((j(S,s)).comp (adicHom f hf)) (p₀(R,t))) := by
  rw [RingHom.comp_apply, adicHom_of, hf]
  exact unit_into s

/-- The induced map on the punctured completions. -/
public def punctureMap (f : R →+* S) (hf : f t = s) : L(R,t) →+* L(S,s) :=
  IsLocalization.Away.lift (S := L(R,t)) (p₀(R,t)) (local_unit f hf)

/-- On the completed ring, the puncture map is induced by the completion map. -/
public theorem punctureMap_apply (f : R →+* S) (h : f t = s) (x : C(R,t)) :
    punctureMap f h (j(R,t) x) = j(S,s) (adicHom f h x) :=
  IsLocalization.Away.lift_eq (S := L(R,t)) (p₀(R,t)) (local_unit f h) _

/-- Naturality of the map from the original ring. -/
public theorem punctureMap_into (f : R →+* S) (h : f t = s) (x : R) :
    punctureMap f h (into t x) = into s (f x) := by
  rw [into, RingHom.comp_apply, punctureMap_apply, adicHom_of]
  rfl

/-- Preservation of identities. -/
public theorem punctureMap_id (t : R) (h : RingHom.id R t = t) :
    punctureMap (RingHom.id R) h = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (S := L(R,t)) (Submonoid.powers (p₀(R,t))) (RingHom.ext fun x => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, punctureMap_apply, RingHom.id_apply]
  exact congrArg (j(R,t)) (adic_id h x)

/-- Preservation of composition. -/
public theorem punctureMap_comp {f : R →+* S} {g : S →+* T} (hf : f t = s) (hg : g s = r)
    (h : g.comp f t = r) : punctureMap (g.comp f) h = (punctureMap g hg).comp (punctureMap f hf) := by
  refine IsLocalization.ringHom_ext (S := L(R,t)) (Submonoid.powers (p₀(R,t))) (RingHom.ext fun x => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, punctureMap_apply,
    punctureMap_apply, punctureMap_apply]
  exact congrArg (j(T,r)) (adic_comp hf hg h x)

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
