module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Cech
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PrismLift

/-! Complete II.3.8.4.1. Evaluation of the original relative diagram
at a marked point over a map of prisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open TauCeti CategoryTheory PrimeComparison CrystallinePullback
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}

/-- Choose a single lift for each generator and repeat it at every
vertex. The resulting evaluations commute with every simplex map. -/
public theorem evaluate_mark (D : RelativeCech p R) {C : CommAlgCat.{u} T}
    (Z : RelativeMark p R C) :
    ∃ f : D.rings ⟶ (Functor.const SimplexCategory).obj C,
      ∀ a, Respects (D.point a) Z (f.app a) := by
  choose w hw using fun i : D.generators ↦ Ideal.Quotient.mk_surjective (Z.mark i.val)
  have hu (a : SimplexCategory) :=
    D.universal a C Z (fun i ↦ w i.2) (fun i ↦ hw i.2)
  choose f hf using fun a ↦ (hu a).exists
  have h (a : SimplexCategory) : Respects (D.point a) Z (f a) :=
    ⟨(hf a).1, (hf a).2.2⟩
  refine ⟨⟨f, ?_⟩, h⟩
  intro a b θ
  change D.rings.map θ ≫ f b = f a ≫ 𝟙 C
  rw [Category.comp_id]
  have he := (simplex_respects D θ).comp (h b)
  refine (hu a).unique ⟨he.1, fun i ↦ ?_, he.2⟩ (hf a)
  exact (congrArg (f b).hom (D.substitution θ i)).trans ((hf b).2.1 _)

/-- At a residue point of a bounded prism over P, the relative diagram
can be evaluated compatibly with δ, the base map, and the whole residue point. -/
public theorem evaluate_at (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)}
    (D : RelativeCech p R) {S : Type u} [CommRing S] [δ : DeltaRing p.val S]
    (Q : Prism p.val S) (hb : Q.IsBounded) (φ : Prism.Hom P Q)
    (f : R →+* (S ⧸ Q.ideal))
    (ho : ∀ x, f (algebraMap (T ⧸ P.ideal) R (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (φ x)) :
    ∃ v : ∀ a, D.rings.obj a →+* S,
      (∀ a x, v a (algebraMap T (D.rings.obj a) x) = φ x) ∧
      (∀ a x, v a ((D.point a).delta.delta x) = δ.delta (v a x)) ∧
      (∀ a r x, (D.point a).mark r = Ideal.Quotient.mk _ x →
        f r = Ideal.Quotient.mk _ (v a x)) ∧
      ∀ ⦃a b⦄ (θ : a ⟶ b) (x : D.rings.obj a), v b ((D.rings.map θ).hom x) = v a x := by
  let := φ.toRingHom.toAlgebra
  let C := CommAlgCat.of T S
  have hi : Q.ideal = P.ideal.map (algebraMap T S) := φ.map_ideal_eq.symm
  let j := Ideal.quotEquivOfEq hi
  let Z : RelativeMark p R C :=
    { delta := δ
      prism := Q
      bounded := hb
      ideal_eq := hi
      delta_base := fun t ↦ (φ.map_delta t).symm
      mark := j.toRingHom.comp f
      over_base := by
        intro t
        rw [RingHom.comp_apply, ho]
        exact Ideal.quotEquivOfEq_mk hi _ }
  obtain ⟨v, hv⟩ := evaluate_mark D Z
  refine ⟨fun a ↦ (v.app a).hom.toRingHom, fun a x ↦ (v.app a).hom.commutes x,
    fun a ↦ (hv a).1, fun a r x hx ↦ j.injective ?_, ?_⟩
  · rw [show j = _ from (rfl : j = Ideal.quotEquivOfEq hi), Ideal.quotEquivOfEq_mk]
    exact (hv a).2 r x hx
  · intro a b θ x
    exact congrArg (fun k : D.rings.obj a ⟶ C ↦ k.hom x) (v.naturality θ)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
