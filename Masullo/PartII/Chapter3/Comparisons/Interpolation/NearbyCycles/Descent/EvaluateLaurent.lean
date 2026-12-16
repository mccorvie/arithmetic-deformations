module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Evaluate
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.Presentation
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Orbit

/-! Complete II.3.8.4.1. Evaluation on the entire Laurent diagram
commutes with its Frobenius before taking fixed points. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open TauCeti CategoryTheory PrimeComparison
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} {R : CommAlgCat.{u} (T ⧸ P.ideal)}
    {D : RelativeCech p R} (L : RelativeLaurent D e)
    {S : Type u} [CommRing S] [δ : DeltaRing p.val S] (Q : Prism p.val S)
    (φ : Prism.Hom P Q)
    (E : Type u) [CommRing E] [Algebra S E] [IsLocalization (BaseOpen.orbit p (φ e)) E]

private theorem evaluation_loc (a : SimplexCategory) (v : D.rings.obj a →+* S)
    (h : ∀ x, v (algebraMap T (D.rings.obj a) x) = φ x) :
    ∃ w : L.rings.obj a →+* E, ∀ x, w (L.loc a x) = algebraMap S E (v x) := by
  let := (L.loc a).toAlgebra
  have : IsLocalization (Completed.orbit p e (D.rings.obj a)) (L.rings.obj a) := L.localizes a
  have hf : Function.Semiconj φ (DeltaRing.frobenius p.val T)
      (DeltaRing.frobenius p.val S) := φ.map_frobenius
  have hu : Completed.orbit p e (D.rings.obj a) ≤ (BaseOpen.orbit p (φ e)).comap v := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨n, rfl⟩
    exact Submonoid.subset_closure ⟨n, ((h _).trans (hf.iterate_right n e)).symm⟩
  exact ⟨IsLocalization.map E v hu, fun x ↦ IsLocalization.map_eq hu x⟩

private theorem loc_ext (a : SimplexCategory) {g h : L.rings.obj a →+* E}
    (ht : ∀ x, g (L.loc a x) = h (L.loc a x)) : g = h := by
  let := (L.loc a).toAlgebra
  have : IsLocalization (Completed.orbit p e (D.rings.obj a)) (L.rings.obj a) := L.localizes a
  exact IsLocalization.ringHom_ext (S := L.rings.obj a)
    (Completed.orbit p e (D.rings.obj a)) (RingHom.ext ht)

/-- A residue point gives a Frobenius-equivariant map of the Laurent
diagrams whose components lift it and extend the chosen prism map. -/
public theorem evaluate_laurent (hb : Q.IsBounded)
    (f : R →+* (S ⧸ Q.ideal))
    (ho : ∀ x, f (algebraMap (T ⧸ P.ideal) R (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (φ x)) :
    let K := BaseOpen.laurent p Q hb (φ e) E
    ∃ w : L.rings ⟶ K.rings, L.frob ≫ w = w ≫ K.frob ∧
      ∀ a, ∃ v : D.rings.obj a →+* S,
        (∀ x, v (algebraMap T (D.rings.obj a) x) = φ x) ∧
        (∀ r x, (D.point a).mark r = Ideal.Quotient.mk _ x →
          f r = Ideal.Quotient.mk _ (v x)) ∧
        ∀ x, (w.app a).hom (L.loc a x) = algebraMap S E (v x) := by
  obtain ⟨v, h, hd, hr, hn⟩ := evaluate_at P D Q hb φ f ho
  choose w hw using fun a ↦ evaluation_loc P L Q φ E a (v a) (h a)
  let K := BaseOpen.laurent p Q hb (φ e) E
  have nt {a b : SimplexCategory} (θ : a ⟶ b) :
      L.rings.map θ ≫ CommRingCat.ofHom (w b) = CommRingCat.ofHom (w a) ≫ K.rings.map θ := by
    apply CommRingCat.hom_ext
    apply loc_ext P L E a
    intro x
    change w b ((L.rings.map θ).hom (L.loc a x)) = w a (L.loc a x)
    rw [L.natural, hw, hw, hn]
  let W : L.rings ⟶ K.rings := ⟨fun a ↦ CommRingCat.ofHom (w a), fun _ _ θ ↦ nt θ⟩
  refine ⟨W, ?_, fun a ↦ ⟨v a, h a, hr a, hw a⟩⟩
  apply NatTrans.ext
  funext a
  apply CommRingCat.hom_ext
  apply loc_ext P L E a
  intro x
  change w a ((L.frob.app a).hom (L.loc a x)) =
    BaseOpen.frobenius p (φ e) E (w a (L.loc a x))
  rw [L.frob_loc, hw, hw, BaseOpen.frobenius_apply]
  let := (D.point a).delta
  exact congrArg (algebraMap S E) (DeltaRing.map_frobenius (v a) (hd a) x)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
