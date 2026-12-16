module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcDetect
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRoots

/-! Complete II.3.8.4.1. Any sharp model agrees with the first coordinate of
the compatible system on the generic fibre, and hence detects zero. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
universe u

open TauCeti Perfection PrismTilt

variable {p : ℕ} [Fact p.Prime] {T : Type u} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation)
local notation "B" => T ⧸ P.ideal
local notation "W" => Localization.Away (p : B)
local notation "q" => Ideal.Quotient.mk P.ideal
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : T)})
local notation "S" => Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p T)^[n] D.gen))

variable {E : Type u} [CommRing E] [Algebra T E] [IsLocalization (Submonoid.closure (Set.range
      (fun n : ℕ => (DeltaRing.frobenius p T)^[n] D.gen))) E]
    {V : Type u} [CommRing V] {j : (T ⧸ P.ideal) →+* V}

private theorem identify [Fact (¬ IsUnit (p : B))]
    (hb : P.IsBounded) (hp : Function.Bijective (DeltaRing.frobenius p T))
    (X : Sharp.Model p (q) j E) (w : W ≃+* V) (hw : ∀ b, w (algebraMap (B) (W) b) = j b) :
    let i := (laurent P D hp E).toMulEquiv.trans (genericRootsWithTorsion P D hb hp)
    X.generic = w.toMonoidHom.comp ((coeffMonoidHom (W) p 0).comp i.toMonoidHom) := by
  let := X.complete
  have := X.perfect
  have hi : X.integral = PreTilt.untilt.comp (equiv P D hp).toMonoidHom := by
    apply Sharp.unique_lift p
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (X.reduce x).trans ((PreTilt.mk_untilt_eq_coeff_zero _).trans
      (coeff_equiv P D hp x)).symm
  apply Sharp.localized_ext S
  intro x
  rw [X.extend, hi]
  change j (PreTilt.untilt (equiv P D hp (π x))) =
    w (coeffMonoidHom (W) p 0 (genericRootsWithTorsion P D hb hp
      (laurent P D hp E (Ideal.Quotient.mk _ (algebraMap T E x)))))
  rw [laurent_apply, genericRootsWithTorsion_zero, hw]

include D in
/-- Sharp detects the zero section on the Laurent reduction of a perfect
prism. This also holds after completing the residue before localization. -/
public theorem sharp_zero (hb : P.IsBounded) (hp : Function.Bijective (DeltaRing.frobenius p T))
    (X : Sharp.Model p (q) j E) (w : W ≃+* V) (hw : ∀ b, w (algebraMap (B) (W) b) = j b)
    (x : ModP E p) : X.generic x = 0 ↔ x = 0 := by
  let := X.complete
  rcases subsingleton_or_nontrivial (B) with h | h
  · have ht : Subsingleton T := by
      refine not_nontrivial_iff_subsingleton.mp fun hT ↦ ?_
      apply D.not_isUnit
      have htop : (1 : T) ∈ P.ideal := Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _)
      rw [D.ideal_eq, Ideal.mem_span_singleton] at htop
      exact isUnit_of_dvd_one htop
    have hsub {A C : Type u} [CommRing A] [CommRing C] [Subsingleton A] (f : A →+* C) :
        Subsingleton C := subsingleton_of_zero_eq_one
      ((map_zero f).symm.trans ((congrArg f (Subsingleton.elim 0 1)).trans (map_one f)))
    have hv := @hsub _ _ _ _ h j
    have he := @hsub _ _ _ _ ht ((Ideal.Quotient.mk (Ideal.span {(p : E)})).comp (algebraMap T E))
    exact iff_of_true (@Subsingleton.elim _ hv _ _) (@Subsingleton.elim _ he _ _)
  · have : Fact (¬ IsUnit (p : B)) := ⟨PrismTilt.nonunit P⟩
    have : IsReduced (W) := reduced (root_closed_image P D hp (W))
      (fun _ hz ↦ kernel_killed P D hp hz)
    let i := (laurent P D hp E).toMulEquiv.trans (genericRootsWithTorsion P D hb hp)
    rw [identify P D hb hp X w hw]
    change w (coeffMonoidHom (W) p 0 (i x)) = 0 ↔ x = 0
    rw [map_eq_zero_iff w w.injective]
    exact roots_zero i x


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
