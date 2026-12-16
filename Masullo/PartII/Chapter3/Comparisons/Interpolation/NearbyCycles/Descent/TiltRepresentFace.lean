module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRepresentSum

/-! Complete II.3.8.4.1. Identifying each marked coface with the map
on Laurent sections of a completed tensor insertion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)

variable {e : T}

local notation "L" => Sharp.tilt p B e
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
local notation "C(" d "," X ")" =>
  AdicCompletion (Ideal.map (algebraMap R X) (Ideal.span (singleton d : Set R))) X
local notation "j(" d "," X ")" => algebraMap X C(d,X)

open scoped TensorProduct

/-- The parameter acts by this unit on actual sections. -/
@[expose] public def denominator (e : T) (Z : 𝒯) : (Sharp.tilt p B e).obj Z :=
  loc P e Z (parameter P e Z)

/-- A map on the marked powers that omits the specified leg acts
on the bounded numerators by the completion of that insertion. -/
public theorem represents_face {Y Z Z' : 𝒯} [Algebra R (ModP Y.obj.ring p.val)]
    {A' : Type u} [CommRing A'] [Algebra R A'] {n m : ℕ} (d : R)
    (i : ModP Z.obj.ring p.val ≃+* C(d,A)) (k : ModP Z'.obj.ring p.val ≃+* C(d,A'))
    {l : Fin (n+1) → ModP Y.obj.ring p.val →+* A}
    {l' : Fin m → ModP Y.obj.ring p.val →+* A'}
    (hl : RawPower R l) {s : Fin (n+1) → (Y ⟶ Z)} {t : Fin m → (Y ⟶ Z')}
    (hs : ∀ j, i.toRingHom.comp (TiltPair.restrict P (s j)) = (j(d,A)).comp (l j))
    (ht : ∀ j, k.toRingHom.comp (TiltPair.restrict P (t j)) = (j(d,A')).comp (l' j))
    (f : A →ₐ[R] A') (g : Z ⟶ Z') (r : Fin (n+1) → Fin m)
    (hf : ∀ j, f.toRingHom.comp (l j) = l' (r j)) (hg : ∀ j, s j ≫ g = t (r j)) :
    Represents (denominator P e Z) (denominator P e Z') (sectionMap P e Z d i)
      (sectionMap P e Z' d k) (completed d f.toLinearMap) (((L).map g).hom.toAddMonoidHom) := by
  constructor
  · intro w
    change ((L).map g).hom (loc P e Z (coordinates i w)) =
      loc P e Z' (coordinates k (AdicCompletion.map (Ideal.span {d}) f.toLinearMap w))
    rw [loc_natural]
    congr 1
    refine coordinates_slots (Submodule.fg_span_singleton d) f i k _ hl ?_ w
    intro a x
    have h₁ : i.symm (j(d,A) (l a x)) = TiltPair.restrict P (s a) x := by
      apply i.injective
      rw [RingEquiv.apply_symm_apply]
      exact (RingHom.congr_fun (hs a) x).symm
    have h₂ : f (l a x) = l' (r a) x := RingHom.congr_fun (hf a) x
    rw [h₁, ← RingHom.comp_apply, ← restrict_comp, hg, h₂]
    exact RingHom.congr_fun (ht (r a)) x
  · intro q u
    change ((L).map g).hom (u * loc P e Z (parameter P e Z) ^ q) = _
    rw [map_mul, map_pow, loc_natural, restrict_parameter]
    rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
