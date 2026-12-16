module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRepresentFace

/-! Complete II.3.8.4.1. Comparison of the entire alternating
differential on a pair of consecutive marked powers. -/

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

/-- Alternating differential induced by the given family of marked
arrows on the Laurent sections of the actual prism tests. -/
@[expose] public def alternating (e : T) {Z Z' : 𝒯} {n : ℕ}
    (g : Fin n → (Z ⟶ Z')) : (Sharp.tilt p B e).obj Z →+ (Sharp.tilt p B e).obj Z' :=
  ∑ a, (-1 : ℤ) ^ a.val • (((Sharp.tilt p B e).map (g a)).hom.toAddMonoidHom)

/-- Any family of marked morphisms omitting the indicated slots
induces the completed alternating operator on numerators. -/
public theorem represents_alternating {Y Z Z' : 𝒯} [Algebra R (ModP Y.obj.ring p.val)]
    {n : ℕ} (d : R)
    (i : ModP Z.obj.ring p.val ≃+* C(d,A))
    (k : ModP Z'.obj.ring p.val ≃+* C(d,A ⊗[R] ModP Y.obj.ring p.val))
    {l : Fin (n+1) → ModP Y.obj.ring p.val →+* A}
    (hl : RawPower R l) {s : Fin (n+1) → (Y ⟶ Z)} {t : Fin (n+2) → (Y ⟶ Z')}
    (hs : ∀ j, i.toRingHom.comp (TiltPair.restrict P (s j)) = (j(d,A)).comp (l j))
    (ht : ∀ j, k.toRingHom.comp (TiltPair.restrict P (t j)) =
      (j(d,A ⊗[R] ModP Y.obj.ring p.val)).comp (consLeg R l j))
    {H : Fin (n+2) → A →ₐ[R] (A ⊗[R] ModP Y.obj.ring p.val)} (hH : OrderedFaces l H)
    (g : Fin (n+2) → (Z ⟶ Z')) (hg : ∀ a j, s j ≫ g a = t (a.succAbove j)) :
    Represents (denominator P e Z) (denominator P e Z') (sectionMap P e Z d i)
      (sectionMap P e Z' d k) (completed d (faceSum H)) (alternating P e g) :=
  represents_sum _ _ H (fun a ↦ ((L).map (g a)).hom.toAddMonoidHom) fun a ↦
    represents_face P d i k hl hs ht (H a) (g a) a.succAbove (hH a) (hg a)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
