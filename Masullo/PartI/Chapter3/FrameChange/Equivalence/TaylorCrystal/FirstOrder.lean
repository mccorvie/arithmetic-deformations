module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InCoordinates
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DiagonalOne
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartNormalization

/-! Complete I.3.5.7. The actual mixed isomorphism in normalized
coordinates is the identity on the ordinary diagonal at order one. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)

private theorem change_agrees {A B U V : Type}
    [CommRing A] [CommRing B] [CommRing U] [CommRing V]
    {a : A →+* B} {b : A →+* U} {c : A →+* V} (t : B →+* U) (k : U →+* V)
    (ht : t.comp a = b) (hk : k.comp b = c) (d : B →+* V)
    (he : k.comp t = d) (hd : d.comp a = c)
    (M : ModuleCat.{0} A) (v : M) (x : (extendScalars a).obj M)
    (hx : changeScalars t ht M x = gen b M v) :
    changeScalars d hd M x = gen c M v := by
  subst d
  rw [changeScalars_comp t k ht hk hd,hx]
  exact push_gen k hk M v

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (X : QObj F) (B : MixedTest F G p)
  (D : MixedTriple F F G p) (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)

/-- A full lattice identification on the single chart, normalized by
the identity on the first ordinary comparison. -/
theorem first_order :
    ∃ f : (system p X).single H A E ≅ (extendScalars H.a).obj X.M,
      ∀ v : X.M,
        changeScalars (B.diagonal 1) (B.diagonal_spec 1).1 X.M
          ((inCoordinates (H.right_spec B).2 (mixedIso X B D H A E) f).hom
            (gen B.right X.M v)) = gen r(R,1,p) X.M v := by
  obtain ⟨t,ht,f,hr,hf⟩ := exists_normalized X B D H A E
  obtain ⟨k,he,hk⟩ := H.diagonal_one_factor B t ht hr
  refine ⟨f,fun v => ?_⟩
  exact change_agrees t k ht hk _ he (B.diagonal_spec 1).1 X.M v _
    (inCoordinates_special (H.right_spec B).2 (mixedIso X B D H A E) f
      (Ideal.Quotient.mk H.T.J) t ht hf v)

end Masullo.ADII.Scholze.TaylorCrystal
