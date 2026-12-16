module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FirstOrder

/-! Complete I.3.5.7. Ordinary local comparison at every precision,
with a single choice of coordinates giving the identity at order one. -/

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

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (X : QObj F) (B : MixedTest F G p)
  (D : MixedTriple F F G p) (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)

/-- The ordinary automorphism in a fixed choice of coordinates. -/
@[expose] def ordinary (f : (system p X).single H A E ≅ (extendScalars H.a).obj X.M)
    (m : ℕ) : (extendScalars r(R,m,p)).obj X.M ≅ (extendScalars r(R,m,p)).obj X.M :=
  evaluate (B.diagonal m) (B.diagonal_spec m).1 (B.diagonal_spec m).2.1
    (inCoordinates (H.right_spec B).2 (mixedIso X B D H A E) f)

/-- The normalization is an identity of isomorphisms, also giving
the normalization for transport in the reverse direction. -/
theorem ordinary_one :
    ∃ f : (system p X).single H A E ≅ (extendScalars H.a).obj X.M,
      ordinary X B D H A E f 1 = Iso.refl _ := by
  obtain ⟨f,hf⟩ := first_order X B D H A E
  refine ⟨f, Iso.ext (ExtendScalars.hom_ext fun v => ?_)⟩
  exact (evaluate_gen _ (B.diagonal_spec 1).1 (B.diagonal_spec 1).2.1
    (inCoordinates (H.right_spec B).2 (mixedIso X B D H A E) f) v).trans (hf v)

end Masullo.ADII.Scholze.TaylorCrystal
