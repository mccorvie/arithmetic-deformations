module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairDilation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PlaceNatural
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Overlap

/-! Complete I.3.5.7. Interchanging the two frames on the universal mixed test exchanges the two shifts and preserves the ordinary diagonal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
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
local notation "u(" R ")" => algebraMap S Ah(R) h

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))


variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)

theorem flip_pair {T : PDTest p} {a b : Ah(R) →+* T.B}
    (c : Endpoints T F G a b) : Endpoints T G F b a :=
  ⟨c.second,c.first,fun x => by rw [← neg_sub]; exact neg_mem (c.agree x),c.y,c.x⟩

/-- The same universal test with the order of its two charts reversed. -/
@[expose] def exchange : MixedTest G F p where
  test := B.test
  left := B.right
  right := B.left
  endpoints := flip_pair B.endpoints
  generated := fun D hb ha => B.generated D ha hb
  universal U a b c := by
    obtain ⟨f,⟨hd,hj,hl,hr⟩,hu⟩ := B.universal U b a (flip_pair c)
    exact ⟨f,⟨hd,hj,hr,hl⟩,fun g h => hu g ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩⟩

theorem exchange_sigma (i : Fin d) : sigma (exchange B) i = (leftShift B i).map :=
  (B.universal B.test _ _ (shift_left B.endpoints i)).unique
    ⟨sigma_delta (exchange B) i,(rightShift (exchange B) i).ideal,
      sigma_right (exchange B) i,sigma_left (exchange B) i⟩
    ⟨(leftShift B i).delta,(leftShift B i).ideal,leftShift_left B i,leftShift_right B i⟩

theorem exchange_diagonal (m : ℕ) : (exchange B).diagonal m = B.diagonal m :=
  B.diagonal_unique m _ ((exchange B).diagonal_spec m).2.1 ((exchange B).diagonal_spec m).1
    ((exchange B).diagonal_spec m).2.2.2

theorem overlap_independent (D : MixedTriple F F G p) (D' : MixedTriple G G F p)
    (m : ℕ) (M : ModuleCat.{0} Ah(R)) (x : QObj.precTensor R m M) :
    D.overlap m M x = D'.overlap m M x := by
  unfold MixedTriple.overlap
  rw [D.openAlg_unique m (D'.openAlg m)]

end Masullo.ADII.Scholze.TaylorCrystal
