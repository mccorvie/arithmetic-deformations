module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TermHorizontal

/-! Complete I.3.5.7. Logarithmic partials on a mixed pair at the
ordinary diagonal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)

open CategoryTheory ModuleCat MixedTest QObj
variable (X : QObj F)
  (D : MixedTriple F F G p) (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)
  {m : ℕ} {C : Type} [CommRing C] (k : Bm(R,m) →+* C) (f : B.test.B →+* C)
  (r : Ah(R) →+* C)

local notation "V" => System.single (system p X) H A E
local notation "η" => targetGen X B D H A E
local instance targetRestricted : Module Ah(R) V := Module.compHom V H.a
local notation "ι(" x ")" => (1 : Bm(R,m)) ⊗ₜ[Ah(R)] x

theorem horizontal_terms (j : Fin e)
    (hl : f.comp B.left = r)
    (hp : (LogData.map (finiteLog R m) k).h = f (B.test.q - 1))
    (δ : Derivation ℤ C C)
    (hd : (pairTotal B f k j hp).d = (Tangent.after f δ).d)
    (u : precTensor R m X.M →+ ((extendScalars r).obj X.M))
    (v : Bm(R,m) ⊗[Ah(R)] V →+ ((extendScalars r).obj X.M))
    (hu : ∀ a x, u (a • x) = k a • u x) (hv : ∀ a y, v (a • y) = k a • v y)
    (hx : ∀ x, u ι(x) = gen r X.M x)
    (hy : ∀ y, v ι(y) = moved B.left f hl X.M (η y))
    (T : PrecQConnection G m (Bm(R,m) ⊗[Ah(R)] V))
    (ht : ∀ i b y, T.D i (b ⊗ₜ[Ah(R)] y) =
        precJackson G m i b ⊗ₜ[Ah(R)] y +
          precShift G m i b ⊗ₜ[Ah(R)] (system p X).singleD H A E i y) :
    ∀ x y, u x = v y →
      u (logOp G m j (((precBaseChange F m X).changeFrame G).D j) x) =
        v (logOp G m j (T.D j) y) := by
  let g := moved B.left f hl X.M
  let : Module (reversePair B).test.B ((extendScalars B.left).obj X.M) :=
    inferInstanceAs (Module B.test.B ((extendScalars B.left).obj X.M))
  choose L hL hL' using left_operator X B D H A E
  obtain ⟨J,hJ,hJ'⟩ := right_operator X B D H A E j
  have rule (a x) : totalTerm B g k J L (a • x) =
      δ (f a) • g x + f a • totalTerm B g k J L x := by
    rw [totalTerm_rule B f g k J L (moved_scalar _ _ _ _) hp,hd]
    rfl
  obtain ⟨U,hU⟩ := moved_derivative B.left f hl X.M δ (totalTerm B g k J L) rule
  let l : X.M →+ (extendScalars B.left).obj X.M :=
    ((extendRestrictScalarsAdj B.left).unit.app X.M).hom.toAddMonoidHom
  have h1 (x : X.M) : u ι(x) = g (l x) :=
    (hx x).trans (moved_gen B.left f hl X.M x).symm
  have h2 (a : Ah(R)) (y : V) : η (a • y) = B.right a • η y := by
    refine (targetGen_smul X B D H A E (H.a a) y).trans ?_
    rw [← RingHom.comp_apply,(H.right_spec B).2]
  intro x y he
  have hs := source_ordinary B g k J L l u U X.conn (precBaseChange F m X)
    (precBaseChange_tmul F m X) hu h1 (gen_scalar B.left X.M) hL hJ hU x
  have hr := target_ordinary B g k J L η v U ((system p X).singleConnection H A E)
    T ht hv hy h2 hJ' hL' hU y
  exact hs.symm.trans ((congrArg U he).trans hr)

end Masullo.ADII.Scholze.TaylorCrystal
