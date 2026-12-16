module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogHorizontal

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
local notation "ι(" x ")" => (1 : Bm(R,m)) ⊗ₜ[Ah(R)] x

theorem jackson_gen (j : Fin e)
    (hl : f.comp B.left = r)
    (hp : (LogData.map (finiteLog R m) k).h = f (B.test.q - 1))
    (δ : Derivation ℤ C C)
    (hd : (pairTotal B f k j hp).d = (Tangent.after f δ).d)
    (u : precTensor R m X.M →+ ((extendScalars r).obj X.M))
    (hu : ∀ a x, u (a • x) = k a • u x)
    (hx : ∀ x, u ι(x) = gen r X.M x)
    (hr : f.comp B.right = r) (hk : k.comp (precMap R m) = r)
    (x : precTensor R m X.M) (y : V)
    (he : u x = moved B.left f hl X.M (η y)) :
    u (((precBaseChange F m X).changeFrame G).D j x) =
      moved B.left f hl X.M (η ((system p X).singleD H A E j y)) := by
  let : Module Ah(R) V := Module.compHom V H.a
  let g := moved B.left f hl X.M
  have hη (a : Ah(R)) (z : V) : g (η (a • z)) = k (precMap R m a) • g (η z) := by
    have h : η (a • z) = B.right a • η z := by
      refine (targetGen_smul X B D H A E (H.a a) z).trans ?_
      rw [← RingHom.comp_apply,(H.right_spec B).2]
    have heq : f (B.right a) = k (precMap R m a) := RingHom.congr_fun (hr.trans hk.symm) a
    rw [h,moved_scalar,heq]
  obtain ⟨v,hg,hv⟩ := tensor_family (A := Ah(R)) k (g.comp η) hη
  let Y := (system p X).singleConnection H A E
  obtain ⟨T,hT⟩ := prec_connection G m Y
  have hlog := horizontal_terms B X D H A E k f r j hl hp δ hd u v hu hv hx hg T hT
  have hh := jackson_relation G k u v hu hv ((precBaseChange F m X).changeFrame G)
    T j hlog x ι(y) (he.trans (hg y).symm)
  rw [precision_gen G Y T hT j,hg] at hh
  exact hh

end Masullo.ADII.Scholze.TaylorCrystal
