module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Comparison
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Overlap
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! Complete, Part I, Chapter 3.

ADII v1 Theorem 9.4.1 and (9.5.1)–(9.5.2), pp. 28–32.
Complete I.3.5.6.1, second proof, pp. 112–115.
Reduce the completed transport to a single integral comparison per prime
and its identities on the mixed envelope. -/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti CategoryTheory ModuleCat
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
  {F : ZFrame d R} {G : ZFrame e R}

namespace MixedTest

section Scalars

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

private theorem changeScalars_id (a : A →+* B) (M : ModuleCat.{0} A) (x : (extendScalars a).obj M) :
    changeScalars (a := a) (b := a) (RingHom.id B) rfl M x = x := by
  have h : push (a := a) (b := a) (RingHom.id B) rfl M = 𝟙 ((extendScalars a).obj M) := by
    apply ExtendScalars.hom_ext
    exact push_gen _ _ _
  exact congrArg (fun u => u x) h

private theorem tensor_push [Algebra A B] (M : ModuleCat.{0} A) (N : ModuleCat.{0} B)
    (l : M ⟶ (restrictScalars (algebraMap A B)).obj N) :
    ∃ u : ModuleCat.of B (B ⊗[A] M) ⟶ N, ∀ v : M, u ((1 : B) ⊗ₜ[A] v) = l v := by
  let : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : M →ₗ[A] N := l.hom
  exact ⟨ModuleCat.ofHom (f.liftBaseChange B), fun v => f.liftBaseChange_one_tmul B v⟩

private theorem tensor_push_map [Algebra A B] (k : B →+* C) (r : A →+* C)
    (hr : k.comp (algebraMap A B) = r) (M : ModuleCat.{0} A) :
    ∃ u : ModuleCat.of B (B ⊗[A] M) ⟶ (restrictScalars k).obj ((extendScalars r).obj M),
      ∀ v : M, u ((1 : B) ⊗ₜ[A] v) = gen r M v := by
  subst r
  exact tensor_push (B := B) M
    ((restrictScalars k).obj ((extendScalars (k.comp (algebraMap A B))).obj M))
    ((extendRestrictScalarsAdj (k.comp (algebraMap A B))).unit.app M)

end Scalars

private theorem open_push_exists (E : MixedTest F G p) (m : ℕ) (M : ModuleCat.{0} Ah(R)) :
    ∃ u : QObj.precTensor R m M ⟶
        (restrictScalars (E.openMap m)).obj ((extendScalars r(R, m, p)).obj M),
      ∀ v, u (QObj.precOf m v) = gen r(R, m, p) M v :=
  tensor_push_map (E.openMap m) r(R, m, p) (by
    rw [IsScalarTower.algebraMap_eq Ah(R) Am(R, m) Bm(R, m)]
    exact (E.diagonal_spec m).2.2.1) M

/-- Scalar extension of the finite-precision module to the rational overlap. -/
public def openPush (E : MixedTest F G p) (m : ℕ) (M : ModuleCat.{0} Ah(R)) :
    QObj.precTensor R m M ⟶
      (restrictScalars (E.openMap m)).obj ((extendScalars r(R, m, p)).obj M) :=
  (open_push_exists E m M).choose

/-- The finite-precision generator maps to the corresponding overlap generator. -/
public theorem openPush_gen (E : MixedTest F G p) (m : ℕ) (M : ModuleCat.{0} Ah(R)) (v : M) :
    E.openPush m M (QObj.precOf m v) = gen r(R, m, p) M v :=
  (open_push_exists E m M).choose_spec v

variable {Φ : QObj F ⥤ QObj G}

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Data to check at one prime. There is
one integral comparison on the universal test, subject to two dilation
identities there and equality with P on its canonical ordinary diagonals. -/
@[expose] public def Compares (E : MixedTest F G p) (Φ : QObj F ⥤ QObj G)
    (P : ∀ (m : ℕ) (X : QObj F),
      QObj.precTensor R m (Φ.obj X).M ≃ₗ[Bm(R, m)] QObj.precTensor R m X.M) : Prop :=
  ∃ u : (Φ ⋙ QObj.forget G) ⋙ extendScalars E.right ≅ QObj.forget F ⋙ extendScalars E.left,
    E.Dilation u ∧ ∀ m : ℕ, 0 < m → ∀ (X : QObj F) (v : (Φ.obj X).M),
      changeScalars (E.diagonal m) (E.diagonal_spec m).1 X.M
        (u.hom.app X (gen E.right (Φ.obj X).M v)) =
      E.openPush m X.M (P m X (QObj.precOf m v))

/-- Paper: Complete proof of Theorem I.3.5.6.1, p. 110. One integral comparison
per prime suffices for the full completed transport in Sec9h. -/
public theorem mixedTransport_of_universal
    {P : ∀ (m : ℕ) (X : QObj F),
      QObj.precTensor R m (Φ.obj X).M ≃ₗ[Bm(R, m)] QObj.precTensor R m X.M}
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ E : MixedTest F G p, E.Compares Φ P) :
    MixedTransport F G Φ P := by
  intro p hp
  obtain ⟨E, u, hd, ho⟩ := h p
  refine ⟨fun _ _ _ c => E.specialize u c, ?_, ?_⟩
  · intro T a b c X
    obtain ⟨hy, hx⟩ := E.specialize_dilation hd c X
    refine ⟨hy, hx, ?_⟩
    intro U f hf hj c'
    exact ⟨push (a := a) f rfl X.M, push_gen f rfl X.M,
      fun v => ((E.specialize_change u c c' f hf hj rfl rfl X).1 v).symm⟩
  intro m hm L C ι r
  obtain ⟨ha, hb, hk, hbound⟩ := E.diagonal_spec m
  refine ⟨E.test, E.left, E.right, E.endpoints, E.diagonal m, E.openMap m,
    ha, hb, hk, ⟨_, hbound⟩, ?_⟩
  intro X M
  refine ⟨push _ ha X.M, E.openPush m X.M, push_gen _ ha X.M, E.openPush_gen m X.M, ?_⟩
  intro v
  have he := (E.specialize_gen u E.endpoints (RingHom.id _) ⟨fun _ => rfl⟩ le_rfl rfl rfl X).1 v
  have he' := he.trans (changeScalars_id E.left X.M _)
  exact (congrArg (changeScalars (E.diagonal m) ha X.M) he').trans (ho m hm X v)

end MixedTest
end Masullo.ADII.Scholze
