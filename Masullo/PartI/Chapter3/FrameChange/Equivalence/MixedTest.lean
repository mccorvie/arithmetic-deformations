module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Formal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Ideal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Transport

/-! Complete, Part I, Chapter 3.

ADII v1 Theorem 9.4.1 and Lemma 9.5.1, pp. 28–32,
Complete I.3.5.6.1 and I.3.5.7.1, pp. 110–115.

The integral test and its endpoints are independent of precision. The
ordinary diagonal is canonical among bounded maps, so every witness of
the completed transport can be tested on this same envelope.
-/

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

/-- Paper: Complete §I.3.5.7 and Lemma I.3.5.7.1, p. 112. For any two frames there
is a single flat universal test, with bounded diagonal maps at every
precision. Over a nonzero completed special fibre the test is faithfully
flat over the p-adic integers and its q-PD ideal is proper. -/
public theorem exists_mixed_diagonal_test (F : ZFrame d R) (G : ZFrame e R) (p : ℕ)
    [Fact p.Prime] :
    ∃ (T : PDTest p) (a b : Ah(R) →+* T.B) (_ : Endpoints T F G a b)
      (s : ℤ_[p] →+* T.B), s.Flat ∧
      (Nontrivial pc(p, R) → s.FaithfullyFlat ∧ T.J ≠ ⊤) ∧
      (∀ (U : PDTest p) (l r : Ah(R) →+* U.B), Endpoints U F G l r →
        ∃! f : T.B →+* U.B, DeltaRing.IsDeltaMap p f ∧ T.J ≤ U.J.comap f ∧
          f.comp a = l ∧ f.comp b = r) ∧
      ∀ m : ℕ, ∃ (g : T.B →+* C(R, m, p)) (k : Bm(R, m) →+* C(R, m, p)),
        g.comp a = r(R, m, p) ∧ g.comp b = r(R, m, p) ∧ k.comp (precMap R m) = r(R, m, p) ∧
        ∀ z, ∃ y, (p : C(R, m, p)) ^ (2 * (m - 1)) * g z = ι(R, m, p) y := by
  let E := mixedTest F G p
  obtain ⟨s, hs⟩ := MixedTest.exists_flat_map E.test
  refine ⟨E.test, E.left, E.right, E.endpoints, s, hs, ?_, E.universal, E.evaluation⟩
  intro hR
  have := E.nontrivial
  refine ⟨MixedTest.padic_faithfullyFlat E.test s, ?_⟩
  obtain ⟨g, _, hg⟩ := E.special_augmentation
  intro htop
  have he := RingHom.mem_ker.mp (hg (show (1 : E.test.B) ∈ E.test.J by rw [htop]; trivial))
  exact one_ne_zero ((map_one g).symm.trans he)

namespace MixedTest

section Compatibility

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

private theorem gen_ext (a : A →+* B) (M : ModuleCat.{0} A) (N : ModuleCat.{0} B)
    {u v : (extendScalars a).obj M ⟶ N} (h : ∀ x, u (gen a M x) = v (gen a M x)) :
    u = v := ExtendScalars.hom_ext h

private theorem push_apply (a : A →+* B) (f : B →+* C) (M : ModuleCat.{0} A)
    (w : (extendScalars a).obj M ⟶ (restrictScalars f).obj ((extendScalars (f.comp a)).obj M))
    (hw : ∀ v, w (gen a M v) = gen (f.comp a) M v) (x : (extendScalars a).obj M) :
    changeScalars (a := a) f rfl M x = w x := by
  have he : push (a := a) f rfl M = w :=
    gen_ext a M _ fun v => (push_gen (a := a) f rfl M v).trans (hw v).symm
  exact congrArg (fun u => u x) he

private theorem push_chain (a : A →+* B) (f : B →+* C) (g : C →+* D)
    {r : A →+* D} {k : B →+* D} (hk : g.comp f = k) (hr : k.comp a = r)
    (M : ModuleCat.{0} A)
    (w : (extendScalars a).obj M ⟶ (restrictScalars f).obj ((extendScalars (f.comp a)).obj M))
    (u : (extendScalars (f.comp a)).obj M ⟶ (restrictScalars g).obj ((extendScalars r).obj M))
    (hw : ∀ v, w (gen a M v) = gen (f.comp a) M v)
    (hu : ∀ v, u (gen (f.comp a) M v) = gen r M v) (x : (extendScalars a).obj M) :
    changeScalars k hr M x = u (w x) := by
  subst k
  have he : push (g.comp f) hr M = w ≫ (restrictScalars f).map u := by
    apply ExtendScalars.hom_ext
    intro v
    exact (push_gen _ hr M v).trans ((congrArg u (hw v)).trans (hu v)).symm
  exact congrArg (fun l => l x) he

private theorem tensor_ext [Algebra A B] (M : ModuleCat.{0} A) (N : ModuleCat.{0} B)
    (v w : ModuleCat.of B (B ⊗[A] M) ⟶ N)
    (he : ∀ x : M, v ((1 : B) ⊗ₜ[A] x) = w ((1 : B) ⊗ₜ[A] x)) : v = w := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, he x]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Compatibility

variable {Φ : QObj F ⥤ QObj G}

private theorem specialize_eq (E : MixedTest F G p)
    (u : (Φ ⋙ QObj.forget G) ⋙ extendScalars E.right ≅ QObj.forget F ⋙ extendScalars E.left)
    (T : PDTest p) (f : E.test.B →+* T.B) (hf : DeltaRing.IsDeltaMap p f)
    (hj : E.test.J ≤ T.J.comap f)
    (c : Endpoints T F G (f.comp E.left) (f.comp E.right))
    (i : Φ ⋙ QObj.forget G ⋙ extendScalars (f.comp E.right) ≅
      QObj.forget F ⋙ extendScalars (f.comp E.left))
    (hi : ∀ X : QObj F, ∃ w : (extendScalars E.left).obj X.M ⟶
          (restrictScalars f).obj ((extendScalars (f.comp E.left)).obj X.M),
        (∀ v, w (gen E.left X.M v) = gen (f.comp E.left) X.M v) ∧
        ∀ v, w (u.hom.app X (gen E.right (Φ.obj X).M v)) =
          i.hom.app X (gen (f.comp E.right) (Φ.obj X).M v)) :
    E.specialize u c = i := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  obtain ⟨w, hw, he⟩ := hi X
  apply gen_ext (f.comp E.right) (Φ.obj X).M ((extendScalars (f.comp E.left)).obj X.M)
  intro v
  exact ((E.specialize_gen u c f hf hj rfl rfl X).1 v).trans
    ((push_apply E.left f X.M w hw _).trans (he v))

private theorem openPush_unique (E : MixedTest F G p) (m : ℕ) (M : ModuleCat.{0} Ah(R))
    (u : QObj.precTensor R m M ⟶
        (restrictScalars (E.openMap m)).obj ((extendScalars r(R, m, p)).obj M))
    (hu : ∀ v, u (QObj.precOf m v) = gen r(R, m, p) M v) : u = E.openPush m M :=
  tensor_ext (B := Bm(R, m)) M _ u (E.openPush m M)
    fun v => (hu v).trans (E.openPush_gen m M v).symm

variable {P : ∀ (m : ℕ) (X : QObj F),
  QObj.precTensor R m (Φ.obj X).M ≃ₗ[Bm(R, m)] QObj.precTensor R m X.M}

/-- A completed transport agrees with the canonical diagonal on any
universal test, regardless of the witnesses used in its definition. -/
public theorem compares_of_mixedTransport (E : MixedTest F G p) (h : MixedTransport F G Φ P) :
    E.Compares Φ P := by
  obtain ⟨i, hi, hd⟩ := h p
  let u := i E.test E.left E.right E.endpoints
  have hn := fun X => (hi E.test E.left E.right E.endpoints X).2.2
  have he (T : PDTest p) (a b : Ah(R) →+* T.B) (c : Endpoints T F G a b) :
      E.specialize (Φ := Φ) u c = i T a b c := by
    obtain ⟨f, ⟨hf, hj, ha, hb⟩, _⟩ := E.universal T a b c
    subst a b
    exact specialize_eq E u T f hf hj c _ fun X => hn X T f hf hj c
  refine ⟨u, ?_, ?_⟩
  · intro X
    obtain ⟨hy, hx, _⟩ := hi E.test E.left E.right E.endpoints X
    constructor
    · intro j v
      rw [he]
      exact hy j _ v
    · intro j v
      rw [he]
      exact hx j _ v
  intro m hm X v
  obtain ⟨T, a, b, c, g, k, ha, hb, hk, ⟨N, hN⟩, hdiag⟩ := hd m hm
  obtain ⟨f, ⟨hf, hj, hl, hr, hg⟩, _⟩ := E.diagonal_factor m T a b c g ha hb hN
  have hke := E.openMap_unique m k hk
  subst a b k
  obtain ⟨w, hw, hw'⟩ := hn X T f hf hj c
  obtain ⟨l, t, hle, hte, heq⟩ := hdiag X
  have he' := E.openPush_unique m X.M t hte
  subst t
  exact (push_chain E.left f g hg (E.diagonal_spec m).1 X.M w l hw hle
    (u.hom.app X (gen E.right (Φ.obj X).M v))).trans
      ((congrArg l (hw' v)).trans (heq v))

/-- Paper: ADII proof of Theorem 9.4.1, pp. 30–32, Complete I.3.5.6.1.
The entire completed transport is equivalent to a single integral
comparison at each prime with universal dilation and overlap identities. -/
public theorem mixedTransport_iff :
    MixedTransport F G Φ P ↔ ∀ (p : ℕ) [Fact p.Prime], (mixedTest F G p).Compares Φ P :=
  ⟨fun h _ _ => compares_of_mixedTransport _ h, fun h =>
    mixedTransport_of_universal fun p _ => ⟨mixedTest F G p, h p⟩⟩

end MixedTest
end Masullo.ADII.Scholze
