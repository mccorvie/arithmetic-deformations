module

public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition
import Mathlib.Algebra.Ring.Shrink
import TauCeti.RingTheory.AdicCompletion.Principal

/-! Complete, Part I, Chapter 3.

ADII v1 §9.5, p. 29, Complete I.3.5.7, p. 111. The mixed coproduct.

We use a presentation by operations and relations. Start with both lifts, use
the same q in both, and adjoin δ, the divided powers of elements of the diagonal
ideal, and convergent series in p and q − 1. Identify expressions equal on all
complete tests with the prescribed endpoints. This saturates the relations for
both p and [p]q. The diagonal ideal is tested in the same family. Factoring
tails *in the generated ring* proves completeness for its own adic filtration.
-/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti Finset
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

/-- Generation by the two legs under ring operations, δ, q-divided powers
on the ideal, and adic limits. This gives an induction principle for evaluating
the completed envelope even in targets that do not carry a δ-structure. -/
@[expose] public def PDTest.GeneratedBy {A : Type} [CommRing A] (T : PDTest p)
    (a b : A →+* T.B) : Prop :=
  ∀ D : Subring T.B, (∀ x, a x ∈ D) → (∀ x, b x ∈ D) →
    (∀ x ∈ D, DeltaRing.delta p x ∈ D) →
    (∀ x ∈ D, x ∈ T.J → QCrys.gamma p T.q x ∈ D) →
    (∀ x, (∀ n : ℕ, ∃ y ∈ D, x - y ∈ Ideal.span {(p : T.B), T.q - 1} ^ n) → x ∈ D) →
    ∀ x, x ∈ D

/-- Paper: Complete §I.3.5.7. The completed mixed envelope represents pairs of
toric endpoints agreeing modulo the closed q-PD ideal. -/
public structure MixedTest (F : ZFrame d R) (G : ZFrame e R) (p : ℕ) [Fact p.Prime] where
  /-- The integral test. -/
  test : PDTest p
  /-- The structural map from the first lift. -/
  left : Ah(R) →+* test.B
  /-- The structural map from the second lift. -/
  right : Ah(R) →+* test.B
  /-- Toric coordinates on each lift and agreement along the diagonal. -/
  endpoints : Endpoints test F G left right
  /-- Generation by the two lifts. -/
  generated : test.GeneratedBy left right
  /-- Initiality among complete tests with these two endpoints. -/
  universal : ∀ (U : PDTest p) (a b : Ah(R) →+* U.B), Endpoints U F G a b →
    ∃! f : test.B →+* U.B, DeltaRing.IsDeltaMap p f ∧ test.J ≤ U.J.comap f ∧
      f.comp left = a ∧ f.comp right = b

namespace MixedTest

section Series

variable {B : Type} [CommRing B]

private theorem separated {I : Ideal B} [IsHausdorff I B] {x y : B}
    (hxy : ∀ n : ℕ, x - y ∈ I ^ n) : x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hxy

private theorem series_exists {I : Ideal B} [IsAdicComplete I B] {r : B}
    (hr : r ∈ I) (c : ℕ → B) :
    ∃ z : B, ∀ n : ℕ, (∑ j ∈ range n, r ^ j * c j) - z ∈ I ^ n := by
  obtain ⟨z, hz⟩ := IsAdicComplete.exists_smodEq_sum_range hr c
  refine ⟨z, fun n => Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).mpr hr) n ?_⟩
  simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hz n

private def series {I : Ideal B} [IsAdicComplete I B] {r : B} (hr : r ∈ I) (c : ℕ → B) : B :=
  (series_exists hr c).choose

private theorem series_split {I : Ideal B} [IsAdicComplete I B] {r : B} (hr : r ∈ I)
    (c : ℕ → B) (n : ℕ) :
    series hr c = (∑ j ∈ range n, r ^ j * c j) + r ^ n * series hr (fun j => c (n+j)) := by
  apply separated (I := I)
  intro m
  have h₁ := Ideal.pow_le_pow_right (Nat.le_add_left m n)
    ((series_exists hr c).choose_spec (n + m))
  have h₂ := (I ^ m).mul_mem_left (r ^ n)
    ((series_exists hr (fun j => c (n + j))).choose_spec m)
  rw [sum_range_add] at h₁
  simp only [pow_add, mul_assoc, ← mul_sum] at h₁
  convert (I ^ m).sub_mem h₂ h₁ using 1
  unfold series
  ring

/-- It suffices to sum series for each generator separately. -/
private theorem pair_precomplete (x y : B)
    (hs : ∀ r : B, r = x ∨ r = y → ∀ c : ℕ → B,
      ∃ z : B, ∀ n : ℕ, (∑ j ∈ range n, r ^ j * c j) - z ∈ Ideal.span {x, y} ^ n) :
    IsPrecomplete (Ideal.span {x, y}) B := by
  let I := Ideal.span {x, y}
  refine ⟨fun f hf => ?_⟩
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
  let g (n : ℕ) := f (n + n)
  have hd (n : ℕ) : ∃ a b : B, g (n+1) - g n = x ^ n * a + y ^ n * b := by
    have hm : g (n+1) - g n ∈ I ^ (n + n) :=
      (neg_mem_iff.mp (by rw [neg_sub]; exact hf (by omega)))
    have hle : I ^ (n+n) ≤ Ideal.span {x ^ n} ⊔ Ideal.span {y ^ n} := by
      rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, show I =
        Ideal.span {x} ⊔ Ideal.span {y} from Ideal.span_insert _ _]
      exact Ideal.sup_pow_add_le_pow_sup_pow
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hle hm)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact ⟨a, b, huv.symm⟩
  choose a b hab using hd
  obtain ⟨u, hu⟩ := hs x (.inl rfl) a
  obtain ⟨v, hv⟩ := hs y (.inr rfl) b
  refine ⟨g 0 + (u+v), fun n => ?_⟩
  have h₁ := (I ^ n).add_mem (hu n) (hv n)
  have htel : (∑ i ∈ range n, (x ^ i * a i + y ^ i * b i)) = g n - g 0 := by
    rw [← sum_range_sub g n]
    exact sum_congr rfl fun i _ => (hab i).symm
  rw [sub_add_sub_comm, ← sum_add_distrib, htel] at h₁
  have h₂ : f n - g n ∈ I ^ n := hf (Nat.le_add_right n n)
  convert (I ^ n).add_mem h₂ h₁ using 1
  abel

end Series


/-- The operations generating the envelope. The two series sum in p and in h. -/
private inductive Word (A : Type) where
  | first (x : A)
  | second (x : A)
  | add (x y : Word A)
  | mul (x y : Word A)
  | neg (x : Word A)
  | delta (x : Word A)
  | divided (x : Word A)
  | limit (s : Bool) (x : ℕ → Word A)

private def scalar (p : ℕ) {B : Type} [CommRing B] (q : B) (s : Bool) : B :=
  cond s (p : B) (q - 1)

private theorem scalar_mem {B : Type} [CommRing B] (p : ℕ) (q : B) (s : Bool) :
    scalar p q s ∈ Ideal.span {(p : B), q - 1} := by
  cases s
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · exact Ideal.subset_span (Set.mem_insert _ _)

private theorem map_scalar {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    (p : ℕ) (q : B) (s : Bool) : f (scalar p q s) = scalar p (f q) s := by
  cases s <;> simp only [scalar, Bool.cond_true, Bool.cond_false, map_natCast, map_sub, map_one]

private def testSeries (T : PDTest p) (s : Bool) (c : ℕ → T.B) : T.B :=
  have := T.complete
  series (scalar_mem p T.q s) c

section Presentation

variable {A : Type} [CommRing A] {ι : Type 1} (T : ι → PDTest p)
  (a b : ∀ i, A →+* (T i).B)

/-- Only divide elements mapping into every test ideal. -/
private def divided (x : ∀ i, (T i).B) : ∀ i, (T i).B := by
  classical
  exact if ∀ i, x i ∈ (T i).J then fun i => QCrys.gamma p (T i).q (x i) else 0

private def read : Word A → ∀ i, (T i).B
  | .first x => fun i => a i x
  | .second x => fun i => b i x
  | .add x y => read x + read y
  | .mul x y => read x * read y
  | .neg x => -read x
  | .delta x => fun i => DeltaRing.delta p (read x i)
  | .divided x => divided T (read x)
  | .limit s x => fun i => testSeries (T i) s (fun j => read (x j) i)

/-- A small copy of the image of the joint evaluation, with separating projections. -/
private structure Model where
  B : Type
  [ring : CommRing B]
  proj : ∀ i, B →+* (T i).B
  ext : ∀ {x y : B}, (∀ i, proj i x = proj i y) → x = y
  rep : Word A → B
  onto : Function.Surjective rep
  eval : ∀ w i, proj i (rep w) = read T a b w i

attribute [local instance] Model.ring

private theorem model_exists : Nonempty (Model T a b) := by
  let f := read T a b
  let D : Subring (∀ i, (T i).B) :=
    { carrier := Set.range f
      zero_mem' := ⟨.first 0, funext fun i => by simp only [f, read, map_zero, Pi.zero_apply]⟩
      one_mem' := ⟨.first 1, funext fun i => by simp only [f, read, map_one, Pi.one_apply]⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨.add x y, by rw [show f = read T a b from rfl, read]⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨.mul x y, by rw [show f = read T a b from rfl, read]⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨.neg x, by rw [show f = read T a b from rfl, read]⟩ }
  have : Small.{0} D := small_range f
  let e : Shrink.{0} D ≃+* D := Shrink.ringEquiv D
  let proj (i : ι) := (Pi.evalRingHom (fun j => (T j).B) i).comp
    (D.subtype.comp e.toRingHom)
  let rep (w : Word A) := e.symm ⟨f w, w, rfl⟩
  refine ⟨⟨_, proj, fun h => e.injective (Subtype.ext (funext h)), rep, ?_, ?_⟩⟩
  · intro x
    obtain ⟨w, hw⟩ := (e x).property
    exact ⟨w, e.injective ((e.apply_symm_apply _).trans (Subtype.ext hw))⟩
  · intro w i
    exact congrArg (fun x : D => x.val i) (e.apply_symm_apply _)

end Presentation


namespace Model
attribute [local instance] Model.ring

variable {A : Type} [CommRing A] {ι : Type 1} {T : ι → PDTest p}
  {a b : ∀ i, A →+* (T i).B} (M : Model T a b)

private theorem hasDelta (x : M.B) : ∃ y, ∀ i, M.proj i y = DeltaRing.delta p (M.proj i x) := by
  obtain ⟨w, rfl⟩ := M.onto x
  exact ⟨M.rep (.delta w), fun i => by rw [M.eval, read, M.eval]⟩

private def deriv (x : M.B) := (M.hasDelta x).choose

private theorem proj_deriv (i : ι) (x : M.B) :
    M.proj i (M.deriv x) = DeltaRing.delta p (M.proj i x) :=
  (M.hasDelta x).choose_spec i

@[instance_reducible] private def deltaRing : DeltaRing p M.B where
  delta := M.deriv
  delta_zero := M.ext fun i => by rw [M.proj_deriv, map_zero, DeltaRing.delta_zero]
  delta_one := M.ext fun i => by rw [M.proj_deriv, map_one, DeltaRing.delta_one, map_zero]
  delta_add x y := M.ext fun i => by
    simp only [M.proj_deriv, map_add, DeltaRing.map_addCorrection, DeltaRing.delta_add]
  delta_mul x y := M.ext fun i => by
    simp only [M.proj_deriv, map_mul, map_add, map_pow, map_natCast, DeltaRing.delta_mul]

attribute [local instance] deltaRing

private theorem proj_delta (i : ι) : DeltaRing.IsDeltaMap p (M.proj i) :=
  ⟨M.proj_deriv i⟩

private def ideal : Ideal M.B := ⨅ i, (T i).J.comap (M.proj i)

private theorem mem_ideal (x : M.B) : x ∈ M.ideal ↔ ∀ i, M.proj i x ∈ (T i).J :=
  Submodule.mem_iInf _

private theorem regular_of_proj (x : M.B) (hx : ∀ i, IsRegular (M.proj i x)) :
    IsRegular x := by
  apply (Commute.isRegular_iff (Commute.all _)).mpr
  intro u v huv
  apply M.ext
  intro i
  apply (hx i).left
  simpa only [map_mul] using congrArg (M.proj i) huv

private theorem preg : IsRegular (p : M.B) :=
  M.regular_of_proj _ fun i => by rw [map_natCast]; exact (T i).preg

private theorem proj_frob (i : ι) (x : M.B) :
    M.proj i (DeltaRing.frobenius p M.B x) = DeltaRing.frobenius p (T i).B (M.proj i x) := by
  rw [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast,
    (M.proj_delta i).map_delta, DeltaRing.frobenius_apply]

private theorem split (q : M.B) (hq : ∀ i, M.proj i q = (T i).q)
    (s : Bool) (w : ℕ → Word A) (n : ℕ) :
    M.rep (.limit s w) = (∑ j ∈ range n, scalar p q s ^ j * M.rep (w j)) +
      scalar p q s ^ n * M.rep (.limit s (fun j => w (n + j))) := by
  apply M.ext
  intro i
  have := (T i).complete
  simp only [map_add, map_mul, map_pow, map_sum, map_scalar, hq, M.eval, read, testSeries]
  exact series_split _ (fun j => read T a b (w j) i) n

private theorem map_power (q : M.B) (hq : ∀ i, M.proj i q = (T i).q) (i : ι) (n : ℕ) :
    (Ideal.span {(p : M.B), q - 1} ^ n).map (M.proj i) =
      Ideal.span {(p : (T i).B), (T i).q - 1} ^ n := by
  rw [Ideal.map_pow, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    map_natCast, map_sub, map_one, hq]

private theorem complete (q : M.B) (hq : ∀ i, M.proj i q = (T i).q) :
    IsAdicComplete (Ideal.span {(p : M.B), q - 1}) M.B := by
  rw [isAdicComplete_iff]
  constructor
  · constructor
    intro x hx
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero] at hx
    apply M.ext
    intro i
    have := (T i).complete
    rw [map_zero]
    apply separated (I := Ideal.span {(p : (T i).B), (T i).q - 1})
    intro n
    rw [sub_zero, ← M.map_power q hq]
    exact Ideal.mem_map_of_mem _ (hx n)
  · apply pair_precomplete
    intro r hr c
    obtain ⟨s, rfl⟩ : ∃ s, r = scalar p q s := hr.elim
      (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
    choose w hw using fun n => M.onto (c n)
    refine ⟨M.rep (.limit s w), fun n => ?_⟩
    rw [M.split q hq s w n]
    simp only [hw, sub_add_cancel_left, neg_mem_iff]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (scalar_mem p q s) n)

private theorem closed (q : M.B) (hq : ∀ i, M.proj i q = (T i).q) :
    (⨅ n : ℕ, M.ideal ⊔ Ideal.span {(p : M.B), q - 1} ^ n) = M.ideal := by
  refine le_antisymm (fun x hx => (M.mem_ideal _).mpr fun i => ?_)
    (le_iInf fun _ => le_sup_left)
  rw [← (T i).closed]
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx n)
  rw [map_add, ← M.map_power q hq]
  exact Submodule.add_mem_sup ((M.mem_ideal _).mp hu i) (Ideal.mem_map_of_mem _ hv)


private theorem qreg (q : M.B) (hq : ∀ i, M.proj i q = (T i).q) :
    IsRegular (QCrys.qInteger q p) :=
  M.regular_of_proj _ fun i => by rw [QCrys.map_qInteger, hq]; exact (T i).regular

private theorem divided_spec (q : M.B) (hq : ∀ i, M.proj i q = (T i).q)
    (w : Word A) (hw : M.rep w ∈ M.ideal) :
    M.rep (.divided w) ∈ M.ideal ∧
    QCrys.qInteger q p * (M.rep (.divided w) + DeltaRing.delta p (M.rep w)) =
      DeltaRing.frobenius p M.B (M.rep w) := by
  have hc := (M.mem_ideal _).mp hw
  have hd (i) : M.proj i (M.rep (.divided w)) = QCrys.gamma p (T i).q (M.proj i (M.rep w)) := by
    have hmem : ∀ i, read T a b w i ∈ (T i).J := fun i => (M.eval w i) ▸ hc i
    rw [M.eval, read, divided, ite_eq_left hmem, M.eval]
  refine ⟨(M.mem_ideal _).mpr (fun i => (hd i).symm ▸ (T i).gamma _ (hc i)), M.ext fun i => ?_⟩
  rw [map_mul, QCrys.map_qInteger, hq, map_add, hd, (M.proj_delta i).map_delta, M.proj_frob]
  exact QCrys.pAnalog_mul_gamma ((T i).pre (hc i))

private theorem divided_zero (w : Word A) (hw : M.rep w ∉ M.ideal) :
    M.rep (.divided w) = 0 := by
  have hn : ¬∀ i, read T a b w i ∈ (T i).J := fun he =>
    hw ((M.mem_ideal _).mpr fun i => by rw [M.eval]; exact he i)
  exact M.ext fun i => by rw [M.eval, read, divided, ite_eq_right hn, Pi.zero_apply, map_zero]

private def test (q : M.B) (hq : ∀ i, M.proj i q = (T i).q) : PDTest p where
  B := M.B
  q := q
  J := M.ideal
  toric := M.ext fun i => by rw [(M.proj_delta i).map_delta, hq, (T i).toric, map_zero]
  base := (M.mem_ideal _).mpr fun i => by rw [map_sub, hq, map_one]; exact (T i).base
  complete := M.complete q hq
  closed := M.closed q hq
  preg := M.preg
  regular := M.qreg q hq
  pre := by
    intro x hx
    obtain ⟨w, rfl⟩ := M.onto x
    exact QCrys.mem_frobeniusPreimageIdeal.mpr ⟨_, (M.divided_spec q hq w hx).2.symm⟩
  gamma := by
    intro x hx
    obtain ⟨w, rfl⟩ := M.onto x
    obtain ⟨hm, he⟩ := M.divided_spec q hq w hx
    rwa [QCrys.gamma_eq_of_mul_eq (M.qreg q hq) he]

private def left : A →+* M.B where
  toFun x := M.rep (.first x)
  map_one' := M.ext fun i => by simp only [M.eval, read, map_one]
  map_zero' := M.ext fun i => by simp only [M.eval, read, map_zero]
  map_mul' x y := M.ext fun i => by simp only [map_mul, M.eval, read]
  map_add' x y := M.ext fun i => by simp only [map_add, M.eval, read]

private def right : A →+* M.B where
  toFun x := M.rep (.second x)
  map_one' := M.ext fun i => by simp only [M.eval, read, map_one]
  map_zero' := M.ext fun i => by simp only [M.eval, read, map_zero]
  map_mul' x y := M.ext fun i => by simp only [map_mul, M.eval, read]
  map_add' x y := M.ext fun i => by simp only [map_add, M.eval, read]

private theorem proj_left (i : ι) (x : A) : M.proj i (M.left x) = a i x := by
  change M.proj i (M.rep (.first x)) = _
  rw [M.eval, read]

private theorem proj_right (i : ι) (x : A) : M.proj i (M.right x) = b i x := by
  change M.proj i (M.rep (.second x)) = _
  rw [M.eval, read]


private theorem generated (q : M.B) (hq : ∀ i, M.proj i q = (T i).q)
    (hq₀ : ∃ x, M.left x = q) :
    (M.test q hq).GeneratedBy M.left M.right := by
  intro D hl hr hd hg hc z
  change Subring M.B at D
  obtain ⟨w, rfl⟩ := M.onto z
  induction w with
  | first x => exact hl x
  | second x => exact hr x
  | add x y hx hy =>
    have he : M.rep (.add x y) = M.rep x + M.rep y :=
      M.ext fun i => by simp only [M.eval, read, Pi.add_apply, map_add]
    exact he.symm ▸ D.add_mem hx hy
  | mul x y hx hy =>
    have he : M.rep (.mul x y) = M.rep x * M.rep y :=
      M.ext fun i => by simp only [M.eval, read, Pi.mul_apply, map_mul]
    exact he.symm ▸ D.mul_mem hx hy
  | neg x hx =>
    have he : M.rep (.neg x) = -M.rep x :=
      M.ext fun i => by simp only [M.eval, read, Pi.neg_apply, map_neg]
    exact he.symm ▸ D.neg_mem hx
  | delta x hx =>
    have he : M.rep (.delta x) = DeltaRing.delta p (M.rep x) :=
      M.ext fun i => by rw [(M.proj_delta i).map_delta, M.eval, M.eval, read]
    rw [he]
    exact hd _ hx
  | divided x hx =>
    by_cases hmem : M.rep x ∈ M.ideal
    · rw [← QCrys.gamma_eq_of_mul_eq (M.qreg q hq) (M.divided_spec q hq x hmem).2]
      exact hg _ hx hmem
    · rw [M.divided_zero x hmem]
      exact D.zero_mem
  | limit s w ih =>
    have hs : scalar p q s ∈ D := by
      obtain ⟨x, hx⟩ := hq₀
      cases s
      · exact D.sub_mem (hx ▸ hl x) D.one_mem
      · exact natCast_mem D p
    apply hc
    intro n
    refine ⟨_, D.sum_mem (t := range n) (f := fun j => scalar p q s ^ j * M.rep (w j))
      (fun j _ => D.mul_mem (D.pow_mem hs j) (ih j)), ?_⟩
    change M.rep (.limit s w) - (∑ j ∈ range n, scalar p q s ^ j * M.rep (w j)) ∈
      Ideal.span {(p : M.B), q - 1} ^ n
    rw [M.split q hq s w n, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (scalar_mem p q s) n)

end Model

section Ext

variable {A : Type} [CommRing A] {T U : PDTest p} {a b : A →+* T.B}

/-- The q-divided power commutes with a change of test by cancellation in the target. -/
private theorem map_gamma (f : T.B →+* U.B) (hf : DeltaRing.IsDeltaMap p f)
    (hq : f T.q = U.q) {x : T.B} (hx : x ∈ T.J) :
    f (QCrys.gamma p T.q x) = QCrys.gamma p U.q (f x) := by
  apply Eq.symm
  apply QCrys.gamma_eq_of_mul_eq U.regular
  have he := congrArg f (QCrys.pAnalog_mul_gamma (T.pre hx))
  rw [map_mul, QCrys.map_qInteger, hq, map_add, hf.map_delta,
    DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast, hf.map_delta] at he
  rw [DeltaRing.frobenius_apply]
  exact he

private theorem unique (hgen : T.GeneratedBy a b) (hq : ∃ x, a x = T.q)
    (f g : T.B →+* U.B) (hf : DeltaRing.IsDeltaMap p f) (hg : DeltaRing.IsDeltaMap p g)
    (hfq : f T.q = U.q) (ha : f.comp a = g.comp a) (hb : f.comp b = g.comp b) :
    f = g := by
  obtain ⟨x, hx⟩ := hq
  have hgq : g T.q = U.q := by rw [← hfq, ← hx]; exact (RingHom.congr_fun ha x).symm
  refine RingHom.ext fun z => RingHom.mem_eqLocus.mp
    (hgen (f.eqLocus g) (RingHom.congr_fun ha) (RingHom.congr_fun hb) ?_ ?_ ?_ z)
  · intro u hu
    rw [RingHom.mem_eqLocus] at hu ⊢
    rw [hf.map_delta, hg.map_delta, hu]
  · intro u hu hj
    rw [RingHom.mem_eqLocus] at hu ⊢
    rw [map_gamma f hf hfq hj, map_gamma g hg hgq hj, hu]
  · intro u hu
    have := U.complete
    rw [RingHom.mem_eqLocus]
    apply separated (I := Ideal.span {(p : U.B), U.q - 1})
    intro n
    obtain ⟨y, hy, hmem⟩ := hu n
    have hmap (l : T.B →+* U.B) (hl : l T.q = U.q) :
        l u - l y ∈ Ideal.span {(p : U.B), U.q - 1} ^ n := by
      have ht := Ideal.mem_map_of_mem l hmem
      rwa [Ideal.map_pow, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
        map_sub, map_one, hl, map_sub] at ht
    have he := sub_mem (hmap f hfq) (hmap g hgq)
    rwa [RingHom.mem_eqLocus.mp hy, sub_sub_sub_cancel_right] at he

end Ext


section Construction

variable (F : ZFrame d R) (G : ZFrame e R) (p : ℕ) [Fact p.Prime]

private structure Point where
  test : PDTest p
  left : Ah(R) →+* test.B
  right : Ah(R) →+* test.B
  ends : Endpoints test F G left right

attribute [local instance] Model.ring Model.deltaRing

private theorem exists_model : Nonempty (MixedTest F G p) := by
  let ι := Point F G p
  let T (i : ι) := i.test
  let a (i : ι) := i.left
  let b (i : ι) := i.right
  obtain ⟨M⟩ := model_exists T a b
  let X := algebraMap S Ah(R) Polynomial.X
  let q := M.left X
  have hq (i : ι) : M.proj i q = (T i).q := (M.proj_left i X).trans i.ends.first
  let E := M.test q hq
  have hgen : E.GeneratedBy M.left M.right := M.generated q hq ⟨X, rfl⟩
  refine ⟨⟨E, M.left, M.right, ?_, hgen, ?_⟩⟩
  · constructor
    · rfl
    · exact M.ext fun i => (M.proj_right i X).trans (i.ends.second.trans (hq i).symm)
    · intro x
      apply (M.mem_ideal (M.left x - M.right x)).mpr
      intro i
      rw [map_sub, M.proj_left, M.proj_right]
      exact i.ends.agree x
    · intro j
      change DeltaRing.delta p (M.left (F.lift.t j)) = 0
      apply M.ext
      intro i
      rw [(M.proj_delta i).map_delta, M.proj_left, map_zero]
      exact i.ends.x j
    · intro j
      change DeltaRing.delta p (M.right (G.lift.t j)) = 0
      apply M.ext
      intro i
      rw [(M.proj_delta i).map_delta, M.proj_right, map_zero]
      exact i.ends.y j
  · intro U u v c
    let i : ι := ⟨U, u, v, c⟩
    have hl : (M.proj i).comp M.left = u := RingHom.ext (M.proj_left i)
    have hr : (M.proj i).comp M.right = v := RingHom.ext (M.proj_right i)
    refine ⟨M.proj i, ⟨M.proj_delta i, fun x hx => (M.mem_ideal x).mp hx i, hl, hr⟩, ?_⟩
    rintro f ⟨hf, _, he, he'⟩
    exact unique (T := E) (U := U) hgen ⟨X, rfl⟩ f _ hf (M.proj_delta i)
      ((RingHom.congr_fun he X).trans c.first) (he.trans hl.symm) (he'.trans hr.symm)

end Construction

end MixedTest

/-- Paper: ADII §9.5, p. 29, Complete I.3.5.7, p. 111. The integral completed
mixed q-PD envelope for two independently framed copies of the same ring. -/
public def mixedTest (F : ZFrame d R) (G : ZFrame e R) (p : ℕ) [Fact p.Prime] :
    MixedTest F G p := Classical.choice (MixedTest.exists_model F G p)

end Masullo.ADII.Scholze
