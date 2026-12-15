module

public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete, Part I, Chapter 3.

ADII v1, proof of Lemma 9.4.3. Convergence of the Taylor expansion at a
test can be checked one vector at a time, using the two scalar generators of
the ideal of definition. No Noetherian hypothesis on the test is required. -/

noncomputable section
namespace Masullo.ADII.Scholze

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

section Decay

variable {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
local notation "level(" x "," y "," n ")" =>
  Ideal.span {x, y} ^ n • (⊤ : Submodule A V)

/-- Express the next power of the ideal using its two generators. -/
private theorem sec9h_decompose (x y : A) (n : ℕ) (v : V) :
    v ∈ level(x, y, n + 1) ↔
      ∃ u ∈ level(x, y, n), ∃ w ∈ level(x, y, n), x • u + y • w = v := by
  rw [pow_succ', Submodule.mul_smul]
  let P := level(x, y, n)
  change v ∈ Ideal.span {x, y} • P ↔ ∃ u ∈ P, ∃ w ∈ P, x • u + y • w = v
  rw [Ideal.span_insert, Submodule.sup_smul, Submodule.ideal_span_singleton_smul,
    Submodule.ideal_span_singleton_smul, Submodule.mem_sup]
  simp only [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, hv⟩
    exact ⟨u, hu, w, hw, hv⟩
  · rintro ⟨u, hu, w, hw, hv⟩
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, hv⟩

variable {x y : A} (D : V →+ V)

private theorem sec9h_iterate_pair (hx : ∀ v, D (x • v) = x • D v)
    (hy : ∀ v, D (y • v) = y • D v) (k : ℕ) (u w : V) :
    (⇑D)^[k] (x • u + y • w) = x • (⇑D)^[k] u + y • (⇑D)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, hx, hy,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem sec9h_stable (hx : ∀ v, D (x • v) = x • D v)
    (hy : ∀ v, D (y • v) = y • D v) (n k : ℕ) (v : V)
    (hv : v ∈ level(x, y, n)) : (⇑D)^[k] v ∈ level(x, y, n) := by
  induction n generalizing v with
  | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨u, hu, w, hw, rfl⟩ := (sec9h_decompose x y n v).mp hv
    exact (sec9h_decompose x y n _).mpr
      ⟨_, ih u hu, _, ih w hw, (sec9h_iterate_pair D hx hy k u w).symm⟩

private theorem sec9h_decay (hx : ∀ v, D (x • v) = x • D v)
    (hy : ∀ v, D (y • v) = y • D v)
    (hq : ∀ v, ∃ k, (⇑D)^[k] v ∈ level(x, y, 1)) (n : ℕ) (v : V) :
    ∃ k, ∀ j ≥ k, (⇑D)^[j] v ∈ level(x, y, n) := by
  induction n generalizing v with
  | zero =>
    refine ⟨0, fun j _ => ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨k, hk⟩ := hq v
    obtain ⟨u, _, w, _, huv⟩ := (sec9h_decompose x y 0 _).mp hk
    obtain ⟨a, ha⟩ := ih u
    obtain ⟨b, hb⟩ := ih w
    refine ⟨max a b + k, fun j hj => ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
    rw [add_comm k, Function.iterate_add_apply, ← huv, sec9h_iterate_pair D hx hy]
    exact (sec9h_decompose x y n _).mpr
      ⟨_, ha r (by omega), _, hb r (by omega), rfl⟩

end Decay

section Ordered

variable {d : ℕ} {V : Type} (D : Fin d → V → V) (ν : Fin d → ℕ)

private def sec9h_ordered (l : List (Fin d)) (v : V) :=
  l.foldr (fun i w => (D i)^[ν i] w) v

private theorem sec9h_pass (hc : ∀ i j, Function.Commute (D i) (D j))
    (i : Fin d) (l : List (Fin d)) (v : V) :
    (D i)^[ν i] (sec9h_ordered D ν l v) = sec9h_ordered D ν l ((D i)^[ν i] v) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    exact ((hc i j).iterate_iterate (ν i) (ν j) _).trans (congrArg (D j)^[ν j] ih)

private theorem sec9h_ordered_mem (hc : ∀ i j, Function.Commute (D i) (D j))
    (P : Set V) (hs : ∀ i k, ∀ v ∈ P, (D i)^[k] v ∈ P) (v : V)
    (i : Fin d) (hi : (D i)^[ν i] v ∈ P) (l : List (Fin d)) (hil : i ∈ l) :
    sec9h_ordered D ν l v ∈ P := by
  induction l with
  | nil => exact (List.not_mem_nil hil).elim
  | cons j l ih =>
    rcases List.mem_cons.mp hil with rfl | h
    · change (D i)^[ν i] (sec9h_ordered D ν l v) ∈ P
      rw [sec9h_pass D ν hc]
      clear ih hil
      induction l with
      | nil => exact hi
      | cons j l h => exact hs j _ _ h
    · exact hs j _ _ (ih h)

end Ordered

section Limits

variable {B V ι : Type} [CommRing B] [AddCommGroup V] [Module B V]

private theorem sec9h_sum_mod (P : Submodule B V) (f : ι → V) {s t : Finset ι}
    (hst : s ⊆ t) (hs : ∀ i ∉ s, f i ∈ P) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ t, f i) [SMOD P] := by
  change P.mkQ (∑ i ∈ s, f i) = P.mkQ (∑ i ∈ t, f i)
  rw [map_sum, map_sum]
  exact Finset.sum_subset hst fun i _ hi => (Submodule.Quotient.mk_eq_zero P).mpr (hs i hi)

/-- Sum an arbitrary family whose terms eventually vanish at every precision. -/
private theorem sec9h_approx (I : Ideal B) [IsAdicComplete I V] (f : ι → V)
    (hf : ∀ n : ℕ, ∃ s : Finset ι, ∀ i ∉ s, f i ∈ I ^ n • (⊤ : Submodule B V)) :
    ∃! y : V, ∀ n : ℕ, ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
      (∑ i ∈ t, f i) ≡ y [SMOD (I ^ n • (⊤ : Submodule B V))] := by
  classical
  choose u hu using hf
  let s (n : ℕ) := (Finset.range (n + 1)).biUnion u
  have hs (n : ℕ) (t : Finset ι) (ht : s n ⊆ t) :
      (∑ i ∈ s n, f i) ≡ (∑ i ∈ t, f i) [SMOD (I ^ n • (⊤ : Submodule B V))] :=
    sec9h_sum_mod _ f ht fun i hi =>
      hu n i fun h => hi (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), h⟩)
  have hmono : Monotone s := by
    intro m n h i hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ h)), hji⟩
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (I := I) (M := V) inferInstance
    (f := fun n => ∑ i ∈ s n, f i) fun h => hs _ _ (hmono h)
  refine ⟨y, fun n => ⟨s n, fun t ht => (hs n t ht).symm.trans (hy n)⟩, ?_⟩
  intro z hz
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro n
  obtain ⟨t, ht⟩ := hz n
  exact (ht (t ∪ s n) Finset.subset_union_left).symm.trans
    ((hs n _ Finset.subset_union_right).symm.trans (hy n))

private theorem sec9h_generator_mem {A V W : Type} [CommRing A] [AddCommGroup V]
    [Module A V] [AddCommGroup W] [Module B W] (x y : A) (x' y' : B)
    (u : V →+ W) (hx : ∀ v, u (x • v) = x' • u v) (hy : ∀ v, u (y • v) = y' • u v)
    (n : ℕ) (v : V) (hv : v ∈ Ideal.span {x, y} ^ n • (⊤ : Submodule A V)) :
    u v ∈ Ideal.span {x', y'} ^ n • (⊤ : Submodule B W) := by
  induction n generalizing v with
  | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨w, hw, z, hz, rfl⟩ := (sec9h_decompose x y n v).mp hv
    rw [map_add, hx, hy]
    exact (sec9h_decompose x' y' n _).mpr ⟨_, ih w hw, _, ih z hz, rfl⟩

end Limits

section Coaction

variable {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}

private theorem sec9h_D_h (X : QObj F) (i : Fin d) (v : X.M) :
    X.conn.D i (algebraMap S Ah(R) h • v) = algebraMap S Ah(R) h • X.conn.D i v := by
  have hz : F.lift.partialOp i (algebraMap S Ah(R) h) = 0 := by
    apply F.lift.ht_regular i
    beta_reduce
    rw [F.lift.partial_difference, AlgHom.commutes, sub_self, mul_zero]
  rw [X.conn.leibniz, hz, zero_smul, zero_add, AlgHom.commutes]

private theorem sec9h_D_p (X : QObj F) (i : Fin d) (p : ℕ) (v : X.M) :
    X.conn.D i ((p : Ah(R)) • v) = (p : Ah(R)) • X.conn.D i v := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem sec9h_first_level (X : QObj F) (p : ℕ) [Fact p.Prime] (i : Fin d) (v : X.M) :
    ∃ k, (⇑(X.conn.D i))^[k] v ∈
      Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h} ^ 1 • (⊤ : Submodule Ah(R) X.M) := by
  obtain ⟨k, hk⟩ := X.qn v i p (Fact.out : p.Prime).pos
  refine ⟨k, ?_⟩
  rw [pow_one]
  refine Submodule.smul_mono_left ?_ (hk k le_rfl)
  rw [Ideal.span_insert, Ideal.span_insert]
  exact sup_le_sup ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
    (Nat.cast_dvd_cast (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)))) le_rfl

/-- Beyond a finite box, one block of iterates is small. All other blocks
preserve its level and can be commuted past it. -/
private theorem sec9h_box (X : QObj F) (p : ℕ) [Fact p.Prime] (v : X.M) (n : ℕ) :
    ∃ s : Finset (Fin d → ℕ), ∀ ν ∉ s,
      sec9h_ordered (fun i => ⇑(X.conn.D i)) ν Finset.univ.toList v ∈
        Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h} ^ n • (⊤ : Submodule Ah(R) X.M) := by
  choose k hk using fun i => sec9h_decay (X.conn.D i) (sec9h_D_p X i p) (sec9h_D_h X i)
    (sec9h_first_level X p i) n v
  refine ⟨Fintype.piFinset (fun i => Finset.range (k i)), fun ν hν => ?_⟩
  rw [Fintype.mem_piFinset] at hν
  obtain ⟨i, hi⟩ := not_forall.mp hν
  rw [Finset.mem_range, not_lt] at hi
  exact sec9h_ordered_mem (fun j => ⇑(X.conn.D j)) ν X.conn.comm
    (↑(Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h} ^ n • (⊤ : Submodule Ah(R) X.M)) : Set X.M)
    (fun j => sec9h_stable (X.conn.D j) (sec9h_D_p X j p) (sec9h_D_h X j) n)
    v i (hk i _ hi) _ (Finset.mem_toList.mpr (Finset.mem_univ _))

private theorem sec9h_test_module_complete {A B : Type} [CommRing A] [CommRing B]
    (a : A →+* B) (M : ModuleCat.{0} A) [Module.Finite A M] [Module.Projective A M]
    (I : Ideal B) [IsAdicComplete I B] : IsAdicComplete I ((ModuleCat.extendScalars a).obj M) := by
  let : Algebra A B := a.toAlgebra
  exact IsAdicComplete.of_finite_projective I (B ⊗[A] M)

private def sec9h_unit_add {A B : Type} [CommRing A] [CommRing B] (a : A →+* B)
    (M : ModuleCat.{0} A) : M →+ (ModuleCat.extendScalars a).obj M :=
  ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app M).hom.toAddMonoidHom

private theorem sec9h_unit_smul {A B : Type} [CommRing A] [CommRing B] (a : A →+* B)
    (M : ModuleCat.{0} A) (x : A) (v : M) :
    sec9h_unit_add a M (x • v) = a x • sec9h_unit_add a M v :=
  ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app M).hom.map_smul x v

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. For any integral coefficient family on a test,
the ordered Taylor series of each vector has a unique sum in the extended module.
At every adic precision all sufficiently large finite partial sums give that value.
This addresses convergence separately from constructing the dual Jackson coefficients. -/
public theorem existsUnique_test_taylor_sum (X : QObj F) (v : X.M)
    {p : ℕ} [Fact p.Prime] (T : PDTest p) (a : Ah(R) →+* T.B)
    (ha : a (algebraMap S Ah(R) Polynomial.X) = T.q) (Γ : (Fin d → ℕ) → T.B) :
    let M := (ModuleCat.extendScalars a).obj X.M
    let η : X.M → M := fun w => (ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app X.M w
    let D := fun ν : Fin d → ℕ =>
      (Finset.univ : Finset (Fin d)).toList.foldr (fun i w => (⇑(X.conn.D i))^[ν i] w) v
    ∃! y : M, ∀ n : ℕ, ∃ s : Finset (Fin d → ℕ), ∀ t : Finset (Fin d → ℕ), s ⊆ t →
      (∑ ν ∈ t, Γ ν • η (D ν)) ≡ y
        [SMOD (Ideal.span {(p : T.B), T.q - 1} ^ n • (⊤ : Submodule T.B M))] := by
  intro M η D
  let I := Ideal.span {(p : T.B), T.q - 1}
  have : Module.Finite Ah(R) X.M := X.finite
  have : Module.Projective Ah(R) X.M := X.projective
  have : IsAdicComplete I T.B := T.complete
  have : IsAdicComplete I M := sec9h_test_module_complete a X.M I
  have hh : a (algebraMap S Ah(R) h) = T.q - 1 := by
    change a (algebraMap S Ah(R) (Polynomial.X - 1)) = T.q - 1
    rw [map_sub, map_one, map_sub, map_one, ha]
  apply sec9h_approx I (fun ν => Γ ν • η (D ν))
  intro n
  obtain ⟨s, hs⟩ := sec9h_box X p v n
  refine ⟨s, fun ν hν => Submodule.smul_mem _ _ ?_⟩
  exact sec9h_generator_mem (p : Ah(R)) (algebraMap S Ah(R) h) (p : T.B) (T.q - 1)
    (sec9h_unit_add a X.M) (fun w => by rw [sec9h_unit_smul, map_natCast])
    (fun w => by rw [sec9h_unit_smul, hh]) n _ (hs ν hν)

end Coaction

section Naturality

open CategoryTheory

variable {d p : ℕ} {R : Type} [CommRing R] {F : ZFrame d R} [Fact p.Prime]
  {T U : PDTest p} {a : Ah(R) →+* T.B}

private theorem sec9h_add_iter {V : Type} [AddCommGroup V] (u : V →+ V)
    (n : ℕ) (v w : V) : (⇑u)^[n] (v + w) = (⇑u)^[n] v + (⇑u)^[n] w := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem sec9h_of_eq {B V : Type} [CommRing B] [AddCommGroup V] [Module B V]
    {x y : V} {P : Submodule B V} (h : x = y) : x ≡ y [SMOD P] := h ▸ SModEq.rfl

private theorem sec9h_ordered_add (X : QObj F) (ν : Fin d → ℕ) (l : List (Fin d))
    (v w : X.M) :
    sec9h_ordered (fun i => ⇑(X.conn.D i)) ν l (v + w) =
      sec9h_ordered (fun i => ⇑(X.conn.D i)) ν l v +
      sec9h_ordered (fun i => ⇑(X.conn.D i)) ν l w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [sec9h_ordered, List.foldr_cons] at ih ⊢
    rw [ih]
    exact sec9h_add_iter _ _ _ _

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The convergent Taylor series is additive in
the input vector, for any fixed family of integral coefficients. -/
public def testTaylorSum (X : QObj F) (T : PDTest p) (a : Ah(R) →+* T.B)
    (ha : a (algebraMap S Ah(R) Polynomial.X) = T.q) (Γ : (Fin d → ℕ) → T.B) :
    X.M →+ (ModuleCat.extendScalars a).obj X.M := by
  let c := fun v : X.M => existsUnique_test_taylor_sum X v T a ha Γ
  refine AddMonoidHom.mk' (fun v => (c v).exists.choose) ?_
  intro v w
  apply (c (v + w)).unique (c (v + w)).exists.choose_spec
  intro n
  obtain ⟨s, hs⟩ := (c v).exists.choose_spec n
  obtain ⟨t, ht⟩ := (c w).exists.choose_spec n
  refine ⟨s ∪ t, fun u hu => ?_⟩
  have H := (hs u (Finset.subset_union_left.trans hu)).add
    (ht u (Finset.subset_union_right.trans hu))
  rw [← Finset.sum_add_distrib] at H
  refine SModEq.trans (sec9h_of_eq (Finset.sum_congr rfl ?_)) H
  intro ν _
  let D := sec9h_ordered (fun i => ⇑(X.conn.D i)) ν Finset.univ.toList
  change Γ ν • sec9h_unit_add a X.M (D (v + w)) =
    Γ ν • sec9h_unit_add a X.M (D v) + Γ ν • sec9h_unit_add a X.M (D w)
  rw [show D (v + w) = D v + D w from sec9h_ordered_add X _ _ _ _, map_add, smul_add]

private theorem sec9h_ordered_map {X Y : QObj F} (u : X ⟶ Y) (ν : Fin d → ℕ)
    (l : List (Fin d)) (v : X.M) :
    u.f (sec9h_ordered (fun i => ⇑(X.conn.D i)) ν l v) =
      sec9h_ordered (fun i => ⇑(Y.conn.D i)) ν l (u.f v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : Function.Semiconj u.f (X.conn.D i) (Y.conn.D i) := u.horizontal i
    exact (h.iterate_right (ν i) _).trans (congrArg (⇑(Y.conn.D i))^[ν i] ih)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Naturality for horizontal maps and changes of
test. It suffices that the map takes generators to generators and that the
coefficients are carried to the new coefficients. -/
public theorem testTaylorSum_map {X Y : QObj F} (u : X ⟶ Y)
    (ha : a (algebraMap S Ah(R) Polynomial.X) = T.q) (f : T.B →+* U.B)
    (hf : (f.comp a) (algebraMap S Ah(R) Polynomial.X) = U.q)
    {Γ : (Fin d → ℕ) → T.B} {Γ' : (Fin d → ℕ) → U.B} (hΓ : ∀ ν, f (Γ ν) = Γ' ν)
    (w : (ModuleCat.extendScalars a).obj X.M ⟶
      (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars (f.comp a)).obj Y.M))
    (hw : ∀ v : X.M, w ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app X.M v) =
      (ModuleCat.extendRestrictScalarsAdj.{0,0,0} (f.comp a)).unit.app Y.M (u.f v))
    (v : X.M) :
    w (testTaylorSum X T a ha Γ v) = testTaylorSum Y U (f.comp a) hf Γ' (u.f v) := by
  let c := existsUnique_test_taylor_sum Y (u.f v) U (f.comp a) hf Γ'
  apply c.unique _ c.exists.choose_spec
  intro n
  obtain ⟨s, hs⟩ := (existsUnique_test_taylor_sum X v T a ha Γ).exists.choose_spec n
  refine ⟨s, fun t ht => ?_⟩
  let W : (ModuleCat.extendScalars a).obj X.M →+
      (ModuleCat.extendScalars (f.comp a)).obj Y.M := w.hom.toAddMonoidHom
  have hW (x : T.B) (z : (ModuleCat.extendScalars a).obj X.M) :
      W (x • z) = f x • W z := w.hom.map_smul x z
  have hq : f (T.q - 1) = U.q - 1 := by
    rw [map_sub, map_one, ← ha]
    exact congrArg (· - 1) hf
  have H := sec9h_generator_mem (p : T.B) (T.q - 1) (p : U.B) (U.q - 1) W
    (fun z => by rw [hW, map_natCast]) (fun z => by rw [hW, hq]) n _
    (SModEq.sub_mem.mp (hs t ht))
  rw [map_sub, map_sum] at H
  refine SModEq.trans (sec9h_of_eq (Finset.sum_congr rfl ?_)) (SModEq.sub_mem.mpr H)
  intro ν _
  let DX := sec9h_ordered (fun i => ⇑(X.conn.D i)) ν Finset.univ.toList
  let DY := sec9h_ordered (fun i => ⇑(Y.conn.D i)) ν Finset.univ.toList
  change Γ' ν • sec9h_unit_add (f.comp a) Y.M (DY (u.f v)) =
    W (Γ ν • sec9h_unit_add a X.M (DX v))
  rw [hW, hΓ, ← show u.f (DX v) = DY (u.f v) from sec9h_ordered_map u ν _ v]
  exact congrArg (fun z : (ModuleCat.extendScalars (f.comp a)).obj Y.M => Γ' ν • z)
    (hw (DX v)).symm

/-- Approximation by all sufficiently large finite partial sums. -/
public theorem testTaylorSum_spec (X : QObj F)
    (ha : a (algebraMap S Ah(R) Polynomial.X) = T.q) (Γ : (Fin d → ℕ) → T.B) (v : X.M) :
    let M := (ModuleCat.extendScalars a).obj X.M
    let η : X.M → M := fun w => (ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app X.M w
    let D := fun ν : Fin d → ℕ =>
      (Finset.univ : Finset (Fin d)).toList.foldr (fun i w => (⇑(X.conn.D i))^[ν i] w) v
    ∀ n : ℕ, ∃ s : Finset (Fin d → ℕ), ∀ t : Finset (Fin d → ℕ), s ⊆ t →
      (∑ ν ∈ t, Γ ν • η (D ν)) ≡ testTaylorSum X T a ha Γ v
        [SMOD (Ideal.span {(p : T.B), T.q - 1} ^ n • (⊤ : Submodule T.B M))] :=
  (existsUnique_test_taylor_sum X v T a ha Γ).exists.choose_spec

private theorem sec9h_ordered_zero (X : QObj F) (l : List (Fin d)) (v : X.M) :
    sec9h_ordered (fun i => ⇑(X.conn.D i)) 0 l v = v := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

/-- For normalized diagonal coefficients the sum is the scalar extension generator. -/
public theorem testTaylorSum_diagonal (X : QObj F)
    (ha : a (algebraMap S Ah(R) Polynomial.X) = T.q) {Γ : (Fin d → ℕ) → T.B}
    (hΓ : ∀ ν, Γ ν = if ν = 0 then 1 else 0) (v : X.M) :
    testTaylorSum X T a ha Γ v = (ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app X.M v := by
  apply (existsUnique_test_taylor_sum X v T a ha Γ).unique (testTaylorSum_spec X ha Γ v)
  intro n
  refine ⟨{0}, fun t ht => sec9h_of_eq ?_⟩
  have h0 : (0 : Fin d → ℕ) ∈ t := ht (Finset.mem_singleton_self _)
  let D := fun ν : Fin d → ℕ => sec9h_ordered (fun i => ⇑(X.conn.D i)) ν Finset.univ.toList v
  change ∑ ν ∈ t, Γ ν • sec9h_unit_add a X.M (D ν) = sec9h_unit_add a X.M v
  rw [Finset.sum_eq_single_of_mem _ h0]
  · rw [hΓ, ite_eq_left rfl, one_smul, show D 0 = v from sec9h_ordered_zero X Finset.univ.toList v]
  · intro ν _ hν
    rw [hΓ, ite_eq_right hν, zero_smul]

/-- In a fixed test the sum commutes with every horizontal map. -/
public theorem testTaylorSum_natural {X Y : QObj F} (u : X ⟶ Y)
    (ha : a (algebraMap S Ah(R) Polynomial.X) = T.q) (Γ : (Fin d → ℕ) → T.B) (v : X.M) :
    (ModuleCat.extendScalars a).map (ModuleCat.ofHom u.f) (testTaylorSum X T a ha Γ v) =
      testTaylorSum Y T a ha Γ (u.f v) :=
  testTaylorSum_map (T := T) (U := T) (a := a) u ha (RingHom.id T.B) ha
    (Γ := Γ) (Γ' := Γ) (fun _ => rfl)
    ((ModuleCat.extendScalars a).map (ModuleCat.ofHom u.f)) (fun _ => rfl) v

end Naturality

end Masullo.ADII.Scholze
