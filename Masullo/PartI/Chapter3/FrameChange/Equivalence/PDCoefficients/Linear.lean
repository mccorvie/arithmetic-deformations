module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients.Dilation
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.3, p. 29. Semilinearity of the convergent sum.
At each precision high p-powers act through the second endpoint.
Étaleness then suffices to pass from the coordinates to the whole chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {T : PDTest p} {a b : Ah(R) →+* T.B}

section Descent

variable {P A B C V W : Type} [CommRing P] [CommRing A] [CommRing B] [CommRing C]
  [AddCommGroup V] [Module C V] [AddCommGroup W] [Module B W]

private theorem pow_diff_radical (n : ℕ) {x y : B} (hp : x^(p^n) = y^(p^n))
    (hm : (p : B)^n * x = (p : B)^n * y) : x - y ∈ Ring.jacobson B := by
  rw [← Ideal.jacobson_bot, Ideal.jacobson, Submodule.mem_sInf]
  rintro J ⟨_, hJ⟩
  let π := Ideal.Quotient.mk J
  have : Ideal.IsMaximal J := hJ
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  by_cases h : (p : B ⧸ J) = 0
  · have : CharP (B ⧸ J) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr h
    apply eq_zero_of_pow_eq_zero (n := p^n)
    rw [sub_pow_char_pow, ← map_pow, ← map_pow, hp, sub_self]
  · rw [← sub_eq_zero] at hm
    rw [← mul_sub] at hm
    have he := congrArg π hm
    rw [map_mul, map_pow, map_natCast, map_sub, map_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h)

open Algebra.FormallyUnramified in
private theorem etale_power_ext (e : P →+* A) (he : e.Etale) (f g : A →+* B)
    (heq : f.comp e = g.comp e) (n : ℕ)
    (hp : ∀ r, f (r^(p^n)) = g (r^(p^n)))
    (hm : ∀ r, f ((p : A)^n * r) = g ((p : A)^n * r)) : f = g := by
  let : Algebra P A := e.toAlgebra
  let : Algebra P B := (f.comp e).toAlgebra
  have : Algebra.Etale P A := he
  let u : A →ₐ[P] B := { f with commutes' := fun _ => rfl }
  let v : A →ₐ[P] B := { g with commutes' := fun x => (RingHom.congr_fun heq x).symm }
  have hu : IsUnit (equalizerIdempotent u v) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [← neg_sub, neg_mem_iff, ← Ideal.span_singleton_le_iff_mem, span_equalizerIdempotent_one_sub_eq,
      Ideal.span_le, Set.range_subset_iff]
    intro r
    apply pow_diff_radical (p := p) n (x := f r) (y := g r)
    · simpa only [map_pow] using hp r
    · simpa only [map_mul, map_pow, map_natCast] using hm r
  exact RingHom.ext (AlgHom.congr_fun (equalizerIdempotent_eq_one_iff.mp
    ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp (isIdempotentElem_equalizerIdempotent u v))))

private def linearScalars (j : A →+* C) (k : A →+* B) (L : V →+ W) : Subring A where
  carrier := {r | ∀ v, L (j r • v) = k r • L v}
  zero_mem' := by intro v; simp
  one_mem' := by intro v; simp
  neg_mem' := by intro r hr v; simp only [map_neg, neg_smul, hr v]
  add_mem' := by intro r s hr hs v; simp only [map_add, add_smul, hr v, hs v]
  mul_mem' := by intro r s hr hs v; simp only [map_mul, mul_smul, hr _, hs v]

/-- On the tensor square over the scalars already respected by L, the
inclusions agree on the chart, p-powers and multiples of p^n. Étaleness
identifies them. Pairing a tensor with a vector gives the desired equality. -/
private theorem extend_scalars (e : P →+* A) (he : e.Etale) (j : A →+* C)
    (k : A →+* B) (L : V →+ W) (n : ℕ)
    (hbase : ∀ s, e s ∈ linearScalars j k L)
    (hp : ∀ r, r^(p^n) ∈ linearScalars j k L)
    (hz : ∀ w : W, (p : B)^n • w = 0) (r : A) (v : V) : L (j r • v) = k r • L v := by
  let G := linearScalars j k L
  let u : A →ₐ[G] A ⊗[G] A := Algebra.TensorProduct.includeLeft
  let w : A →ₐ[G] A ⊗[G] A := Algebra.TensorProduct.includeRight
  have H (x : A) (hx : x ∈ G) : u x = w x :=
    (u.commutes (⟨x,hx⟩ : G)).trans (w.commutes (⟨x,hx⟩ : G)).symm
  have eq : u.toRingHom = w.toRingHom := by
    refine etale_power_ext (p := p) e he _ _ (RingHom.ext fun s => H _ (hbase s)) n
      (fun s => H _ (hp s)) (fun s => H _ ?_)
    intro x
    rw [map_mul, map_pow, map_natCast, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_mul, map_pow, map_natCast, mul_smul, hz, ← Nat.cast_smul_eq_nsmul B,
      Nat.cast_pow, hz]
  let : Module G W := Module.compHom W (k.comp G.subtype)
  let m : A →ₗ[G] A →ₗ[G] W := LinearMap.mk₂ G (fun x y => k x • L (j y • v))
    (by intros; rw [map_add, add_smul])
    (by
      intro s x y
      change k (s.val * x) • L (j y • v) = k s.val • k x • L (j y • v)
      rw [map_mul, mul_smul])
    (by intros; rw [map_add, add_smul, map_add, smul_add])
    (by
      intro s x y
      change k x • L (j (s.val * y) • v) = k s.val • k x • L (j y • v)
      rw [map_mul, mul_smul, show L (j s.val • _) = _ from s.property (j y • v), smul_comm])
  have h : r ⊗ₜ[G] (1 : A) = (1 : A) ⊗ₜ[G] r := RingHom.congr_fun eq r
  have hm := congrArg (TensorProduct.lift m) h.symm
  simpa only [TensorProduct.lift.tmul, m, LinearMap.mk₂_apply, map_one, one_smul] using hm

end Descent

section Powers

private theorem geom_mem {A : Type} [CommRing A] (I : Ideal A) (hp : (p : A) ∈ I)
    {x y : A} (hxy : x-y ∈ I) :
    ∑ i ∈ Finset.range p, x^i * y^(p-1-i) ∈ I := by
  let π := Ideal.Quotient.mk I
  have he : π x = π y := Ideal.Quotient.eq.mpr hxy
  have h0 : (p : A ⧸ I) = 0 := by
    rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]; exact hp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
  calc
    _ = ∑ _i ∈ Finset.range p, π y ^ (p-1) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [map_mul, map_pow, map_pow, he, ← pow_add, Nat.add_sub_of_le
        (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))]
    _ = 0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h0, zero_mul]

local notation "J₀" => Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h}
local notation "I₀" => Ideal.span {(p : T.B), T.q - 1}

private theorem partial_pow_mem (F : ZFrame d R) (i : Fin d) (r : Ah(R)) (n : ℕ) :
    F.lift.partialOp i (r^(p^n)) ∈ J₀^n := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
  | succ n ih =>
    rw [pow_succ p, pow_mul, pow_succ']
    generalize r ^ p ^ n = w at ih ⊢
    let z := F.lift.shift i w
    let g := ∑ j ∈ Finset.range p, z^j * w^(p-1-j)
    have hg : g ∈ J₀ := by
      refine geom_mem (p := p) J₀ (Ideal.subset_span (Set.mem_insert _ _))
        (x := F.lift.shift i w) (y := w) ?_
      rw [← F.lift.partial_difference, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have hD : F.lift.partialOp i (w^p) = g * F.lift.partialOp i w := by
      apply F.lift.ht_regular i
      beta_reduce
      rw [F.lift.partial_difference, map_pow, mul_left_comm, F.lift.partial_difference]
      exact (geom_sum₂_mul z w p).symm
    rw [hD]
    exact Ideal.mul_mem_mul hg ih

private theorem endpoint_p (c : Endpoints T F F a b) (r : Ah(R)) :
    a r ^ p - b r ^ p ∈ I₀ := by
  let π := Ideal.Quotient.mk I₀
  have hp : π (p : T.B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hq : π T.q = 1 := by
    rw [← map_one π, Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨z, hz⟩ := QCrys.mem_frobeniusPreimageIdeal.mp (T.pre (c.agree r))
  have he := congrArg π hz
  rw [map_sub, DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_sub, map_add,
    map_add, map_mul, map_mul, hp, zero_mul, zero_mul, add_zero, add_zero, map_mul,
    QCrys.map_qInteger, hq, QCrys.qInteger_one_left, ← map_natCast π, hp, zero_mul] at he
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  exact he

private theorem endpoint_pow (c : Endpoints T F F a b) (r : Ah(R)) (n : ℕ) :
    a (r^(p^n)) - b (r^(p^n)) ∈ I₀^n := by
  rw [map_pow, map_pow]
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; simpa only [zero_add, pow_one] using endpoint_p c r
    rw [pow_succ p, pow_mul, pow_mul, ← geom_sum₂_mul, pow_succ']
    exact Ideal.mul_mem_mul (geom_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      ((Ideal.pow_le_self (by omega)) ih)) ih

end Powers

section Stability

variable {A B V W : Type} [CommRing A] [CommRing B] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module B W]

private theorem adic_image (x : A) (y : B) (p : ℕ) (L : V →+ W)
    (hx : ∀ v, L (x • v) = y • L v) (n : ℕ) {v : V}
    (hv : v ∈ Ideal.span {(p : A),x} ^ n • (⊤ : Submodule A V)) :
    L v ∈ Ideal.span {(p : B),y} ^ n • (⊤ : Submodule B W) := by
  induction n generalizing v with
  | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ', Submodule.mul_smul, Ideal.span_insert, Submodule.sup_smul,
      Submodule.ideal_span_singleton_smul, Submodule.ideal_span_singleton_smul,
      Submodule.mem_sup] at hv ⊢
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩ := hv
    rw [← Ideal.span_insert] at hu hw ⊢
    refine ⟨_, ⟨L u, ih hu, rfl⟩, _, ⟨L w, ih hw, rfl⟩, ?_⟩
    change (p : B) • L u + y • L w = L ((p : A) • u + x • w)
    rw [map_add, hx, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

end Stability

section Iteration
local notation "J₀" => Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h}
local notation "I₀" => Ideal.span {(p : T.B), T.q - 1}
local notation "dirs" => Finset.toList (Finset.univ : Finset (Fin d))

variable (X : QObj F)

private theorem D_compatible (i : Fin d) (r : Ah(R)) (n : ℕ) {u v : X.M}
    (h0 : u ≡ r^(p^n) • v [SMOD J₀^n • (⊤ : Submodule Ah(R) X.M)]) :
    X.conn.D i u ≡ r^(p^n) • X.conn.D i v [SMOD J₀^n • (⊤ : Submodule Ah(R) X.M)] := by
  have hs (w : X.M) : X.conn.D i (algebraMap S Ah(R) h • w) =
      algebraMap S Ah(R) h • X.conn.D i w := by
    have hD : F.lift.partialOp i (algebraMap S Ah(R) h) = 0 := by
      apply F.lift.ht_regular i
      beta_reduce
      rw [F.lift.partial_difference, AlgHom.commutes, sub_self, mul_zero]
    rw [X.conn.leibniz, hD, zero_smul, zero_add, AlgHom.commutes]
  have hu := adic_image _ _ p (X.conn.D i) hs n (SModEq.sub_mem.mp h0)
  rw [map_sub] at hu
  refine (SModEq.sub_mem.mpr hu).trans (SModEq.sub_mem.mpr ?_)
  rw [X.conn.leibniz, add_sub_assoc, ← sub_smul, ← F.lift.partial_difference]
  have hr := partial_pow_mem (p := p) F i r n
  exact Submodule.add_mem _ (Submodule.smul_mem_smul hr Submodule.mem_top)
    (Submodule.smul_mem_smul (Ideal.mul_mem_left _ _ hr) Submodule.mem_top)

private theorem ordered_compatible (r : Ah(R)) (n : ℕ) (ν : Fin d → ℕ) (v : X.M) :
    (dirs).foldr (fun i w => (⇑(X.conn.D i))^[ν i] w) (r^(p^n) • v) ≡
      r^(p^n) • (dirs).foldr (fun i w => (⇑(X.conn.D i))^[ν i] w) v
      [SMOD J₀^n • (⊤ : Submodule Ah(R) X.M)] := by
  generalize (Finset.univ : Finset (Fin d)).toList = l
  induction l with
  | nil => exact SModEq.refl _
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons]
    generalize ν i = k
    induction k with
    | zero => exact ih
    | succ k hk =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact D_compatible X i r n hk


private theorem map_h_test (ha : a (algebraMap S Ah(R) Polynomial.X) = T.q) :
    a (algebraMap S Ah(R) h) = T.q-1 := by
  change a (algebraMap S Ah(R) (Polynomial.X - 1)) = _
  rw [map_sub, map_one, map_sub, map_one, ha]

/-- All ordered iterates commute with scalars raised to p^n at precision n.
After applying the unit map, the two evaluations of these powers agree. -/
private theorem sum_pow (c : Endpoints T F F a b) (Γ : (Fin d → ℕ) → T.B)
    (r : Ah(R)) (n : ℕ) (v : X.M) :
    testTaylorSum X T a c.first Γ (r^(p^n) • v) ≡
      b (r^(p^n)) • testTaylorSum X T a c.first Γ v
        [SMOD I₀^n • (⊤ : Submodule T.B ((ModuleCat.extendScalars a).obj X.M))] := by
  obtain ⟨s, hs⟩ := testTaylorSum_spec X c.first Γ (r^(p^n) • v) n
  obtain ⟨t, ht⟩ := testTaylorSum_spec X c.first Γ v n
  refine (hs (s ∪ t) Finset.subset_union_left).symm.trans (SModEq.trans ?_
    ((ht (s ∪ t) Finset.subset_union_right).smul (b (r^(p^n)))))
  rw [Finset.smul_sum]
  apply SModEq.sum
  intro ν _
  let η : X.M →+ (ModuleCat.extendScalars a).obj X.M :=
    ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app X.M).hom.toAddMonoidHom
  have hη (s : Ah(R)) (w : X.M) : η (s • w) = a s • η w :=
    ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app X.M).hom.map_smul s w
  have hu := adic_image (algebraMap S Ah(R) h) (T.q-1) p η
    (fun w => by rw [hη, map_h_test c.first]) n
    (SModEq.sub_mem.mp (ordered_compatible (p := p) X r n ν v))
  rw [map_sub, hη] at hu
  let D := fun z : X.M => (dirs).foldr (fun i w => (⇑(X.conn.D i))^[ν i] w) z
  change Γ ν • η (D (r^(p^n) • v)) ≡ b (r^(p^n)) • Γ ν • η (D v) [SMOD _]
  rw [smul_comm (b _) (Γ ν)]
  apply SModEq.smul
  refine (SModEq.trans (SModEq.sub_mem.mpr hu) (SModEq.sub_mem.mpr ?_))
  rw [← sub_smul]
  exact Submodule.smul_mem_smul (endpoint_pow c r n) Submodule.mem_top

end Iteration


section Semilinearity

local notation "I₀" => Ideal.span {(p : T.B), T.q - 1}
local notation "A₀" => S ⊗[ℤ] R

private theorem kill_level {B W : Type} [CommRing B] [AddCommGroup W] [Module B W]
    {I : Ideal B} {x : B} (hx : x ∈ I) (n : ℕ) (w : W ⧸ (I^n • (⊤ : Submodule B W))) :
    x^n • w = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hx n) Submodule.mem_top

local notation "L₀(" c "," X ")" => testTaylorSum X T a (Endpoints.first c) (pdTaylorCoeff T a b c)

private theorem sum_chart (c : Endpoints T F F a b) (X : QObj F) (r : A₀) (v : X.M) (n : ℕ) :
    L₀(c,X) (algebraMap A₀ Ah(R) r • v) ≡ b (algebraMap A₀ Ah(R) r) • L₀(c,X) v
      [SMOD I₀^n • (⊤ : Submodule T.B ((ModuleCat.extendScalars a).obj X.M))] := by
  let P := I₀^n • (⊤ : Submodule T.B ((ModuleCat.extendScalars a).obj X.M))
  let L := P.mkQ.toAddMonoidHom.comp L₀(c,X)
  let j := algebraMap A₀ Ah(R)
  let k := b.comp j
  have hmem (x : A₀) (h : ∀ w, L₀(c,X) (j x • w) ≡ b (j x) • L₀(c,X) w [SMOD P]) :
      x ∈ linearScalars j k L := by
    intro w
    change P.mkQ _ = k x • P.mkQ _
    rw [← map_smul]
    exact h w
  have hbase : ∀ s, F.lift.g.toRingHom s ∈ linearScalars j k L := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C s =>
      apply hmem
      intro w
      change L₀(c,X) (algebraMap A₀ Ah(R) (F.lift.g (algebraMap S (MvPolynomial (Fin d) S) s)) • w) ≡
        b (algebraMap A₀ Ah(R) (F.lift.g (algebraMap S (MvPolynomial (Fin d) S) s))) • L₀(c,X) w [SMOD P]
      rw [F.lift.g.commutes, ← IsScalarTower.algebraMap_apply, pdTaylorSum_base]
    | add s t hs ht => rw [map_add]; exact Subring.add_mem _ hs ht
    | mul_X s i hs =>
      rw [map_mul]
      refine Subring.mul_mem _ hs (hmem _ (fun w => ?_))
      change L₀(c,X) (F.lift.t i • w) ≡ b (F.lift.t i) • L₀(c,X) w [SMOD P]
      rw [pdTaylorSum_coord]
  have hp (s : A₀) : s^(p^n) ∈ linearScalars j k L := by
    refine hmem _ (fun w => ?_)
    rw [map_pow]
    exact sum_pow X c _ _ _ _
  have he := extend_scalars (p := p) _ F.lift.etale j k L n hbase hp
    (kill_level (Ideal.subset_span (Set.mem_insert _ _)) n) r v
  change P.mkQ _ = k r • P.mkQ _ at he
  rw [← map_smul] at he
  exact he

private theorem approximate_chart (r : Ah(R)) (n : ℕ) :
    ∃ (x : A₀) (y : Ah(R)), r = algebraMap A₀ Ah(R) x + algebraMap S Ah(R) (h^n) * y := by
  let J := Ideal.span {algebraMap S A₀ h}
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (r.val n)
  have hr : r - algebraMap A₀ Ah(R) x ∈ J^n • (⊤ : Submodule A₀ Ah(R)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hx.symm
  rw [show J = Ideal.span {algebraMap S A₀ h} from rfl,
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hr
  obtain ⟨y, -, hy⟩ := hr
  change (algebraMap S A₀ h)^n • y = _ at hy
  rw [Algebra.smul_def, ← map_pow, ← IsScalarTower.algebraMap_apply] at hy
  exact ⟨x, y, by rw [hy, add_sub_cancel]⟩

private theorem level_complete {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (M : ModuleCat.{0} A) [Module.Finite A M] [Module.Projective A M]
    (I : Ideal B) [IsAdicComplete I B] : IsAdicComplete I ((ModuleCat.extendScalars f).obj M) := by
  let : Algebra A B := f.toAlgebra
  exact IsAdicComplete.of_finite_projective I (B ⊗[A] M)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The entire completed chart acts
on the Taylor sum through the second endpoint. -/
theorem pdTaylorSum_smul (c : Endpoints T F F a b) (X : QObj F) (r : Ah(R)) (v : X.M) : L₀(c,X) (r • v) = b r • L₀(c,X) v := by
  have : Module.Finite Ah(R) X.M := X.finite
  have : Module.Projective Ah(R) X.M := X.projective
  have : IsAdicComplete I₀ T.B := T.complete
  have := level_complete a X.M I₀
  apply (IsHausdorff.eq_iff_smodEq (I := I₀)).mpr
  intro n
  obtain ⟨x, y, rfl⟩ := approximate_chart r n
  rw [add_smul, map_add, map_add, add_smul, mul_smul, map_mul, mul_smul, pdTaylorSum_base]
  refine (sum_chart c X x v n).add (SModEq.sub_mem.mpr ?_)
  rw [← smul_sub, map_pow, map_pow, map_h_test c.second]
  exact Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) n) Submodule.mem_top

end Semilinearity


section Transport

open CategoryTheory

private def linearGen {A B : Type} [CommRing A] [CommRing B]
    (b : A →+* B) (M : ModuleCat.{0} A) (N : ModuleCat.{0} B) (f : M →+ N)
    (h : ∀ r : A, ∀ v : M, f (r • v) = b r • f v) :
    M ⟶ (ModuleCat.restrictScalars b).obj N :=
  let : Module A N := Module.compHom N b
  ModuleCat.ofHom (show M →ₗ[A] N from
    { toFun := fun v => f v
      map_add' := map_add f
      map_smul' := h })

private def transportGen (c : Endpoints T F F a b) (X : QObj F) :
    X.M ⟶ (ModuleCat.restrictScalars b).obj ((ModuleCat.extendScalars a).obj X.M) :=
  linearGen b X.M ((ModuleCat.extendScalars a).obj X.M)
    (testTaylorSum X T a c.first (pdTaylorCoeff T a b c)) (pdTaylorSum_smul c X)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The integral Taylor map between
the scalar extensions at two endpoints of the same frame. -/
def pdTaylorTransport (T : PDTest p) (a b : Ah(R) →+* T.B) (c : Endpoints T F F a b)
    (X : QObj F) : (ModuleCat.extendScalars b).obj X.M ⟶ (ModuleCat.extendScalars a).obj X.M :=
  ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} b).homEquiv X.M _).symm (transportGen c X)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Evaluation on a generator is the
convergent ordered expansion. -/
theorem pdTaylorTransport_eval (c : Endpoints T F F a b) (X : QObj F) (v : X.M) :
    pdTaylorTransport T a b c X ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} b).unit.app X.M v) =
      testTaylorSum X T a c.first (pdTaylorCoeff T a b c) v := by
  let N := (ModuleCat.extendScalars a).obj X.M
  exact congrArg (fun f : X.M ⟶ (ModuleCat.restrictScalars b).obj N => f v)
    (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} b).homEquiv X.M N).apply_symm_apply
      (transportGen c X))

/-- The integral Taylor map intertwines dilation of the second endpoint
with the connection dilation on generators. -/
theorem pdTaylorTransport_dilation (c : Endpoints T F F a b) (X : QObj F) (i : Fin d)
    (c' : Endpoints T F F a (b.comp (F.lift.shift i).toRingHom)) (v : X.M) :
    pdTaylorTransport T a _ c' X
      ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} (b.comp (F.lift.shift i).toRingHom)).unit.app
        X.M v) =
    pdTaylorTransport T a b c X
      ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} b).unit.app X.M (X.conn.dilation i v)) := by
  rw [pdTaylorTransport_eval, pdTaylorTransport_eval]
  exact pdTaylorSum_dilation c X i c' v

end Transport

end Masullo.ADII.Scholze
