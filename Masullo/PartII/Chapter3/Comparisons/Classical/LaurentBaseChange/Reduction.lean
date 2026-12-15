module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Koszul
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Flat.Stability
import StacksFrontier.Homology.PseudoCoherent.Relative.Composition
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# The completed pushout modulo the prism equation and powers of p

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1814).
Complete, Equation (II.3.8.4.2), p. 210 (`2:eq:p-etale-scalar`, lines 17471–17482).

Finite precision detects both divisibility and the torsion classes.
We use flatness of the ordinary tensor product and boundedness of the two
prisms. No flatness assumption is made on the completed tensor product.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory
open scoped Pointwise

universe u
variable {S : Type u} [CommRing S]

section Exact

variable {M N : ModuleCat.{u} S}

/-- A comparison inducing isomorphisms at every finite precision
induces derived isomorphisms modulo all powers, provided both modules
have bounded power torsion. The two bounds can differ. -/
theorem exactMod_pow_of_bounded (r : S) (g : M ⟶ N)
    (hs : ∀ (n : ℕ) (y : N), ∃ (x : M) (z : N), y = g x + r ^ n • z)
    (hi : ∀ (n : ℕ) (x : M) (y : N), g x = r ^ n • y → ∃ t : M, x = r ^ n • t)
    (hM : ∃ c : ℕ, ∀ (x : M) (k : ℕ), r ^ k • x = 0 → r ^ c • x = 0)
    (hN : ∃ c : ℕ, ∀ (x : N) (k : ℕ), r ^ k • x = 0 → r ^ c • x = 0)
    (n : ℕ) : ExactMod (r ^ n) g := by
  refine ⟨hs n, ?_, ?_⟩
  · intro b x hx
    obtain ⟨c, hc⟩ := hN
    obtain ⟨s, y, hy⟩ := hs c x
    have h : g (b + r ^ n • s) = r ^ (n + c) • (-y) := by
      rw [map_add, map_smul, eq_neg_of_add_eq_zero_left hx, hy, smul_add, pow_add, mul_smul,
        smul_neg, smul_neg]
      abel
    obtain ⟨t, ht⟩ := hi _ _ _ h
    rw [ht, map_smul] at h
    have ht' := hc (g t + y) (n+c) (by rw [smul_add, h, smul_neg, neg_add_cancel])
    rw [smul_add] at ht'
    refine ⟨s - r ^ c • t, ?_, ?_⟩
    · rw [smul_sub, ← mul_smul, ← pow_add, ← ht]
      abel
    · rw [map_sub, map_smul, eq_neg_of_add_eq_zero_left ht', sub_neg_eq_add, ← hy]
  · intro b hb h0
    obtain ⟨c, hc⟩ := hM
    obtain ⟨t, rfl⟩ := hi c b 0 (by rw [h0, smul_zero])
    exact hc t (n+c) (by rwa [pow_add, mul_smul])

end Exact

section Bounds

open TauCeti

variable {p : ℕ} [Fact p.Prime] {M : Type u} [AddCommGroup M] [Module S M]
    (e : S)

local notation "π" => Submodule.mkQ (e • (⊤ : Submodule S M))

private theorem vanish (x : M) : π x = 0 ↔ ∃ y, x = e • y := by
  change (Submodule.Quotient.mk x : QuotSMulTop e M) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, eq_comm]

private theorem bounded_flat [Module.Flat S M] [DeltaRing p S] (P : Prism p S)
    (hb : P.IsBounded) (he : P.ideal = Ideal.span {e}) :
    ∃ c : ℕ, ∀ (x : QuotSMulTop e M) (k : ℕ),
      (p : S) ^ k • x = 0 → (p : S) ^ c • x = 0 := by
  obtain ⟨c, hc⟩ := P.isBounded_iff.mp hb
  refine ⟨c, fun x k hx => ?_⟩
  obtain ⟨x, rfl⟩ := (e • (⊤ : Submodule S M)).mkQ_surjective x
  rw [← map_smul, vanish] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  let r : Bool → S := fun i => if i then (p : S)^k else -e
  let z : Bool → M := fun i => if i then x else y
  have hz : ∑ i, r i • z i = 0 := by simp [r, z, hy]
  obtain ⟨n, a, t, ha, hr⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hz
  have hm (i : Fin n) : (p : S)^c * a true i ∈ P.ideal := by
    have hk : (p : S)^k * a true i ∈ P.ideal := by
      rw [he, Ideal.mem_span_singleton]
      exact ⟨a false i, by simpa [r, ← sub_eq_add_neg, sub_eq_zero] using hr i⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast] at hk ⊢
    exact hc _ ⟨k, hk⟩
  choose b hb' using fun i => Ideal.mem_span_singleton.mp (he ▸ hm i)
  refine ⟨∑ i, b i • t i, ?_⟩
  rw [show x = ∑ i, a true i • t i from ha true, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul, hb']

variable {U : Type u} [CommRing U] [Algebra S U]

private theorem bounded_stage [DeltaRing p U] (Q : Prism p U)
    (hb : Q.IsBounded) (he : Q.ideal = Ideal.span {algebraMap S U e}) :
    ∃ c : ℕ, ∀ (x : QuotSMulTop e U) (k : ℕ),
      (p : S) ^ k • x = 0 → (p : S) ^ c • x = 0 := by
  obtain ⟨c, hc⟩ := Q.isBounded_iff.mp hb
  refine ⟨c, fun x k hx => ?_⟩
  obtain ⟨x, rfl⟩ := (e • (⊤ : Submodule S U)).mkQ_surjective x
  have h (m : ℕ) : (p : S) ^ m • (Submodule.Quotient.mk x : QuotSMulTop e U) = 0 ↔
      (p : U ⧸ Q.ideal) ^ m * Ideal.Quotient.mk Q.ideal x = 0 := by
    change (p : S) ^ m • ((e • (⊤ : Submodule S U)).mkQ x) = 0 ↔ _
    rw [← map_smul, vanish, ← map_natCast (Ideal.Quotient.mk Q.ideal),
      ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, he, Ideal.mem_span_singleton]
    simp only [Algebra.smul_def, map_pow, map_natCast, dvd_def]
  exact (h c).mpr (hc _ ⟨k, (h k).mp hx⟩)

end Bounds

section Precision

private theorem scalar_iso_iff (e : S) {M N : ModuleCat.{u} S} (f : M ⟶ N) :
    IsIso ((scalarReduction e).map f) ↔
      (∀ y : N, ∃ (x : M) (z : N), y = f x + e • z) ∧
      (∀ (x : M) (y : N), f x = e • y → ∃ t : M, x = e • t) := by
  let g := (scalarReduction e).map f
  let q (A : ModuleCat.{u} S) := (e • (⊤ : Submodule S A)).mkQ
  have h (x : M) : g (q M x) = q N (f x) := rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rintro ⟨hi, hs⟩
    constructor
    · intro y
      obtain ⟨x, hx⟩ := hs (q N y)
      obtain ⟨x, rfl⟩ := (e • (⊤ : Submodule S M)).mkQ_surjective x
      have hy : q N (y - f x) = 0 := by rw [map_sub, ← h]; exact sub_eq_zero.mpr hx.symm
      obtain ⟨z, hz⟩ := (vanish e _).mp hy
      exact ⟨x, z, (sub_eq_iff_eq_add'.mp hz)⟩
    · intro x y hy
      apply (vanish e x).mp
      apply hi
      change g (q M x) = g 0
      rw [h, map_zero]
      exact (vanish e _).mpr ⟨y, hy⟩
  · rintro ⟨hs, hi⟩
    constructor
    · apply (injective_iff_map_eq_zero g.hom).mpr
      intro x hx
      obtain ⟨x, rfl⟩ := (e • (⊤ : Submodule S M)).mkQ_surjective x
      obtain ⟨y, hy⟩ := (vanish e (f x)).mp hx
      exact (vanish e x).mpr (hi x y hy)
    · intro y
      obtain ⟨y, rfl⟩ := (e • (⊤ : Submodule S N)).mkQ_surjective y
      obtain ⟨x, z, hz⟩ := hs y
      refine ⟨q M x, ?_⟩
      change g (q M x) = q N y
      rw [h, hz, map_add, show q N (e • z) = 0 from (vanish e _).mpr ⟨z, rfl⟩, add_zero]

variable {U : Type u} [CommRing U] [Algebra S U] (e r : S)

local notation "H" => Ideal.span {algebraMap S U r} ⊔ Ideal.span {algebraMap S U e}
local notation "W" => AdicCompletion H U
local notation "j" => algebraMap U W
local notation:max "J(" T ")" => Ideal.span {algebraMap S T r} ⊔ Ideal.span {algebraMap S T e}
local notation:max "π(" T ")" => Submodule.mkQ (e • (⊤ : Submodule S T))

private theorem mem_pair (x : U) : x ∈ J(U) ↔ ∃ a b : U, x = r • a + e • b := by
  simp only [Submodule.mem_sup, Ideal.mem_span_singleton, dvd_def, Algebra.smul_def]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩

private theorem mod_mem_pair (x : U) : x ∈ J(U) ↔ ∃ v : QuotSMulTop e U, π(U) x = r • v := by
  rw [mem_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨π(U) a, by rw [map_add, map_smul, (vanish e _).mpr ⟨b, rfl⟩, add_zero]⟩
  · rintro ⟨v, hv⟩
    obtain ⟨a, rfl⟩ := (e • (⊤ : Submodule S U)).mkQ_surjective v
    rw [← map_smul, ← sub_eq_zero, ← map_sub, vanish] at hv
    obtain ⟨b, hb⟩ := hv
    exact ⟨a, b, sub_eq_iff_eq_add'.mp hb⟩

private theorem doubleReduction_iso {V : Type u} [CommRing V] [Algebra S V]
    (f : U →ₐ[S] V)
    (hs : ∀ y : V, ∃ x : U, y - f x ∈ J(V))
    (hi : ∀ x : U, f x ∈ J(V) → x ∈ J(U)) :
    IsIso ((scalarReduction r).map
      ((scalarReduction e).map (ModuleCat.ofHom f.toLinearMap))) := by
  rw [scalar_iso_iff]
  constructor
  · intro y
    obtain ⟨y, rfl⟩ := (e • (⊤ : Submodule S V)).mkQ_surjective y
    obtain ⟨x, hx⟩ := hs y
    obtain ⟨v, hv⟩ := (mod_mem_pair e r _).mp hx
    rw [map_sub] at hv
    exact ⟨π(U) x, v, sub_eq_iff_eq_add'.mp hv⟩
  · intro x y hy
    obtain ⟨x, rfl⟩ := (e • (⊤ : Submodule S U)).mkQ_surjective x
    exact (mod_mem_pair e r x).mp (hi x ((mod_mem_pair e r _).mpr ⟨y, hy⟩))

private theorem completed_congruence {I K : Ideal U} (hfg : I.FG) {n : ℕ} (h : I ^ n ≤ K) :
    let i := algebraMap U (AdicCompletion I U)
    (∀ y : AdicCompletion I U, ∃ x : U, y - i x ∈ K.map i) ∧
    (∀ x : U, i x ∈ K.map i → x ∈ K) := by
  intro i
  constructor
  · intro y
    obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg n y
    exact ⟨x, Ideal.map_mono h hx⟩
  · intro x hx
    obtain ⟨a, ha, he⟩ := AdicCompletion.exists_mem_mk_eq_evalₐ hx n
    have ha' := Ideal.Quotient.eq.mp (he.trans (AdicCompletion.evalₐ_of I n x))
    simpa only [sub_sub_cancel] using sub_mem ha (h ha')

/-- Completion at the joint ideal preserves the simultaneous quotient
by any two prescribed powers. This includes zero exponents. -/
theorem completed_doubleReduction (n k : ℕ) :
    let f := IsScalarTower.toAlgHom S U W
    IsIso ((scalarReduction (r ^ n)).map
      ((scalarReduction (e ^ k)).map (ModuleCat.ofHom f.toLinearMap))) := by
  let I := Ideal.span {algebraMap S U r} ⊔ Ideal.span {algebraMap S U e}
  let K := Ideal.span {algebraMap S U (r ^ n)} ⊔ Ideal.span {algebraMap S U (e ^ k)}
  have hfg : I.FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have h : I ^ (n+k) ≤ K := by
    apply Ideal.sup_pow_add_le_pow_sup_pow.trans
    simp only [K, Ideal.span_singleton_pow, map_pow, le_refl]
  have hm := completed_congruence hfg h
  dsimp only [K] at hm
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at hm
  exact doubleReduction_iso _ _ _ hm.1 hm.2

end Precision

section Diagram

open scoped TensorProduct ChangeOfRings

private theorem completion_iso_pow {U : Type u} [CommRing U] [Algebra S U]
    (e : S) (p : ℕ) (I : Ideal U)
    (hi : I = Ideal.span {(p : U)} ⊔ Ideal.span {algebraMap S U e}) (n k : ℕ) :
    let f := IsScalarTower.toAlgHom S U (AdicCompletion I U)
    IsIso ((scalarReduction ((p : S) ^ n)).map
      ((scalarReduction (e ^ k)).map (ModuleCat.ofHom f.toLinearMap))) := by
  rw [← map_natCast (algebraMap S U)] at hi
  subst I
  exact completed_doubleReduction e (p : S) n k

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D) (a : SimplexCategory)

local instance laurentBaseChangePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "B" => CompletedBase G p
local notation "X" => D.algebras.obj a
local notation "Y" => L.charts.obj a
local notation "extX" => (Functor.obj (ModuleCat.extendScalars (algebraMap B B'))
  (ModuleCat.of B X) : ModuleCat B')
local notation "U" => B' ⊗[B] X
local notation "H" => Ideal.span {(p.val : U)} ⊔ Ideal.span {algebraMap B' U T.e}
local notation "W" => AdicCompletion H U
local notation "j" => IsScalarTower.toAlgHom B' U W

private theorem pushout_iso (hD : D.IsCechAlexander) :
    let P := T.completedPushout D a hD
    ∃ b : P.obj ≅ Y, ∀ x : X, b.hom.hom (P.fromChart x) = L.fromChart a x := by
  intro P
  obtain ⟨f, ⟨hf, _⟩, _⟩ := P.universal Y (L.stage a) (L.fromChart a) (L.base a) (L.delta a)
  obtain ⟨g, ⟨hg, _⟩, _⟩ := L.universal a P.obj P.stage P.fromChart P.base P.delta
  have h (x : X) : f.hom (P.fromChart x) = L.fromChart a x := RingHom.congr_fun hf x
  have h' (x : X) : g.hom (L.fromChart a x) = P.fromChart x := RingHom.congr_fun hg x
  refine ⟨⟨f, g, ?_, ?_⟩, h⟩
  · apply P.hom_ext hD P.stage
    exact fun x => (congrArg g.hom (h x)).trans (h' x)
  · apply (L.pushout a).hom_ext hD (L.stage a)
    exact fun x => (congrArg f.hom (h' x)).trans (h x)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The component of the actual comparison
is the adic completion map, up to the canonical module identifications
on both sides. This holds for every choice of the pushouts. -/
theorem tensorComparison_factor (hD : D.IsCechAlexander) :
    ∃ (i : extX ≅ ModuleCat.of B' U) (b : ModuleCat.of B' W ≅ ModuleCat.of B' Y),
      L.tensorComparison.app a = i.hom ≫ ModuleCat.ofHom (j).toLinearMap ≫ b.hom := by
  let i : extX ≅ ModuleCat.of B' U :=
    PseudoCoherence.extendScalarsAlgebraMapObjIso (ModuleCat.of B X)
  obtain ⟨c, hc⟩ := L.pushout_iso a hD
  let F := forget₂ (CommAlgCat B') (AlgCat B') ⋙ forget₂ (AlgCat B') (ModuleCat B')
  refine ⟨i, F.mapIso c, ?_⟩
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact (L.tensorComparison_one a x).trans (hc x).symm

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. In each simplicial degree the comparison
identifies the ordinary reductions by eᵏ and pⁿ for all k and n. -/
theorem tensorComparison_modPow (hD : D.IsCechAlexander) (n k : ℕ) :
    IsIso ((scalarReduction ((p.val : B') ^ n)).map
      ((scalarReduction (T.e ^ k)).map (L.tensorComparison.app a))) := by
  obtain ⟨i, b, hf⟩ := L.tensorComparison_factor a hD
  have h := completion_iso_pow T.e p.val (H) rfl n k
  rw [hf, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The extended module in one degree is flat over the perfect target.
No completed tensor product occurs on this side. -/
theorem tensorComparison_flat (hD : D.IsCechAlexander) :
    Module.Flat B' extX := by
  have := cechAlexander_flat_completedBase D hD a
  let i : extX ≅ ModuleCat.of B' U :=
    PseudoCoherence.extendScalarsAlgebraMapObjIso (ModuleCat.of B X)
  exact Module.Flat.of_linearEquiv i.toLinearEquiv

/-- Multiplication by the Cartier equation is injective on both sides
of the degreewise comparison. -/
theorem tensorComparison_regular (hD : D.IsCechAlexander) :
    IsSMulRegular extX T.e ∧ IsSMulRegular Y T.e := by
  let := T.delta
  let := (L.stage a).delta
  let o : T.prism.Orientation := ⟨T.e, T.generated⟩
  let o' : (L.stage a).prism.Orientation := ⟨_, (L.stage a).ideal_eq⟩
  have := tensorComparison_flat (B' := B') (D := D) a hD
  exact ⟨Module.Flat.isSMulRegular_of_isRegular o.isRegular,
    (isSMulRegular_algebraMap_iff Y).mp o'.isRegular.isSMulRegular⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. After reducing by the Cartier equation
the comparison passes the derived pⁿ test, including the torsion term. -/
theorem tensorComparison_exactMod (hD : D.IsCechAlexander) (n : ℕ) :
    ExactMod ((p.val : B') ^ n) ((scalarReduction T.e).map (L.tensorComparison.app a)) := by
  let := T.delta
  let := (L.stage a).delta
  have := tensorComparison_flat (B' := B') (D := D) a hD
  have hp (k : ℕ) : IsIso ((scalarReduction ((p.val : B') ^ k)).map
      ((scalarReduction T.e).map (L.tensorComparison.app a))) := by
    have hk := L.tensorComparison_modPow a hD k 1
    rw [pow_one] at hk
    exact hk
  have h (k : ℕ) := (scalar_iso_iff _ _).mp (hp k)
  have hY := bounded_stage T.e (L.stage a).prism (L.stage a).bounded (L.stage a).ideal_eq
  exact exactMod_pow_of_bounded _ _ (fun k => (h k).1) (fun k => (h k).2)
    (bounded_flat (M := extX) T.e T.prism T.bounded T.generated) hY n

end Diagram

end Masullo.ADIV.PrimeComparison.LaurentChart
