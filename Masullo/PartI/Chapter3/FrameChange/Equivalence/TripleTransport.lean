module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients.Linear
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.BaseChange
public import Masullo.PartI.Chapter3.FrameChange.Equivalence
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TripleTransport.Convolution
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TripleTransport.Leibniz
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.3, p. 29. Complete (2026-12-13), (I.3.5.7.2), p. 112.

The integral cocycle for three lifts of one frame. Modulo each power of
(p, q−1), the unit images of the iterates have finite support. Regroup the
double sum on that support, apply the coefficient identity, and use
separatedness of the finite projective scalar extension. The same finite
support argument, with the Newton product law in place of convolution,
gives compatibility with the tensor product. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {T : PDTest p} {a b c : Ah(R) →+* T.B}

open Finset CategoryTheory

section Sums

variable {B W : Type} [CommRing B] [AddCommGroup W] [Module B W]

local notation "I" => Fin d → ℕ

private def Sums (f : (I) → W) (z : W) :=
  ∃ s : Finset (I), ∀ t : Finset (I), s ⊆ t → ∑ i ∈ t, f i = z

private theorem Sums.outside {f : (I) → W} {z : W} (h : Sums f z) :
    ∃ s : Finset (I), ∀ i ∉ s, f i = 0 := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun i hi => ?_⟩
  have h0 := hs (insert i s) (subset_insert ..)
  rw [sum_insert hi, hs _ (Subset.refl s)] at h0
  exact add_right_cancel (h0.trans (zero_add z).symm)

private theorem Sums.support {f : (I) → W} {z : W} (h : Sums f z)
    (s : Finset (I)) (hf : ∀ i ∉ s, f i = 0) : z = ∑ i ∈ s, f i := by
  obtain ⟨t, ht⟩ := h
  rw [← ht (s ∪ t) subset_union_right]
  exact (sum_subset subset_union_left (fun i _ hi => hf i hi)).symm

private def pair (z : Fin d → ℕ × ℕ) : (I) × (I) := (fun i => (z i).1, fun i => (z i).2)

private theorem pair_inj : Function.Injective (pair (d := d)) := by
  intro a b he
  funext i
  exact Prod.ext (congrFun (congrArg Prod.fst he) i) (congrFun (congrArg Prod.snd he) i)

private def splits (ν : I) :=
  (Fintype.piFinset (fun i => antidiagonal (ν i))).image pair

private theorem mem_splits {ν : I} {e : (I) × (I)} :
    e ∈ splits ν ↔ e.1 + e.2 = ν := by
  rw [splits, mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact funext (fun i => mem_antidiagonal.mp (Fintype.mem_piFinset.mp hz i))
  · intro h
    exact ⟨fun i => (e.1 i, e.2 i),
      Fintype.mem_piFinset.mpr (fun i => mem_antidiagonal.mpr (congrFun h i)), rfl⟩

/-- At a fixed precision restrict both sums to the projections of the
finite set of splittings of the support, then regroup by total index. -/
private theorem convolution_apply (F G A : (I) → B)
    (hc : ∀ ν : I, ∑ z ∈ Fintype.piFinset (fun i => antidiagonal (ν i)),
      F (fun i => (z i).1) * G (fun i => (z i).2) = A ν)
    (Z U : (I) → W) {y w v : W} (hZ : Sums Z w)
    (hU : ∀ i, Sums (fun k => F k • Z (k+i)) (U i))
    (hY : Sums (fun i => G i • U i) y) (hV : Sums (fun i => A i • Z i) v) : y = v := by
  obtain ⟨s, hz⟩ := hZ.outside
  let D := s.biUnion splits
  have hd (e : (I) × (I)) : e ∈ D ↔ e.1 + e.2 ∈ s := by
    simp only [D, mem_biUnion, mem_splits]
    exact ⟨fun ⟨_, h, he⟩ => he.symm ▸ h, fun h => ⟨_, h, rfl⟩⟩
  let l := D.image Prod.fst
  let r := D.image Prod.snd
  have hu (i : I) : U i = ∑ k ∈ l, F k • Z (k+i) := by
    refine (hU i).support l (fun k hk => ?_)
    rw [hz _ (fun h => hk (mem_image_of_mem Prod.fst ((hd (k,i)).mpr h))), smul_zero]
  have hy : y = ∑ i ∈ r, G i • U i := by
    refine hY.support r (fun i hi => ?_)
    rw [hu, sum_eq_zero, smul_zero]
    intro k _
    rw [hz _ (fun h => hi (mem_image_of_mem Prod.snd ((hd (k,i)).mpr h))), smul_zero]
  let H := fun e : (I) × (I) => (F e.1 * G e.2) • Z (e.1+e.2)
  have hx (ν : I) : ∑ e ∈ splits ν, H e = A ν • Z ν := by
    rw [← hc, sum_smul, splits, sum_image pair_inj.injOn]
    refine sum_congr rfl (fun z hz => ?_)
    unfold H
    rw [mem_splits.mp (mem_image_of_mem pair hz)]
    rfl
  have disj : Set.PairwiseDisjoint (↑s : Set (I)) splits := by
    intro i _ k _ h
    exact disjoint_left.mpr (fun _ hi hk => h ((mem_splits.mp hi).symm.trans (mem_splits.mp hk)))
  calc
    y = ∑ e ∈ l ×ˢ r, H e := by
      rw [hy, sum_product_right]
      simp only [hu, smul_sum, H, mul_comm (F _) (G _), mul_smul]
    _ = ∑ e ∈ D, H e := by
      symm
      apply sum_subset
      · exact fun e he => mem_product.mpr ⟨mem_image_of_mem Prod.fst he, mem_image_of_mem Prod.snd he⟩
      · intro e _ he
        unfold H
        rw [hz _ (mt (hd e).mpr he), smul_zero]
    _ = v := by
      rw [show D = s.biUnion splits from rfl, sum_biUnion disj]
      simp only [hx]
      exact (hV.support s (fun i hi => by rw [hz i hi, smul_zero])).symm

end Sums

section Operators

variable (X : QObj F)

private def iter (ν : Fin d → ℕ) (l : List (Fin d)) (v : X.M) :=
  l.foldr (fun i w => (⇑(X.conn.D i))^[ν i] w) v

private theorem iter_pass (ν : Fin d → ℕ) (l : List (Fin d)) (i : Fin d) (m : ℕ) (v : X.M) :
    iter X ν l ((⇑(X.conn.D i))^[m] v) = (⇑(X.conn.D i))^[m] (iter X ν l v) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have h : Function.Commute (X.conn.D k) (X.conn.D i) := X.conn.comm k i
    exact (congrArg (⇑(X.conn.D k))^[ν k] ih).trans (h.iterate_iterate (ν k) m _)

private theorem iter_add (μ ν : Fin d → ℕ) (l : List (Fin d)) (v : X.M) :
    iter X ν l (iter X μ l v) = iter X (ν+μ) l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (⇑(X.conn.D i))^[ν i] (iter X ν l ((⇑(X.conn.D i))^[μ i] (iter X μ l v))) =
      (⇑(X.conn.D i))^[ν i + μ i] (iter X (ν+μ) l v)
    rw [iter_pass, ih, ← Function.iterate_add_apply]

end Operators

section Composition

local notation "I₀" => Ideal.span {(p : T.B), T.q - 1}
local notation "dirs" => Finset.toList (Finset.univ : Finset (Fin d))

private def incl (a : Ah(R) →+* T.B) (X : QObj F) (v : X.M) :
    (ModuleCat.extendScalars a).obj X.M :=
  (ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app X.M v

private theorem sums_mod (X : QObj F) (ha : a (algebraMap S Ah(R) Polynomial.X) = T.q)
    (Γ : (Fin d → ℕ) → T.B) (v : X.M) {W : Type} [AddCommGroup W] [Module T.B W]
    (f : ((ModuleCat.extendScalars a).obj X.M) →ₗ[T.B] W) (n : ℕ) :
    let P := I₀^n • (⊤ : Submodule T.B W)
    Sums (fun i => Γ i • P.mkQ (f (incl a X (iter X i dirs v))))
      (P.mkQ (f (testTaylorSum X T a ha Γ v))) := by
  intro P
  obtain ⟨s, hs⟩ := testTaylorSum_spec X ha Γ v n
  refine ⟨s, fun t ht => ?_⟩
  have h : f ((∑ i ∈ t, Γ i • incl a X (iter X i dirs v)) - testTaylorSum X T a ha Γ v) ∈ P := by
    refine Submodule.smul_induction_on (SModEq.sub_mem.mp (hs t ht)) ?_ ?_
    · intro r hr w _
      rw [map_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro x y hx hy
      rw [map_add]
      exact P.add_mem hx hy
  rw [map_sub] at h
  have he : P.mkQ (f (∑ i ∈ t, Γ i • incl a X (iter X i dirs v))) =
      P.mkQ (f (testTaylorSum X T a ha Γ v)) := SModEq.sub_mem.mpr h
  simpa only [map_sum, map_smul] using he

private theorem compose_mod (ab : Endpoints T F F a b) (bc : Endpoints T F F b c)
    (ac : Endpoints T F F a c) (X : QObj F) (v : X.M) (n : ℕ) :
    pdTaylorTransport T a b ab X (testTaylorSum X T b bc.first (pdTaylorCoeff T b c bc) v) ≡
      testTaylorSum X T a ac.first (pdTaylorCoeff T a c ac) v
      [SMOD I₀^n • (⊤ : Submodule T.B ((ModuleCat.extendScalars a).obj X.M))] := by
  let P := I₀^n • (⊤ : Submodule T.B ((ModuleCat.extendScalars a).obj X.M))
  let Z := fun i => P.mkQ (incl a X (iter X i dirs v))
  let L := (pdTaylorTransport T a b ab X).hom
  let U := fun i => P.mkQ (L (incl b X (iter X i dirs v)))
  have hZ : Sums Z (P.mkQ (testTaylorSum X T a ab.first (fun _ => 1) v)) := by
    simpa only [Z, LinearMap.id_apply, one_smul] using
      sums_mod X ab.first (fun _ => 1) v LinearMap.id n
  have hU (i) : Sums (fun k => pdTaylorCoeff T a b ab k • Z (k+i)) (U i) := by
    have he : L (incl b X (iter X i dirs v)) =
        testTaylorSum X T a ab.first (pdTaylorCoeff T a b ab) (iter X i dirs v) :=
      pdTaylorTransport_eval ab X _
    unfold U
    rw [he]
    simpa only [Z, LinearMap.id_apply, iter_add] using
      sums_mod X ab.first (pdTaylorCoeff T a b ab) (iter X i dirs v) LinearMap.id n
  exact convolution_apply _ _ _ (pdTaylorCoeff_cocycle ab bc ac) Z U hZ hU
    (sums_mod X bc.first (pdTaylorCoeff T b c bc) v L n)
    (sums_mod X ac.first (pdTaylorCoeff T a c ac) v LinearMap.id n)

private theorem separated_extension {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (M : ModuleCat.{0} A) [Module.Finite A M] [Module.Projective A M]
    (I : Ideal B) [IsAdicComplete I B] : IsHausdorff I ((ModuleCat.extendScalars f).obj M) := by
  let : Algebra A B := f.toAlgebra
  exact (IsAdicComplete.of_finite_projective I (B ⊗[A] M)).toIsHausdorff

/-- Paper: Complete (I.3.5.7.2), p. 112, and ADII v1, Lemma 9.4.3, p. 29.
For three lifts of a frame the integral transports from c to b to a compose
to the direct transport from c to a on the complete scalar extensions. -/
theorem pdTaylorTransport_cocycle (ab : Endpoints T F F a b) (bc : Endpoints T F F b c)
    (ac : Endpoints T F F a c) (X : QObj F) :
    pdTaylorTransport T b c bc X ≫ pdTaylorTransport T a b ab X =
      pdTaylorTransport T a c ac X := by
  have : Module.Finite Ah(R) X.M := X.finite
  have : Module.Projective Ah(R) X.M := X.projective
  have : IsAdicComplete I₀ T.B := T.complete
  have := separated_extension a X.M I₀
  refine ModuleCat.ExtendScalars.hom_ext fun v => ?_
  change pdTaylorTransport T a b ab X (pdTaylorTransport T b c bc X (incl c X v)) =
    pdTaylorTransport T a c ac X (incl c X v)
  rw [incl, pdTaylorTransport_eval, pdTaylorTransport_eval]
  exact (IsHausdorff.eq_iff_smodEq (I := I₀)).mpr (compose_mod ab bc ac X v)

end Composition

/-- The transport for a repeated endpoint is the identity on the entire module. -/
theorem pdTaylorTransport_diag (aa : Endpoints T F F a a) (X : QObj F) :
    pdTaylorTransport T a a aa X = 𝟙 _ := by
  refine ModuleCat.ExtendScalars.hom_ext fun v => ?_
  exact (pdTaylorTransport_eval aa X v).trans
    (testTaylorSum_diagonal X aa.first (pdTaylorCoeff_diag T a aa) v)

/-- Transport commutes with extension of every horizontal map. -/
theorem pdTaylorTransport_natural (ab : Endpoints T F F a b) {X Y : QObj F} (f : X ⟶ Y) :
    (ModuleCat.extendScalars b).map (ModuleCat.ofHom f.f) ≫ pdTaylorTransport T a b ab Y =
      pdTaylorTransport T a b ab X ≫ (ModuleCat.extendScalars a).map (ModuleCat.ofHom f.f) := by
  refine ModuleCat.ExtendScalars.hom_ext fun v => ?_
  change pdTaylorTransport T a b ab Y (incl b Y (f.f v)) =
    (ModuleCat.extendScalars a).map (ModuleCat.ofHom f.f) (pdTaylorTransport T a b ab X (incl b X v))
  simp only [incl, pdTaylorTransport_eval, testTaylorSum_natural]

section Isomorphism

open ModuleCat MixedTest

/-- Reversing the endpoints gives the inverse, as a module map. -/
theorem pdTaylorTransport_comp_reverse (ab : Endpoints T F F a b) (ba : Endpoints T F F b a)
    (X : QObj F) :
    pdTaylorTransport T a b ab X ≫ pdTaylorTransport T b a ba X = 𝟙 _ := by
  have bb : Endpoints T F F b b :=
    ⟨ab.second, ab.second, fun r => by rw [sub_self]; exact T.J.zero_mem, ab.y, ab.y⟩
  exact (pdTaylorTransport_cocycle ba ab bb X).trans (pdTaylorTransport_diag bb X)

/-- Paper: Complete (I.3.5.7.1)–(I.3.5.7.2), p. 112. The comparison
between lifts of one frame as a natural isomorphism of evaluations. -/
def pdTaylorIso (ab : Endpoints T F F a b) :
    QObj.forget F ⋙ extendScalars b ≅ QObj.forget F ⋙ extendScalars a :=
  let ba : Endpoints T F F b a :=
    ⟨ab.second, ab.first, fun r => by rw [← neg_sub]; exact neg_mem (ab.agree r), ab.y, ab.x⟩
  NatIso.ofComponents (fun X =>
    { hom := pdTaylorTransport T a b ab X
      inv := pdTaylorTransport T b a ba X
      hom_inv_id := pdTaylorTransport_comp_reverse ab ba X
      inv_hom_id := pdTaylorTransport_comp_reverse ba ab X })
    (fun {_ _} f => pdTaylorTransport_natural ab f)

/-- The component of the comparison is the actual integral Taylor map. -/
theorem pdTaylorIso_hom_app (ab : Endpoints T F F a b) (X : QObj F) :
    (pdTaylorIso ab).hom.app X = pdTaylorTransport T a b ab X := by rfl

/-- The inverse component is the Taylor map with the endpoints exchanged. -/
theorem pdTaylorIso_inv_app (ab : Endpoints T F F a b) (ba : Endpoints T F F b a) (X : QObj F) :
    (pdTaylorIso ab).inv.app X = pdTaylorTransport T b a ba X := by rfl

/-- Paper: Complete (I.3.5.7.2), p. 112. The cocycle as an identity of
natural isomorphisms of the three evaluation functors. -/
theorem pdTaylorIso_cocycle (ab : Endpoints T F F a b) (bc : Endpoints T F F b c)
    (ac : Endpoints T F F a c) :
    pdTaylorIso bc ≪≫ pdTaylorIso ab = pdTaylorIso ac := by
  apply Iso.ext
  exact NatTrans.ext (funext (pdTaylorTransport_cocycle ab bc ac))

variable {U : PDTest p} {a' b' : Ah(R) →+* U.B}

/-- The Taylor map commutes with the canonical scalar change on all vectors.
Endpoint compatibility suffices in addition to the δ-map property. -/
theorem pdTaylorTransport_change (ab : Endpoints T F F a b) (f : T.B →+* U.B)
    (hf : DeltaRing.IsDeltaMap p f) (ha : f.comp a = a') (hb : f.comp b = b')
    (ab' : Endpoints U F F a' b') (X : QObj F) :
    pdTaylorTransport T a b ab X ≫ push f ha X.M =
      push f hb X.M ≫ (restrictScalars f).map (pdTaylorTransport U a' b' ab' X) := by
  subst a' b'
  refine ExtendScalars.hom_ext fun v => ?_
  change push f (a := a) rfl X.M (pdTaylorTransport T a b ab X (gen b X.M v)) =
    pdTaylorTransport U _ _ ab' X (push f (a := b) rfl X.M (gen b X.M v))
  rw [push_gen, gen, gen, pdTaylorTransport_eval, pdTaylorTransport_eval]
  exact testTaylorSum_map (𝟙 X) ab.first f ab'.first
    (pdTaylorCoeff_change T a b ab U f hf ab') (push f rfl X.M) (push_gen f rfl X.M) v

/-- Paper: Complete §I.3.5.7, p. 112. Pullback along a map of tests
identifies the integral comparison with that of the new endpoints. -/
theorem pdTaylorIso_pull (ab : Endpoints T F F a b) (f : T.B →+* U.B)
    (hf : DeltaRing.IsDeltaMap p f) (ha : f.comp a = a') (hb : f.comp b = b')
    (ab' : Endpoints U F F a' b') :
    pull f ha hb (pdTaylorIso ab) = pdTaylorIso ab' := by
  apply Iso.ext
  refine NatTrans.ext (funext fun X => ?_)
  refine ExtendScalars.hom_ext fun v => ?_
  refine (pull_gen f ha hb (pdTaylorIso ab) X v).trans ?_
  have he := congrArg (fun g => g (gen b X.M v)) (pdTaylorTransport_change ab f hf ha hb ab' X)
  change push f ha X.M (pdTaylorTransport T a b ab X (gen b X.M v)) =
    pdTaylorTransport U _ _ ab' X (push f hb X.M (gen b X.M v)) at he
  exact he.trans (congrArg (pdTaylorTransport U _ _ ab' X) (push_gen f hb X.M v))

end Isomorphism

section Tensor

open ModuleCat PDNewton
open CategoryTheory.MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

local notation "I" => Fin d → ℕ
local notation "J" => (I) × (I)
local notation "I₀" => Ideal.span {(p : T.B), T.q - 1}
local notation "dirs" => Finset.toList (Finset.univ : Finset (Fin d))
local notation "lev(" V "," n ")" => I₀ ^ n • (⊤ : Submodule T.B V)

private theorem tensor_sum {W : Type} [AddCommGroup W] [Module T.B W]
    (ab : Endpoints T F F a b) (H : (I) → W) (Z : (J) → W) (s : Finset (J)) (y : W)
    (hy : Sums (fun ν => pdTaylorCoeff T a b ab ν • H ν) y)
    (he : ∀ ν : I, H ν = ∑ e ∈ s,
      (∏ i, productCoeff T.q (a (F.lift.t i)) (e.1 i) (e.2 i) (ν i)) • Z e) :
    y = ∑ e ∈ s, (pdTaylorCoeff T a b ab e.1 * pdTaylorCoeff T a b ab e.2) • Z e := by
  obtain ⟨t, ht⟩ := hy
  let m := t.sup (fun ν => ∑ i, ν i)
  let k := s.sup (fun e => ∑ i, (e.1 i + e.2 i))
  let N := max m k + 1
  have hN : ∀ e ∈ s, ∀ i, e.1 i + e.2 i < N := by
    intro e hs i
    have hl : e.1 i + e.2 i ≤ k := le_trans
      (single_le_sum (f := fun j => e.1 j + e.2 j) (fun _ _ => Nat.zero_le _) (mem_univ i))
      (le_sup (f := fun z : J => ∑ j, (z.1 j + z.2 j)) hs)
    exact Nat.lt_succ_of_le (le_trans hl (le_max_right _ _))
  have hbox : t ⊆ Fintype.piFinset (fun _ : Fin d => range N) := by
    intro ν hν
    refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
    have hl : ν i ≤ m := le_trans (single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (mem_univ i))
      (le_sup (f := fun z : I => ∑ j, z j) hν)
    exact Nat.lt_succ_of_le (le_trans hl (le_max_left _ _))
  rw [← ht _ hbox]
  simp only [he, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← pdTaylorCoeff_product ab e.1 e.2 N (hN e he), sum_smul]
  refine sum_congr rfl fun ν _ => ?_
  rw [mul_comm, mul_smul]

/-- One finite support works after every linear map to the chosen target. -/
private theorem uniform_support (X : QObj F) (ha : a (algebraMap S Ah(R) Polynomial.X) = T.q)
    (v : X.M) (n : ℕ) (W : Type) [AddCommGroup W] [Module T.B W] :
    ∃ s : Finset (I), ∀ i ∉ s, ∀ f : ((extendScalars a).obj X.M) →ₗ[T.B] W,
      (lev(W,n)).mkQ (f (incl a X (iter X i dirs v))) = 0 := by
  obtain ⟨s, hs⟩ := (sums_mod X ha (fun _ => 1) v LinearMap.id n).outside
  refine ⟨s, fun i hi f => ?_⟩
  have h := hs i hi
  rw [one_smul, LinearMap.id_apply] at h
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine Submodule.smul_induction_on ((Submodule.Quotient.mk_eq_zero _).mp h) ?_ ?_
  · intro x hx w _
    rw [map_smul]
    exact Submodule.smul_mem_smul hx Submodule.mem_top
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

private theorem bilinear_sum (X Y : QObj F) (ha : a (algebraMap S Ah(R) Polynomial.X) = T.q)
    (Γ : (I) → T.B) (v : X.M) (w : Y.M) (n : ℕ) {W : Type} [AddCommGroup W] [Module T.B W]
    (β : ((extendScalars a).obj X.M) →ₗ[T.B] ((extendScalars a).obj Y.M) →ₗ[T.B] W) :
    let P := lev(W,n)
    let Z := fun e : J => P.mkQ (β (incl a X (iter X e.1 dirs v)) (incl a Y (iter Y e.2 dirs w)))
    ∃ s : Finset (J), (∀ e ∉ s, Z e = 0) ∧
      P.mkQ (β (testTaylorSum X T a ha Γ v) (testTaylorSum Y T a ha Γ w)) =
        ∑ e ∈ s, (Γ e.1 * Γ e.2) • Z e := by
  intro P Z
  obtain ⟨l, hl⟩ := uniform_support X ha v n W
  obtain ⟨r, hr⟩ := uniform_support Y ha w n W
  refine ⟨l ×ˢ r, ?_, ?_⟩
  · intro e he
    by_cases h : e.1 ∈ l
    · exact hr _ (fun k => he (mem_product.mpr ⟨h,k⟩)) (β _)
    · exact hl _ h (β.flip _)
  · let y := testTaylorSum Y T a ha Γ w
    have hu := (sums_mod X ha Γ v (β.flip y) n).support l
      (fun i hi => by rw [hl i hi, smul_zero])
    refine hu.trans ?_
    rw [sum_product]
    refine sum_congr rfl fun i _ => ?_
    let f := β (incl a X (iter X i dirs v))
    have hv := (sums_mod Y ha Γ w f n).support r (fun j hj => by rw [hr j hj, smul_zero])
    change Γ i • P.mkQ (f y) = _
    rw [show P.mkQ (f y) = _ from hv, smul_sum]
    exact sum_congr rfl fun j _ => (mul_smul (Γ i) (Γ j) (Z (i,j))).symm

private def combine (a : Ah(R) →+* T.B) (X Y : QObj F) :
    ((extendScalars a).obj X.M) →ₗ[T.B] ((extendScalars a).obj Y.M) →ₗ[T.B]
      ((extendScalars a).obj (X.tensor Y).M) :=
  TensorProduct.curry (μ (extendScalars a) X.M Y.M).hom

private theorem combine_gen (a : Ah(R) →+* T.B) (X Y : QObj F) (v : X.M) (w : Y.M) :
    combine a X Y (incl a X v) (incl a Y w) = incl a (X.tensor Y) (v ⊗ₜ[Ah(R)] w) := by
  exact congrArg (fun g => g (incl a (X.tensor Y) (v ⊗ₜ[Ah(R)] w)))
    (Functor.Monoidal.δ_μ (extendScalars a) X.M Y.M)

private theorem tensor_mod (ab : Endpoints T F F a b) (X Y : QObj F) (v : X.M) (w : Y.M) (n : ℕ) :
    let Γ := pdTaylorCoeff T a b ab
    testTaylorSum (X.tensor Y) T a ab.first Γ (v ⊗ₜ[Ah(R)] w) ≡
      combine a X Y (testTaylorSum X T a ab.first Γ v) (testTaylorSum Y T a ab.first Γ w)
      [SMOD lev(((extendScalars a).obj (X.tensor Y).M),n)] := by
  intro Γ
  let P := lev(((extendScalars a).obj (X.tensor Y).M),n)
  let f : (X.tensor Y).M →+ (((extendScalars a).obj (X.tensor Y).M) ⧸ P) :=
    P.mkQ.toAddMonoidHom.comp
      ((extendRestrictScalarsAdj.{0,0,0} a).unit.app (X.tensor Y).M).hom.toAddMonoidHom
  have hf (r : Ah(R)) (z : (X.tensor Y).M) : f (r • z) = a r • f z := by
    have h : incl a (X.tensor Y) (r • z) = a r • incl a (X.tensor Y) z :=
      ((extendRestrictScalarsAdj.{0,0,0} a).unit.app (X.tensor Y).M).hom.map_smul r z
    change P.mkQ (incl a (X.tensor Y) (r • z)) = _
    rw [h, map_smul]
    rfl
  obtain ⟨s, hs, he⟩ := bilinear_sum X Y ab.first Γ v w n (combine a X Y)
  simp only [combine_gen] at hs he
  let H := fun ν => f (iter (X.tensor Y) ν dirs (v ⊗ₜ[Ah(R)] w))
  let Z := fun e : J => f (iter X e.1 dirs v ⊗ₜ[Ah(R)] iter Y e.2 dirs w)
  refine Eq.trans (tensor_sum ab H Z s _ ?_ ?_) he.symm
  · exact sums_mod (X.tensor Y) ab.first Γ (v ⊗ₜ[Ah(R)] w) LinearMap.id n
  · intro ν
    have e := ordered_tensor_expansion a X Y f hf v w ν s hs
    rw [ab.first] at e
    exact e

private theorem tensor_gen (ab : Endpoints T F F a b) (X Y : QObj F) (v : X.M) (w : Y.M) :
    pdTaylorTransport T a b ab (X.tensor Y) (incl b (X.tensor Y) (v ⊗ₜ[Ah(R)] w)) =
      combine a X Y (pdTaylorTransport T a b ab X (incl b X v))
        (pdTaylorTransport T a b ab Y (incl b Y w)) := by
  have : Module.Finite Ah(R) (X.tensor Y).M := (X.tensor Y).finite
  have : Module.Projective Ah(R) (X.tensor Y).M := (X.tensor Y).projective
  have : IsAdicComplete I₀ T.B := T.complete
  have := separated_extension a (X.tensor Y).M I₀
  erw [incl, pdTaylorTransport_eval, incl, pdTaylorTransport_eval, incl, pdTaylorTransport_eval]
  exact (IsHausdorff.eq_iff_smodEq («I» := I₀)).mpr (tensor_mod ab X Y v w)

/-- Paper: Complete §I.3.5.7, p. 112. Compatibility with the tensor product
on the full scalar extensions via the canonical base change isomorphism. -/
theorem pdTaylorTransport_tensor (ab : Endpoints T F F a b) (X Y : QObj F) :
    μ (extendScalars b) X.M Y.M ≫ pdTaylorTransport T a b ab (X.tensor Y) =
      (pdTaylorTransport T a b ab X ⊗ₘ pdTaylorTransport T a b ab Y) ≫
        μ (extendScalars a) X.M Y.M := by
  erw [← cancel_epi (δ (extendScalars b) X.M Y.M), Functor.Monoidal.δ_μ_assoc]
  apply ((extendRestrictScalarsAdj.{0,0,0} b).homEquiv _ _).injective
  exact ModuleCat.MonoidalCategory.tensor_ext (tensor_gen ab X Y)

private def unitVec (F : ZFrame d R) : (QObj.unit F).M := (1 : Ah(R))

private theorem unit_iterate (F : ZFrame d R) (ν : I) (l : List (Fin d)) :
    iter (QObj.unit F) ν l (unitVec F) = if ∀ i ∈ l, ν i = 0 then unitVec F else 0 := by
  classical
  have hD (i : Fin d) : (QObj.unit F).conn.D i (unitVec F) = 0 := by
    change F.lift.partialOp i 1 = 0
    refine F.lift.ht_regular i ?_
    beta_reduce
    rw [F.lift.partial_difference, map_one, sub_self, mul_zero]
  have h0 (i : Fin d) (n : ℕ) : (⇑((QObj.unit F).conn.D i))^[n] 0 = 0 :=
    Function.iterate_fixed (map_zero _) n
  induction l with
  | nil => simp [iter]
  | cons i l ih =>
    change (⇑((QObj.unit F).conn.D i))^[ν i] (iter _ _ l _) = _
    rw [ih]
    have hc : (∀ j ∈ i :: l, ν j = 0) ↔ ν i = 0 ∧ ∀ j ∈ l, ν j = 0 := List.forall_mem_cons
    by_cases hl : ∀ j ∈ l, ν j = 0
    · rw [ite_eq_left hl]
      by_cases hi : ν i = 0
      · rw [ite_eq_left (hc.mpr ⟨hi,hl⟩), hi]
        rfl
      · rw [ite_eq_right (fun h => hi (hc.mp h).1)]
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hi
        rw [hn, Function.iterate_succ_apply, hD, h0]
    · rw [ite_eq_right hl, ite_eq_right (fun h => hl (hc.mp h).2), h0]

private theorem tensor_unit_gen (ab : Endpoints T F F a b) :
    pdTaylorTransport T a b ab (QObj.unit F) (incl b (QObj.unit F) (unitVec F)) =
      incl a (QObj.unit F) (unitVec F) := by
  rw [incl, pdTaylorTransport_eval]
  refine (existsUnique_test_taylor_sum (QObj.unit F) (unitVec F) T a ab.first
    (pdTaylorCoeff T a b ab)).unique (testTaylorSum_spec _ _ _ _) ?_
  intro n
  refine ⟨{0}, fun s hs => ?_⟩
  let u := incl a (QObj.unit F)
  have hu : u 0 = 0 := map_zero ((extendRestrictScalarsAdj.{0,0,0} a).unit.app (QObj.unit F).M).hom
  change ∑ ν ∈ s, pdTaylorCoeff T a b ab ν • u (iter (QObj.unit F) ν dirs (unitVec F)) ≡
    u (unitVec F) [SMOD _]
  rw [sum_eq_single_of_mem 0 (hs (mem_singleton_self _))]
  · rw [pdTaylorCoeff_zero, one_smul, unit_iterate,
      ite_eq_left (show ∀ i ∈ dirs, (0 : I) i = 0 from fun _ _ => rfl)]
  · intro ν _ hν
    rw [unit_iterate, ite_eq_right (fun h => hν (funext (fun i =>
      h i (mem_toList.mpr (mem_univ i))))), hu, smul_zero]

/-- The Taylor map on the unit is the canonical identification of the base rings. -/
theorem pdTaylorTransport_unit (ab : Endpoints T F F a b) :
    ε (extendScalars b) ≫ pdTaylorTransport T a b ab (QObj.unit F) = ε (extendScalars a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  let x : T.B := r
  have hr : r = x • (1 : T.B) := (mul_one x).symm
  erw [hr, map_smul, map_smul]
  exact congrArg (fun z : (extendScalars a).obj (QObj.unit F).M => x • z) (tensor_unit_gen ab)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, and Complete §I.3.5.7, p. 112.
Integral comparison of lifts of a single frame respects the monoidal structures
of the evaluation functors. -/
theorem pdTaylorIso_isMonoidal (ab : Endpoints T F F a b) :
    NatTrans.IsMonoidal (pdTaylorIso ab).hom := by
  constructor
  · rw [comp_ε, comp_ε]
    have h : ε (QObj.forget F) = 𝟙 (𝟙_ (ModuleCat Ah(R))) := by rfl
    erw [h, (extendScalars b).map_id, (extendScalars a).map_id, Category.comp_id, Category.comp_id]
    exact pdTaylorTransport_unit ab
  · intro X Y
    rw [comp_μ, comp_μ]
    have h : μ (QObj.forget F) X Y = 𝟙 (X.tensor Y).M := by rfl
    erw [h, (extendScalars b).map_id, (extendScalars a).map_id, Category.comp_id, Category.comp_id]
    exact pdTaylorTransport_tensor ab X Y

end Tensor

end Masullo.ADII.Scholze
