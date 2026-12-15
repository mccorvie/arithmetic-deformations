module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients.Linear
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients.Convolution
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.3, p. 29. The transport in the opposite direction
is inverse on generators. At each precision the ordered derivatives have
finite support after applying the unit map. This follows by applying the
convergence theorem to the constant coefficient family. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {T : PDTest p} {a b : Ah(R) →+* T.B}

open Finset CategoryTheory

section Sums

variable {B W : Type} [CommRing B] [AddCommGroup W] [Module B W]

local notation "I" => Fin d → ℕ

private def Sums (f : (I) → W) (z : W) :=
  ∃ s : Finset (I), ∀ t : Finset (I), s ⊆ t → ∑ i ∈ t, f i = z

private theorem Sums.outside {f : (I) → W} {z : W} (h : Sums f z) :
    ∃ s : Finset (I), (0 : I) ∈ s ∧ ∀ i ∉ s, f i = 0 := by
  obtain ⟨s, hs⟩ := h
  refine ⟨insert 0 s, mem_insert_self .., fun i hi => ?_⟩
  have h0 := hs (insert i s) (subset_insert ..)
  rw [sum_insert (fun h => hi (mem_insert_of_mem h)), hs _ (Subset.refl s)] at h0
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
private theorem convolution_apply (F G : (I) → B)
    (hc : ∀ ν : I, ∑ z ∈ Fintype.piFinset (fun i => antidiagonal (ν i)),
      F (fun i => (z i).1) * G (fun i => (z i).2) = if ν = 0 then 1 else 0)
    (Z U : (I) → W) {y w : W} (hZ : Sums Z w)
    (hU : ∀ i, Sums (fun k => G k • Z (i+k)) (U i))
    (hY : Sums (fun i => F i • U i) y) : y = Z 0 := by
  obtain ⟨s, hs, hz⟩ := hZ.outside
  let D := s.biUnion splits
  have hd (e : (I) × (I)) : e ∈ D ↔ e.1 + e.2 ∈ s := by
    simp only [D, mem_biUnion, mem_splits]
    exact ⟨fun ⟨_, h, he⟩ => he.symm ▸ h, fun h => ⟨_, h, rfl⟩⟩
  let l := D.image Prod.fst
  let r := D.image Prod.snd
  have hu (i : I) : U i = ∑ k ∈ r, G k • Z (i+k) := by
    refine (hU i).support r (fun k hk => ?_)
    rw [hz _ (fun h => hk (mem_image_of_mem Prod.snd ((hd (i,k)).mpr h))), smul_zero]
  have hy : y = ∑ i ∈ l, F i • U i := by
    refine hY.support l (fun i hi => ?_)
    rw [hu, sum_eq_zero, smul_zero]
    intro k _
    rw [hz _ (fun h => hi (mem_image_of_mem Prod.fst ((hd (i,k)).mpr h))), smul_zero]
  let H := fun e : (I) × (I) => (F e.1 * G e.2) • Z (e.1+e.2)
  have hx (ν : I) : ∑ e ∈ splits ν, H e = (if ν = 0 then (1 : B) else 0) • Z ν := by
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
      rw [hy, sum_product]
      simp only [hu, smul_sum, H, mul_smul]
    _ = ∑ e ∈ D, H e := by
      symm
      apply sum_subset
      · exact fun e he => mem_product.mpr ⟨mem_image_of_mem Prod.fst he, mem_image_of_mem Prod.snd he⟩
      · intro e _ he
        unfold H
        rw [hz _ (mt (hd e).mpr he), smul_zero]
    _ = Z 0 := by
      rw [show D = s.biUnion splits from rfl, sum_biUnion disj]
      simp only [hx, ite_smul, one_smul, zero_smul, sum_ite_eq', ite_eq_left hs]
end Sums


section Operators

variable (X : QObj F)

private def iter (ν : Fin d → ℕ) (l : List (Fin d)) (v : X.M) :=
  l.foldr (fun i w => (⇑(X.conn.D i))^[ν i] w) v

private theorem iter_zero (l : List (Fin d)) (v : X.M) : iter X 0 l v = v := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

private theorem iter_pass (ν : Fin d → ℕ) (l : List (Fin d)) (i : Fin d) (m : ℕ) (v : X.M) :
    iter X ν l ((⇑(X.conn.D i))^[m] v) = (⇑(X.conn.D i))^[m] (iter X ν l v) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have h : Function.Commute (X.conn.D k) (X.conn.D i) := X.conn.comm k i
    exact (congrArg (⇑(X.conn.D k))^[ν k] ih).trans (h.iterate_iterate (ν k) m _)

private theorem iter_add (μ ν : Fin d → ℕ) (l : List (Fin d)) (v : X.M) :
    iter X ν l (iter X μ l v) = iter X (μ+ν) l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (⇑(X.conn.D i))^[ν i] (iter X ν l ((⇑(X.conn.D i))^[μ i] (iter X μ l v))) =
      (⇑(X.conn.D i))^[μ i + ν i] (iter X (μ+ν) l v)
    rw [iter_pass, ih, ← Function.iterate_add_apply, add_comm (ν i)]

end Operators

section Inversion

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


private theorem invert_mod (c : Endpoints T F F a b) (c' : Endpoints T F F b a)
    (X : QObj F) (v : X.M) (n : ℕ) :
    pdTaylorTransport T b a c' X (testTaylorSum X T a c.first (pdTaylorCoeff T a b c) v) ≡
      incl b X v [SMOD I₀^n • (⊤ : Submodule T.B ((ModuleCat.extendScalars b).obj X.M))] := by
  let P := I₀^n • (⊤ : Submodule T.B ((ModuleCat.extendScalars b).obj X.M))
  let Z := fun i => P.mkQ (incl b X (iter X i dirs v))
  let L := (pdTaylorTransport T b a c' X).hom
  let U := fun i => P.mkQ (L (incl a X (iter X i dirs v)))
  have hZ : Sums Z (P.mkQ (testTaylorSum X T b c.second (fun _ => 1) v)) := by
    simpa only [Z, LinearMap.id_apply, one_smul] using
      sums_mod X c.second (fun _ => 1) v LinearMap.id n
  have hU (i) : Sums (fun k => pdTaylorCoeff T b a c' k • Z (i+k)) (U i) := by
    have he : L (incl a X (iter X i dirs v)) =
        testTaylorSum X T b c'.first (pdTaylorCoeff T b a c') (iter X i dirs v) :=
      pdTaylorTransport_eval c' X _
    unfold U
    rw [he]
    simpa only [Z, LinearMap.id_apply, iter_add] using
      sums_mod X c'.first (pdTaylorCoeff T b a c') (iter X i dirs v) LinearMap.id n
  have ht := convolution_apply _ _ (pdTaylorCoeff_convolution c c') Z U hZ hU
    (sums_mod X c.first (pdTaylorCoeff T a b c) v L n)
  unfold Z at ht
  rw [iter_zero] at ht
  exact ht

private theorem separated_extension {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (M : ModuleCat.{0} A) [Module.Finite A M] [Module.Projective A M]
    (I : Ideal B) [IsAdicComplete I B] : IsHausdorff I ((ModuleCat.extendScalars f).obj M) := by
  let : Algebra A B := f.toAlgebra
  exact (IsAdicComplete.of_finite_projective I (B ⊗[A] M)).toIsHausdorff

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The integral Taylor maps for
opposite pairs compose to the identity on each generator. -/
theorem pdTaylorTransport_inverse (c : Endpoints T F F a b) (c' : Endpoints T F F b a)
    (X : QObj F) (v : X.M) :
    pdTaylorTransport T b a c' X (pdTaylorTransport T a b c X
      ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} b).unit.app X.M v)) =
      (ModuleCat.extendRestrictScalarsAdj.{0,0,0} b).unit.app X.M v := by
  have : Module.Finite Ah(R) X.M := X.finite
  have : Module.Projective Ah(R) X.M := X.projective
  have : IsAdicComplete I₀ T.B := T.complete
  have := separated_extension b X.M I₀
  rw [pdTaylorTransport_eval]
  exact (IsHausdorff.eq_iff_smodEq (I := I₀)).mpr (invert_mod c c' X v)

end Inversion

end Masullo.ADII.Scholze
