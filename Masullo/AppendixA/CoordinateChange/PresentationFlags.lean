module

public import Masullo.AppendixA.Envelopes.ExactLayers
public import Mathlib.Data.Finset.Sort
import Masullo.AppendixA.CoordinateChange.PresentationFlags_Imports

/-! Complete, Appendix A.

ADI v1, §§3.3.7, 3.6.2. The constant flag gives simultaneous presentations
of a single algebra. In a general flag augmentation uses its last retained algebra. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory
open scoped Classical TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Lemma A.3.3.17, p. 479. Inverting the diagonal idempotent of an étale algebra
identifies its relative self-product with the diagonal by multiplication. -/
theorem diagonal_idempotent {C R : Type*} [CommRing C] [CommRing R] [Algebra C R]
    (_he : Algebra.Etale C R) :
    let μ : (R ⊗[C] R) →ₐ[C] R := Algebra.TensorProduct.lmul' C
    ∃ e : R ⊗[C] R, IsIdempotentElem e ∧ μ e = 1 ∧
      (∀ z, μ z = 0 → e*z = 0) ∧
      ∃ f : Localization.Away e ≃+* R, ∀ z, f (algebraMap _ _ z) = μ z := by
  intro μ
  obtain ⟨t, ht, ht1⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := C)).mp
    (inferInstance : Algebra.FormallyUnramified C R)
  have hker : ∀ z, μ z = 0 → t * z = 0 := by
    intro z hz
    have hz' : z ∈ KaehlerDifferential.ideal C R := hz
    rw [← KaehlerDifferential.span_range_eq_ideal] at hz'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
    · rintro _ ⟨s, rfl⟩; rw [mul_comm]; exact ht s
    · exact mul_zero t
    · intro x y _ _ hx hy; rw [mul_add, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  have hμ1 : μ (1 - t) = 0 := by rw [map_sub, map_one, ht1, sub_self]
  have hidem : IsIdempotentElem t := by
    have := hker _ hμ1
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  refine ⟨t, hidem, ht1, hker, ?_⟩
  let _ : Algebra (R ⊗[C] R) R := μ.toRingHom.toAlgebra
  have hsurj : Function.Surjective μ := fun r ↦ ⟨r ⊗ₜ 1, by
    simp only [μ, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]⟩
  have hK : RingHom.ker (algebraMap (R ⊗[C] R) R) = Ideal.span {1 - t} := by
    apply le_antisymm
    · intro z hz
      have hz : μ z = 0 := hz
      rw [Ideal.mem_span_singleton]
      exact ⟨z, by rw [sub_mul, one_mul, hker z hz, sub_zero]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hμ1
  have := IsLocalization.away_of_isIdempotentElem hidem hK hsurj
  exact ⟨(IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) R).toRingEquiv,
    fun z ↦ (IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) R).commutes z⟩

/-- Paper: Complete Definition A.3.6.10, p. 504. Extending Definition 3.3.15 (p. 20), a finite ordered flag, its regular
factor presentations and one auxiliary chart on the first algebra. Each parameter lift
is chosen once, before passing to any face. -/
structure PresentationFlag (n : ℕ) where
  rings : Fin (n+1) ⥤ CommAlgCat.{0} S
  etale : ∀ {i j} (hij : i ≤ j), (rings.map (homOfLE hij)).hom.toRingHom.Etale
  nonzero : ∀ i, Nontrivial (rings.obj i)
  vertex : ∀ i, PolynomialPresentation (rings.obj i)
  regular : ∀ i, (vertex i).data.RegularEquations
  dim : ℕ
  aux : Chart S (rings.obj 0) dim
  lift : ∀ i, Fin dim → P[(vertex i).vars]
  lift_spec : ∀ i k, (vertex i).data.ε (lift i k) =
    (rings.map (homOfLE (Fin.zero_le i))).hom (aux.map (MvPolynomial.X k))

namespace PresentationFlag
variable {n : ℕ} (F : PresentationFlag n)
local notation "Idx" => Fin (n+1)

/-- Paper: Complete Definition A.3.6.10, p. 504. The selector polynomial represents the idempotent
in Rᵢ ⊗_C Rⱼ. This tensor product is presented by imposing both factor kernels and all
auxiliary parameter differences. Its graph value is one and it kills every graph difference. -/
@[expose] def IsSelector {i j : Idx} (hij : i < j) (s : P[(F.vertex i).vars + (F.vertex j).vars]) : Prop :=
  let l := Graph.left ((F.vertex i).vars) ((F.vertex j).vars)
  let r := Graph.right ((F.vertex i).vars) ((F.vertex j).vars)
  let f := (F.vertex i).data.ε
  let g := (F.vertex j).data.ε
  let φ := (F.rings.map (homOfLE hij.le)).hom
  let J := (RingHom.ker f.toRingHom).map l ⊔ (RingHom.ker g.toRingHom).map r ⊔
    Ideal.span (Set.range fun k ↦ r (F.lift j k) - l (F.lift i k))
  let ε := MvPolynomial.aeval (Fin.addCases (fun k ↦ φ (f (MvPolynomial.X k)))
    (fun k ↦ g (MvPolynomial.X k)))
  ε s = 1 ∧ s*s-s ∈ J ∧ ∀ b c, φ (f b) = g c → s * (l b - r c) ∈ J

/-- Paper: Complete Definition A.3.3.19, p. 480. Choose a lift of each pair's graph idempotent. -/
structure Selectors where
  value : ∀ {i j : Idx}, i < j → P[(F.vertex i).vars + (F.vertex j).vars]
  spec : ∀ {i j : Idx} (h : i < j), F.IsSelector h (value h)

section SelectorHelpers

private theorem sel_exists_factor {A B Q : Type*} [CommRing A] [Algebra S A] [CommRing B]
    [Algebra S B] [CommRing Q] [Algebra S Q] (f : A →ₐ[S] B) (hf : Function.Surjective f)
    (g : A →ₐ[S] Q) (h : ∀ a, f a = 0 → g a = 0) : ∃ α : B →ₐ[S] Q, ∀ a, α (f a) = g a := by
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) g (fun a ha ↦ h a ha)).comp
    (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom, fun a ↦ ?_⟩
  show Ideal.Quotient.liftₐ (RingHom.ker f) g (fun a ha ↦ h a ha)
    ((Ideal.quotientKerAlgEquivOfSurjective hf).symm (f a)) = g a
  rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
  rfl

private theorem sel_map_comp {n : ℕ} (F : PresentationFlag n) {i j k : Fin (n+1)}
    (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) (x : F.rings.obj i) :
    (F.rings.map (homOfLE hjk)).hom ((F.rings.map (homOfLE hij)).hom x) =
      (F.rings.map (homOfLE hik)).hom x := by
  rw [← CommAlgCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem sel_abstract {d : ℕ} {Pi Pj P Ri Rj : Type*} [CommRing Pi] [Algebra S Pi]
    [CommRing Pj] [Algebra S Pj] [CommRing P] [Algebra S P] [CommRing Ri] [Algebra S Ri]
    [CommRing Rj] [Algebra S Rj]
    (f : Pi →ₐ[S] Ri) (hf : Function.Surjective f) (g : Pj →ₐ[S] Rj) (hg : Function.Surjective g)
    (φ : Ri →ₐ[S] Rj) (ψ : MvPolynomial (Fin d) S →ₐ[S] Ri) (hψ : ψ.toRingHom.Etale)
    (li : Fin d → Pi) (lj : Fin d → Pj) (hli : ∀ k, f (li k) = ψ (MvPolynomial.X k))
    (hlj : ∀ k, g (lj k) = φ (ψ (MvPolynomial.X k)))
    (l : Pi →ₐ[S] P) (r : Pj →ₐ[S] P) (ε : P →ₐ[S] Rj)
    (hεl : ∀ b, ε (l b) = φ (f b)) (hεr : ∀ c, ε (r c) = g c) :
    let J := (RingHom.ker f.toRingHom).map l ⊔ (RingHom.ker g.toRingHom).map r ⊔
      Ideal.span (Set.range fun k ↦ r (lj k) - l (li k))
    ∃ s : P, ε s = 1 ∧ s*s-s ∈ J ∧ ∀ b c, φ (f b) = g c → s * (l b - r c) ∈ J := by
  intro J
  let Q := P ⧸ J
  let π : P →ₐ[S] Q := Ideal.Quotient.mkₐ S J
  have hπ : ∀ x, π x = 0 ↔ x ∈ J := fun x ↦ Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨α, hα⟩ := sel_exists_factor f hf (π.comp l) (fun a ha ↦ by
    rw [AlgHom.comp_apply, hπ]
    exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)))
  obtain ⟨β, hβ⟩ := sel_exists_factor g hg (π.comp r) (fun a ha ↦ by
    rw [AlgHom.comp_apply, hπ]
    exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha)))
  obtain ⟨εb, hεb⟩ : ∃ εb : Q →ₐ[S] Rj, ∀ x, εb (π x) = ε x := by
    refine ⟨Ideal.Quotient.liftₐ J ε (fun x hx ↦ ?_), fun x ↦ rfl⟩
    have hJ : J ≤ RingHom.ker ε := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro b hb
        rw [Ideal.mem_comap, RingHom.mem_ker, hεl,
          show f b = 0 from hb, map_zero]
      · rw [Ideal.map_le_iff_le_comap]
        intro c hc
        rw [Ideal.mem_comap, RingHom.mem_ker, hεr]
        exact hc
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hεl, hεr, hli, hlj, sub_self]
    exact hJ hx
  have hεα : ∀ x, εb (α x) = φ x := fun x ↦ by
    obtain ⟨b, rfl⟩ := hf x
    rw [hα, AlgHom.comp_apply, hεb, hεl]
  have hεβ : ∀ x, εb (β x) = x := fun x ↦ by
    obtain ⟨c, rfl⟩ := hg x
    rw [hβ, AlgHom.comp_apply, hεb, hεr]
  let T := MvPolynomial (Fin d) S
  let _ : Algebra T Ri := ψ.toRingHom.toAlgebra
  have hψ' : Algebra.Etale T Ri := hψ
  let _ : Algebra T Q := (α.toRingHom.comp ψ.toRingHom).toAlgebra
  have hcompat : ∀ t, β (φ (ψ t)) = α (ψ t) := by
    have : ((β.comp φ).comp ψ : T →ₐ[S] Q) = (α.comp ψ) := by
      refine MvPolynomial.algHom_ext fun k ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, ← hlj, ← hli, hα, hβ,
        AlgHom.comp_apply, AlgHom.comp_apply]
      rw [← sub_eq_zero, ← map_sub, hπ]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩)
    exact fun t ↦ AlgHom.congr_fun this t
  let αT : Ri →ₐ[T] Q := { toRingHom := (α : Ri →+* Q), commutes' := fun _ ↦ rfl }
  let βT : Ri →ₐ[T] Q :=
    { toRingHom := ((β.comp φ : Ri →ₐ[S] Q) : Ri →+* Q), commutes' := fun t ↦ hcompat t }
  let Φ : Ri ⊗[T] Ri →ₐ[T] Q := Algebra.TensorProduct.lift αT βT (fun _ _ ↦ Commute.all _ _)
  have hΦ : ∀ x y, Φ (x ⊗ₜ y) = α x * β (φ y) := fun x y ↦ by
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  obtain ⟨e, he, he1, hekill, -⟩ := diagonal_idempotent hψ'
  have hεΦ : ∀ z, εb (Φ z) = φ (Algebra.TensorProduct.lmul' T z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [hΦ, map_mul, hεα, hεβ, Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (Φ e)
  have hs' : π s = Φ e := hs
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [← hεb, hs', hεΦ, he1, map_one]
  · rw [← hπ, map_sub, map_mul, hs', ← map_mul, he.eq, sub_self]
  · intro b c hbc
    rw [← hπ, map_mul, map_sub, hs', ← AlgHom.comp_apply π l, ← AlgHom.comp_apply π r,
      ← hα, ← hβ, ← hbc]
    have h1 : α (f b) = Φ (f b ⊗ₜ 1) := by rw [hΦ, map_one, map_one, mul_one]
    have h2 : β (φ (f b)) = Φ (1 ⊗ₜ f b) := by rw [hΦ, map_one, one_mul]
    rw [h1, h2, ← map_sub, ← map_mul, hekill, map_zero]
    rw [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      mul_one, one_mul, sub_self]

private theorem sel_pair {n : ℕ} (F : PresentationFlag n) {i j : Fin (n+1)} (hij : i < j) :
    ∃ s, F.IsSelector hij s := by
  have hψ : ((F.rings.map (homOfLE (Fin.zero_le i))).hom.comp F.aux.map).toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition _ _ F.aux.etale (F.etale (Fin.zero_le i))
  refine sel_abstract (F.vertex i).data.ε (F.vertex i).data.onto (F.vertex j).data.ε
    (F.vertex j).data.onto (F.rings.map (homOfLE hij.le)).hom _ hψ (F.lift i) (F.lift j)
    (fun k ↦ F.lift_spec i k)
    (fun k ↦ by rw [F.lift_spec j k, AlgHom.comp_apply, sel_map_comp])
    (Graph.left _ _) (Graph.right _ _) _ (fun b ↦ ?_) (fun c ↦ ?_)
  · refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun k ↦ ?_ :
      (MvPolynomial.aeval _).comp (Graph.left _ _) =
        (F.rings.map (homOfLE hij.le)).hom.comp (F.vertex i).data.ε) b
    simp only [AlgHom.comp_apply, Graph.left, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      Fin.addCases_left]
  · refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun k ↦ ?_ :
      (MvPolynomial.aeval _).comp (Graph.right _ _) = (F.vertex j).data.ε) c
    simp only [AlgHom.comp_apply, Graph.right, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      Fin.addCases_right]

end SelectorHelpers

/-- Paper: Complete Definition A.3.6.10, p. 504. The simultaneous selector choices exist. -/
theorem exists_selectors : Nonempty F.Selectors :=
  ⟨⟨fun h ↦ (sel_pair F h).choose, fun h ↦ (sel_pair F h).choose_spec⟩⟩

/-- Paper: Complete (A.3.6.8), p. 504. Number of ambient variables of the polynomial face ring. -/
@[expose] def faceSize (E : Finset Idx) : ℕ :=
  Fintype.card (((i : E) × Fin (F.vertex i.val).vars) ⊕ {p : E × E // p.1 < p.2})

/-- Paper: Complete (A.3.6.8), p. 504. Variables of a face are the disjoint polynomial blocks and one
extra variable for each ordered pair i<j. A finite enumeration identifies the ambient ring
with the finite polynomial rings of §2. -/
@[expose] def faceIndex (E : Finset Idx) :=
  Fintype.equivFin (((i : E) × Fin ((F.vertex i.val).vars)) ⊕ {p : E × E // p.1 < p.2})

/-- Paper: Complete Definition A.3.3.19, p. 480. Inclusion of a whole vertex ring in the face ambient. -/
@[expose] def block (E : Finset Idx) (i : E) :=
  MvPolynomial.rename (R := S) fun k : Fin ((F.vertex i.val).vars) ↦ F.faceIndex E (Sum.inl ⟨i,k⟩)

/-- Paper: Complete Definition A.3.3.19, p. 480. The single ordered list for a face, retaining all vertex
lists, consecutive parameter differences, and every selector equation in lexicographic order. -/
@[expose] def equations (s : F.Selectors) (E : Finset Idx) : List (P[F.faceSize E]) :=
  let indices : List E := Finset.univ.sort (· ≤ ·)
  let blocks := indices.flatMap fun i ↦ (List.ofFn (F.vertex i.val).data.equation).map (F.block E i)
  let differences := (indices.zipWith (fun i j ↦ List.ofFn (fun k : Fin F.dim ↦
    F.block E j (F.lift j.val k) - F.block E i (F.lift i.val k))) indices.tail).flatten
  let selectors := indices.flatMap fun i ↦ indices.filterMap fun j ↦
    if h : i < j then
      let t := MvPolynomial.X (F.faceIndex E (Sum.inr ⟨(i,j),h⟩))
      let inc := MvPolynomial.rename (Fin.addCases
        (fun k ↦ F.faceIndex E (Sum.inl ⟨i,k⟩)) (fun k ↦ F.faceIndex E (Sum.inl ⟨j,k⟩)))
      some (t * inc (s.value h) - 1)
    else none
  blocks ++ differences ++ selectors

/-- Paper: Complete (A.3.6.8), p. 504. Each retained factor maps to the last algebra via the flag.
All the pair variables augment to one. -/
@[expose] def augment (E : Finset Idx) (hne : E.Nonempty) :
    P[F.faceSize E] →ₐ[S] (F.rings.obj (E.max' hne)) :=
  MvPolynomial.aeval (fun k ↦ match (F.faceIndex E).symm k with
    | Sum.inl ⟨i,t⟩ => (F.rings.map (homOfLE (Finset.le_max' E i.val i.property))).hom
        ((F.vertex i.val).data.ε (MvPolynomial.X t))
    | Sum.inr _ => (1 : F.rings.obj (E.max' hne)))

section GenerateHelpers

private theorem gen_chain {α R Q : Type*} [CommRing R] [CommRing Q] (π : R →+* Q) {d : ℕ}
    (D : α → Fin d → R) (L : List α)
    (h : ∀ x ∈ (L.zipWith (fun i j ↦ List.ofFn fun k ↦ D j k - D i k) L.tail).flatten, π x = 0) :
    ∀ a ∈ L, ∀ b ∈ L, ∀ k, π (D a k) = π (D b k) := by
  induction L with
  | nil => intro a ha; simp at ha
  | cons a L ih =>
    cases L with
    | nil =>
      intro x hx y hy k
      rw [List.mem_singleton] at hx hy
      rw [hx, hy]
    | cons b L =>
      have hab : ∀ k, π (D a k) = π (D b k) := fun k ↦ by
        have := h (D b k - D a k) (List.mem_flatten.mpr ⟨_, List.mem_cons_self .., by
          rw [List.mem_ofFn]; exact ⟨k, rfl⟩⟩)
        rw [map_sub, sub_eq_zero] at this
        exact this.symm
      have ih' := ih (fun x hx ↦ h x (by
        rw [List.tail_cons, List.zipWith_cons_cons, List.flatten_cons, List.mem_append]
        exact Or.inr hx))
      intro x hx y hy k
      have key : ∀ z ∈ a :: b :: L, π (D z k) = π (D b k) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hab k
        · exact ih' z hz b (List.mem_cons_self ..) k
      rw [key x hx, key y hy]

private theorem gen_mem_zip {α R : Type*} [Ring R] {d : ℕ} (D : α → Fin d → R) (L M : List α)
    (x : R) (hx : x ∈ (L.zipWith (fun i j ↦ List.ofFn fun k ↦ D j k - D i k) M).flatten) :
    ∃ a b k, x = D b k - D a k := by
  induction L generalizing M with
  | nil => simp at hx
  | cons a L ih =>
    cases M with
    | nil => simp at hx
    | cons b M =>
      rw [List.zipWith_cons_cons, List.flatten_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_ofFn] at hx
        obtain ⟨k, rfl⟩ := hx
        exact ⟨a, b, k, rfl⟩
      · exact ih M hx

end GenerateHelpers

section GenerateHelpers2
variable (s : F.Selectors) (E : Finset (Fin (n+1)))

/-- The pair-variable equation of a face, as it appears in `equations`. -/
private def gen_selEq (i j : E) (h : i < j) : P[F.faceSize E] :=
  MvPolynomial.X (F.faceIndex E (Sum.inr ⟨(i,j),h⟩)) * MvPolynomial.rename (Fin.addCases
    (fun k ↦ F.faceIndex E (Sum.inl ⟨i,k⟩)) (fun k ↦ F.faceIndex E (Sum.inl ⟨j,k⟩))) (s.value h) - 1

private theorem gen_cases {z : P[F.faceSize E]} (hz : z ∈ F.equations s E) :
    (∃ (i : E) (m : Fin (F.vertex i.val).data.arity), z = F.block E i ((F.vertex i.val).data.equation m)) ∨
    (∃ (i j : E) (k : Fin F.dim), z = F.block E j (F.lift j.val k) - F.block E i (F.lift i.val k)) ∨
    (∃ (i j : E) (h : i < j), z = gen_selEq F s E i j h) := by
  rcases List.mem_append.mp hz with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hp
      exact Or.inl ⟨i, m, rfl⟩
    · obtain ⟨i, j, k, hk⟩ := gen_mem_zip (fun i k ↦ F.block E i (F.lift i.val k)) _ _ z h
      exact Or.inr (Or.inl ⟨i, j, k, hk⟩)
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hi
    split at hj
    · exact Or.inr (Or.inr ⟨i, j, by assumption, (Option.some.inj hj).symm⟩)
    · exact absurd hj (by simp)

private theorem gen_block_mem (i : E) (m : Fin (F.vertex i.val).data.arity) :
    F.block E i ((F.vertex i.val).data.equation m) ∈ F.equations s E :=
  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
    ⟨i, (Finset.mem_sort _).mpr (Finset.mem_univ _),
      List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨m, rfl⟩, rfl⟩⟩))))

private theorem gen_sel_mem (i j : E) (h : i < j) : gen_selEq F s E i j h ∈ F.equations s E := by
  refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
    ⟨i, (Finset.mem_sort _).mpr (Finset.mem_univ _), List.mem_filterMap.mpr
      ⟨j, (Finset.mem_sort _).mpr (Finset.mem_univ _), ?_⟩⟩))
  split
  · rfl
  · contradiction

private theorem gen_diff {Q : Type*} [CommRing Q] (π : P[F.faceSize E] →+* Q)
    (hπ : ∀ z ∈ F.equations s E, π z = 0) (i j : E) (k : Fin F.dim) :
    π (F.block E i (F.lift i.val k)) = π (F.block E j (F.lift j.val k)) :=
  gen_chain π (fun i k ↦ F.block E i (F.lift i.val k)) _
    (fun x hx ↦ hπ x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))))
    i ((Finset.mem_sort _).mpr (Finset.mem_univ _)) j ((Finset.mem_sort _).mpr (Finset.mem_univ _)) k

/-- The pair-variable inclusion `P[vᵢ + vⱼ] → P[faceSize E]`. -/
private def gen_inc (i j : E) : P[(F.vertex i.val).vars + (F.vertex j.val).vars] →ₐ[S] P[F.faceSize E] :=
  MvPolynomial.rename (Fin.addCases
    (fun k ↦ F.faceIndex E (Sum.inl ⟨i,k⟩)) (fun k ↦ F.faceIndex E (Sum.inl ⟨j,k⟩)))

private theorem gen_selEq_eq (i j : E) (h : i < j) :
    gen_selEq F s E i j h =
      MvPolynomial.X (σ := Fin (F.faceSize E)) (F.faceIndex E (Sum.inr ⟨(i,j),h⟩)) *
        gen_inc F E i j (s.value h) - 1 := rfl

private theorem gen_inc_left (i j : E) (b : P[(F.vertex i.val).vars]) :
    gen_inc F E i j (Graph.left _ _ b) = F.block E i b := by
  rw [gen_inc, Graph.left, MvPolynomial.rename_rename, block]
  exact congrArg (fun f ↦ MvPolynomial.rename f _) (funext fun k ↦ by
    rw [Function.comp_apply]
    exact Fin.addCases_left (motive := fun _ ↦ Fin (F.faceSize E)) k)

private theorem gen_inc_right (i j : E) (c : P[(F.vertex j.val).vars]) :
    gen_inc F E i j (Graph.right _ _ c) = F.block E j c := by
  rw [gen_inc, Graph.right, MvPolynomial.rename_rename, block]
  exact congrArg (fun f ↦ MvPolynomial.rename f _) (funext fun k ↦ by
    rw [Function.comp_apply]
    exact Fin.addCases_right (motive := fun _ ↦ Fin (F.faceSize E)) k)

private theorem gen_pair {Q : Type*} [CommRing Q] [Algebra S Q] (π : P[F.faceSize E] →ₐ[S] Q)
    (hπ : ∀ z ∈ F.equations s E, π z = 0) (α : ∀ i : E, F.rings.obj i.val →ₐ[S] Q)
    (hα : ∀ i p, α i ((F.vertex i.val).data.ε p) = π (F.block E i p))
    (i j : E) (h : i < j) :
    π (MvPolynomial.X (F.faceIndex E (Sum.inr ⟨(i,j),h⟩))) = 1 ∧
      ∀ x, α i x = α j ((F.rings.map (homOfLE (show i.val ≤ j.val from h.le))).hom x) := by
  obtain ⟨-, hidem, hkill⟩ := s.spec (show i.val < j.val from h)
  set J : Ideal P[(F.vertex i.val).vars + (F.vertex j.val).vars] :=
    (RingHom.ker (F.vertex i.val).data.ε.toRingHom).map (Graph.left _ _) ⊔
      (RingHom.ker (F.vertex j.val).data.ε.toRingHom).map (Graph.right _ _) ⊔
      Ideal.span (Set.range fun k ↦ Graph.right _ _ (F.lift j.val k) - Graph.left _ _ (F.lift i.val k))
  have hJ : ∀ z ∈ J, π (gen_inc F E i j z) = 0 := by
    intro z hz
    have hle : J ≤ RingHom.ker (π.comp (gen_inc F E i j)) := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro b hb
        rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.comp_apply, gen_inc_left, ← hα]
        rw [show (F.vertex i.val).data.ε b = 0 from hb, map_zero]
      · rw [Ideal.map_le_iff_le_comap]
        intro c hc
        rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.comp_apply, gen_inc_right, ← hα]
        rw [show (F.vertex j.val).data.ε c = 0 from hc, map_zero]
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, map_sub, map_sub, gen_inc_left,
          gen_inc_right, sub_eq_zero]
        exact gen_diff F s E π.toRingHom hπ j i k
    exact hle hz
  set u := π (gen_inc F E i j (s.value h)) with hu_def
  set t := π (MvPolynomial.X (F.faceIndex E (Sum.inr ⟨(i,j),h⟩)))
  have htu : t * u = 1 := by
    have := hπ _ (gen_sel_mem F s E i j h)
    rw [gen_selEq_eq, map_sub, map_mul, map_one, sub_eq_zero] at this
    exact this
  have huu : u * u = u := by
    have := hJ _ hidem
    rw [map_sub, map_mul, map_sub, map_mul, sub_eq_zero] at this
    exact this
  have hu1 : u = 1 := by
    calc u = t * u * u := by rw [htu, one_mul]
      _ = t * u := by rw [mul_assoc, huu]
      _ = 1 := htu
  refine ⟨by rw [← htu, hu1, mul_one], fun x ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (F.vertex i.val).data.onto x
  obtain ⟨c, hc⟩ := (F.vertex j.val).data.onto
    ((F.rings.map (homOfLE (show i.val ≤ j.val from h.le))).hom ((F.vertex i.val).data.ε b))
  have := hJ _ (hkill b c hc.symm)
  rw [map_mul, map_mul, ← hu_def, hu1, one_mul, map_sub, map_sub, gen_inc_left, gen_inc_right,
    sub_eq_zero] at this
  rw [← hc, hα, hα, this]

private theorem face_augment_block (hne : E.Nonempty) (i : E) (p : P[(F.vertex i.val).vars]) :
    F.augment E hne (F.block E i p) = (F.rings.map (homOfLE (Finset.le_max' E i.val i.property))).hom
      ((F.vertex i.val).data.ε p) := by
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun t ↦ ?_ :
    (F.augment E hne).comp (F.block E i) =
      (F.rings.map (homOfLE (Finset.le_max' E i.val i.property))).hom.comp (F.vertex i.val).data.ε) p
  show F.augment E hne (F.block E i (MvPolynomial.X t)) = _
  rw [block, MvPolynomial.rename_X, augment]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  rw [Equiv.symm_apply_apply]
  rfl

private theorem gen_aug_inr (hne : E.Nonempty) (p : {p : E × E // p.1 < p.2}) :
    F.augment E hne (MvPolynomial.X (σ := Fin (F.faceSize E)) (F.faceIndex E (Sum.inr p))) = 1 := by
  rw [augment]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  rw [Equiv.symm_apply_apply]

private theorem gen_aug_inc (hne : E.Nonempty) (i j : E) (h : i < j)
    (q : P[(F.vertex i.val).vars + (F.vertex j.val).vars]) :
    F.augment E hne (gen_inc F E i j q) =
      (F.rings.map (homOfLE (Finset.le_max' E j.val j.property))).hom
        (MvPolynomial.aeval (Fin.addCases
          (fun k ↦ (F.rings.map (homOfLE (show i.val ≤ j.val from h.le))).hom
            ((F.vertex i.val).data.ε (MvPolynomial.X k)))
          (fun k ↦ (F.vertex j.val).data.ε (MvPolynomial.X k))) q) := by
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun m ↦ ?_ :
    (F.augment E hne).comp (gen_inc F E i j) =
      (F.rings.map (homOfLE (Finset.le_max' E j.val j.property))).hom.comp
        (MvPolynomial.aeval (Fin.addCases
          (fun k ↦ (F.rings.map (homOfLE (show i.val ≤ j.val from h.le))).hom
            ((F.vertex i.val).data.ε (MvPolynomial.X k)))
          (fun k ↦ (F.vertex j.val).data.ε (MvPolynomial.X k))))) q
  induction m using Fin.addCases with
  | left k =>
    rw [AlgHom.comp_apply, AlgHom.comp_apply,
      show (MvPolynomial.X (Fin.castAdd _ k) : P[_ + _]) = Graph.left _ _ (MvPolynomial.X k) from
        (MvPolynomial.rename_X _ _).symm, gen_inc_left, face_augment_block, Graph.left,
      MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.addCases_left, sel_map_comp]
  | right k =>
    rw [AlgHom.comp_apply, AlgHom.comp_apply,
      show (MvPolynomial.X (Fin.natAdd _ k) : P[_ + _]) = Graph.right _ _ (MvPolynomial.X k) from
        (MvPolynomial.rename_X _ _).symm, gen_inc_right, face_augment_block, Graph.right,
      MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.addCases_right]

end GenerateHelpers2

/-- Paper: Complete Proposition A.3.6.11, p. 504. The displayed list generates the entire
augmentation ideal, including the constant flag of Proposition 3.3.18 (p. 20). -/
theorem equations_generate (s : F.Selectors) (E : Finset Idx) (hne : E.Nonempty) :
    Ideal.span {z | z ∈ F.equations s E} = RingHom.ker (F.augment E hne).toRingHom := by
  set I := Ideal.span {z | z ∈ F.equations s E}
  let π : P[F.faceSize E] →ₐ[S] P[F.faceSize E] ⧸ I := Ideal.Quotient.mkₐ S I
  have hπ : ∀ z ∈ F.equations s E, π z = 0 := fun z hz ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hz)
  have hker : ∀ i : E, ∀ m, (F.vertex i.val).data.ε ((F.vertex i.val).data.equation m) = 0 :=
    fun i m ↦ by
      have h : (F.vertex i.val).data.equation m ∈ RingHom.ker (F.vertex i.val).data.ε.toRingHom := by
        rw [← (F.vertex i.val).data.generates]
        exact Ideal.subset_span ⟨m, rfl⟩
      exact h
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rcases gen_cases F s E hz with ⟨i, m, rfl⟩ | ⟨i, j, k, rfl⟩ | ⟨i, j, h, rfl⟩
    · rw [face_augment_block, hker, map_zero]
    · refine (map_sub (F.augment E hne) _ _).trans ?_
      rw [face_augment_block, face_augment_block, F.lift_spec j.val k, F.lift_spec i.val k,
        sel_map_comp F _ _ (Fin.zero_le _), sel_map_comp F _ _ (Fin.zero_le _), sub_self]
    · obtain ⟨hs1, -, -⟩ := s.spec (show i.val < j.val from h)
      rw [gen_selEq_eq, map_sub, map_mul, map_one, gen_aug_inr, one_mul, gen_aug_inc F E hne i j h,
        hs1, map_one, sub_self]
  · intro x hx
    have hα : ∀ i : E, ∃ α : F.rings.obj i.val →ₐ[S] P[F.faceSize E] ⧸ I,
        ∀ p, α ((F.vertex i.val).data.ε p) = π (F.block E i p) := fun i ↦
      sel_exists_factor (F.vertex i.val).data.ε (F.vertex i.val).data.onto (π.comp (F.block E i))
        (fun a ha ↦ by
          have hle : RingHom.ker (F.vertex i.val).data.ε.toRingHom ≤
              RingHom.ker (π.comp (F.block E i)) := by
            rw [← (F.vertex i.val).data.generates, Ideal.span_le]
            rintro _ ⟨m, rfl⟩
            exact hπ _ (gen_block_mem F s E i m)
          exact hle ha)
    choose α hα using hα
    let mx : E := ⟨E.max' hne, E.max'_mem hne⟩
    have hσ : ∀ i : E, ∀ y,
        α mx ((F.rings.map (homOfLE (Finset.le_max' E i.val i.property))).hom y) = α i y := by
      intro i y
      rcases (E.le_max' i.val i.property).lt_or_eq with hlt | heq
      · exact ((gen_pair F s E π hπ α hα i mx hlt).2 y).symm
      · obtain ⟨v, hv⟩ := i
        have heq' : v = E.max' hne := heq
        clear heq
        subst heq'
        have hid : ∀ h : E.max' hne ≤ E.max' hne, homOfLE h = 𝟙 (E.max' hne) := fun _ ↦ rfl
        rw [hid, F.rings.map_id, CommAlgCat.hom_id, AlgHom.id_apply]
    have hcomp : (α mx).comp (F.augment E hne) = π := by
      refine MvPolynomial.algHom_ext fun v ↦ ?_
      obtain ⟨a, rfl⟩ := (F.faceIndex E).surjective v
      rcases a with ⟨i, t⟩ | p
      · have hX : (MvPolynomial.X (F.faceIndex E (Sum.inl ⟨i, t⟩)) : P[F.faceSize E]) =
            F.block E i (MvPolynomial.X t) :=
          (MvPolynomial.rename_X (fun k ↦ F.faceIndex E (Sum.inl ⟨i, k⟩)) t).symm
        rw [AlgHom.comp_apply, hX, face_augment_block, hσ, hα]
      · rw [AlgHom.comp_apply, gen_aug_inr, map_one]
        obtain ⟨⟨i, j⟩, h⟩ := p
        exact ((gen_pair F s E π hπ α hα i j h).1).symm
    have h0 : π x = 0 := by
      rw [← hcomp, AlgHom.comp_apply, show F.augment E hne x = 0 from hx, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0

/-- Paper: Complete Proposition A.3.6.11, p. 504. The ordered face list is regular. -/
theorem equations_regular (s : F.Selectors) (E : Finset Idx) (hne : E.Nonempty) :
    RingTheory.Sequence.IsRegular (P[F.faceSize E]) (F.equations s E) := by sorry

section FaceHelpers

private theorem face_augment_surjective {n : ℕ} (F : PresentationFlag n) (E : Finset (Fin (n+1)))
    (hne : E.Nonempty) : Function.Surjective (F.augment E hne) := by
  intro y
  obtain ⟨p, hp⟩ := (F.vertex (E.max' hne)).data.onto y
  refine ⟨F.block E ⟨E.max' hne, E.max'_mem hne⟩ p, ?_⟩
  rw [face_augment_block]
  have h : homOfLE (Finset.le_max' E (E.max' hne) (E.max'_mem hne)) = 𝟙 (E.max' hne) := rfl
  rw [h, F.rings.map_id, CommAlgCat.hom_id, AlgHom.id_apply, hp]

end FaceHelpers

/-- Paper: Complete Proposition A.3.6.11, p. 504. The face has a toric §2 presentation with precisely
these equations and this augmentation. -/
theorem exists_face (s : F.Selectors) (E : Finset Idx) (hne : E.Nonempty) :
    ∃ U : Presentation P[F.faceSize E] (F.rings.obj (E.max' hne)), U.ε = F.augment E hne ∧
      List.ofFn U.equation = F.equations s E ∧
      ∀ j, U.lambda.IsLine (MvPolynomial.X j) := by
  obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin (F.faceSize E))
  let U : Presentation P[F.faceSize E] (F.rings.obj (E.max' hne)) :=
    { lambda := Λ
      special := hs
      adams_q := fun _ hn ↦ hq.adams_eq_pow hn
      flat := inferInstance
      finiteType := inferInstance
      smooth := (F.vertex (E.max' hne)).data.smooth
      ε := F.augment E hne
      onto := face_augment_surjective F E hne
      arity := (F.equations s E).length
      equation := (F.equations s E).get
      generates := by
        rw [Set.range_list_get]
        exact F.equations_generate s E hne }
  exact ⟨U, rfl, List.ofFn_get _, hline⟩

/-- Paper: Complete Definition A.3.6.10, p. 504. The ambient polynomial presentation used to define K_E. -/
@[expose] def face (s : F.Selectors) (E : Finset Idx) (hne : E.Nonempty) :
    PolynomialPresentation (F.rings.obj (E.max' hne)) :=
  ⟨F.faceSize E, (F.exists_face s E hne).choose, (F.exists_face s E hne).choose_spec.2.2⟩

/-- Paper: Complete Proposition A.3.6.11, p. 504. The inclusion of variable indices for E⊆G sends
an old parameter or pair variable to the corresponding variable with the same labels. -/
@[expose] def inclusion {E G : Finset Idx} (hEG : E ⊆ G) :=
  let inc := fun i : E ↦ (⟨i.val,hEG i.property⟩ : G)
  fun k ↦ F.faceIndex G (match (F.faceIndex E).symm k with
    | Sum.inl ⟨i,t⟩ => Sum.inl ⟨inc i,t⟩
    | Sum.inr ⟨(i,j),h⟩ => Sum.inr ⟨(inc i,inc j),h⟩)

section WitnessHelpers

/-- Translation `X ↦ X + c` on the line. -/
private def tw_shift (c : ℕ) : P[1] →ₐ[S] P[1] :=
  MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 + (c : P[1])

private def tw_unshift (c : ℕ) : P[1] →ₐ[S] P[1] :=
  MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 - (c : P[1])

private theorem tw_unshift_shift (c : ℕ) (p : P[1]) : tw_unshift c (tw_shift c p) = p := by
  have h : (tw_unshift c).comp (tw_shift c) = AlgHom.id S P[1] := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, tw_shift, MvPolynomial.aeval_X, map_add, map_natCast, tw_unshift,
      MvPolynomial.aeval_X, AlgHom.id_apply, sub_add_cancel, Subsingleton.elim k 0]
  exact AlgHom.congr_fun h p

private theorem tw_shift_unshift (c : ℕ) (p : P[1]) : tw_shift c (tw_unshift c p) = p := by
  have h : (tw_shift c).comp (tw_unshift c) = AlgHom.id S P[1] := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, tw_unshift, MvPolynomial.aeval_X, map_sub, map_natCast, tw_shift,
      MvPolynomial.aeval_X, AlgHom.id_apply, add_sub_cancel_right, Subsingleton.elim k 0]
  exact AlgHom.congr_fun h p

/-- The line presentation with augmentation `X ↦ X + c` and no equations. -/
private def tw_vertex (Λ : TauCeti.PreLambdaStructure P[1]) (hs : Λ.IsSpecial)
    (hq : Λ.IsLine (MvPolynomial.C Polynomial.X)) (hline : ∀ i, Λ.IsLine (MvPolynomial.X i))
    (c : ℕ) : PolynomialPresentation P[1] where
  vars := 1
  data :=
    { lambda := Λ
      special := hs
      adams_q := fun _ hn ↦ hq.adams_eq_pow hn
      flat := inferInstance
      finiteType := inferInstance
      smooth := ⟨inferInstance, inferInstance⟩
      ε := tw_shift c
      onto := fun y ↦ ⟨tw_unshift c y, tw_shift_unshift c y⟩
      arity := 0
      equation := Fin.elim0
      generates := by
        rw [Set.range_eq_empty, Ideal.span_empty]
        refine ((RingHom.injective_iff_ker_eq_bot _).mp fun x y hxy ↦ ?_).symm
        rw [← tw_unshift_shift c x, ← tw_unshift_shift c y]
        exact congrArg (tw_unshift c) hxy }
  toric := hline

private theorem tw_selector_mem (u v : ℕ) (b c : P[1]) (hbc : tw_shift u b = tw_shift v c) :
    Graph.left 1 1 b - Graph.right 1 1 c ∈ Ideal.span (Set.range fun _ : Fin 1 ↦
      Graph.right 1 1 (MvPolynomial.X 0 - (v : P[1])) -
        Graph.left 1 1 (MvPolynomial.X 0 - (u : P[1]))) := by
  let a : Fin 1 → P[1] := fun _ ↦ MvPolynomial.X 0 + (v : P[1]) - (u : P[1])
  have heq : (fun _ : Fin 1 ↦ Graph.right 1 1 (MvPolynomial.X 0 - (v : P[1])) -
      Graph.left 1 1 (MvPolynomial.X 0 - (u : P[1]))) = Graph.equation a := by
    funext k
    rw [Subsingleton.elim k 0, Graph.equation]
    simp only [a, map_sub, map_add, map_natCast, Graph.left, Graph.right, MvPolynomial.rename_X]
    ring
  rw [heq, ← Graph.ker_augment, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_sub, sub_eq_zero]
  have h1 := AlgHom.congr_fun (Graph.augment_factors a).1 b
  have h2 := AlgHom.congr_fun (Graph.augment_factors a).2 c
  rw [AlgHom.comp_apply] at h1 h2
  rw [h1, h2, AlgHom.id_apply, ← tw_unshift_shift u b, hbc, Graph.substitution, tw_shift,
    ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext k
  rw [tw_unshift, map_add, map_natCast, MvPolynomial.aeval_X]
  ring

private theorem tw_inclusion_injective {n : ℕ} (F : PresentationFlag n)
    {E G : Finset (Fin (n+1))} (hEG : E ⊆ G) : Function.Injective (F.inclusion hEG) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := (F.faceIndex E).surjective x
  obtain ⟨b, rfl⟩ := (F.faceIndex E).surjective y
  simp only [inclusion, Equiv.symm_apply_apply] at hxy
  have h := (F.faceIndex G).injective hxy
  congr 1
  rcases a with ⟨i, t⟩ | ⟨⟨i, j⟩, hij⟩ <;> rcases b with ⟨i', t'⟩ | ⟨⟨i', j'⟩, hij'⟩
  · simp only [Sum.inl.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : i = i' := Subtype.ext h1
    subst h1'
    rw [heq_iff_eq] at h2
    rw [h2]
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : i = i' := Subtype.ext h1
    have h2' : j = j' := Subtype.ext h2
    subst h1' h2'
    rfl

end WitnessHelpers

/-- Paper: Complete Example A.3.3.22, p. 482. On three copies of the line one can choose the three
translated parameters, lift the common auxiliary parameter by subtracting 0,1,2, and use
the constant polynomial one for every selector. -/
theorem translated_flag_witness :
    let B := P[1]
    ∃ (F : PresentationFlag 2) (s : F.Selectors),
      F.dim = 1 ∧ (∀ i, Nonempty (F.rings.obj i ≃ₐ[S] B)) ∧
      (∀ i, (F.vertex i).vars = 1 ∧ (F.vertex i).data.arity = 0) ∧
      (∀ i k, ∃ j, F.lift i k = MvPolynomial.X j - (i.val : P[(F.vertex i).vars])) ∧
      (∀ {i j} (h : i < j), s.value h = 1) ∧
      (F.equations s Finset.univ).length = 5 ∧
      Function.Injective (F.inclusion (Finset.subset_univ ({0,2} : Finset (Fin 3)))) ∧
      (∃ j, F.block Finset.univ ⟨0,Finset.mem_univ _⟩ (MvPolynomial.X j) ≠ 0) := by
  intro B
  obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin 1)
  let R : Fin (2+1) ⥤ CommAlgCat.{0} S := (Functor.const _).obj (CommAlgCat.of S P[1])
  let F : PresentationFlag 2 :=
    { rings := R
      etale := fun _ ↦ RingHom.Etale.of_bijective Function.bijective_id
      nonzero := fun _ ↦ inferInstanceAs (Nontrivial P[1])
      vertex := fun i ↦ tw_vertex Λ hs hq hline i.val
      regular := fun _ ↦ by
        show RingTheory.Sequence.IsRegular P[1] (List.ofFn (Fin.elim0 : Fin 0 → P[1]))
        rw [List.ofFn_zero]
        exact RingTheory.Sequence.IsRegular.nil P[1] P[1]
      dim := 1
      aux :=
        { tower := inferInstanceAs (IsScalarTower S S P[1])
          flatBase := inferInstance
          smooth := ⟨inferInstanceAs (Algebra.FormallySmooth S P[1]),
            inferInstanceAs (Algebra.FinitePresentation S P[1])⟩
          map := AlgHom.id S P[1]
          etale := RingHom.Etale.of_bijective Function.bijective_id }
      lift := fun i _ ↦ MvPolynomial.X 0 - (i.val : P[1])
      lift_spec := fun i k ↦ by
        show tw_shift i.val (MvPolynomial.X 0 - (i.val : P[1])) = MvPolynomial.X k
        rw [map_sub, map_natCast, tw_shift, MvPolynomial.aeval_X, add_sub_cancel_right,
          Subsingleton.elim k 0] }
  let sel : F.Selectors :=
    { value := fun _ ↦ 1
      spec := fun {i j} _ ↦ by
        refine ⟨map_one _, ?_, fun b c hbc ↦ ?_⟩
        · rw [mul_one, sub_self]
          exact zero_mem _
        · rw [one_mul]
          exact Ideal.mem_sup_right (tw_selector_mem i.val j.val b c hbc) }
  refine ⟨F, sel, rfl, fun _ ↦ ⟨AlgEquiv.refl⟩, fun _ ↦ ⟨rfl, rfl⟩, fun i _ ↦ ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩,
    fun _ ↦ rfl, ?_, ?_, ?_⟩
  · have huniv : (Finset.univ : Finset {x // x ∈ (Finset.univ : Finset (Fin (2+1)))}) =
        [⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩, ⟨2, Finset.mem_univ _⟩].toFinset := by
      decide
    have hsort : (Finset.univ : Finset {x // x ∈ (Finset.univ : Finset (Fin (2+1)))}).sort
        (· ≤ ·) = [⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩, ⟨2, Finset.mem_univ _⟩] := by
      rw [huniv]
      exact (List.toFinset_sort _ (by decide)).2 (by decide)
    simp only [equations, hsort]
    rfl
  · exact tw_inclusion_injective F _
  · refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
    rw [block, MvPolynomial.rename_X]
    exact MvPolynomial.X_ne_zero _

end PresentationFlag
end Masullo.ADI
