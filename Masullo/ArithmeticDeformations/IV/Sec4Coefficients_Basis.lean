module

public import Masullo.GeneralBases.Sec6b

/-! Descent for modules given on affine opens with principal localization. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
universe u

variable {X : Scheme.{u}}

/-- A module on the affine basis with localization on principal opens. -/
structure AffineModule (X : Scheme.{u}) where
  val (U : X.affineOpens) : ModuleCat.{u} Γ(X, U.1)
  res {U V : X.affineOpens} (h : V.1 ≤ U.1) :
    val U →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] val V
  identity (U : X.affineOpens) (x : val U) : res (V := U) (U := U) le_rfl x = x
  comp {U V W : X.affineOpens} (h : V.1 ≤ U.1) (k : W.1 ≤ V.1) (x : val U) :
    res (V := W) (U := V) k (res (V := V) (U := U) h x) =
      res (V := W) (U := U) (k.trans h) x
  away (U : X.affineOpens) (b : Γ(X, U.1)) :
    let V : X.affineOpens := ⟨X.basicOpen b, U.2.basicOpen b⟩
    let f := res (U := U) (V := V) (X.basicOpen_le b)
    (∀ y, ∃ (n : ℕ) (x : val U), f x = X.presheaf.map (homOfLE (X.basicOpen_le b)).op (b ^ n) • y) ∧
      ∀ x y, f x = f y → ∃ n : ℕ, b ^ n • x = b ^ n • y

namespace AffineModule

section
variable {R : Type u} [CommRing R]

-- The prime ideal test and uniform exponent argument from GB §6.
private theorem supported (P : R → Prop) (z : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ a x, P x → P (a*x))
    (h : ∀ p : PrimeSpectrum R, ∃ b : R, b ∉ p.asIdeal ∧ P b) : P 1 := by
  let I : Ideal R := {
    carrier := {x | P x}, add_mem' := fun hx hy ↦ add _ _ hx hy,
    zero_mem' := z, smul_mem' := fun a x hx ↦ mul a x hx }
  by_contra hn
  obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal I fun e ↦ hn ((Ideal.eq_top_iff_one _).mp e)
  obtain ⟨b, hb, hb'⟩ := h ⟨m, hm.isPrime⟩
  exact hb (hm' hb')

private theorem local_eq {M : Type*} [AddCommGroup M] [Module R M] (x y : M)
    (h : ∀ p : PrimeSpectrum R, ∃ b : R, b ∉ p.asIdeal ∧ b • x = b • y) : x = y := by
  have he := supported (fun b : R ↦ b • x = b • y) (by rw [zero_smul, zero_smul])
    (fun a b ha hb ↦ by rw [add_smul, add_smul, ha, hb])
    (fun a b hb ↦ by rw [mul_smul, mul_smul, hb]) h
  rwa [one_smul, one_smul] at he

private theorem common_power {ι : Type u} [Finite ι]
    (P : ι → ℕ → Prop) (mono : ∀ i n, P i n → P i (n+1)) (h : ∀ i, ∃ n, P i n) :
    ∃ n, ∀ i, P i n := by
  choose m hm using h
  obtain ⟨n, hn⟩ := (Set.finite_range m).bddAbove
  exact ⟨n, fun i ↦ Nat.le_induction (hm i) (fun n _ ↦ mono i n) _ (hn (Set.mem_range_self i))⟩


private theorem misses {s : Set R} (h : Ideal.span s = ⊤) (p : PrimeSpectrum R) :
    ∃ b ∈ s, b ∉ p.asIdeal := by
  by_contra! he
  exact p.isPrime.ne_top (top_unique (h ▸ (Ideal.span_le.mpr (show s ⊆ p.asIdeal from he) :
    Ideal.span s ≤ p.asIdeal)))

end

variable (M : AffineModule X)

/-- Restriction with both affine opens specified explicitly. -/
@[expose] def toOpen (U V : X.affineOpens) (h : V.1 ≤ U.1) :
    M.val U →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] M.val V :=
  M.res (U := U) (V := V) h

private theorem basic_sep (U : X.affineOpens) (x y : M.val U) (s : Set Γ(X, U.1))
    (hs : Ideal.span s = ⊤)
    (he : ∀ b ∈ s, M.toOpen U ⟨X.basicOpen b, U.2.basicOpen b⟩ (X.basicOpen_le b) x =
      M.toOpen U ⟨X.basicOpen b, U.2.basicOpen b⟩ (X.basicOpen_le b) y) : x = y := by
  refine local_eq (R := Γ(X, U.1)) x y fun p => ?_
  obtain ⟨b, hb, hp⟩ := misses hs p
  obtain ⟨n, hn⟩ := (M.away U b).2 x y (he b hb)
  exact ⟨b^n, fun h => hp (p.isPrime.mem_of_pow_mem _ h), hn⟩

private theorem basic_glue (U : X.affineOpens) (s : Finset Γ(X, U.1))
    (hs : Ideal.span (s : Set Γ(X, U.1)) = ⊤) :
    let V := fun b : s => (⟨X.basicOpen b.val, U.2.basicOpen b.val⟩ : X.affineOpens)
    let f := fun b : s => M.toOpen U (V b) (X.basicOpen_le b.val)
    ∀ x : ∀ b, M.val (V b), (∀ b c W h k, M.toOpen (V b) W h (x b) = M.toOpen (V c) W k (x c)) →
      ∃ y, ∀ b, f b y = x b := by
  intro V f x hx
  let r := fun b : s => (X.presheaf.map (homOfLE (X.basicOpen_le b.val)).op).hom
  let Q (a : Γ(X, U.1)) := ∃ y, ∀ b, f b y = r b a • x b
  suffices h : Q 1 by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, fun b => (hy b).trans (by rw [map_one, one_smul])⟩
  apply supported Q
  · exact ⟨0, fun b => by rw [map_zero, map_zero, zero_smul]⟩
  · rintro a b ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y+z, fun i => by rw [map_add, hy, hz, map_add, add_smul]⟩
  · rintro a b ⟨y, hy⟩
    refine ⟨a • y, fun i => ?_⟩
    rw [map_smulₛₗ, hy, map_mul, mul_smul]
  intro p
  obtain ⟨b, hb, hp⟩ := misses hs p
  let i : s := ⟨b, hb⟩
  obtain ⟨n, y, hy⟩ := (M.away U b).1 (x i)
  let z (j : s) := r j (b^n) • x j
  let R (j : s) (m : ℕ) := r j b ^ m • f j y = r j b ^ m • z j
  have hr (j : s) : ∃ m, R j m := by
    let a := r j b
    let W : X.affineOpens := ⟨X.basicOpen a, (V j).2.basicOpen a⟩
    have hw : W.1 ≤ (V i).1 := (Scheme.basicOpen_res X b (homOfLE (X.basicOpen_le j.val)).op).le.trans inf_le_right
    let h := X.basicOpen_le a
    let g := M.toOpen (V j) W h
    have hg : g (f j y) = M.toOpen (V i) W hw (f i y) :=
      (M.comp (U := U) (V := V j) (W := W) (X.basicOpen_le j.val) h y).trans
        (M.comp (U := U) (V := V i) (W := W) (X.basicOpen_le i.val) hw y).symm
    refine (M.away (V j) a).2 _ _ (show g (f j y) = g (z j) from ?_)
    have hi : f i y = r i (b ^ n) • x i := hy
    unfold z
    rw [hg, hi, map_smulₛₗ, map_smulₛₗ, hx i j W hw h]
    exact congrArg (· • g (x j)) ((ConcreteCategory.congr_hom
      (X.presheaf.map_comp (homOfLE (X.basicOpen_le i.val)).op (homOfLE hw).op) (b ^ n)).symm.trans
        (ConcreteCategory.congr_hom
          (X.presheaf.map_comp (homOfLE (X.basicOpen_le j.val)).op (homOfLE h).op) (b ^ n)))
  obtain ⟨m, hm⟩ := common_power R (fun j m he => by
    dsimp only [R] at *
    rw [pow_succ', mul_smul, mul_smul, he]) hr
  refine ⟨b ^ (m+n), fun he => hp (p.isPrime.mem_of_pow_mem _ he), b^m • y, fun j => ?_⟩
  refine ((f j).map_smulₛₗ _ _).trans ?_
  change r j (b^m) • f j y = _
  rw [map_pow, hm j, pow_add, map_mul, map_pow, mul_smul]

private theorem basic_cover (U : X.affineOpens) (S : X.Opens → Prop)
    (down : ∀ {V W}, W ≤ V → S V → S W) (cover : ∀ p ∈ U.1, ∃ V, S V ∧ p ∈ V) :
    Ideal.span {b : Γ(X, U.1) | S (X.basicOpen b)} = ⊤ := by
  apply U.2.self_le_iSup_basicOpen_iff.mp
  intro p hp
  obtain ⟨V, hv, h⟩ := cover p hp
  obtain ⟨b, hb, hpb⟩ := U.2.exists_basicOpen_le (V := V) ⟨p, h⟩ hp
  exact le_iSup (fun b : {b : Γ(X, U.1) | S (X.basicOpen b)} => X.basicOpen b.val)
    ⟨b, down hb hv⟩ hpb

/-- Uniqueness of a section over an affine can be tested on affine
subopens belonging to a covering sieve. -/
theorem separate (U : X.affineOpens) (S : X.Opens → Prop)
    (down : ∀ {V W}, W ≤ V → S V → S W) (cover : ∀ p ∈ U.1, ∃ V, S V ∧ p ∈ V)
    (x y : M.val U) (he : ∀ V (h : V.1 ≤ U.1), S V.1 → M.toOpen U V h x = M.toOpen U V h y) :
    x = y :=
  M.basic_sep U x y _ (basic_cover U S down cover) fun b hb =>
    he ⟨X.basicOpen b, U.2.basicOpen b⟩ (X.basicOpen_le b) hb

/-- Glue a matching family on the affine members of a covering sieve. -/
theorem amalgamate (U : X.affineOpens) (S : X.Opens → Prop)
    (down : ∀ {V W}, W ≤ V → S V → S W) (cover : ∀ p ∈ U.1, ∃ V, S V ∧ p ∈ V)
    (x : ∀ V : X.affineOpens, S V.1 → M.val V)
    (hx : ∀ V W h hv hw, M.toOpen V W h (x V hv) = x W hw) :
    ∃ y : M.val U, ∀ V (h : V.1 ≤ U.1) (hv : S V.1), M.toOpen U V h y = x V hv := by
  obtain ⟨s, hs, ht⟩ := (Ideal.span_eq_top_iff_finite _).mp (basic_cover U S down cover)
  let V := fun b : s => (⟨X.basicOpen b.val, U.2.basicOpen b.val⟩ : X.affineOpens)
  have hv (b : s) : S (V b).1 := hs b.property
  obtain ⟨y, hy⟩ := M.basic_glue U s ht (fun b => x (V b) (hv b))
    (fun b c W h k => (hx _ _ h _ (down h (hv b))).trans (hx _ _ k _ _).symm)
  refine ⟨y, ?_⟩
  intro W h hw
  let S' (O : X.Opens) := ∃ b : s, O ≤ (V b).1
  have hcover : ∀ p ∈ W.1, ∃ O, S' O ∧ p ∈ O := by
    intro p hp
    have hh := U.2.self_le_iSup_basicOpen_iff.mpr ht
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp (hh (h hp))
    exact ⟨(V b).1, ⟨b, le_rfl⟩, hb⟩
  refine M.separate W S' (fun l ⟨b, hb⟩ => ⟨b, l.trans hb⟩) hcover _ _ ?_
  rintro Z k ⟨b, l⟩
  exact (M.comp (U := U) (V := W) (W := Z) h k y).trans
    ((M.comp (U := U) (V := V b) (W := Z) (X.basicOpen_le b.val) l y).symm.trans
      ((congrArg (M.toOpen (V b) Z l) (hy b)).trans
        ((hx _ _ l _ (down k hw)).trans (hx W Z k hw _).symm)))

end AffineModule
end Masullo.ADIV.FibreConnection
