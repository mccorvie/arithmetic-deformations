module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Joint
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Regular.Pair

/-! Complete I.3.5.3.1, p. 102. Passing the two-parameter reduction
test across the adjunction for flat extension of scalars. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory ModuleCat PrimeAction RingTheory.Sequence
open scoped TensorProduct Pointwise

variable {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (t a : R)
local notation "U" => restrictScalars f
local notation "E" => extendScalars f
local notation "inclUnit" => Adjunction.unit (extendRestrictScalarsAdj f)

private theorem regular_extend (hf : f.Flat) (M : ModuleCat.{0} R) (hM : PairRegular t a M) :
    PairRegular (f t) (f a) ((E).obj M) := by
  let := f.toAlgebra
  have : Module.Flat R A := hf
  have hr : IsWeaklyRegular M [t,a] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
      TauCeti.isSMulRegular_quotSMulTop_iff]
    refine ⟨hM.regular, fun x y he => ?_⟩
    obtain ⟨z, hz⟩ := hM.cancel x y he.symm
    exact ⟨z, Submodule.mem_top, hz.symm⟩
  have he : IsWeaklyRegular (A ⊗[R] M) [f t, f a] :=
    hr.of_flat_of_isBaseChange (TensorProduct.isBaseChange R M A)
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    TauCeti.isSMulRegular_quotSMulTop_iff] at he
  refine ⟨he.1, fun x y h => ?_⟩
  obtain ⟨z, _, hz⟩ := he.2 x y h.symm
  exact ⟨z, hz.symm⟩

private def inc (M : ModuleCat.{0} R) (m : M) : (E).obj M :=
  (inclUnit).app M m

private theorem inc_add (M : ModuleCat.{0} R) (x y : M) :
    inc f M (x + y) = inc f M x + inc f M y := map_add ((inclUnit).app M).hom x y

private theorem inc_smul (M : ModuleCat.{0} R) (s : R) (x : M) :
    inc f M (s • x) = f s • inc f M x := map_smul ((inclUnit).app M).hom s x

private theorem dense_extend (hd : ∀ y : A, ∃ x z, y = f x + f a * z)
    (M : ModuleCat.{0} R) (x : (E).obj M) :
    ∃ (y : M) (z : (E).obj M), x = inc f M y + f a • z := by
  let := f.toAlgebra
  induction (show A ⊗[R] M from x) using TensorProduct.inductionOn with
  | tmul r m =>
    obtain ⟨s, b, rfl⟩ := hd r
    refine ⟨s • m, b ⊗ₜ[R] m, ?_⟩
    change (f s + f a * b) ⊗ₜ[R] m = (1 : A) ⊗ₜ[R] (s • m) + f a • (b ⊗ₜ[R] m)
    rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨m,b,hb⟩ := hx
    obtain ⟨n,c,hc⟩ := hy
    refine ⟨m+n,b+c,?_⟩
    erw [inc_add, smul_add, hb, hc, add_add_add_comm]
    rfl

/-- If a map identifies reductions before extension, its transpose
identifies reductions over the flat algebra. Surjectivity modulo the
second parameter suffices for the scalar map. -/
theorem transpose_pair (hf : f.Flat) (hd : ∀ y : A, ∃ x z, y = f x + f a * z)
    {M : ModuleCat.{0} R} {N : ModuleCat.{0} A} (g : (E).obj M ⟶ N)
    (h : PairComparison t a ((extendRestrictScalarsAdj f).homEquiv M N g)) :
    PairComparison (f t) (f a) g := by
  refine ⟨regular_extend f t a hf M h.source, ⟨h.target.regular, h.target.cancel⟩, ?_, ?_⟩
  · intro y
    obtain ⟨x,b,c,e⟩ := h.lift y
    exact ⟨(inclUnit).app M x,b,c,e⟩
  · intro x b c e
    obtain ⟨m,z,rfl⟩ := dense_extend f a hd M x
    have he : g (inc f M m) = f t • b + f a • (c - g z) := by
      erw [map_add, map_smul] at e
      rw [smul_sub, ← add_sub_assoc, ← e, add_sub_cancel_right]
    obtain ⟨u,v,hm⟩ := h.reflect m b (c - g z) he
    refine ⟨inc f M u, inc f M v + z, ?_⟩
    rw [hm, inc_add, inc_smul, inc_smul, smul_add, ← add_assoc]

/-- Posting a regular-pair comparison with a module isomorphism
preserves the comparison. -/
theorem pair_post {M N L : ModuleCat.{0} R} (u : M ⟶ N) (e : N ≅ L)
    (hu : PairComparison t a u) : PairComparison t a (u ≫ e.hom) := by
  refine ⟨hu.source, regular_iso t a e.symm hu.target, ?_, ?_⟩
  · intro y
    obtain ⟨x,b,c,h⟩ := hu.lift (e.inv y)
    refine ⟨x, e.hom b, e.hom c, ?_⟩
    have he := congrArg e.hom h
    rw [map_sub, map_add, map_smul, map_smul, show e.hom (e.inv y) = y from
      ConcreteCategory.congr_hom e.inv_hom_id y] at he
    exact he
  · intro x b c h
    refine hu.reflect x (e.inv b) (e.inv c) ?_
    exact (show e.inv (e.hom (u x)) = u x from ConcreteCategory.congr_hom e.hom_inv_id _).symm.trans
      ((congrArg e.inv h).trans (by rw [map_add, map_smul, map_smul]))

variable {K : CochainComplex (ModuleCat.{0} R) ℕ} {L : CochainComplex (ModuleCat.{0} A) ℕ}

/-- The transpose on nonnegative complexes, obtained from the usual
extension-restriction adjunction on each term. -/
@[expose] def chainTranspose
    (u : K ⟶ ((U).mapHomologicalComplex (.up ℕ)).obj L) :
    ((E).mapHomologicalComplex (.up ℕ)).obj K ⟶ L where
  f n := ((extendRestrictScalarsAdj f).homEquiv (K.X n) (L.X n)).symm (u.f n)
  comm' i j _ := ((extendRestrictScalarsAdj f).homEquiv_naturality_right_square
    (K.d i j) (u.f j) (u.f i) (L.d i j) ((u.comm i j).symm)).symm

/-- A comparison on the original two-parameter quotients gives the
same comparison over the larger base, in every degree. -/
theorem chainTranspose_pair (hf : f.Flat) (hd : ∀ y : A, ∃ x z, y = f x + f a * z)
    (u : K ⟶ ((U).mapHomologicalComplex (.up ℕ)).obj L)
    (hu : ∀ n, PairComparison t a (u.f n)) (n : ℕ) :
    PairComparison (f t) (f a) ((chainTranspose f u).f n) := by
  refine transpose_pair f t a hf hd (M := K.X n) (N := L.X n) _ ?_
  unfold chainTranspose
  simp only [Equiv.apply_symm_apply]
  exact hu n

end Masullo.ADII.Scholze.ToricNerve
