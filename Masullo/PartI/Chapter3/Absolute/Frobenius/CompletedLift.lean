module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.EnvelopeFrobenius
public import Masullo.PartI.Chapter3.Absolute.Frobenius.ToricAction

/-! Complete I.3.5.2.2. Compatibility of the lift with Frobenius on full joint completions. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze
open CategoryTheory Masullo.ADII.Affine PrimeAction
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

private theorem nil_image {B T : Type} [CommRing B] [CommRing T] (p : Nat.Primes)
    (f : B →+* T) (x y : B) (hp : IsNilpotent (p.val : T))
    (hx : IsNilpotent (f x)) (hy : y - x ^ p.val ∈ Ideal.span {(p.val : B)}) :
    IsNilpotent (f y) := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hy
  rw [sub_eq_iff_eq_add.mp hz, map_add, map_mul, map_natCast, map_pow]
  exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_right hp)
    (hx.pow_of_pos p.property.ne_zero)

private theorem finite_nil (p : Nat.Primes) (B : CommAlgCat.{0} Sh) (n : ℕ) :
    let I := primeIdeal p B
    let π := (AdicCompletion.evalₐ I n).toRingHom
    IsNilpotent (p.val : B ⧸ I ^ n) ∧ IsNilpotent (π (parameter (primeCompletion p B))) := by
  intro I π
  have hn (x : B) (hx : x ∈ I) : IsNilpotent (Ideal.Quotient.mk (I ^ n) x) := by
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx n)
  have hp := hn p.val (Ideal.subset_span (Set.mem_insert _ _))
  rw [map_natCast] at hp
  refine ⟨hp, ?_⟩
  have hw : parameter (primeCompletion p B) =
      algebraMap B (AdicCompletion I B) (parameter B) := by
    exact IsScalarTower.algebraMap_apply Sh B (AdicCompletion I B) _
  rw [hw]
  exact hn (parameter B) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private theorem extend_toric_square (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R]
    [Algebra S R] (U : ToricPresentation l R) (B : CommAlgCat.{0} Sh)
    (f : primeCompletion p (coefficient U) →ₐ[Sh] primeCompletion p B)
    (ψ : primeCompletion p B →+* primeCompletion p B)
    (ht : ∀ x, ψ (f (toricUnit U p (includeAt U p x))) =
      f (toricUnit U p (includeAt U p (action U.toAmbient U.J p x)))) (x) :
    ψ (f x) = f (toricOperation U p x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  let π := (AdicCompletion.evalₐ (primeIdeal p B) n).toRingHom
  have hp := (finite_nil p B n).1
  have hx : IsNilpotent ((π.comp f.toRingHom) (parameter (primeCompletion p (coefficient U)))) := by
    change IsNilpotent (π (f (algebraMap Sh _ (algebraMap S Sh h))))
    rw [f.commutes]
    exact (finite_nil p B n).2
  have hh := nil_image p (π.comp f.toRingHom) _ _ hp hx (toricOperation_lift U p _)
  have he : (π.comp f.toRingHom).comp (toricOperation U p) =
      (π.comp ψ).comp f.toRingHom := by
    apply toric_ext_at U p hp hh
    intro t
    change π (f (toricOperation U p (toricUnit U p (includeAt U p t)))) =
      π (ψ (f (toricUnit U p (includeAt U p t))))
    rw [toricOperation_includeAt, ht]
  exact (RingHom.congr_fun he x).symm

/-- Paper: Proposition I.3.5.2.2, p. 101. Every lift to the common algebra
intertwines the two Frobenius maps on the full joint completions, in
every cosimplicial degree. No choice of distinct labels is needed. -/
theorem envelopeFrobenius_completedLift (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R]
    [Algebra S R] (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
    (a : SimplexCategory) :
    let f := primeCompletionMap p ((liftMap U A φ).app a).hom
    ∀ x, (envelopeFrobenius p).phi A a (f x) =
      f (toricOperation (U.blocks a.len) p x) := by
  intro f
  refine extend_toric_square p (U.blocks a.len) ((common A).obj a) f
    ((envelopeFrobenius p).phi A a) ?_
  have unit (x : coefficient (U.blocks a.len)) :
      f (toricUnit (U.blocks a.len) p x) =
        (toCompletedCommon p A).app a ((liftMap U A φ).app a x) :=
    AdicCompletion.mapₐ_of _ _ x
  intro t
  refine (congrArg ((envelopeFrobenius p).phi A a)
    (unit (includeAt (U.blocks a.len) p t))).trans ?_
  exact (envelopeFrobenius_lift p U A φ a t).trans (unit _).symm

end Masullo.ADII.Scholze
