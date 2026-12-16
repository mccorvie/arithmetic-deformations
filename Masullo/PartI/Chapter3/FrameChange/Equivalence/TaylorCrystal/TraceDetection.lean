module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.AllPrimePowers
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TruncatedTangent
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Coordinates
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.FrameEvaluation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Modules

/-! Complete I.3.5.7. Arithmetic overlaps jointly detect vectors over the completed constant lift. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)
local notation "u(" R ")" => algebraMap S Ah(R) h

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))

variable {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}

private theorem all_completions {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] (x : A)
    (h : ∀ (p : ℕ) [Fact p.Prime], algebraMap A pc(p,A) x = 0) : x = 0 := by
  apply all_prime_powers x
  intro p hp n
  have : Fact p.Prime := ⟨hp⟩
  have he := congrArg (AdicCompletion.eval pI(p,A) A n) (h p)
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of, map_zero,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul, Ideal.mul_top] at he
  exact he

private theorem finite_at_order (F : ZFrame d R) (m : ℕ) : Algebra.FiniteType ℤ Am(R,m) := by
  let D := S ⊗[ℤ] R
  let P := MvPolynomial (Fin d) S
  let : Algebra P D := F.lift.g.toRingHom.toAlgebra
  have : Algebra.Etale P D := F.lift.etale
  have : Algebra.FiniteType ℤ P :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ S)
      (inferInstance : Algebra.FiniteType S P)
  have hg : (algebraMap P D).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have hf : (algebraMap ℤ P).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have : Algebra.FiniteType ℤ D := by
    apply RingHom.finiteType_algebraMap.mp
    rw [Subsingleton.elim (algebraMap ℤ D) ((algebraMap P D).comp (algebraMap ℤ P))]
    exact hg.comp hf
  let a : D →+* Am(R,m) :=
    RingHom.comp (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m)) (algebraMap D Ah(R))
  let f : D →ₐ[ℤ] Am(R,m) := a.toIntAlgHom
  exact Algebra.FiniteType.of_surjective f (am_surjective R m)

private theorem prime_trace_scalar (F : ZFrame d R) (x y : Ah(R))
    (h : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), r(R,m,p) x = r(R,m,p) y) : x = y := by
  apply sub_eq_zero.mp
  apply precMap_ext F
  intro m
  rw [map_zero, precMap_eq_zero_iff F]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply @all_completions Am(R,m) _ (finite_at_order F m)
  intro p hp
  apply completed_injective F m p
  rw [map_zero]
  change r(R,m,p) (x-y) = 0
  rw [map_sub, sub_eq_zero]
  exact h p m

/-- All localized primewise specializations together distinguish integral vectors. -/
theorem trace_detection (X : QObj F) (v w : X.M)
    (h : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), gen r(R,m,p) X.M v = gen r(R,m,p) X.M w) :
    v = w := by
  have := X.finite
  have := X.projective
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective Ah(R) X.M
  have he : g v = g w := by
    funext i
    apply prime_trace_scalar F
    intro p hp m
    let l : X.M →ₗ[Ah(R)] Ah(R) := (LinearMap.proj i) ∘ₗ g
    have hc := congrArg (coordinate r(R,m,p) X.M l) (h p m)
    rw [coordinate_gen, coordinate_gen] at hc
    exact hc
  have := congrArg f he
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hfg] at this

end Masullo.ADII.Scholze.TaylorCrystal
