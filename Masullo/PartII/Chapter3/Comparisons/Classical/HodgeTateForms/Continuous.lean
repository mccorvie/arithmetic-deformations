module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Injection

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, p. 32. Continuous differentials on *all*
functions of the completed pullback. We use closedness of the image and
injectivity to realize the completed module action and the differential
inside ordinary fibre cohomology. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Action

variable {S Z U P : Type u} [CommRing S] [CommRing Z] [Algebra S Z]
    [AddCommGroup U] [Module S U] [AddCommGroup P] [Module S P]
    (m : Z →ₐ[S] Module.End S P) (f : U →ₗ[S] P)

private theorem restrict_action (hi : Function.Injective f)
    (h : ∀ y w, m y (f w) ∈ LinearMap.range f) :
    ∃ a : Z →ₐ[S] Module.End S U, ∀ y w, f (a y w) = m y (f w) := by
  choose a ha using h
  let l (y : Z) : Module.End S U :=
    { toFun := a y
      map_add' := fun v w => hi (by rw [ha, map_add, map_add, map_add, ha, ha])
      map_smul' := fun c v => hi (by rw [ha, map_smul, map_smul, map_smul, ha]; rfl) }
  have hl (y : Z) (v : U) : f (l y v) = m y (f v) := ha y v
  refine ⟨{ toFun := l
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_
            commutes' := ?_ },hl⟩
  · ext v
    apply hi
    rw [hl, map_one]
    rfl
  · intro y z
    ext v
    apply hi
    change f (l (y*z) v) = f (l y (l z v))
    rw [hl, hl, hl, map_mul]
    rfl
  · ext v
    apply hi
    rw [hl, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · intro y z
    ext v
    apply hi
    rw [hl, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hl, hl]
  · intro c
    ext v
    apply hi
    change f (l _ v) = f (c • v)
    rw [hl, m.commutes, map_smul]
    rfl

private theorem descend_linear (hi : Function.Injective f)
    (g : Z →ₗ[S] P) (h : ∀ y, g y ∈ LinearMap.range f) :
    ∃ l : Z →ₗ[S] U, ∀ y, f (l y) = g y := by
  choose l hl using h
  exact ⟨{ toFun := l
           map_add' := fun v w => hi (by rw [hl, map_add, map_add, hl, hl])
           map_smul' := fun c v => hi (by rw [hl, map_smul, map_smul, hl]; rfl) },hl⟩

end Action

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "K" => Functor.obj (affineCochains C) (D.algebras ⋙ cartierFibre J)
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "H" => ModuleCat.carrier (homology (K) 1)
local notation "i₁" => ModuleCat.Hom.hom (homologyι (K) 1)
local notation "I" => Ideal.span {(p.val : C)}
local notation "Ω" => ⋀[R]^1 (KaehlerDifferential A₀ R)
local notation "W" => AdicCompletion I (C ⊗[A₀] Ω)

/-- Density for linear maps out of the completed Adams pullback. -/
theorem functions_ext {P : Type u} [AddCommGroup P] [Module C P] [IsHausdorff I P]
    (f g : Y →ₗ[C] P) (h : ∀ x, f (r x) = g (r x)) : f = g := by
  let := (completedResidue G p).toAlgebra
  let X := C ⊗[A₀] R
  let α := algebraMap X (AdicCompletion (pI X) X)
  have he (u : X) : f (α u) = g (α u) := by
    induction u using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add α]
      exact ((f.map_add _ _).trans (congrArg₂ (· + ·) ha hb)).trans (g.map_add _ _).symm
    | tmul c v =>
      have hv : α (c ⊗ₜ[A₀] v) = c • r v := by
        rw [Algebra.smul_def, show algebraMap C Y c = α (algebraMap C X c) from
          IsScalarTower.algebraMap_apply C X (AdicCompletion (pI X) X) c]
        change α _ = α _ * α (1 ⊗ₜ[A₀] v)
        rw [← map_mul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hv, map_smul, map_smul, h]
  ext y
  apply (IsHausdorff.eq_iff_smodEq («I» := I)).mpr
  intro n
  obtain ⟨u,z,hz⟩ := approximate (p.val : X) y n
  let w : Y := α u
  have hw : f w = g w := he u
  have hx : y - w = (p.val : C) ^ n • (show Y from z) := by
    refine hz.trans ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_pow, map_natCast, map_pow, map_natCast]
    rfl
  rw [SModEq.sub_mem, ← sub_sub_sub_cancel_right (f y) (g y) (g w),
    ← hw, ← map_sub, hw, ← map_sub, hx, map_smul, map_smul, ← smul_sub]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial

private theorem functions_range (hD : D.IsAdamsDiagonal) (f : Y →ₗ[C] H) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (∀ t, f (r t) ∈ LinearMap.range (oriented D)) → ∀ y, f y ∈ LinearMap.range (oriented D) := by
  let := (completedResidue G p).toAlgebra
  intro hf y
  have := obstruction_complete D hD
  let q := LinearMap.range ((i₁).comp (oriented D)) |>.mkQ
  have eq : q.comp ((i₁).comp f) = 0 := by
    apply functions_ext
    intro t
    obtain ⟨x,hx⟩ := hf t
    exact (LinearMap.exact_map_mkQ_range ((i₁).comp (oriented D)) _).mpr ⟨x,congrArg (i₁) hx⟩
  obtain ⟨x,hx⟩ := (LinearMap.exact_map_mkQ_range ((i₁).comp (oriented D)) _).mp
    (LinearMap.congr_fun eq y)
  exact ⟨x, (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance hx⟩

private theorem action_range (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ y w, markedAction D 1 y (oriented D w) ∈ LinearMap.range (oriented D) := by
  let := (completedResidue G p).toAlgebra
  intro y w
  have := obstruction_complete D hD
  let q := LinearMap.range ((i₁).comp (oriented D)) |>.mkQ
  let f := (markedAction D 1 y).comp (oriented D)
  have eq : q.comp ((i₁).comp f) = 0 := by
    apply forms_ext
    intro t x
    let b := markedAction D 1 (r t) (beta D (r x))
    let g := (LinearMap.applyₗ (R := C) b).comp (markedAction D 1).toLinearMap
    have hg (a : R) : g (r a) ∈ LinearMap.range (oriented D) := by
      refine ⟨_,(oriented_apply D (a*t) x).trans ?_⟩
      rw [map_mul, map_mul]
      rfl
    obtain ⟨z,hz⟩ := functions_range D hD g hg y
    apply (LinearMap.exact_map_mkQ_range ((i₁).comp (oriented D)) _).mpr
    refine ⟨z,?_⟩
    simp only [f, LinearMap.comp_apply, oriented_apply, hz]
    rfl
  obtain ⟨v,hv⟩ := (LinearMap.exact_map_mkQ_range ((i₁).comp (oriented D)) _).mp
    (LinearMap.congr_fun eq w)
  exact ⟨v,(ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance hv⟩

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. The continuous relative differential
and the action of the completed pullback on completed forms. The
comparison intertwines the actions, carries dy to the Bockstein for
every completed function y, and sends the usual algebraic t dx to the
same symbol as multiplication by t after taking dx. -/
theorem continuous_factorization (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∃ (a : Y →ₐ[C] Module.End C W) (d : Y →ₗ[C] W),
      (∀ y w, oriented D (a y w) = markedAction D 1 y (oriented D w)) ∧
      (∀ y, oriented D (d y) = beta D y) ∧
      (∀ y z, d (y*z) = a y (d z) + a z (d y)) ∧
      ∀ t x : R, a (r t) (d (r x)) = AdicCompletion.of I _ (1 ⊗ₜ[A₀]
        (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R x))) := by
  let := (completedResidue G p).toAlgebra
  have hi := oriented_injective D hD
  obtain ⟨a,ha⟩ := restrict_action (markedAction D 1) (oriented D) hi (action_range D hD)
  have hb (x : R) : beta D (r x) ∈ LinearMap.range (oriented D) := by
    refine ⟨_, (oriented_apply D 1 x).trans ?_⟩
    rw [map_one r, map_one (markedAction D 1)]
    rfl
  obtain ⟨d,hd⟩ := descend_linear (oriented D) hi (beta D) (functions_range D hD _ hb)
  refine ⟨a,d,ha,hd,fun y z => hi ?_, fun t x => hi ?_⟩
  · rw [hd, beta_leibniz, map_add, ha, ha, hd, hd]
  · rw [ha, hd, oriented_apply]

end Masullo.ADIV.PrimeComparison.HodgeTateForms
