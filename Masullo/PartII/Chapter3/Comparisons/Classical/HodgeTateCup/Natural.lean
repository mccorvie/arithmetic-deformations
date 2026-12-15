module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Forms
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Naturality on all completed exterior powers by comparison inside finite
projective modules over the completed pullback. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex HodgeTateForms
open scoped Simplicial TensorProduct

universe u

section Pullback

variable {k S R T : Type u} [CommRing k] [CommRing S] [CommRing R] [CommRing T]
    [Algebra k S] [Algebra k R] [Algebra k T] (ρ : R →ₐ[k] T) (n : ℕ)
local notation "Ω" X:arg => KaehlerDifferential k X
local notation "F" X:arg => ⋀[X]^n (Ω X)

private def pull (f : R →ₐ[k] T) :
    letI := f.toAlgebra
    (F R) →ₗ[R] (F T) := by
  let := f.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let l := KaehlerDifferential.map k k R T
  refine exteriorPower.alternatingMapLinearEquiv ?_
  refine { toFun := fun v => exteriorPower.ιMulti T n (l ∘ v)
           map_update_add' := ?_
           map_update_smul' := ?_
           map_eq_zero_of_eq' := ?_ }
  · intro _ v i x y
    simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
  · intro _ v i a x
    simp only [Function.comp_update, map_smul, RingHom.id_apply,
      ← IsScalarTower.algebraMap_smul T a, AlternatingMap.map_update_smul]
  · intro v i j h he
    exact (exteriorPower.ιMulti T n).map_eq_zero_of_eq _ (congrArg l h) he

/-- Pullback of the ordinary exterior power along a morphism of charts. -/
def pullForms : (F R) →ₗ[k] (F T) :=
  letI := ρ.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  (pull n ρ).restrictScalars k

theorem pullForms_smul (t : R) (w : F R) :
    pullForms ρ n (t • w) = ρ t • pullForms ρ n w := by
  let := ρ.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  exact ((pull n ρ).map_smul t w).trans (IsScalarTower.algebraMap_smul T t _).symm

theorem pullForms_apply (v : Fin n → R) :
    pullForms ρ n (exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D k R (v i))) =
      exteriorPower.ιMulti T n (fun i => KaehlerDifferential.D k T (ρ (v i))) := by
  let := ρ.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  unfold pullForms pull
  rw [LinearMap.restrictScalars_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti T n)
  funext i
  exact KaehlerDifferential.map_D k k R T (v i)

/-- Pullback on completed forms of any degree. -/
def restrict (P : Ideal S) :
    AdicCompletion P (S ⊗[k] F R) →ₗ[S] AdicCompletion P (S ⊗[k] F T) :=
  (AdicCompletion.map P ((pullForms ρ n).baseChange S)).restrictScalars S

theorem restrict_apply (P : Ideal S) (x : F R) :
    restrict ρ n P (AdicCompletion.of P _ (1 ⊗ₜ[k] x)) =
      AdicCompletion.of P _ (1 ⊗ₜ[k] pullForms ρ n x) := by
  rw [restrict, LinearMap.restrictScalars_apply, AdicCompletion.map_of, LinearMap.baseChange_tmul]

end Pullback

section Completion

variable {k S R U V M T : Type u} [CommRing k] [CommRing S] [CommRing R] [CommRing U]
    [CommRing V] [Algebra k S] [Algebra R U] [Algebra S U] [Algebra S V]
    [AddCommGroup M] [Module k M] [Module R M]
    [AddCommGroup T] [Module V T] [Module S T] [IsScalarTower S V T]

/-- Test maps to a separated module on the elements coming from the
original module before extension of scalars and completion. -/
theorem completedTensor_ext (s : S) [IsHausdorff (Ideal.span {s}) T]
    (f g : AdicCompletion (Ideal.span {s}) (S ⊗[k] M) →ₗ[S] T)
    (h : ∀ x, f (AdicCompletion.of _ _ (1 ⊗ₜ[k] x)) =
      g (AdicCompletion.of _ _ (1 ⊗ₜ[k] x))) :
    f = g := by
  have he (x : S ⊗[k] M) : f (AdicCompletion.of _ _ x) = g (AdicCompletion.of _ _ x) := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | tmul a x =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, h, map_smul]
  apply LinearMap.ext
  intro w
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {s})).mpr
  intro n
  obtain ⟨a,z,hz⟩ := approximate s w n
  rw [SModEq.sub_mem, sub_eq_iff_eq_add'.mp hz, map_add, map_add, he, map_smul, map_smul,
    add_sub_add_left_eq_sub, ← smul_sub]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial

/-- Compare the two extensions in a separated target before taking any
map from this target to cohomology. -/
private theorem tensor_square (s : S) [IsHausdorff (Ideal.span {s}) T] (a : U →ₐ[S] V)
    (i : M →+ T) (hi : ∀ (r : R) x, i (r • x) = a (algebraMap R U r) • i x)
    (z : AdicCompletion (Ideal.span {s}) (S ⊗[k] M) →ₗ[S] (U ⊗[R] M))
    (w : AdicCompletion (Ideal.span {s}) (S ⊗[k] M) →ₗ[S] T)
    (hz : ∀ x, z (AdicCompletion.of _ _ (1 ⊗ₜ[k] x)) = 1 ⊗ₜ[R] x)
    (hw : ∀ x, w (AdicCompletion.of _ _ (1 ⊗ₜ[k] x)) = i x) :
    ∃ e : U ⊗[R] M →ₗ[S] T, (∀ y x, e (y ⊗ₜ[R] x) = a y • i x) ∧ e.comp z = w := by
  let := Module.compHom T a.toRingHom
  let := Module.compHom T (algebraMap R U)
  let : IsScalarTower S U T := IsScalarTower.of_algebraMap_smul fun c x => by
    change a (algebraMap S U c) • x = c • x
    rw [a.commutes, IsScalarTower.algebraMap_smul]
  let : IsScalarTower R U T := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l : M →ₗ[R] T := { i with map_smul' := hi }
  let e := (l.liftBaseChange U).restrictScalars S
  refine ⟨e, fun _ _ => rfl, completedTensor_ext s _ _ (fun x => ?_)⟩
  rw [LinearMap.comp_apply, hz, hw]
  exact LinearMap.liftBaseChange_one_tmul U l x

end Completion

section Generation

variable {k R U H : Type u} [CommRing k] [CommRing R] [CommRing U]
    [Algebra k R] [Algebra R U] [AddCommGroup H] (n : ℕ)

local notation "Ω" => KaehlerDifferential k R
local notation "F" => ⋀[R]^n Ω

/-- It suffices to compare on wedges of exact forms with arbitrary
coefficients in the new ring. This also tests additive maps. -/
theorem formsTensor_ext (f g : U ⊗[R] F →+ H)
    (h : ∀ (y : U) (v : Fin n → R),
      f (y ⊗ₜ[R] exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D k R (v i))) =
      g (y ⊗ₜ[R] exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D k R (v i)))) :
    f = g := by
  have he (x : F) : ∀ y : U, f (y ⊗ₜ[R] x) = g (y ⊗ₜ[R] x) := by
    have hx : x ∈ Submodule.span R (exteriorPower.ιMulti R n ''
        {a | Set.range a ⊆ Set.range (KaehlerDifferential.D k R)}) := by
      rw [exteriorPower.ιMulti_span_of_span _ _ _ (KaehlerDifferential.span_range_derivation _ _)]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,hv,rfl⟩ := hx
      choose w hw using fun i => hv (Set.mem_range_self i)
      rw [show v = (fun i => KaehlerDifferential.D k R (w i)) from (funext hw).symm]
      exact fun y => h y w
    | zero => intro y; rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add x z _ _ hx hz =>
      intro y
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hz]
    | smul t x _ hx =>
      intro y
      rw [← TensorProduct.smul_tmul, hx]
  apply AddMonoidHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul y x => exact he x y
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Generation

section Diagrams

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "E" => D.algebras ⋙ cartierFibre J
local notation "K" => Functor.obj (affineCochains C) E
local notation "H" m:arg => ModuleCat.carrier (homology (K) m)
local notation "P" => Ideal.span {(p.val : C)}
local notation "r" => pullbackCoordinate G R p
local notation "F" X:arg n:arg => ⋀[X]^n (KaehlerDifferential A₀ X)
local notation "W" X:arg n:arg => AdicCompletion P (C ⊗[A₀] F X n)

variable {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {V' : Chart G R'}
    (D' : MarkedDiagram N V' p) (ρ : R →ₐ[A ⧸ G.I] R')
local notation "Y'" => adamsPullback G R' p
local notation "r'" => pullbackCoordinate G R' p
local notation "K'" => Functor.obj (affineCochains C) (MarkedDiagram.algebras D' ⋙ cartierFibre J)
local notation "g" f:arg =>
  CategoryTheory.Functor.map (affineCochains C) (Functor.whiskerRight f (cartierFibre J))

theorem action_natural (f : D.algebras ⟶ D'.algebras) (a : Y →ₐ[C] Y')
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f)
    (n : ℕ) (y : Y) (b : H n) :
    homologyMap (g f) n (markedAction D n y b) =
      markedAction D' n (a y) (homologyMap (g f) n b) := by
  rw [← structure_cup, cup_natural, structureMap_natural D D' ρ f a hρ hf, structure_cup]

private theorem symbol_restriction (f : D.algebras ⟶ D'.algebras) (a : Y →ₐ[C] Y')
    (hD' : D'.IsAdamsDiagonal)
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f)
    (n : ℕ) (y : Y) (v : Fin n → R) :
    homologyMap (g f) n (markedAction D n y (symbol D n (r ∘ v))) =
      markedAction D' n (a y) (symbol D' n (r' ∘ ρ ∘ v)) := by
  rw [action_natural D D' ρ f a hρ hf, symbol_natural D D' ρ f a hρ hf]
  exact congrArg (fun w => markedAction D' n (a y) (symbol D' n w))
    (funext fun i => restriction_coordinate D D' ρ f a hD' hρ hf (v i))

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Naturality of the oriented map on
the entire completed module, without assuming separated higher cohomology. -/
theorem continuous_natural (f : D.algebras ⟶ D'.algebras) (a : Y →ₐ[C] Y')
    (hD : D.IsAdamsDiagonal) (hD' : D'.IsAdamsDiagonal)
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f)
    (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ x : W R n, homologyMap (g f) n (continuous D hD n x) =
      continuous D' hD' n (restrict ρ n P x) := by
  let := (completedResidue G p).toAlgebra
  let : Algebra R Y := (r).toAlgebra
  let : Algebra R' Y' := (r').toAlgebra
  let := Module.compHom (H n) (markedAction D n).toRingHom
  let := Module.compHom ((K').homology n) (markedAction D' n).toRingHom
  obtain ⟨z,l,hz,hl,he⟩ := continuous_factors D hD n
  obtain ⟨z',l',hz',hl',he'⟩ := continuous_factors D' hD' n
  let T := Y' ⊗[R'] F R' n
  let : Algebra.Smooth A₀ R' := V'.smooth
  have : Module.Projective R' (KaehlerDifferential A₀ R') :=
    Algebra.FormallySmooth.projective_kaehlerDifferential
  have : Module.Projective R' (F R' n) := exteriorPower.instProjective n
  have : IsAdicComplete (Ideal.span {(p.val : Y')}) Y' := HodgeTateZero.pullback_complete R' p
  have : IsAdicComplete P T := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := Y'), Ideal.map_span, Set.image_singleton,
      map_natCast]
    exact IsAdicComplete.of_finite_projective _ (Y' ⊗[R'] F R' n)
  let i : F R n →+ T :=
    { toFun := fun x => 1 ⊗ₜ[R'] pullForms ρ n x
      map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
      map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add] }
  have hi (t : R) (x : F R n) : i (t • x) = a (algebraMap R Y t) • i x := by
    change (1 : Y') ⊗ₜ[R'] pullForms ρ n (t • x) = a (r t) • ((1 : Y') ⊗ₜ[R'] pullForms ρ n x)
    rw [pullForms_smul, restriction_coordinate D D' ρ f a hD' hρ hf,
      TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul Y']
    rfl
  obtain ⟨e,et,ew⟩ := tensor_square (p.val : C) a i hi z (z'.comp (restrict ρ n P)) hz
    (fun x => by rw [LinearMap.comp_apply, restrict_apply, hz']; rfl)
  have h : (homologyMap (g f) n).hom.toAddMonoidHom.comp l.toAddMonoidHom =
      l'.toAddMonoidHom.comp e.toAddMonoidHom := by
    apply formsTensor_ext
    intro y v
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, et]
    have hi' : i (exteriorPower.ιMulti R n (fun j => KaehlerDifferential.D A₀ R (v j))) =
        (1 : Y') ⊗ₜ[R'] exteriorPower.ιMulti R' n
          (fun j => KaehlerDifferential.D A₀ R' (ρ (v j))) :=
      congrArg (fun w => (1 : Y') ⊗ₜ[R'] w) (pullForms_apply ρ n v)
    rw [hi', ← mul_one y, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul l, hl,
      smul_eq_mul, mul_one, map_smul l']
    erw [hl' (ρ ∘ v)]
    exact symbol_restriction D D' ρ f a hD' hρ hf n y v
  intro x
  rw [he, he', ← LinearMap.comp_apply z', ← ew]
  exact DFunLike.congr_fun h (z x)

end Diagrams

end Masullo.ADIV.PrimeComparison.HodgeTateCup
