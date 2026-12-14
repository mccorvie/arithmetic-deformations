module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Total.Star
import Masullo.PartI.Chapter3.Absolute.Frobenius.JacksonFrobenius.Coefficients
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic

/-! Proposition I.3.5.2.2, p. 101. Identify the two successive
module completions on a toric coefficient with the joint completion.
The comparison is determined by its values on the completion units. -/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusTotal

open CategoryTheory Masullo.ADII.Affine PrimeAction ToricPresentation
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "F(" p ")" => hCompletion ⋙ modulePrimeCompletion p
local notation "PC(" U "," p ")" => primeCompletion p (coefficient U)

variable (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation l R)


open JacksonFrobenius

local notation "raw(" U ")" => ModuleCat.of S (ToricPresentation.coeff U)
local notation "ip(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "pc(" p "," A ")" => AdicCompletion (ip(p,A)) A

/-- The two successive completion units on a module. -/
@[expose] public def unit (M : ModuleCat.{0} S) (x : M) : (F(p)).obj M :=
  AdicCompletion.of (ip(p,Sh)) (hCompletion.obj M) (AdicCompletion.of Ih M x)

/-- Functoriality of the two units. -/
public theorem map_unit {M N : ModuleCat.{0} S} (f : M ⟶ N) (x : M) :
    (F(p)).map f (unit p M x) = unit p N (f x) := by
  refine (AdicCompletion.map_of (ip(p,Sh)) (hCompletion.map f).hom _).trans ?_
  exact congrArg (AdicCompletion.of (ip(p,Sh)) (hCompletion.obj N))
    (AdicCompletion.map_of Ih f.hom x)

private theorem complete : IsAdicComplete Ih U.coeff := by
  change IsAdicComplete (Ideal.span {h}) U.coeff
  rw [← IsAdicComplete.span_algebraMap_iff («S» := (U.coeff : Type))]
  have he : algebraMap S U.coeff h = parameter (coefficient U) := (toric_scalar U h).symm
  rw [he]
  exact toric_complete U

private def innerAux (M : Type) [AddCommGroup M] [Module S M] [Module Sh M]
    (he : ∀ (s : S) (x : M), algebraMap S Sh s • x = s • x) (hc : IsAdicComplete Ih M) :
    M ≃ₗ[Sh] AdicCompletion Ih M :=
  haveI : IsScalarTower S Sh M := IsScalarTower.of_algebraMap_smul he
  let f : M →ₗ[Sh] AdicCompletion Ih M :=
    { toFun := AdicCompletion.of Ih M
      map_add' := map_add _
      map_smul' := AdicCompletion.of_smul (Submodule.fg_span_singleton _) }
  have hf : Function.Bijective (AdicCompletion.of Ih M) := AdicCompletion.of_bijective_iff.mpr hc
  LinearEquiv.ofBijective f hf

private theorem smul_base (s : S) (x : U.coeff) :
    @Eq U.coeff (algebraMap S Sh s • (show coefficient U from x)) (s • x) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact congrArg (· * x) (toric_scalar U s)

/-- The completion unit is linear also for the completed scalar action. -/
private def innerEquiv : coefficient U ≃ₗ[Sh] hCompletion.obj (raw(U)) :=
  letI : Module Sh U.coeff := (inferInstance : Module Sh (coefficient U))
  innerAux U.coeff (smul_base U) (complete U)

private def primeEquiv {M : ModuleCat.{0} Sh} (B : CommAlgCat.{0} Sh) (u : M ≃ₗ[Sh] B) :
    (modulePrimeCompletion p).obj M ≃ₗ[Sh] pc(p,B) := by
  let e := congrAdd p Sh B u.toAddEquiv
  have he (x : M) : e (AdicCompletion.of (ip(p,Sh)) M x) = AdicCompletion.of (ip(p,B)) B (u x) :=
    congrAdd_of p Sh B u.toAddEquiv x
  refine { e with map_smul' := fun s x => ?_ }
  refine extAdd p Sh B (M := M) (N := B) (fun z => e (s • z)) (fun z => s • e z)
    (fun a b => by rw [smul_add, map_add]) (fun a b => by rw [map_add, smul_add]) ?_ x
  intro y
  rw [← map_smul, he, he, map_smul u]
  exact (IsScalarTower.toAlgHom Sh B pc(p,B)).toLinearMap.map_smul s (u y)

private theorem primeEquiv_of {M : ModuleCat.{0} Sh} (B : CommAlgCat.{0} Sh)
    (u : B ≃ₗ[Sh] M) (x : B) :
    primeEquiv p B u.symm (AdicCompletion.of (ip(p,Sh)) M (u x)) = algebraMap B pc(p,B) x := by
  refine (congrAdd_of p Sh B u.symm.toAddEquiv (u x)).trans ?_
  exact congrArg (algebraMap B pc(p,B)) (u.symm_apply_apply x)

/-- Paper: Proposition I.3.5.2.2, p. 101. The iterated module completion
of the toric coefficients identifies with the joint completion. -/
public def coeffEquiv : (F(p)).obj (raw(U)) ≃ₗ[Sh] PC(U,p) :=
  (primeEquiv p (coefficient U) (innerEquiv U).symm).trans (toricPadicEquiv U p).toLinearEquiv

/-- The identification respects the canonical maps from the coefficients. -/
public theorem coeffEquiv_unit (x : U.coeff) :
    coeffEquiv p U (unit p (raw(U)) x) = toricUnit U p x := by
  exact (congrArg (toricPadicEquiv U p)
    (primeEquiv_of p (coefficient U) (innerEquiv U) x)).trans (toricPadicEquiv_of U p x)


/-- To compare additive maps to a completed toric coefficient it suffices
to test on the two units when the source is already h-complete. -/
public theorem joint_ext (M : ModuleCat.{0} S)
    (hc : Function.Surjective (AdicCompletion.of Ih M))
    (f g : (F(p)).obj M → PC(U,p))
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (he : ∀ x, f (unit p M x) = g (unit p M x)) (z : (F(p)).obj M) : f z = g z := by
  let e := (coeffEquiv p U).symm
  apply e.injective
  refine extAdd p Sh Sh (M := hCompletion.obj M) (N := hCompletion.obj (raw(U)))
    (fun x => e (f x)) (fun x => e (g x)) (fun x y => (congrArg e (hf x y)).trans (map_add e _ _))
      (fun x y => (congrArg e (hg x y)).trans (map_add e _ _)) ?_ z
  intro y
  obtain ⟨x, rfl⟩ := hc y
  exact congrArg e (he x)

private theorem raw_ext {k : ℕ} (V : ToricPresentation k R)
    (f g : (F(p)).obj (raw(U)) → PC(V,p))
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (he : ∀ x, f (unit p (raw(U)) x) = g (unit p (raw(U)) x))
    (z : (F(p)).obj (raw(U))) : f z = g z :=
  joint_ext p V (raw(U)) (AdicCompletion.of_bijective_iff.mpr (complete U)).surjective
    f g hf hg he z

/-- All block maps in the completed module model act by the corresponding
jointly completed algebra map. -/
public theorem coeffEquiv_blocks {a c : ℕ} (f : Fin (a+1) → Fin (c+1))
    (z : (F(p)).obj (raw(U.blocks a))) :
    coeffEquiv p (U.blocks c)
        ((F(p)).map (ModuleCat.ofHom (U.blockMap f).toLinearMap) z) =
      blocksMap p U f (coeffEquiv p (U.blocks a) z) := by
  let g : raw(U.blocks a) ⟶ raw(U.blocks c) := ModuleCat.ofHom (U.blockMap f).toLinearMap
  refine raw_ext p (U.blocks a) (U.blocks c)
    (fun x => coeffEquiv p (U.blocks c) ((F(p)).map g x))
    (fun x => blocksMap p U f (coeffEquiv p (U.blocks a) x)) ?_ ?_ ?_ z
  · intro x y
    rw [map_add ((F(p)).map g).hom, map_add]
  · intro x y
    rw [map_add, map_add]
  · intro x
    rw [map_unit, coeffEquiv_unit, coeffEquiv_unit]
    let m := toricMap (U.blocks a) (U.blocks c)
      ((U.blocks a).exists_rename (U.blocks c) (blockIndex f) (U.blockIndex_eval f)).choose
    have hm : primeCompletionMap p m (toricUnit (U.blocks a) p x) =
        toricUnit (U.blocks c) p (m x) :=
      AdicCompletion.mapₐ_of m _ (show coefficient (U.blocks a) from x)
    exact hm.symm

/-- The completed partial is the actual map of the two module completions. -/
public theorem coeffEquiv_partial (i : Fin l) (z : (F(p)).obj (raw(U))) :
    coeffEquiv p U ((F(p)).map (ModuleCat.ofHom (U.partialOp i)) z) =
      toricDerivative U p i (coeffEquiv p U z) := by
  let g : raw(U) ⟶ raw(U) := ModuleCat.ofHom (U.partialOp i)
  refine raw_ext p U U (fun x => coeffEquiv p U ((F(p)).map g x))
    (fun x => toricDerivative U p i (coeffEquiv p U x)) ?_ ?_ ?_ z
  · intro x y
    rw [map_add ((F(p)).map g).hom, map_add]
  · intro x y
    rw [map_add, map_add]
  · intro x
    rw [map_unit, coeffEquiv_unit, coeffEquiv_unit]
    exact (toricDerivative_of U p i x).symm

end Masullo.ADII.Scholze.FrobeniusTotal
