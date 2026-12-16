module

public import Masullo.AppendixA.Relative.Construction.IntegralLayers
import Mathlib.RingTheory.Regular.Flat

/-! Complete A.7.3.6. Transfer the localized filtration calculations to de Rham coefficients by
associativity of extension of scalars. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.FiniteLayer

open CategoryTheory Masullo.ADII.Scholze
open RelativeTotal.Precision (lower down_gen down_smul)
open scoped TensorProduct Pointwise
open RelFrame.Precision (gen gen_smul gen_induction map_gen)

variable {P : Type} [CommRing P] (t : P) (l : ℕ)
local notation "Q[" n "]" => P ⧸ (Ideal.span (singleton t : Set P) ^ n)
local notation "B[" n "]" => Localization.Away (l : Q[n])
local notation "π[" n "]" => Ideal.Quotient.mk (Ideal.span (singleton t : Set P) ^ n)
local notation "f[" n "]" => RingHom.comp (algebraMap (Q[n]) (B[n])) (π[n])
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

section

variable {R C D : Type} [CommRing R] [CommRing C] [CommRing D]
    (j : R →+* P) (f : P →+* C) (g : P →+* D) (b : C →+* D) (N : ModuleCat.{0} R)

private theorem tower_square (e : b.comp f = g)
    (x : ↥(M[f.comp j,N])) :
    (ModuleCat.extendScalarsComp j g).hom.app N
      (lower (f.comp j) b (g.comp j) (congrArg (fun a => RingHom.comp a j) e) N x) =
    lower f b g e (M[j,N]) ((ModuleCat.extendScalarsComp j f).hom.app N x) := by
  have hg (k : Type) [CommRing k] (a : P →+* k) (z : N) :
      (ModuleCat.extendScalarsComp j a).hom.app N (gen (a.comp j) N z) =
      gen a (M[j,N]) (gen j N z) := ModuleCat.extendScalarsComp_hom_app_one_tmul j a N z
  induction x using gen_induction (f.comp j) N with
  | ht r z => rw [down_smul, down_gen, map_smul, map_smul, hg, hg, down_smul, down_gen]
  | ha x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem extend_regular (ht : IsRegular t) (h : Module.Flat R N) :
    IsSMulRegular ↥(M[j,N]) t := by
  let := j.toAlgebra
  exact Module.Flat.isSMulRegular_of_isRegular (M := P ⊗[R] N) ht

end

variable {R : Type} [CommRing R] (j : R →+* P) (N : ModuleCat.{0} R) (m n : ℕ)

local notation "g[" i "]" => RingHom.comp (f[i]) j


theorem constant_ker (b : B[m] →+* B[n]) (e : b.comp (f[m]) = f[n]) (x : ↥(M[g[m],N])) :
    lower (g[m]) b (g[n]) (congrArg (fun a => RingHom.comp a j) e) N x = 0 ↔
      ∃ z, (f[m]) (t ^ n) • z = x := by
  let u := (ModuleCat.extendScalarsComp j (f[m])).app N
  let v := (ModuleCat.extendScalarsComp j (f[n])).app N
  rw [← v.toLinearEquiv.map_eq_zero_iff]
  change (ModuleCat.extendScalarsComp j (f[n])).hom.app N _ = 0 ↔ _
  rw [tower_square j (f[m]) (f[n]) b N e x, reduce_ker t l _ m n _ (down_gen _ _ _ e _)]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨u.inv z, (map_smul u.inv.hom _ _).symm.trans
      ((congrArg u.inv hz).trans (u.hom_inv_id_apply _))⟩
  · rintro ⟨z, rfl⟩
    exact ⟨u.hom z, (map_smul u.hom.hom _ _).symm⟩

theorem constant_ann (ht : IsRegular t) (h : Module.Flat R N)
    (b : B[m+1] →+* B[1]) (e : b.comp (f[m+1]) = f[1]) (x : ↥(M[g[m+1],N])) :
    (f[m+1]) (t ^ m) • x = 0 ↔
      lower (g[m+1]) b (g[1]) (congrArg (fun a => RingHom.comp a j) e) N x = 0 := by
  let u := (ModuleCat.extendScalarsComp j (f[m+1])).app N
  let v := (ModuleCat.extendScalarsComp j (f[1])).app N
  rw [← v.toLinearEquiv.map_eq_zero_iff, ← u.toLinearEquiv.map_eq_zero_iff, map_smul]
  change (f[m+1]) (t ^ m) • u.hom x = 0 ↔ (ModuleCat.extendScalarsComp j (f[1])).hom.app N _ = 0
  rw [tower_square j (f[m+1]) (f[1]) b N e x]
  exact reduce_ann t l (M[j,N]) m (extend_regular t j N ht h) _ (down_gen _ _ _ e _) _

local notation "c(" a "," n ")" => RingHom.comp (a n) j
local notation "pc(" a "," m "," n "," b "," e ")" =>
  lower (c(a,m)) b (c(a,n)) (congrArg (fun u => RingHom.comp u j) e)

theorem filtration (a : ∀ m : ℕ, P →+* B[m]) (ha : a = fun n => f[n])
    (m n : ℕ) (b : B[m] →+* B[n]) (e : b.comp (a m) = a n)
    (U : ModuleCat.{0} P) (V : ModuleCat.{0} R) :
    Function.Surjective (lower (a m) b (a n) e U) ∧
    (∀ x, lower (a m) b (a n) e U x = 0 ↔ ∃ y, a m (t ^ n) • y = x) ∧
    (∀ x, pc(a,m,n,b,e) V x = 0 ↔ ∃ y, a m (t ^ n) • y = x) := by
  subst a
  exact ⟨reduce_surj t l U m n _ (down_gen (f[m]) b (f[n]) e U),
    reduce_ker t l U m n _ (down_gen (f[m]) b (f[n]) e U),
    constant_ker t l j V m n b e⟩

theorem annihilators (a : ∀ m : ℕ, P →+* B[m]) (ha : a = fun n => f[n])
    (m : ℕ) (b : B[m+1] →+* B[1]) (e : b.comp (a (m+1)) = a 1)
    (U : ModuleCat.{0} P) (V : ModuleCat.{0} R)
    (ht : IsRegular t) (hu : IsSMulRegular U t) (hv : Module.Flat R V) :
    (∀ x, a (m+1) (t ^ m) • x = 0 ↔ lower (a (m+1)) b (a 1) e U x = 0) ∧
    (∀ x, a (m+1) (t ^ m) • x = 0 ↔ pc(a,m+1,1,b,e) V x = 0) := by
  subst a
  exact ⟨reduce_ann t l U m hu _ (down_gen (f[m+1]) b (f[1]) e U),
    constant_ann t l j V m ht hv b e⟩

end Masullo.ADI.Scholze.Construction.FiniteLayer
