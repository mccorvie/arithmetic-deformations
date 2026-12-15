module

public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
import Masullo.PartI.Chapter3.Absolute.Frobenius.FrobLift
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.TorsionFree
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`, equation I.3.5.2.3).

The Jackson chain rule on completed coefficients. We use the same
iterated completions as in the framed comparison. The exterior multiplier
is determined one omitted index at a time by the difference identity. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "ip(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "pc(" p "," A ")" => AdicCompletion (ip(p, A)) A

namespace JacksonFrobenius

section Additive

variable (p : Nat.Primes) (A B : Type) [CommRing A] [CommRing B]
variable {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]

/-- Completion at an integer is functorial for additive maps, even between modules
over different rings. This applies both to Jackson derivatives and to changes of scalars. -/
def mapAdd (f : M →+ N) :
    AdicCompletion (ip(p, A)) M →+ AdicCompletion (ip(p, B)) N :=
  let g := f.toIntLinearMap
  let u (n : ℕ) := Submodule.mapQ
    (((ip(p, A)) ^ n • (⊤ : Submodule A M)).restrictScalars ℤ)
    (((ip(p, B)) ^ n • (⊤ : Submodule B N)).restrictScalars ℤ) g (by
      intro x hx
      rw [Submodule.restrictScalars_mem, Ideal.span_singleton_pow,
        Submodule.ideal_span_singleton_smul] at hx
      obtain ⟨y, -, rfl⟩ := hx
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Ideal.span_singleton_pow,
        Submodule.ideal_span_singleton_smul]
      refine ⟨g y, Submodule.mem_top, ?_⟩
      change (p.val : B) ^ n • g y = g ((p.val : A) ^ n • y)
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
        map_nsmul])
  { toFun := fun x => ⟨fun n => u n (x.val n), by
      intro m n hmn
      dsimp only
      rw [← x.property hmn]
      obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      rw [← hr]
      rfl⟩
    map_zero' := Subtype.ext (funext fun n => map_zero (u n))
    map_add' := fun x y => Subtype.ext (funext fun n => map_add (u n) (x.val n) (y.val n)) }

/-- Evaluation on an element of the original module. -/
theorem mapAdd_of (f : M →+ N) (x : M) :
    mapAdd p A B f (AdicCompletion.of _ _ x) = AdicCompletion.of _ _ (f x) := by
  exact AdicCompletion.ext fun _ => rfl

/-- Additive maps between completions at the same integer agree everywhere
if they agree on the original module. -/
theorem extAdd (f g : AdicCompletion (ip(p, A)) M → AdicCompletion (ip(p, B)) N)
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (he : ∀ x, f (AdicCompletion.of _ _ x) = g (AdicCompletion.of _ _ x))
    (x : AdicCompletion (ip(p, A)) M) : f x = g x := by
  let F := AddMonoidHom.mk' f hf
  let G := AddMonoidHom.mk' g hg
  apply AdicCompletion.ext
  intro n
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have hx : x - AdicCompletion.of (ip(p, A)) M r ∈
      (ip(p, A)) ^ n • (⊤ : Submodule A (AdicCompletion (ip(p, A)) M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hr.symm
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hx
  obtain ⟨y, -, hy⟩ := hx
  have hm : F x - G x ∈
      (ip(p, B)) ^ n • (⊤ : Submodule B (AdicCompletion (ip(p, B)) N)) := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    refine ⟨F y - G y, Submodule.mem_top, ?_⟩
    change (p.val : B) ^ n • (F y - G y) = _
    change (p.val : A) ^ n • y = _ at hy
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hy ⊢
    rw [smul_sub, ← map_nsmul, ← map_nsmul, hy, map_sub, map_sub,
      show F (AdicCompletion.of _ _ r) = G (AdicCompletion.of _ _ r) from he r,
      sub_sub_sub_cancel_right]
  have hz := AdicCompletion.pow_smul_top_le_ker_eval (ip(p, B)) n hm
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
  exact hz

/-- Transport of an additive equivalence through completion at an integer. -/
def congrAdd (e : M ≃+ N) :
    AdicCompletion (ip(p, A)) M ≃+ AdicCompletion (ip(p, B)) N where
  toFun := mapAdd p A B e.toAddMonoidHom
  invFun := mapAdd p B A e.symm.toAddMonoidHom
  left_inv := extAdd p A A _ _ (fun x y => by simp only [map_add]) (fun _ _ => rfl)
    (fun x => by simp only [mapAdd_of, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply])
  right_inv := extAdd p B B _ _ (fun x y => by simp only [map_add]) (fun _ _ => rfl)
    (fun x => by simp only [mapAdd_of, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply])
  map_add' := map_add _

/-- Transport commutes with the completion units. -/
theorem congrAdd_of (e : M ≃+ N) (x : M) :
    congrAdd p A B e (AdicCompletion.of _ _ x) = AdicCompletion.of _ _ (e x) :=
  mapAdd_of p A B e.toAddMonoidHom x

end Additive

section Derivative

variable {d : ℕ} {R : Type} [CommRing R] [Algebra S R]
variable (p : Nat.Primes) (E : EtaleFrame d R)
local notation "T" => pc(p, hat(R))
local notation "ι" => algebraMap hat(R) T

/-- Paper: Proposition I.3.5.2.2, p. 101. The extension of the Jackson derivative
to the p-adic completion of the framed coefficient ring. -/
def derivative (i : Fin d) : T →+ T :=
  mapAdd p hat(R) hat(R) (E.partialOp i).toAddMonoidHom

/-- The completed derivative restricts to the original Jackson operator. -/
theorem derivative_of (i : Fin d) (x : hat(R)) :
    derivative p E i (ι x) = ι (E.partialOp i x) :=
  mapAdd_of p hat(R) hat(R) (E.partialOp i).toAddMonoidHom x

/-- The completed dilation restricts to the original coordinate dilation. -/
theorem shift_of (i : Fin d) (x : hat(R)) :
    framedShift p E i (ι x) = ι (E.shift i x) := by
  change framedShift p E i (AdicCompletion.of _ _ x) = _
  rw [framedShift, AdicCompletion.mapₐ_of]
  rfl

/-- The p-completed difference identity still holds on arbitrary coefficients. -/
theorem difference (i : Fin d) (x : T) :
    ι (algebraMap S hat(R) h * E.t i) * derivative p E i x = framedShift p E i x - x := by
  refine extAdd p hat(R) hat(R)
    (fun z => ι (algebraMap S hat(R) h * E.t i) * derivative p E i z)
    (fun z => framedShift p E i z - z) (fun a b => ?_) (fun a b => ?_) (fun a => ?_) x
  · rw [map_add, mul_add]
  · rw [map_add, add_sub_add_comm]
  · change _ * derivative p E i (ι a) = framedShift p E i (ι a) - ι a
    rw [derivative_of, shift_of, ← map_mul, E.partial_difference, map_sub]

/-- The h-completion of a framed ring is Noetherian. -/
theorem hat_noetherian (E : EtaleFrame d R) : IsNoetherianRing hat(R) := by
  have : IsNoetherianRing R := FrobLift.noetherian E
  exact (completion_noetherian R (hIdeal(R)) inferInstance (Submodule.fg_span_singleton _)).1

/-- Since completion of a Noetherian ring is flat, multiplication by the
Jackson denominator remains injective after the second completion. -/
theorem regular (i : Fin d) : Function.Injective (ι (algebraMap S hat(R) h * E.t i) * ·) := by
  have : IsNoetherianRing hat(R) := hat_noetherian E
  have hr : IsRegular (algebraMap S hat(R) h * E.t i) :=
    (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr (E.ht_regular i)
  exact Module.Flat.isSMulRegular_of_isRegular (M := T) hr

/-- Paper: Proposition I.3.5.2.2, p. 101. The factor on the generator indexed by `i`. -/
@[expose] def factor (i : Fin d) : T :=
  ι (algebraMap S hat(R) (qInt p.val)) * ι (E.t i) ^ (p.val - 1)

/-- The ratio of the transformed Jackson denominator to the original one,
expressed without inverting any element. -/
theorem denominator (i : Fin d) :
    framedFrobenius p E (ι (algebraMap S hat(R) h * E.t i)) =
      ι (algebraMap S hat(R) h * E.t i) * factor p E i := by
  have hq : framedFrobenius p E (ι (algebraMap S hat(R) Polynomial.X)) =
      ι (algebraMap S hat(R) Polynomial.X) ^ p.val := (framedFrobenius_spec p E).2.1
  have ht : framedFrobenius p E (ι (E.t i)) = ι (E.t i) ^ p.val :=
    (framedFrobenius_spec p E).1 i
  have hi : h * qInt p.val = Polynomial.X ^ p.val - (1 : S) := by
    rw [mul_comm, qInt_eq_sum]
    exact geom_sum_mul _ _
  have hh : framedFrobenius p E (ι (algebraMap S hat(R) h)) =
      ι (algebraMap S hat(R) h) * ι (algebraMap S hat(R) (qInt p.val)) := by
    rw [← map_mul, ← map_mul, hi,
      show algebraMap S hat(R) h = algebraMap S hat(R) (Polynomial.X - 1) from rfl]
    simp only [map_sub, map_one, hq, map_pow]
  rw [map_mul, map_mul, ht, hh, factor, mul_mul_mul_comm (ι (algebraMap S hat(R) h))
    (ι (E.t i)), ← pow_succ', Nat.sub_add_cancel p.property.pos]

/-- Paper: Proposition I.3.5.2.2, p. 101. Complete equation I.3.5.2.3.
The Jackson chain rule on the full iterated completion follows from the
commutation of Frobenius and dilation by cancelling the regular denominator. -/
theorem chain_rule (i : Fin d) (x : T) :
    derivative p E i (framedFrobenius p E x) =
      factor p E i * framedFrobenius p E (derivative p E i x) := by
  apply regular p E i
  dsimp only
  rw [difference, ← mul_assoc, ← denominator, ← map_mul, difference, map_sub,
    framedFrobenius_shift]

/-- A multiplier fixed by the dilation passes through the Jackson derivative. -/
theorem derivative_mul_fixed (i : Fin d) (a x : T) (ha : framedShift p E i a = a) :
    derivative p E i (a * x) = a * derivative p E i x := by
  apply regular p E i
  dsimp only
  rw [difference, map_mul, ha, mul_left_comm _ a, difference, mul_sub]

end Derivative

section Exterior

variable {d n : ℕ} {R : Type} [CommRing R] [Algebra S R]
variable (p : Nat.Primes) (E : EtaleFrame d R)
local notation "T" => pc(p, hat(R))

/-- Paper: Proposition I.3.5.2.2, p. 101. The product of the diagonal factors
over an increasing exterior symbol, including the empty product in degree zero. -/
@[expose] def weight (J : Fin n ↪o Fin d) : T := ∏ j, factor p E (J j)

/-- Dilation in a different variable fixes the multiplier. -/
theorem shift_factor {i k : Fin d} (hk : k ≠ i) :
    framedShift p E i (factor p E k) = factor p E k := by
  rw [factor, map_mul, map_pow, shift_of, shift_of, AlgHom.commutes, E.shift_t, ite_eq_right hk]

/-- Omitting the differentiated variable leaves a multiplier independent
of that variable. This is the individual summand of the cochain identity. -/
theorem derivative_omit (J : Fin (n+1) ↪o Fin d) (j : Fin (n+1)) (x : T) :
    derivative p E (J j)
      (weight p E (j.succAboveOrderEmb.trans J) * framedFrobenius p E x) =
    weight p E J * framedFrobenius p E (derivative p E (J j) x) := by
  have hs : framedShift p E (J j) (weight p E (j.succAboveOrderEmb.trans J)) =
      weight p E (j.succAboveOrderEmb.trans J) := by
    rw [weight, map_prod]
    exact Finset.prod_congr rfl fun k _ =>
      shift_factor p E (J.injective.ne (Fin.succAbove_ne j k))
  have hw : weight p E J = factor p E (J j) * weight p E (j.succAboveOrderEmb.trans J) :=
    Fin.prod_univ_succAbove (fun k => factor p E (J k)) j
  rw [derivative_mul_fixed _ _ _ _ _ hs, chain_rule, hw, mul_left_comm, mul_assoc]

end Exterior

section Scalars

/-- A substitution on the completed base is determined by the image of
the parameter in a target separated for the image of the h-adic ideal. -/
theorem parameter_ext {B : Type} [CommRing B] (a : S →+* B)
    [IsHausdorff ((Ih).map a) B] {f g : Sh →+* B} (m : ℕ)
    (hf : f (algebraMap S Sh Polynomial.X) = a Polynomial.X ^ m)
    (hg : g (algebraMap S Sh Polynomial.X) = a Polynomial.X ^ m) : f = g := by
  have he : f.comp (algebraMap S Sh) = g.comp (algebraMap S Sh) := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · exact hf.trans hg.symm
  apply AdicCompletion.ringHom_ext (J := (Ih).map a) (Submodule.fg_span_singleton _) _ _ he
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact Ideal.map_le_iff_le_comap.mpr
      (FrobLift.map_h (s := f.comp (algebraMap S Sh)) (a := a) m hf)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact Ideal.map_le_iff_le_comap.mpr
      (FrobLift.map_h (s := g.comp (algebraMap S Sh)) (a := a) m hg)

variable (R : Type) [CommRing R] [Algebra S R]

/-- The structural map from the h-completed base to the framed coefficients. -/
def scalar : Sh →ₐ[S] hat(R) :=
  AdicCompletion.mapₐ (Algebra.ofId S R) (by
    erw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _)

/-- The completed scalar action on a family of coefficients, described
using the original S-module completion unit. -/
theorem scalar_smul {D : Type} (s : Sh) (x : D → hat(R)) :
    s • AdicCompletion.of Ih (D → hat(R)) x =
      AdicCompletion.of Ih (D → hat(R)) (fun j => scalar R s * x j) := by
  let : Algebra Sh hat(R) := (scalar R).toRingHom.toAlgebra
  have : IsScalarTower S Sh hat(R) :=
    IsScalarTower.of_algebraMap_eq' (scalar R).comp_algebraMap.symm
  have he : s • x = fun j => scalar R s * x j := by
    funext j
    exact Algebra.smul_def s (x j)
  rw [← he]
  exact (AdicCompletion.of_smul (I := Ih) (Submodule.fg_span_singleton _) s x).symm

variable {R} {d : ℕ} (p : Nat.Primes) (E : EtaleFrame d R)
local notation "T" => pc(p, hat(R))
local notation "ι" => algebraMap hat(R) T

/-- Each finite p-adic quotient of the coefficient ring is h-adically
separated, by finiteness over the complete Noetherian inner ring. -/
theorem quotient_complete (E : EtaleFrame d R) (K : Ideal hat(R)) :
    IsAdicComplete ((Ih).map ((Ideal.Quotient.mk K).comp (algebraMap S hat(R)))) (hat(R) ⧸ K) := by
  have : IsNoetherianRing hat(R) := hat_noetherian E
  have : IsAdicComplete ((Ih).map (algebraMap S hat(R))) hat(R) := by
    have hI : (Ih).map (algebraMap S R) = hIdeal(R) :=
      (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)
    rw [IsScalarTower.algebraMap_eq S R hat(R), ← Ideal.map_map, hI]
    exact AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton _)
  rw [← Ideal.map_map]
  exact (IsAdicComplete.map_algebraMap_iff («S» := hat(R) ⧸ K) _ _).mpr
    (IsAdicComplete.of_finite ((Ih).map (algebraMap S hat(R))) _)

/-- Paper: Proposition I.3.5.2.2, p. 101. The framed lift restricts on the entire
completed base to the given substitution, by checking each finite p-adic quotient. -/
theorem frobenius_scalar (s : Sh) :
    framedFrobenius p E (ι (scalar R s)) = ι (scalar R (qPow (p : ℕ) s)) := by
  obtain ⟨u, hu⟩ := qPow_X (p.val : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hu
  let q := algebraMap S hat(R) Polynomial.X
  have hq : framedFrobenius p E (ι q) = ι q ^ p.val := (framedFrobenius_spec p E).2.1
  apply AdicCompletion.ext_evalₐ
  intro n
  let K := (ip(p, hat(R))) ^ n
  let a := (Ideal.Quotient.mk K).comp (algebraMap S hat(R))
  let π := (AdicCompletion.evalₐ (ip(p, hat(R))) n).toRingHom
  let i := (ι).comp (scalar R).toRingHom
  let f := π.comp ((framedFrobenius p E).comp i)
  let g := π.comp (i.comp (qPow (p : ℕ)))
  have : IsAdicComplete ((Ih).map a) (hat(R) ⧸ K) := quotient_complete E K
  have hi : i (algebraMap S Sh Polynomial.X) = ι q := congrArg ι ((scalar R).commutes _)
  suffices f = g from RingHom.congr_fun this s
  apply parameter_ext a p.val
  · rw [RingHom.comp_apply, RingHom.comp_apply, hi, hq, map_pow]
    rfl
  · rw [RingHom.comp_apply, RingHom.comp_apply, hu, map_pow, hi, map_pow]
    rfl

end Scalars

end JacksonFrobenius

end Masullo.ADII.Scholze
