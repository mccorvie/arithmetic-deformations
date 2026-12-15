module

public import Masullo.AppendixA.AffineDiagram.TaylorComparison
public import StacksFrontier.RingTheory.DeRham.Complex
import Masullo.AppendixA.AffineDiagram.OrdinaryDeRham_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, pp. 46–47: Definition 4.2.7 and the ordinary part of Lemma 4.2.4.

The ordinary relative de Rham complex `D_m(R) = Ω^•_{(R/hᵐR)/S_m}` of the last algebra of a string,
its termwise `p`-completion `D_{p,m}(R)`, rationalization `M ↦ M ⊗_ℤ ℚ` of complexes of
`S_m`-modules, the changes of rings `S → S_m` and `S_{m+1} → S_m`, and the reduction maps
`D_{m+1}(R) → D_m(R)` used for the compatibility with change of precision in Lemmas 4.2.8 and
4.2.10. The ordinary evaluation of Lemma 4.2.8 is in `Sec4k`. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Private helpers: semilinear functoriality of differential forms -/

section Sec4jHelpers

/-- `R`-linear maps out of `Ω^p_{A/R}` agreeing on every `b · da₁ ∧ ⋯ ∧ da_p` are equal. -/
private theorem sec4j_ext {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] {p : ℕ} {f g : ⋀[A]^p (Ω[A⁄R]) →ₗ[R] M}
    (hfg : ∀ (b : A) (a : Fin p → A),
      f (b • exteriorPower.ιMulti A p fun j ↦ KaehlerDifferential.D R A (a j)) =
        g (b • exteriorPower.ιMulti A p fun j ↦ KaehlerDifferential.D R A (a j))) : f = g :=
  LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := R) (KaehlerDifferential.D R A)
    (KaehlerDifferential.span_range_derivation R A) p)
    (by rintro _ ⟨b, rfl⟩; exact hfg (b 0) fun i ↦ b i.succ)

/-- Pullback of forms along a commutative square of rings `R → R'`, `A → B`: additive maps
`Ω^p_{A/R} → Ω^p_{B/R'}`, semilinear over `R → R'`, given on generators by
`b · da₁ ∧ ⋯ ∧ da_p ↦ f(b) · df(a₁) ∧ ⋯ ∧ df(a_p)`, commuting with the de Rham differentials. -/
private theorem sec4j_exists_formMap {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R' B] (φ : R →+* R') (f : A →+* B)
    (hf : ∀ c : R, f (algebraMap R A c) = algebraMap R' B (φ c)) :
    ∃ F : ∀ p : ℕ, ⋀[A]^p (Ω[A⁄R]) →+ ⋀[B]^p (Ω[B⁄R']),
      (∀ (p : ℕ) (c : R) (x : ⋀[A]^p (Ω[A⁄R])), F p (c • x) = φ c • F p x) ∧
      (∀ (p : ℕ) (b : A) (a : Fin p → A),
        F p (b • exteriorPower.ιMulti A p fun j ↦ KaehlerDifferential.D R A (a j)) =
          f b • exteriorPower.ιMulti B p fun j ↦ KaehlerDifferential.D R' B (f (a j))) ∧
      (∀ (p : ℕ) (x : ⋀[A]^p (Ω[A⁄R])),
        F (p + 1) (KaehlerDifferential.deRhamDifferential (A := R) p x) =
          KaehlerDifferential.deRhamDifferential (A := R') p (F p x)) := by
  let : Algebra R R' := φ.toAlgebra
  let : Algebra A B := f.toAlgebra
  let : Algebra R B := ((algebraMap R' B).comp φ).toAlgebra
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun c ↦ (hf c).symm
  have : SMulCommClass R' A B := ⟨fun c a b ↦ by
    simp only [Algebra.smul_def]; exact mul_left_comm _ _ _⟩
  have hgen : ∀ (p : ℕ) (b : A) (a : Fin p → A),
      exteriorPower.mapTower p (KaehlerDifferential.map R R' A B)
          (b • exteriorPower.ιMulti A p fun j ↦ KaehlerDifferential.D R A (a j)) =
        f b • exteriorPower.ιMulti B p fun j ↦ KaehlerDifferential.D R' B (f (a j)) := by
    intro p b a
    rw [map_smul, exteriorPower.mapTower_ιMulti]
    simp only [KaehlerDifferential.map_D]
    exact (algebraMap_smul B b _).symm
  refine ⟨fun p ↦ (exteriorPower.mapTower p (KaehlerDifferential.map R R' A B)).toAddMonoidHom,
    fun p c x ↦ ?_, hgen, fun p x ↦ ?_⟩
  · change exteriorPower.mapTower p (KaehlerDifferential.map R R' A B) (c • x) = _
    rw [← algebraMap_smul A c x, map_smul, ← algebraMap_smul B (algebraMap R A c),
      ← algebraMap_smul B (φ c)]
    exact congrArg (· • _) (hf c)
  · change exteriorPower.mapTower (p + 1) (KaehlerDifferential.map R R' A B) _ =
      KaehlerDifferential.deRhamDifferential (A := R') p
        (exteriorPower.mapTower p (KaehlerDifferential.map R R' A B) x)
    have hx : x ∈ Submodule.span R (Set.range fun b : Fin (p + 1) → A ↦
        b 0 • exteriorPower.ιMulti A p fun i ↦ KaehlerDifferential.D R A (b i.succ)) := by
      rw [Crystalline.span_range_smul_ιMulti_eq_top (R := R) (KaehlerDifferential.D R A)
        (KaehlerDifferential.span_range_derivation R A) p]
      exact Submodule.mem_top
    induction hx using Submodule.closure_induction with
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul_mem c x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← smul_assoc]
      have h1 := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := R) (B := A) p
        (Fin.cons (c • b 0) fun i ↦ b i.succ)
      simp only [Fin.cons_zero, Fin.cons_succ] at h1
      rw [h1, exteriorPower.mapTower_ιMulti, hgen]
      have h2 := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := R') (B := B) p
        (fun i ↦ f ((Fin.cons (c • b 0) fun i ↦ b i.succ : Fin (p + 1) → A) i))
      simp only [Fin.cons_zero, Fin.cons_succ] at h2
      rw [h2]
      simp only [KaehlerDifferential.map_D]
      rfl

/-- `R/hᵐ = 0` once `R/h = 0`. -/
private theorem sec4j_subsingleton_Rm (R : AffObj) (hR : ¬ SpecialNonempty R) (m : ℕ) :
    Subsingleton (Rm R.ring m) := by
  have htop : hIdeal R.ring = ⊤ := by
    by_contra hne
    exact hR (Ideal.Quotient.nontrivial_iff.mpr hne)
  refine Ideal.Quotient.subsingleton_iff.mpr ?_
  rw [htop, Ideal.top_pow]

/-- The reduction `S_{m+1} ⊗_S M → S_m ⊗_S M`, `1 ⊗ x ↦ 1 ⊗ x`, for one `S`-module `M`. -/
private theorem sec4j_exists_extStep (m : ℕ) (M : ModuleCat.{0} S) :
    ∃ a : (ModuleCat.extendScalars (algebraMap S (Sm (m + 1)))).obj M ⟶
        (ModuleCat.restrictScalars (smStep m)).obj
          ((ModuleCat.extendScalars (algebraMap S (Sm m))).obj M),
      ∀ x : M, a ((1 : Sm (m + 1)) ⊗ₜ[S, algebraMap S (Sm (m + 1))] x) =
        ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x :
          (ModuleCat.extendScalars (algebraMap S (Sm m))).obj M) := by
  let β : M ⟶ (ModuleCat.restrictScalars (algebraMap S (Sm (m + 1)))).obj
      ((ModuleCat.restrictScalars (smStep m)).obj
        ((ModuleCat.extendScalars (algebraMap S (Sm m))).obj M)) :=
    (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.app M ≫
      (ModuleCat.restrictScalarsComp'App (algebraMap S (Sm (m + 1))) (smStep m)
        (algebraMap S (Sm m)) rfl _).hom
  refine ⟨(ModuleCat.extendScalars (algebraMap S (Sm (m + 1)))).map β ≫
    (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm (m + 1)))).counit.app _, fun x ↦ ?_⟩
  exact ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul
    (algebraMap S (Sm (m + 1))) ((ModuleCat.restrictScalars (smStep m)).obj
      ((ModuleCat.extendScalars (algebraMap S (Sm m))).obj M)) (β x)

/-- An additive `ℤ/p`-valued functional on `Ω¹` of the polynomial line at precision `h` taking the
value `1` on `dx`: push forms forward to `ℤ[x]` over `ℤ` (`q ↦ 1`), identify `Ω¹` with `ℤ[x]`,
evaluate at `x = 0` and reduce modulo `p`. -/
private theorem sec4j_exists_functional (p : Nat.Primes) :
    ∃ (Λ : ⋀[Rm P[1] 1]^1 (Ω[Rm P[1] 1⁄Sm 1]) →+ ZMod p.val)
      (ω : ⋀[Rm P[1] 1]^1 (Ω[Rm P[1] 1⁄Sm 1])), Λ ω = 1 := by
  have hle : ∀ a ∈ Ideal.span {h ^ 1}, Polynomial.evalRingHom (1 : ℤ) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp only [h, pow_one, map_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, zero_mul]
  let ε : Sm 1 →+* ℤ := Ideal.Quotient.lift _ (Polynomial.evalRingHom (1 : ℤ)) hle
  let g0 : P[1] →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.evalRingHom (1 : ℤ)))
      fun _ ↦ Polynomial.X
  have hker : ∀ a ∈ hIdeal P[1] ^ 1, g0 a = 0 := by
    intro a ha
    rw [pow_one] at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, MvPolynomial.algebraMap_eq]
    simp only [g0, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply,
      Polynomial.coe_evalRingHom, h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      sub_self, map_zero, zero_mul]
  let f : Rm P[1] 1 →+* Polynomial ℤ := Ideal.Quotient.lift _ g0 hker
  have hf : ∀ c : Sm 1,
      f (algebraMap (Sm 1) (Rm P[1] 1) c) = algebraMap ℤ (Polynomial ℤ) (ε c) := by
    intro c
    obtain ⟨s, rfl⟩ := algebraMap_Sm_surjective 1 c
    change g0 (algebraMap S P[1] s) = algebraMap ℤ (Polynomial ℤ) (Polynomial.eval 1 s)
    rw [MvPolynomial.algebraMap_eq]
    simp only [g0, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply,
      Polynomial.coe_evalRingHom]
    rfl
  obtain ⟨F, -, hgen, -⟩ := sec4j_exists_formMap ε f hf
  refine ⟨(Int.castAddHom (ZMod p.val)).comp ((Polynomial.evalRingHom (0 : ℤ)).toAddMonoidHom.comp
      ((KaehlerDifferential.polynomialEquiv ℤ).toLinearMap.toAddMonoidHom.comp
        ((exteriorPower.oneEquiv (Polynomial ℤ) (Ω[Polynomial ℤ⁄ℤ])).toLinearMap.toAddMonoidHom.comp
          (F 1)))),
    (1 : Rm P[1] 1) • exteriorPower.ιMulti (Rm P[1] 1) 1
      (fun _ ↦ KaehlerDifferential.D (Sm 1) (Rm P[1] 1) (rmMk P[1] 1 (MvPolynomial.X 0))), ?_⟩
  change ((Polynomial.eval 0 (KaehlerDifferential.polynomialEquiv ℤ
    (exteriorPower.oneEquiv (Polynomial ℤ) (Ω[Polynomial ℤ⁄ℤ]) (F 1 _))) : ℤ) : ZMod p.val) = 1
  have hx : f (rmMk P[1] 1 (MvPolynomial.X 0)) = Polynomial.X := by
    change g0 (MvPolynomial.X 0) = _
    simp only [g0, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  rw [hgen, map_one, one_smul, exteriorPower.oneEquiv_ιMulti,
    KaehlerDifferential.polynomialEquiv_D, hx, Polynomial.derivative_X, Polynomial.eval_one,
    Int.cast_one]

end Sec4jHelpers

/-! ### Definition 4.2.7: ordinary de Rham coefficients -/

section Ordinary

variable (m : ℕ)

/-- Paper: Complete Definition A.4.2.8, p. 514, display (A.4.2.8). The ordinary relative de Rham complex
`D_m(R) = Ω^•_{(R/hᵐR)/S_m}` of `S_m`-modules. -/
@[expose] def dComplex (R : Type) [CommRing R] [Algebra S R] :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  KaehlerDifferential.deRhamComplex (Sm m) (Rm R m)

variable {A B C : Type} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
  [CommRing C] [Algebra S C]

/-- Paper: Complete Definition A.4.2.8, p. 514. Ordinary pullback of relative differential forms along an
`S`-algebra map: the map of de Rham complexes sending `b · da₁ ∧ ⋯ ∧ da_r` to
`f(b) · df(a₁) ∧ ⋯ ∧ df(a_r)` on reductions modulo `hᵐ`. -/
theorem exists_dMap (f : A →ₐ[S] B) : ∃! φ : dComplex m A ⟶ dComplex m B,
    ∀ (r : ℕ) (b : Rm A m) (a : Fin r → Rm A m),
      φ.f r (b • exteriorPower.ιMulti (Rm A m) r
          (fun j ↦ KaehlerDifferential.D (Sm m) (Rm A m) (a j)) :
          ⋀[Rm A m]^r (Ω[Rm A m⁄Sm m])) =
        (rmMap f m b • exteriorPower.ιMulti (Rm B m) r
          (fun j ↦ KaehlerDifferential.D (Sm m) (Rm B m) (rmMap f m (a j))) :
          ⋀[Rm B m]^r (Ω[Rm B m⁄Sm m])) := by
  have hf : ∀ c : Sm m, (rmMap f m : Rm A m →+* Rm B m) (algebraMap (Sm m) (Rm A m) c) =
      algebraMap (Sm m) (Rm B m) (RingHom.id (Sm m) c) := fun c ↦ by
    obtain ⟨s, rfl⟩ := algebraMap_Sm_surjective m c
    exact (rmMap f m).commutes s
  obtain ⟨F, hsmul, hgen, hd⟩ :=
    sec4j_exists_formMap (RingHom.id (Sm m)) (rmMap f m : Rm A m →+* Rm B m) hf
  refine ⟨{ f := fun r ↦ ModuleCat.ofHom
              { toFun := F r, map_add' := map_add (F r), map_smul' := fun c x ↦ hsmul r c x }
            comm' := ?_ }, fun r b a ↦ hgen r b a, fun ψ hψ ↦ ?_⟩
  · intro i j hij
    obtain rfl : i + 1 = j := hij
    ext x
    change ((KaehlerDifferential.deRhamComplex (Sm m) (Rm B m)).d i (i + 1)).hom (F i x) =
      F (i + 1) (((KaehlerDifferential.deRhamComplex (Sm m) (Rm A m)).d i (i + 1)).hom x)
    rw [KaehlerDifferential.deRhamComplex_d, KaehlerDifferential.deRhamComplex_d]
    exact (hd i x).symm
  · refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (sec4j_ext fun b a ↦ ?_)
    exact (hψ r b a).trans (hgen r b a).symm

/-- Paper: Complete Definition A.4.2.8, p. 514. The ordinary pullback `f*_dR : D_m(A) → D_m(B)`. -/
def dMap (f : A →ₐ[S] B) : dComplex m A ⟶ dComplex m B := (exists_dMap m f).exists.choose

/-- Paper: Complete Definition A.4.2.8, p. 514. `dMap` is ordinary pullback of forms. -/
theorem dMap_spec (f : A →ₐ[S] B) (r : ℕ) (b : Rm A m) (a : Fin r → Rm A m) :
    (dMap m f).f r (b • exteriorPower.ιMulti (Rm A m) r
        (fun j ↦ KaehlerDifferential.D (Sm m) (Rm A m) (a j)) :
        ⋀[Rm A m]^r (Ω[Rm A m⁄Sm m])) =
      (rmMap f m b • exteriorPower.ιMulti (Rm B m) r
        (fun j ↦ KaehlerDifferential.D (Sm m) (Rm B m) (rmMap f m (a j))) :
        ⋀[Rm B m]^r (Ω[Rm B m⁄Sm m])) :=
  (exists_dMap m f).exists.choose_spec r b a

/-- Paper: Complete Definition A.4.2.8, p. 514. Ordinary pullback along the identity is the identity. -/
theorem dMap_id : dMap m (AlgHom.id S A) = 𝟙 (dComplex m A) := by
  refine (exists_dMap m (AlgHom.id S A)).unique (dMap_spec m _) fun r b a ↦ ?_
  have hid : rmMap (AlgHom.id S A) m = AlgHom.id S (Rm A m) :=
    AlgHom.ext fun x ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
  rw [hid]
  rfl

/-- Paper: Complete Definition A.4.2.8, p. 514. Ordinary pullback is compatible with composition. -/
theorem dMap_comp (f : A →ₐ[S] B) (g : B →ₐ[S] C) :
    dMap m (g.comp f) = dMap m f ≫ dMap m g := by
  refine (exists_dMap m (g.comp f)).unique (dMap_spec m _) fun r b a ↦ ?_
  have hcomp : ∀ x : Rm A m, rmMap (g.comp f) m x = rmMap g m (rmMap f m x) := fun x ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  simp only [hcomp]
  change (dMap m g).f r ((dMap m f).f r _) = _
  rw [dMap_spec, dMap_spec]

/-- Paper: Complete Definition A.4.2.8, p. 514. `R ↦ D_m(R)` as a functor on `𝒞`. -/
@[expose] def dFunctor : AffObj ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℕ where
  obj R := dComplex m R.ring
  map f := dMap m (toAlg f)
  map_id _ := dMap_id m
  map_comp f g := dMap_comp m (toAlg f) (toAlg g)

variable (p : Nat.Primes)

/-- Paper: Complete Definition A.4.2.8, p. 514. Termwise `p`-adic completion of `S_m`-modules. -/
@[expose] def pCompletion : ModuleCat.{0} (Sm m) ⥤ ModuleCat.{0} (Sm m) where
  obj M := ModuleCat.of _ (AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)}) M)
  map f := ModuleCat.ofHom (AdicCompletion.map (Ideal.span {((p.val : ℕ) : Sm m)}) f.hom)
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    LinearMap.congr_fun (AdicCompletion.map_id (Ideal.span {((p.val : ℕ) : Sm m)}) M) x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (LinearMap.congr_fun (AdicCompletion.map_comp (Ideal.span {((p.val : ℕ) : Sm m)}) f.hom g.hom) x).symm)

instance instPCompletionPreservesZeroSec4j : (pCompletion m p).PreservesZeroMorphisms where
  map_zero X Y := ModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.congr_fun (map_zero
    (AdicCompletion.map (Ideal.span {((p.val : ℕ) : Sm m)}) (M := X) (N := Y))) x)

/-- Paper: Complete Definition A.4.2.8, p. 514, display (A.4.2.8). `D_{p,m}(R) = lim_a D_m(R)/pᵃ D_m(R)`, as a
functor on `𝒞`. -/
@[expose] def dpFunctor : AffObj ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  dFunctor m ⋙ (pCompletion m p).mapHomologicalComplex (.up ℕ)

/-- Paper: Complete Definition A.4.2.8, p. 514. The canonical map `D_m(R) → D_{p,m}(R)` into the termwise
`p`-completion. -/
@[expose] def pUnitC (K : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) :
    K ⟶ ((pCompletion m p).mapHomologicalComplex (.up ℕ)).obj K where
  f _ := ModuleCat.ofHom (AdicCompletion.of _ _)
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (AdicCompletion.map_of _ _ x).symm)

/-- Paper: Complete Lemma A.4.2.4, p. 513 (ordinary part). If `R/hR = 0` the ordinary de Rham entries vanish,
because `R/hᵐR = 0`. -/
theorem isZero_dComplex_of_not_specialNonempty (R : AffObj) (hR : ¬ SpecialNonempty R) :
    Limits.IsZero (dComplex m R.ring) := by
  have : Subsingleton (Rm R.ring m) := sec4j_subsingleton_Rm R hR m
  rw [Limits.IsZero.iff_id_eq_zero]
  ext r x
  have : Subsingleton (⋀[Rm R.ring m]^r (Ω[Rm R.ring m⁄Sm m])) :=
    Module.subsingleton (Rm R.ring m) _
  exact Subsingleton.elim (α := ⋀[Rm R.ring m]^r (Ω[Rm R.ring m⁄Sm m])) _ _

/-- Paper: Complete Definition A.4.2.8, p. 514. Non-vacuity: for the polynomial line at precision `h` both
`D₁` and its `p`-completion are nonzero in degree one (`dx ≠ 0`). -/
theorem dComplex_witness :
    ¬ Limits.IsZero ((dComplex 1 P[1]).X 1) ∧
      ¬ Limits.IsZero ((pCompletion 1 p).obj ((dComplex 1 P[1]).X 1)) := by
  obtain ⟨Λ, ω, hω⟩ := sec4j_exists_functional p
  have hp : Fact p.val.Prime := ⟨p.prop⟩
  have hne : Λ ω ≠ 0 := by rw [hω]; exact one_ne_zero
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hsub : Subsingleton (⋀[Rm P[1] 1]^1 (Ω[Rm P[1] 1⁄Sm 1])) :=
      ModuleCat.subsingleton_of_isZero hz
    exact hne (by rw [Subsingleton.elim ω 0, map_zero])
  · have hsub : Subsingleton (AdicCompletion (Ideal.span {((p.val : ℕ) : Sm 1)})
        (⋀[Rm P[1] 1]^1 (Ω[Rm P[1] 1⁄Sm 1]))) := ModuleCat.subsingleton_of_isZero hz
    have hmem : ω ∈ (Ideal.span {((p.val : ℕ) : Sm 1)} ^ 1 • ⊤ :
        Submodule (Sm 1) (⋀[Rm P[1] 1]^1 (Ω[Rm P[1] 1⁄Sm 1]))) := by
      have h0 : AdicCompletion.of (Ideal.span {((p.val : ℕ) : Sm 1)})
          (⋀[Rm P[1] 1]^1 (Ω[Rm P[1] 1⁄Sm 1])) ω = 0 := Subsingleton.elim _ _
      have h1 := congrArg (AdicCompletion.eval (Ideal.span {((p.val : ℕ) : Sm 1)})
        (⋀[Rm P[1] 1]^1 (Ω[Rm P[1] 1⁄Sm 1])) 1) h0
      rw [AdicCompletion.eval_of, map_zero] at h1
      exact (Submodule.Quotient.mk_eq_zero _).mp h1
    refine hne ?_
    rw [pow_one] at hmem
    refine Submodule.smul_induction_on hmem (fun r hr n _ ↦ ?_)
      fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    rw [mul_comm c, mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul]

end Ordinary

/-! ### Rationalization and restriction of scalars -/

section Rational

variable (m : ℕ)

/-- Paper: Complete Definition A.4.2.10, p. 516. Rationalization `M ↦ M ⊗_ℤ ℚ` of `S_m`-modules. -/
@[expose] def ratC : ModuleCat.{0} (Sm m) ⥤ ModuleCat.{0} (Sm m) where
  obj M := ModuleCat.of (Sm m) (M ⊗[ℤ] ℚ)
  map f := ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.map f.hom LinearMap.id)
  map_id _ := ModuleCat.hom_ext TensorProduct.AlgebraTensorModule.map_id
  map_comp f g := ModuleCat.hom_ext
    (TensorProduct.AlgebraTensorModule.map_comp g.hom f.hom LinearMap.id LinearMap.id)

instance instRatCPreservesZeroSec4j : (ratC m).PreservesZeroMorphisms where
  map_zero X Y := ModuleCat.hom_ext (by
    simp only [ratC, ModuleCat.hom_ofHom, ModuleCat.hom_zero]
    ext x q
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.restrictScalars_apply, TensorProduct.AlgebraTensorModule.map_tmul,
      LinearMap.zero_apply, TensorProduct.zero_tmul]
    rfl)

/-- Paper: Complete Definition A.4.2.10, p. 516. The canonical map `M → M ⊗ ℚ`, `x ↦ x ⊗ 1`. -/
@[expose] def ratUnit : 𝟭 (ModuleCat.{0} (Sm m)) ⟶ ratC m where
  app _ := ModuleCat.ofHom
    { toFun := fun x ↦ x ⊗ₜ[ℤ] (1 : ℚ)
      map_add' := fun x y ↦ TensorProduct.add_tmul x y 1
      map_smul' := fun c x ↦ (TensorProduct.smul_tmul' c x (1 : ℚ)).symm }
  naturality _ _ _ := rfl

/-- Paper: Complete Definition A.4.2.10, p. 516. Rationalization of complexes of `S_m`-modules, termwise. -/
@[expose] def ratCC : CochainComplex (ModuleCat.{0} (Sm m)) ℕ ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  (ratC m).mapHomologicalComplex (.up ℕ)

/-- Paper: Complete Definition A.4.2.10, p. 516. The canonical map `K → K ⊗ ℚ` of complexes. -/
@[expose] def ratUnitC (K : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) : K ⟶ (ratCC m).obj K where
  f r := (ratUnit m).app (K.X r)
  comm' i j _ := ((ratUnit m).naturality (K.d i j)).symm

/-- Paper: Complete Lemma A.4.2.9, p. 514. Regard complexes of `S_m`-modules as complexes of `S`-modules,
the form in which the primewise complexes `J_{p,m}` of §4.1 are defined. -/
@[expose] def resC : CochainComplex (ModuleCat.{0} (Sm m)) ℕ ⥤ CochainComplex (ModuleCat.{0} S) ℕ :=
  (ModuleCat.restrictScalars (algebraMap S (Sm m))).mapHomologicalComplex (.up ℕ)

/-- Paper: Complete Lemma A.4.2.9, p. 514. Extension of scalars `S → S_m` of complexes; on the complexes
`J_{p,m}`, which are killed by `hᵐ`, it changes nothing but the scalars. -/
@[expose] def toSmC : CochainComplex (ModuleCat.{0} S) ℕ ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  (ModuleCat.extendScalars (algebraMap S (Sm m))).mapHomologicalComplex (.up ℕ)

/-- Paper: Complete Lemma A.4.2.11, p. 516. Restriction of scalars along the precision step
`S_{m+1} → S_m` of `ℕ`-indexed complexes: "reduction from `m + 1` to `m` defines a natural map of
the diagrams after restriction of scalars". -/
@[expose] def resStepN :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ ⥤ CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ :=
  (ModuleCat.restrictScalars (smStep m)).mapHomologicalComplex (.up ℕ)

/-- Paper: Complete Lemma A.4.2.11, p. 516. Restriction of scalars along `S_{m+1} → S_m` of `ℤ`-indexed
complexes. -/
@[expose] def resStepZ :
    CochainComplex (ModuleCat.{0} (Sm m)) ℤ ⥤ CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℤ :=
  (ModuleCat.restrictScalars (smStep m)).mapHomologicalComplex (.up ℤ)

/-- Paper: Complete Lemma A.4.2.9, p. 514. The reduction `S_{m+1} ⊗_S K → S_m ⊗_S K`, `s ⊗ x ↦ s̄ ⊗ x`, as a
natural map of complexes of `S_{m+1}`-modules. -/
theorem exists_toSmStep : ∃! φ : toSmC (m + 1) ⟶ toSmC m ⋙ resStepN m,
    ∀ (K : CochainComplex (ModuleCat.{0} S) ℕ) (r : ℕ) (x : K.X r),
      (φ.app K).f r ((1 : Sm (m + 1)) ⊗ₜ[S, algebraMap S (Sm (m + 1))] x) =
        ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x : ((toSmC m).obj K).X r) := by
  choose a ha using sec4j_exists_extStep m
  have hnat : ∀ {M N : ModuleCat.{0} S} (u : M ⟶ N),
      (ModuleCat.extendScalars (algebraMap S (Sm (m + 1)))).map u ≫ a N =
        a M ≫ (ModuleCat.restrictScalars (smStep m)).map
          ((ModuleCat.extendScalars (algebraMap S (Sm m))).map u) := by
    intro M N u
    refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
    refine (ha N (u x)).trans ?_
    exact (congrArg (fun z ↦ (ModuleCat.extendScalars (algebraMap S (Sm m))).map u z)
      (ha M x)).symm
  refine ⟨{ app := fun K ↦ { f := fun r ↦ a (K.X r)
                             comm' := fun i j _ ↦ (hnat (K.d i j)).symm }
            naturality := fun K L g ↦ HomologicalComplex.hom_ext _ _ fun r ↦ hnat (g.f r) },
    fun K r x ↦ ha (K.X r) x, fun ψ hψ ↦ ?_⟩
  refine NatTrans.ext (funext fun K ↦ HomologicalComplex.hom_ext _ _ fun r ↦
    ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_)
  exact (hψ K r x).trans (ha (K.X r) x).symm

/-- Paper: Complete Lemma A.4.2.9, p. 514. The reduction `S_{m+1} ⊗_S (−) → S_m ⊗_S (−)`. -/
def toSmStep : toSmC (m + 1) ⟶ toSmC m ⋙ resStepN m := (exists_toSmStep m).exists.choose

/-- Paper: Complete Lemma A.4.2.9, p. 514. `toSmStep` is `1 ⊗ x ↦ 1 ⊗ x`. -/
theorem toSmStep_spec (K : CochainComplex (ModuleCat.{0} S) ℕ) (r : ℕ) (x : K.X r) :
    ((toSmStep m).app K).f r ((1 : Sm (m + 1)) ⊗ₜ[S, algebraMap S (Sm (m + 1))] x) =
      ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x : ((toSmC m).obj K).X r) :=
  (exists_toSmStep m).exists.choose_spec K r x

/-- Paper: Complete Lemma A.4.2.9, p. 514. Reduction of ordinary forms from precision `h^{m+1}` to `hᵐ`, a
map of complexes over `S_{m+1} → S_m`: `b · da₁ ∧ ⋯ ∧ da_r ↦ b̄ · dā₁ ∧ ⋯ ∧ dā_r`. -/
theorem exists_dStep (A : Type) [CommRing A] [Algebra S A] :
    ∃! φ : dComplex (m + 1) A ⟶ (resStepN m).obj (dComplex m A),
      ∀ (r : ℕ) (b : Rm A (m + 1)) (a : Fin r → Rm A (m + 1)),
        φ.f r (b • exteriorPower.ιMulti (Rm A (m + 1)) r
            (fun j ↦ KaehlerDifferential.D (Sm (m + 1)) (Rm A (m + 1)) (a j)) :
            ⋀[Rm A (m + 1)]^r (Ω[Rm A (m + 1)⁄Sm (m + 1)])) =
          (rmStep A m b • exteriorPower.ιMulti (Rm A m) r
            (fun j ↦ KaehlerDifferential.D (Sm m) (Rm A m) (rmStep A m (a j))) :
            ⋀[Rm A m]^r (Ω[Rm A m⁄Sm m])) := by
  have hf : ∀ c : Sm (m + 1), (rmStep A m : Rm A (m + 1) →+* Rm A m)
      (algebraMap (Sm (m + 1)) (Rm A (m + 1)) c) = algebraMap (Sm m) (Rm A m) (smStep m c) :=
    fun c ↦ by
      obtain ⟨s, rfl⟩ := algebraMap_Sm_surjective (m + 1) c
      rfl
  obtain ⟨F, hsmul, hgen, hd⟩ :=
    sec4j_exists_formMap (smStep m) (rmStep A m : Rm A (m + 1) →+* Rm A m) hf
  refine ⟨{ f := fun r ↦ ModuleCat.ofHom
              (Y := (ModuleCat.restrictScalars (smStep m)).obj ((dComplex m A).X r))
              { toFun := F r, map_add' := map_add (F r), map_smul' := fun c x ↦ hsmul r c x }
            comm' := ?_ }, fun r b a ↦ hgen r b a, fun ψ hψ ↦ ?_⟩
  · intro i j hij
    obtain rfl : i + 1 = j := hij
    ext x
    change ((KaehlerDifferential.deRhamComplex (Sm m) (Rm A m)).d i (i + 1)).hom (F i x) =
      F (i + 1)
        (((KaehlerDifferential.deRhamComplex (Sm (m + 1)) (Rm A (m + 1))).d i (i + 1)).hom x)
    rw [KaehlerDifferential.deRhamComplex_d, KaehlerDifferential.deRhamComplex_d]
    exact (hd i x).symm
  · refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (sec4j_ext fun b a ↦ ?_)
    exact (hψ r b a).trans (hgen r b a).symm

/-- Paper: Complete Lemma A.4.2.9, p. 514. The reduction `D_{m+1}(A) → D_m(A)`. -/
def dStep (A : Type) [CommRing A] [Algebra S A] : dComplex (m + 1) A ⟶ (resStepN m).obj (dComplex m A) :=
  (exists_dStep m A).exists.choose

/-- Paper: Complete Lemma A.4.2.9, p. 514. `dStep` reduces coefficients and differentials. -/
theorem dStep_spec (A : Type) [CommRing A] [Algebra S A] (r : ℕ) (b : Rm A (m + 1))
    (a : Fin r → Rm A (m + 1)) :
    (dStep m A).f r (b • exteriorPower.ιMulti (Rm A (m + 1)) r
        (fun j ↦ KaehlerDifferential.D (Sm (m + 1)) (Rm A (m + 1)) (a j)) :
        ⋀[Rm A (m + 1)]^r (Ω[Rm A (m + 1)⁄Sm (m + 1)])) =
      (rmStep A m b • exteriorPower.ιMulti (Rm A m) r
        (fun j ↦ KaehlerDifferential.D (Sm m) (Rm A m) (rmStep A m (a j))) :
        ⋀[Rm A m]^r (Ω[Rm A m⁄Sm m])) :=
  (exists_dStep m A).exists.choose_spec r b a

/-- Paper: Complete Definition A.4.2.10, p. 516. Non-vacuity: rationalization of `S₁ = ℤ` is nonzero. -/
theorem ratC_witness : ¬ Limits.IsZero ((ratC 1).obj (ModuleCat.of (Sm 1) (Sm 1))) := by
  intro hz
  have hsub : Subsingleton (Sm 1 ⊗[ℤ] ℚ) := ModuleCat.subsingleton_of_isZero hz
  have hle : ∀ a ∈ Ideal.span {h ^ 1}, Polynomial.evalRingHom (1 : ℤ) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp only [h, pow_one, map_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, zero_mul]
  let ε : Sm 1 →+* ℤ := Ideal.Quotient.lift _ (Polynomial.evalRingHom (1 : ℤ)) hle
  let L : Sm 1 ⊗[ℤ] ℚ →ₗ[ℤ] ℚ :=
    TensorProduct.lift ((LinearMap.lsmul ℤ ℚ).comp ε.toAddMonoidHom.toIntLinearMap)
  have h1 : L ((1 : Sm 1) ⊗ₜ[ℤ] (1 : ℚ)) = 1 := by
    change ε 1 • (1 : ℚ) = 1
    rw [map_one, one_smul]
  have h0 : L ((1 : Sm 1) ⊗ₜ[ℤ] (1 : ℚ)) = 0 := by
    rw [Subsingleton.elim ((1 : Sm 1) ⊗ₜ[ℤ] (1 : ℚ)) 0, map_zero]
  exact one_ne_zero (h1.symm.trans h0)

end Rational

end Masullo.ADI.AffineDiagram
