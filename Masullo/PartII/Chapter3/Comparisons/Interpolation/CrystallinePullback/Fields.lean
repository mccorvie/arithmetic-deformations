module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Purity
public import StacksFrontier.Homology.KFlat.BaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Fibre
import StacksFrontier.Homology.KFlat.Bifunctor
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import StacksFrontier.RingTheory.Flat.Prod
import Mathlib.CategoryTheory.Adjunction.Additive

/-! Descent of a field bound along Frobenius. Localization makes the
height bound on prime quotients uniform and the cone criterion applies. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory MonoidalCategory CochainComplex HomologicalComplex
open Masullo.ADIV.PrimeComparison.LaurentChart

universe u
variable {S T : Type u} [CommRing S] [CommRing T]
local notation "C(" A ")" => CochainComplex (ModuleCat A) ℤ
local notation "E(" f ")" => CochainComplex.extendScalars f
local notation "U(" f ")" => ModuleCat.restrictScalars f
local notation "F(" M ")" => Functor.mapHomologicalComplex (tensorLeft M) (ComplexShape.up ℤ)

/-- Scalar extension of a flat module stays flat over the target. -/
theorem scalar_flat (f : S →+* T) (M : ModuleCat.{u} S) (hm : Module.Flat S M) :
    Module.Flat T ((ModuleCat.extendScalars f).obj M) := by
  let := f.toAlgebra
  exact (Module.Flat.baseChange S T M : Module.Flat T (TensorProduct S T M))

/-- The projection formula tests exactness with coefficients over the
target by restricting the coefficient module back to the source. -/
theorem tensor_exact_scalar (f : S →+* T) (K : C(S)) (V : ModuleCat.{u} T) (i : ℤ) :
    ((F(V)).obj ((E(f)).obj K)).ExactAt i ↔
      ((F((U(f)).obj V)).obj K).ExactAt i := by
  let L := (F(V)).obj ((E(f)).obj K)
  let a : (CochainComplex.restrictScalars f).obj L ≅ (F((U(f)).obj V)).obj K :=
    Hom.isoOfComponents (fun j => projectionFormulaIso f V (K.X j))
      (fun j k _ => (projectionFormulaIso_natural_right f V (K.d j k)).symm)
  have h : ((CochainComplex.restrictScalars f).obj L).ExactAt i ↔ L.ExactAt i := by
    rw [exactAt_iff, exactAt_iff, ShortComplex.moduleCat_exact_iff,
      ShortComplex.moduleCat_exact_iff]
    rfl
  exact ⟨fun t => (h.mpr t).of_iso a, fun t => h.mp (t.of_iso a.symm)⟩

private theorem retract_exact {M N : ModuleCat.{u} S} (f : M ⟶ N) (g : N ⟶ M)
    (h : f ≫ g = 𝟙 M) (K : C(S)) (i : ℤ) (he : ((F(N)).obj K).ExactAt i) :
    ((F(M)).obj K).ExactAt i := by
  let a := (NatTrans.mapHomologicalComplex ((curriedTensor _).map f) (.up ℤ)).app K
  let b := (NatTrans.mapHomologicalComplex ((curriedTensor _).map g) (.up ℤ)).app K
  have ht : a ≫ b = 𝟙 _ := by
    ext j : 1
    change (tensorRight (K.X j)).map f ≫ (tensorRight (K.X j)).map g = 𝟙 _
    rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  rw [exactAt_iff_isZero_homology, Limits.IsZero.iff_id_eq_zero, ← homologyMap_id,
    ← ht, homologyMap_comp]
  rw [he.isZero_homology.eq_of_tgt (homologyMap a i) 0, Limits.zero_comp]

private theorem field_split (p : ℕ) [hp : Fact p.Prime] (hS : (p : S) = 0)
    (φ : S →+* S) (hφ : ∀ x, φ x = x ^ p) (L : Type u) [Field L] [Algebra S L] :
    let V := ModuleCat.of S L
    ∃ (a : V ⟶ (U(φ)).obj V) (b : (U(φ)).obj V ⟶ V), a ≫ b = 𝟙 _ := by
  intro V
  have : CharP L p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    ((map_natCast (algebraMap S L) p).symm.trans ((congrArg _ hS).trans (map_zero _)))
  let ψ := frobenius L p
  let W := (U(ψ)).obj (ModuleCat.of L L)
  let j : L →ₗ[L] W :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun x y => map_mul ψ x y }
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ψ.injective)
  have h (x : S) (y : L) : ψ (algebraMap S L x) * y = (φ x) • y := by
    rw [Algebra.smul_def, hφ, map_pow]
    rfl
  let a : V →ₗ[S] (U(φ)).obj V :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun x y => (congrArg ψ (Algebra.smul_def x (y : L))).trans
        ((map_mul ψ _ _).trans (h x _)) }
  let b : (U(φ)).obj V →ₗ[S] V :=
    { toFun := r
      map_add' := map_add r
      map_smul' := fun x y => (congrArg r (h x y).symm).trans
        ((r.map_smul (algebraMap S L x) y).trans (Algebra.smul_def x _).symm) }
  exact ⟨ModuleCat.ofHom (Y := ↑((U(φ)).obj V)) a, ModuleCat.ofHom (X := ↑((U(φ)).obj V)) b, ModuleCat.hom_ext
    (LinearMap.ext fun x => LinearMap.congr_fun hr x)⟩

/-- A uniform prime quotient bound after Frobenius suffices for a
uniform bound at all field-valued points of the original base. -/
theorem FieldBound.of_frobenius [IsNoetherianRing S] {K : C(S)} {n : ℤ}
    (p : ℕ) [Fact p.Prime] (hS : (p : S) = 0) (φ : S →+* S) (hφ : ∀ x, φ x = x ^ p)
    (hK : ∀ i, Module.Flat S (K.X i))
    (h : PrimeQuotientBound ((E(φ)).obj K) n) : FieldBound K n := by
  intro L _ _
  obtain ⟨a, b, hab⟩ := field_split p hS φ hφ L
  have hb := h.tensor _ (fun i => scalar_flat φ _ (hK i)) (ModuleCat.of S L)
  rw [CochainComplex.isLE_iff] at hb ⊢
  exact fun i hi => retract_exact a b hab K i ((tensor_exact_scalar φ K _ i).mp (hb i hi))

/-- Every field over the new base is already a field over the original base. -/
theorem FieldBound.baseChange {K : C(S)} {n : ℤ} (h : FieldBound K n)
    (f : S →+* T) : FieldBound ((E(f)).obj K) n := by
  intro L _ _
  let := ((algebraMap T L).comp f).toAlgebra
  let a : ModuleCat.of S L ≅ (U(f)).obj (ModuleCat.of T L) :=
    (AddEquiv.toLinearEquiv (M := L) (M₂ := ↑((U(f)).obj (ModuleCat.of T L))) (by rfl)
      (fun s x => (Algebra.smul_def (f s) x).symm)).toModuleIso
  let t := NatIso.mapHomologicalComplex ((curriedTensor _).mapIso a) (.up ℤ)
  rw [CochainComplex.isLE_iff]
  intro i hi
  apply (tensor_exact_scalar f K _ i).mpr
  exact ((CochainComplex.isLE_iff _ n).mp (h L) i hi).of_iso (t.app K)

open LocalizedModule TensorProduct

private theorem tensor_exact_local {X Y Z : Type u}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module S X] [Module S Y] [Module S Z]
    (f : X →ₗ[S] Y) (g : Y →ₗ[S] Z) (M : Type u) [AddCommGroup M] [Module S M]
    (h : ∀ P : Ideal S, ∀ _ : P.IsMaximal,
      Function.Exact (f.lTensor (LocalizedModule P.primeCompl M))
        (g.lTensor (LocalizedModule P.primeCompl M))) :
    Function.Exact (f.lTensor M) (g.lTensor M) := by
  let t (P : Ideal S) [P.IsMaximal] := mkLinearMap P.primeCompl M
  simp_rw [← AlgebraTensorModule.coe_lTensor (A := S)]
  refine exact_of_isLocalized_maximal _
    (fun P => AlgebraTensorModule.rTensor S _ (t P)) _
    (fun P => AlgebraTensorModule.rTensor S _ (t P)) _
    (fun P => AlgebraTensorModule.rTensor S _ (t P)) _ _ fun P hP => ?_
  simpa only [IsLocalizedModule.map_lTensor, AlgebraTensorModule.coe_lTensor] using h P hP

private theorem tensor_exactAt_iff (K : C(S)) (M : ModuleCat.{u} S) (i : ℤ) :
    ((F(M)).obj K).ExactAt i ↔
    Function.Exact ((K.sc i).f.hom.lTensor M) ((K.sc i).g.hom.lTensor M) := by
  rw [exactAt_iff, ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

private theorem localized {X Y : C(S)} (f : X ⟶ Y) (hf : QuasiIso f)
    (hX : KFlat.{u,u} X) (hx : ∀ i, Module.Flat S (X.X i))
    (hy : ∀ i, Module.Flat S (Y.X i)) {n : ℤ} (hb : FieldBound Y n)
    (g : S →+* T) [IsNoetherianRing T] [IsLocalRing T] (hg : g.Flat)
    (M : ModuleCat.{u} T) :
    ((F(M)).obj ((E(g)).obj (mappingCone f))).Acyclic := by
  let U := ModuleCat.extendScalars.{u,u,u} g
  let : U.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj g).isLeftAdjoint
  let : U.Additive := (ModuleCat.extendRestrictScalarsAdj g).left_adjoint_additive
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have hq : QuasiIso ((E(g)).map f) := quasiIso_map_of_preservesHomology f U
  have ha := (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mp hq
  have ht (i) : Module.Flat T (((E(g)).obj Y).X i) := scalar_flat g _ (hy i)
  have hc (i) : Module.Flat T ((mappingCone ((E(g)).map f)).X i) := by
    let a := homotopyCofiber.XIsoBiprod ((E(g)).map f) i (i+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
    have := ht i
    have : Module.Flat T (((E(g)).obj X).X (i+1)) := scalar_flat g _ (hx _)
    have : Module.Flat T ((((E(g)).obj X).X (i+1)) × (((E(g)).obj Y).X i)) := Module.Flat.prod
    exact Module.Flat.of_linearEquiv a.toLinearEquiv
  have H := acyclic_cone_of_primeQuotientBound _ ha hc (kFlat_baseChange g X hX)
    ht (local_bound _ ht (hb.baseChange g)) M
  let b := (F(M)).mapIso (mappingCone.mapHomologicalComplexIso f U)
  exact fun i => (H i).of_iso b.symm

/-- Testing the target at all fields suffices to tensor a K-flat
resolution with arbitrary module coefficients, even for base rings
of infinite Krull dimension. -/
theorem cone_tensor [IsNoetherianRing S] {X Y : C(S)} (f : X ⟶ Y) (hf : QuasiIso f)
    (hX : KFlat.{u,u} X) (hx : ∀ i, Module.Flat S (X.X i))
    (hy : ∀ i, Module.Flat S (Y.X i)) {n : ℤ} (hb : FieldBound Y n)
    (M : ModuleCat.{u} S) : ((F(M)).obj (mappingCone f)).Acyclic := by
  intro i
  apply (tensor_exactAt_iff _ M i).mpr
  apply tensor_exact_local
  intro P hP
  let A := Localization.AtPrime P
  let V := ModuleCat.of A (LocalizedModule P.primeCompl M)
  have hg := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat A P.primeCompl)
  have H := localized f hf hX hx hy hb (algebraMap S A) hg V
  let W := ModuleCat.of S (LocalizedModule P.primeCompl M)
  let U := ModuleCat.restrictScalars (algebraMap S A)
  let a : (U.obj V) ≃ₗ[S] W :=
    { toEquiv := Equiv.refl _
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => algebraMap_smul A r (show LocalizedModule P.primeCompl M from x) }
  let t := NatIso.mapHomologicalComplex ((curriedTensor _).mapIso a.toModuleIso) (.up ℤ)
  exact (tensor_exactAt_iff _ W i).mp (((tensor_exact_scalar _ _ V i).mp (H i)).of_iso
    (t.app (mappingCone f)))

end Masullo.ADIV.Interpolation.CrystallinePullback
