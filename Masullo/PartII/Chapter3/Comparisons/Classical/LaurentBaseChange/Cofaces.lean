module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Fibre
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
public import Masullo.PartII.Chapter3.PrimewiseComparison.Comparison
public import Masullo.PartII.Chapter3.PrimewiseComparison.QuotientDiagram
import Masullo.PartII.Chapter3.PrimewiseComparison.CofaceTransport
import StacksFrontier.Homology.KFlat.BaseChange
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# An ordinary coface criterion for the affine comparison

ADIV v1, Theorem 5.5.1, p. 32. The test uses congruences in the original
marked algebras, with a prime of the completed base containing (p,I).
The prime need not define a regular immersion.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory HomologicalComplex AlgebraicTopology MonoidalCategory
open scoped Simplicial

universe u
variable {S : Type u} [CommRing S] (I : Ideal S)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "U(" T ")" => forget₂ (CommAlgCat T) (AlgCat T) ⋙
  forget₂ (AlgCat T) (ModuleCat T)
local notation "π" => Ideal.Quotient.mk I
local notation "E" => CochainComplex.extendScalars π
local notation "F(" M ")" => Functor.mapHomologicalComplex (tensorLeft M) (ComplexShape.up ℤ)

section Cofaces

variable (D : CosimplicialObject (CommAlgCat.{u} S))
local notation "K" => Functor.obj (affineCochains S) D
local notation "L" => Functor.obj (affineCochains (S ⧸ I)) (D ⋙ cartierFibre I)

private def diagram_iso :
    D ⋙ cartierFibre I ⋙ U(S ⧸ I) ≅ (D ⋙ U(S)) ⋙ ModuleCat.extendScalars π :=
    NatIso.ofComponents
      (fun a => (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (D.obj a) I).toLinearEquiv.toModuleIso)
      (by
        intro a b f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl)

private def quotient_iso : (E).obj ((K).extend ι) ≅ (L).extend ι := by
  let e := diagram_iso I D
  let G := ModuleCat.extendScalars.{u,u,u} π
  let : G.Additive := (ModuleCat.extendRestrictScalarsAdj π).left_adjoint_additive
  let a := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso G
  let b := (a.app (D ⋙ U(S))) ≪≫ (alternatingCofaceMapComplex _).mapIso e.symm
  exact (mapHomologicalComplexExtendIso G K ι).symm ≪≫ ((ι).extendFunctor _).mapIso b

/-- Above degree n, cocycles modulo the extended ideal are boundaries
modulo that same ideal. The condition is stated on representatives. -/
@[expose] def CofaceBound (n : ℕ) : Prop :=
  ∀ j : ℕ, n ≤ j → ∀ x : D.obj ⦋j+1⦌,
    diagonalDifferential D (j+1) x ∈ I.map (algebraMap S (D.obj ⦋j+1+1⦌)) →
      ∃ y : D.obj ⦋j⦌, diagonalDifferential D j y - x ∈ I.map (algebraMap S (D.obj ⦋j+1⦌))

private theorem quotient_exact {n : ℕ} (h : CofaceBound I D n) (j : ℕ) (hj : n ≤ j) :
    (L).ExactAt (j+1) := by
  rw [exactAt_iff' _ j (j+1) (j+1+1) (ComplexShape.prev_eq' _ rfl)
    (ComplexShape.next_eq' _ rfl), ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap S (D.obj ⦋j+1⦌))) x
  change (L).d (j+1) (j+1+1) _ = 0 at hx
  rw [cartierFibre_d_mk] at hx
  obtain ⟨y, hy⟩ := h j hj x (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  refine ⟨Ideal.Quotient.mk (I.map (algebraMap S (D.obj ⦋j⦌))) y, ?_⟩
  exact (cartierFibre_d_mk I D j y).trans (Ideal.Quotient.eq.mpr hy)

/-- The congruence criterion bounds the actual alternating complex
after ordinary scalar extension to the quotient. -/
theorem CofaceBound.isLE {n : ℕ} (h : CofaceBound I D n) :
    ((E).obj ((K).extend ι)).IsLE n := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  apply ExactAt.of_iso _ (quotient_iso I D).symm
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (ι).f (j+1) = i :=
    ⟨(i-1).toNat, by change (((i-1).toNat + 1 : ℕ) : ℤ) = i; omega⟩
  rw [extend_exactAt_iff _ ι hj]
  change ((j + 1 : ℕ) : ℤ) = i at hj
  exact quotient_exact I D h j (by omega)

end Cofaces

section Prime

variable (X : CochainComplex (ModuleCat.{u} S) ℤ)
local notation "U₀" => ModuleCat.restrictScalars π
local notation "U₁" => CochainComplex.restrictScalars π

private theorem restrict_exact_iff (Y : CochainComplex (ModuleCat.{u} (S ⧸ I)) ℤ) (i : ℤ) :
    ((U₁).obj Y).ExactAt i ↔ Y.ExactAt i := by
  rw [exactAt_iff, exactAt_iff, ShortComplex.moduleCat_exact_iff,
    ShortComplex.moduleCat_exact_iff]
  rfl

private theorem bound_restrict {n : ℤ} (h : ((E).obj X).IsLE n) :
    CochainComplex.IsLE ((F(ModuleCat.of S (S ⧸ I))).obj X) n := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  exact (restrict_exact_iff I _ i).mpr (((E).obj X).exactAt_of_isLE n i hi)

private theorem prime_coeff (P : PrimeSpectrum (S ⧸ I)) :
    ∃ J : Ideal S, J.IsPrime ∧ I ≤ J ∧
      Nonempty (ModuleCat.of S (S ⧸ J) ≅
        (U₀).obj (ModuleCat.of (S ⧸ I) ((S ⧸ I) ⧸ P.asIdeal))) := by
  let f := (Ideal.Quotient.mk P.asIdeal).comp π
  let V := (U₀).obj (ModuleCat.of (S ⧸ I) ((S ⧸ I) ⧸ P.asIdeal))
  let g : S →ₗ[S] V :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun a b => map_mul f a b }
  have hg : Function.Surjective g :=
    (Ideal.Quotient.mk_surjective (I := P.asIdeal)).comp (Ideal.Quotient.mk_surjective (I := I))
  refine ⟨RingHom.ker f, RingHom.ker_isPrime f, ?_, ⟨(g.quotKerEquivOfSurjective hg).toModuleIso⟩⟩
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- An upper bound for ordinary scalar extension at every prime of S
over I gives the prime quotient bound on the closed fibre. -/
theorem primeQuotientBound_of_primes {n : ℤ}
    (h : ∀ J : Ideal S, J.IsPrime → I ≤ J →
      ((CochainComplex.extendScalars (Ideal.Quotient.mk J)).obj X).IsLE n) :
    PrimeQuotientBound ((E).obj X) n := by
  intro P
  let M := ModuleCat.of (S ⧸ I) ((S ⧸ I) ⧸ P.asIdeal)
  obtain ⟨J, hj, hi, ⟨a⟩⟩ := prime_coeff I P
  let b := NatIso.mapHomologicalComplex ((curriedTensor _).mapIso a) (.up ℤ)
  let c : (U₁).obj ((F(M)).obj ((E).obj X)) ≅ (F((U₀).obj M)).obj X :=
    Hom.isoOfComponents (fun i => projectionFormulaIso π M (X.X i))
      (fun i j _ => (projectionFormulaIso_natural_right π M (X.d i j)).symm)
  have hb := bound_restrict J X (h J hj hi)
  rw [CochainComplex.isLE_iff]
  intro i hi'
  apply (restrict_exact_iff I _ i).mp
  exact ((CochainComplex.isLE_iff _ n).mp hb i hi').of_iso (b.app X ≪≫ c.symm)

/-- A uniform bound expressed entirely in the original rings suffices
for the cohomological dimension test on the closed fibre. -/
theorem primeQuotientBound_of_cofaces (D : CosimplicialObject (CommAlgCat.{u} S)) (n : ℕ)
    (h : ∀ J : Ideal S, J.IsPrime → I ≤ J → CofaceBound J D n) :
    PrimeQuotientBound ((E).obj (((affineCochains S).obj D).extend ι)) n :=
  primeQuotientBound_of_primes I _ fun J hj hi => CofaceBound.isLE J D (h J hj hi)

end Prime

section Factorization

variable (H : Ideal S) (p : ℕ)
local notation "R" => crystallineReduction H p
local notation "T(" D ")" => ((D ⋙ R) ⋙ U(S)) ⋙ ModuleCat.extendScalars π
local notation "C(" D ")" => (HomologicalComplex.extend (Functor.obj (affineCochains S) D) ι)

private theorem reduction_iso (hi : H ⊔ Ideal.span {(p : S)} ≤ I)
    (A : CommAlgCat.{u} S) :
    IsIso ((U(S ⧸ I)).map ((cartierFibre I).map (crystallineReductionMk H p A))) := by
  let B := (R).obj A
  let f := (crystallineReductionMk H p A).hom.toRingHom
  let J := I.map (algebraMap S A)
  let L := I.map (algebraMap S B)
  have he : L = J.map f := by
    dsimp only [L, J]
    rw [Ideal.map_map]
    exact congrArg (fun g : S →+* B => I.map g) (crystallineReductionMk H p A).hom.comp_algebraMap.symm
  have hk : RingHom.ker f ≤ J := by
    have h := Ideal.map_mono (f := algebraMap S A) hi
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast] at h
    rw [crystallineReductionMk_ker]
    exact h
  have hs : Function.Surjective f := crystallineReductionMk_surjective H p A
  have hc : L.comap f = J := by
    rw [he, Ideal.comap_map_of_surjective' _ hs, sup_eq_left.mpr hk]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact show Function.Bijective (Ideal.quotientMap L f hc.ge) from
    ⟨Ideal.quotientMap_injective' hc.le, Ideal.quotientMap_surjective hs⟩

private def reduction_diagram_iso (hi : H ⊔ Ideal.span {(p : S)} ≤ I)
    (D : CosimplicialObject (CommAlgCat.{u} S)) :
    D ⋙ cartierFibre I ⋙ U(S ⧸ I) ≅ T(D) := by
  let G := cartierFibre I ⋙ U(S ⧸ I)
  let t : D ⋙ G ⟶ (D ⋙ R) ⋙ G :=
    Functor.whiskerRight (Functor.whiskerLeft D (crystallineReductionProj H p)) G
  have : ∀ a, IsIso (t.app a) := fun a => reduction_iso I H p hi (D.obj a)
  have : IsIso t := NatIso.isIso_of_isIso_app t
  exact asIso t ≪≫ diagram_iso I (D ⋙ R)

private def reduction_complex_iso (hi : H ⊔ Ideal.span {(p : S)} ≤ I)
    (D : CosimplicialObject (CommAlgCat.{u} S)) :
    (E).obj (C(D)) ≅ (((alternatingCofaceMapComplex _).obj (T(D))).extend ι) :=
  quotient_iso I D ≪≫ ((ι).extendFunctor _).mapIso
    ((alternatingCofaceMapComplex _).mapIso (reduction_diagram_iso I H p hi D))

/-- The coface factorization of ADIV Theorem 5.1.2 suffices to transfer
the cohomological dimension bound through every prime-quotient test.
Only the one factorization modulo (H,p) is needed. -/
theorem primeQuotientBound_of_factorization
    {D D' : CosimplicialObject (CommAlgCat.{u} S)} (α : D ⟶ D')
    (hf : HasCofaceFactorization (Functor.whiskerRight (Functor.whiskerRight α (R)) (U(S))))
    (n : ℕ) (h : ∀ J : Ideal S, J.IsPrime → H ⊔ Ideal.span {(p : S)} ≤ J → CofaceBound J D' n) :
    PrimeQuotientBound ((CochainComplex.extendScalars
      (Ideal.Quotient.mk (H ⊔ Ideal.span {(p : S)}))).obj (C(D))) n := by
  apply primeQuotientBound_of_primes
  intro J hj hi
  let G := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk J)
  let : G.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk J)).isLeftAdjoint
  let g := (alternatingCofaceMapComplex _).map
    (Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight α (R)) (U(S))) G)
  have hg : QuasiIso g := (hf.whiskerRight G).quasiIso
  have : QuasiIso (extendMap g ι) := (quasiIso_extendMap_iff _ _).mpr hg
  have hb := CofaceBound.isLE J D' (h J hj hi)
  rw [CochainComplex.isLE_iff]
  intro i hi'
  apply ExactAt.of_iso _ (reduction_complex_iso J H p hi D).symm
  apply (exactAt_iff_of_quasiIsoAt (extendMap g ι) i).mpr
  exact ((CochainComplex.isLE_iff _ _).mp hb i hi').of_iso (reduction_complex_iso J H p hi D')

end Factorization

end Masullo.ADIV.PrimeComparison.LaurentChart
