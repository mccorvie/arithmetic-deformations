module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Comparison
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-! §II.3.7.1. Elementary module-coproduct criteria for `HasCofaceBasis` and transport of
`HasCofaceBasis` and `HasCofaceFactorization` across natural isomorphisms and scalar
restrictions.

For a cosimplicial map `f : F ⟶ D` in `ModuleCat B`, degreewise `B`-linear equivalences
`D.obj n ≃ₗ[B] ((Fin (n.len + 1) →₀ M) →₀ F.obj n)` taking `f` to `Finsupp.single 0` and each
coface `D.δ i` on `single s x` to `single (s.mapDomain (SimplexCategory.δ i).toOrderHom) (F.δ i x)`
suffice to prove `HasCofaceBasis f`, without any compatibility with codegeneracies. Variants handle
extra fibrewise or global scalar actions and `Module.Basis` presentations. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CategoryTheory.Limits Simplicial

universe u

section Cofan

variable {B : Type u} [Ring B]

/-- A `B`-linear equivalence `Y ≃ₗ[B] (ι →₀ X)` exhibits `Y` as the coproduct of `ι` copies
of `X` in `ModuleCat B` for any family of injections matching `e.symm ∘ Finsupp.single`. -/
def isColimitCofanOfFinsuppEquiv' {ι : Type u} {X Y : ModuleCat.{u} B}
    (e : Y ≃ₗ[B] (ι →₀ X)) (g : ι → (X ⟶ Y))
    (hg : ∀ s x, g s x = e.symm (Finsupp.single s x)) :
    IsColimit (Cofan.mk (f := fun _ : ι => X) Y g) where
  desc c :=
    let f : ι → (X →ₗ[B] c.pt) := fun s => (c.ι.app ⟨s⟩).hom
    ModuleCat.ofHom ((Finsupp.lsum ℕ f).comp e.toLinearMap)
  fac c j := by
    rcases j with ⟨s⟩
    let f : ι → (X →ₗ[B] c.pt) := fun t => (c.ι.app ⟨t⟩).hom
    apply ModuleCat.hom_ext
    ext x
    change (Finsupp.lsum ℕ f) (e (g s x)) = f s x
    rw [hg s x, e.apply_symm_apply, Finsupp.lsum_single]
  uniq c m hm := by
    let f : ι → (X →ₗ[B] c.pt) := fun t => (c.ι.app ⟨t⟩).hom
    apply ModuleCat.hom_ext
    have hcomp : m.hom.comp e.symm.toLinearMap = Finsupp.lsum ℕ f := by
      refine Finsupp.lhom_ext' fun s => LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        Finsupp.lsingle_apply, Finsupp.lsum_single, LinearEquiv.coe_toLinearMap, ← hg s x]
      exact ConcreteCategory.congr_hom (hm ⟨s⟩) x
    ext y
    have hy := LinearMap.congr_fun hcomp (e y)
    simpa only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      e.symm_apply_apply] using hy

/-- A `B`-linear equivalence `Y ≃ₗ[B] (ι →₀ X)` exhibits `Y` as the coproduct of `ι` copies
of `X` in `ModuleCat B`, with injections `x ↦ e.symm (Finsupp.single s x)`. -/
def isColimitCofanOfFinsuppEquiv {ι : Type u} {X Y : ModuleCat.{u} B}
    (e : Y ≃ₗ[B] (ι →₀ X)) :
    IsColimit (Cofan.mk (f := fun _ : ι => X) Y
      fun s => ModuleCat.ofHom (e.symm.toLinearMap.comp (Finsupp.lsingle s))) :=
  isColimitCofanOfFinsuppEquiv' e _ fun _ _ => rfl

/-- Transport an `R`-linear `Finsupp` equivalence `V ≃ₗ[R] (ι →₀ U)` to a `B`-linear
equivalence `Y ≃ₗ[B] (ι →₀ X)` along `B`-linear identifications `X ≃ₗ[B] U` and `Y ≃ₗ[B] V`. -/
def finsuppEquivOfCompatibleSMul {S R : Type u} [Semiring S] [Semiring R] {ι : Type u}
    {X Y U V : Type u}
    [AddCommMonoid X] [Module S X]
    [AddCommMonoid Y] [Module S Y]
    [AddCommMonoid U] [Module S U] [Module R U]
    [AddCommMonoid V] [Module S V] [Module R V]
    [LinearMap.CompatibleSMul V U S R]
    (eX : X ≃ₗ[S] U) (eY : Y ≃ₗ[S] V) (e : V ≃ₗ[R] (ι →₀ U)) :
    Y ≃ₗ[S] (ι →₀ X) :=
  eY.trans ((e.restrictScalars S).trans (Finsupp.mapRange.linearEquiv eX.symm))

theorem finsuppEquivOfCompatibleSMul_apply {S R : Type u} [Semiring S] [Semiring R] {ι : Type u}
    {X Y U V : Type u}
    [AddCommMonoid X] [Module S X]
    [AddCommMonoid Y] [Module S Y]
    [AddCommMonoid U] [Module S U] [Module R U]
    [AddCommMonoid V] [Module S V] [Module R V]
    [LinearMap.CompatibleSMul V U S R]
    (eX : X ≃ₗ[S] U) (eY : Y ≃ₗ[S] V) (e : V ≃ₗ[R] (ι →₀ U)) (y : Y) :
    finsuppEquivOfCompatibleSMul eX eY e y =
      (e (eY y)).mapRange eX.symm (map_zero eX.symm) := by
  rfl

theorem finsuppEquivOfCompatibleSMul_symm_single {S R : Type u} [Semiring S] [Semiring R]
    {ι : Type u} {X Y U V : Type u}
    [AddCommMonoid X] [Module S X]
    [AddCommMonoid Y] [Module S Y]
    [AddCommMonoid U] [Module S U] [Module R U]
    [AddCommMonoid V] [Module S V] [Module R V]
    [LinearMap.CompatibleSMul V U S R]
    (eX : X ≃ₗ[S] U) (eY : Y ≃ₗ[S] V) (e : V ≃ₗ[R] (ι →₀ U)) (s : ι) (x : X) :
    (finsuppEquivOfCompatibleSMul eX eY e).symm (Finsupp.single s x) =
      eY.symm (e.symm (Finsupp.single s (eX x))) := by
  change eY.symm (e.symm ((Finsupp.single s x).mapRange eX (map_zero eX))) = _
  rw [Finsupp.mapRange_single]

theorem finsuppEquivOfCompatibleSMul_eq_single_iff {S R : Type u} [Semiring S] [Semiring R]
    {ι : Type u} {X Y U V : Type u}
    [AddCommMonoid X] [Module S X]
    [AddCommMonoid Y] [Module S Y]
    [AddCommMonoid U] [Module S U] [Module R U]
    [AddCommMonoid V] [Module S V] [Module R V]
    [LinearMap.CompatibleSMul V U S R]
    (eX : X ≃ₗ[S] U) (eY : Y ≃ₗ[S] V) (e : V ≃ₗ[R] (ι →₀ U)) (y : Y) (s : ι) (x : X) :
    finsuppEquivOfCompatibleSMul eX eY e y = Finsupp.single s x ↔
      e (eY y) = Finsupp.single s (eX x) := by
  constructor
  · intro h
    have h' := congrArg (finsuppEquivOfCompatibleSMul eX eY e).symm h
    rw [LinearEquiv.symm_apply_apply, finsuppEquivOfCompatibleSMul_symm_single] at h'
    exact (e.symm_apply_eq.mp (eY.symm_apply_eq.mp h'.symm)).symm
  · intro h
    rw [finsuppEquivOfCompatibleSMul_apply, h, Finsupp.mapRange_single,
      LinearEquiv.symm_apply_apply]

end Cofan

section Criteria

variable {B : Type u} [CommRing B] {F D : CosimplicialObject (ModuleCat.{u} B)}

/-- Elementary criterion for `HasCofaceBasis` from degreewise `B`-linear equivalences
`D.obj n ≃ₗ[B] ((Fin (n.len + 1) →₀ M) →₀ F.obj n)`. The map `f` must land on `Finsupp.single 0`,
and each coface `D.δ i` must act on `single s x` by vertex insertion
`Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s` and applying `F.δ i` to `x`.
No compatibility with codegeneracies is required. -/
theorem hasCofaceBasis_of_linearEquiv {f : F ⟶ D}
    {M : Type u} [AddCommMonoid M]
    (e : ∀ n : SimplexCategory, D.obj n ≃ₗ[B] ((Fin (n.len + 1) →₀ M) →₀ F.obj n))
    (h0 : ∀ (n : SimplexCategory) (x : F.obj n), e n ((f.app n) x) = Finsupp.single 0 x)
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)) (s : Fin (n + 1) →₀ M) (x : F.obj ⦋n⦌),
      e ⦋n + 1⦌ ((D.δ i) ((e ⦋n⦌).symm (Finsupp.single s x))) =
        Finsupp.single (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s) ((F.δ i) x)) :
    HasCofaceBasis f := by
  refine ⟨M, inferInstance,
    fun n s => ModuleCat.ofHom ((e n).symm.toLinearMap.comp (Finsupp.lsingle s)),
    fun n => ⟨isColimitCofanOfFinsuppEquiv (e n)⟩, ?_, ?_⟩
  · intro n
    apply ModuleCat.hom_ext
    ext x
    change (f.app n) x = (e n).symm (Finsupp.single 0 x)
    exact (e n).eq_symm_apply.mpr (h0 n x)
  · intro n i s
    apply ModuleCat.hom_ext
    ext x
    change (D.δ i) ((e ⦋n⦌).symm (Finsupp.single s x)) =
      (e ⦋n + 1⦌).symm (Finsupp.single
        (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s) ((F.δ i) x))
    exact (e ⦋n + 1⦌).eq_symm_apply.mpr (hδ n i s x)

/-- Variant of `hasCofaceBasis_of_linearEquiv` with equations stated directly on
`(e n).symm (Finsupp.single s x)`. -/
theorem hasCofaceBasis_of_linearEquiv_symm {f : F ⟶ D}
    {M : Type u} [AddCommMonoid M]
    (e : ∀ n : SimplexCategory, D.obj n ≃ₗ[B] ((Fin (n.len + 1) →₀ M) →₀ F.obj n))
    (h0 : ∀ (n : SimplexCategory) (x : F.obj n), (f.app n) x = (e n).symm (Finsupp.single 0 x))
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)) (s : Fin (n + 1) →₀ M) (x : F.obj ⦋n⦌),
      (D.δ i) ((e ⦋n⦌).symm (Finsupp.single s x)) =
        (e ⦋n + 1⦌).symm (Finsupp.single
          (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s) ((F.δ i) x))) :
    HasCofaceBasis f :=
  hasCofaceBasis_of_linearEquiv e
    (fun n x => (e n).eq_symm_apply.mp (h0 n x))
    (fun n i s x => (e ⦋n + 1⦌).eq_symm_apply.mp (hδ n i s x))

/-- Criterion for `HasCofaceBasis` over `B` when each fibre degree carries an extra scalar
action by a semiring `R n` compatible with the `B`-module structures. -/
theorem hasCofaceBasis_of_linearEquiv_restrictScalars {f : F ⟶ D}
    {M : Type u} [AddCommMonoid M]
    {R : SimplexCategory → Type u} [∀ n, Semiring (R n)]
    [∀ n, Module (R n) (F.obj n)] [∀ n, Module (R n) (D.obj n)]
    [∀ n, LinearMap.CompatibleSMul (D.obj n) (F.obj n) B (R n)]
    (e : ∀ n : SimplexCategory, D.obj n ≃ₗ[R n] ((Fin (n.len + 1) →₀ M) →₀ F.obj n))
    (h0 : ∀ (n : SimplexCategory) (x : F.obj n), e n ((f.app n) x) = Finsupp.single 0 x)
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)) (s : Fin (n + 1) →₀ M) (x : F.obj ⦋n⦌),
      e ⦋n + 1⦌ ((D.δ i) ((e ⦋n⦌).symm (Finsupp.single s x))) =
        Finsupp.single (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s) ((F.δ i) x)) :
    HasCofaceBasis f :=
  hasCofaceBasis_of_linearEquiv (fun n => (e n).restrictScalars B) h0 hδ

/-- Inverse-direction variant of `hasCofaceBasis_of_linearEquiv_restrictScalars`. -/
theorem hasCofaceBasis_of_linearEquiv_restrictScalars_symm {f : F ⟶ D}
    {M : Type u} [AddCommMonoid M]
    {R : SimplexCategory → Type u} [∀ n, Semiring (R n)]
    [∀ n, Module (R n) (F.obj n)] [∀ n, Module (R n) (D.obj n)]
    [∀ n, LinearMap.CompatibleSMul (D.obj n) (F.obj n) B (R n)]
    (e : ∀ n : SimplexCategory, D.obj n ≃ₗ[R n] ((Fin (n.len + 1) →₀ M) →₀ F.obj n))
    (h0 : ∀ (n : SimplexCategory) (x : F.obj n), (f.app n) x = (e n).symm (Finsupp.single 0 x))
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)) (s : Fin (n + 1) →₀ M) (x : F.obj ⦋n⦌),
      (D.δ i) ((e ⦋n⦌).symm (Finsupp.single s x)) =
        (e ⦋n + 1⦌).symm (Finsupp.single
          (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s) ((F.δ i) x))) :
    HasCofaceBasis f :=
  hasCofaceBasis_of_linearEquiv_symm (fun n => (e n).restrictScalars B) h0 hδ

/-- Criterion for `HasCofaceBasis` over `B` via degreewise `B`-linear identifications
`eF n : F.obj n ≃ₗ[B] U n` and `eD n : D.obj n ≃ₗ[B] V n` with fibre modules carrying extra
`R n`-actions (for example fibre rings `U n = R n` with `[Algebra B (R n)]` and
`[IsScalarTower B (R n) (V n)]`). No degeneracy compatibility is required for `eF`, `eD`, or `e`. -/
theorem hasCofaceBasis_of_equiv_restrictScalars {f : F ⟶ D}
    {M : Type u} [AddCommMonoid M]
    {R U V : SimplexCategory → Type u}
    [∀ n, Semiring (R n)]
    [∀ n, AddCommMonoid (U n)] [∀ n, Module B (U n)] [∀ n, Module (R n) (U n)]
    [∀ n, AddCommMonoid (V n)] [∀ n, Module B (V n)] [∀ n, Module (R n) (V n)]
    [∀ n, LinearMap.CompatibleSMul (V n) (U n) B (R n)]
    (eF : ∀ n : SimplexCategory, F.obj n ≃ₗ[B] U n)
    (eD : ∀ n : SimplexCategory, D.obj n ≃ₗ[B] V n)
    (e : ∀ n : SimplexCategory, V n ≃ₗ[R n] ((Fin (n.len + 1) →₀ M) →₀ U n))
    (h0 : ∀ (n : SimplexCategory) (x : F.obj n),
      e n (eD n ((f.app n) x)) = Finsupp.single 0 (eF n x))
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)) (s : Fin (n + 1) →₀ M) (x : U ⦋n⦌),
      e ⦋n + 1⦌ (eD ⦋n + 1⦌ ((D.δ i) ((eD ⦋n⦌).symm ((e ⦋n⦌).symm (Finsupp.single s x))))) =
        Finsupp.single (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s)
          (eF ⦋n + 1⦌ ((F.δ i) ((eF ⦋n⦌).symm x)))) :
    HasCofaceBasis f := by
  refine hasCofaceBasis_of_linearEquiv
    (fun n => finsuppEquivOfCompatibleSMul (eF n) (eD n) (e n)) ?_ ?_
  · intro n x
    exact (finsuppEquivOfCompatibleSMul_eq_single_iff (eF n) (eD n) (e n) _ _ _).mpr (h0 n x)
  · intro n i s x
    rw [finsuppEquivOfCompatibleSMul_symm_single,
      finsuppEquivOfCompatibleSMul_eq_single_iff]
    simpa only [LinearEquiv.symm_apply_apply] using hδ n i s (eF ⦋n⦌ x)

/-- Inverse-direction variant of `hasCofaceBasis_of_equiv_restrictScalars`. -/
theorem hasCofaceBasis_of_equiv_restrictScalars_symm {f : F ⟶ D}
    {M : Type u} [AddCommMonoid M]
    {R U V : SimplexCategory → Type u}
    [∀ n, Semiring (R n)]
    [∀ n, AddCommMonoid (U n)] [∀ n, Module B (U n)] [∀ n, Module (R n) (U n)]
    [∀ n, AddCommMonoid (V n)] [∀ n, Module B (V n)] [∀ n, Module (R n) (V n)]
    [∀ n, LinearMap.CompatibleSMul (V n) (U n) B (R n)]
    (eF : ∀ n : SimplexCategory, F.obj n ≃ₗ[B] U n)
    (eD : ∀ n : SimplexCategory, D.obj n ≃ₗ[B] V n)
    (e : ∀ n : SimplexCategory, V n ≃ₗ[R n] ((Fin (n.len + 1) →₀ M) →₀ U n))
    (h0 : ∀ (n : SimplexCategory) (x : U n),
      eD n ((f.app n) ((eF n).symm x)) = (e n).symm (Finsupp.single 0 x))
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)) (s : Fin (n + 1) →₀ M) (x : U ⦋n⦌),
      eD ⦋n + 1⦌ ((D.δ i) ((eD ⦋n⦌).symm ((e ⦋n⦌).symm (Finsupp.single s x)))) =
        (e ⦋n + 1⦌).symm (Finsupp.single
          (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s)
          (eF ⦋n + 1⦌ ((F.δ i) ((eF ⦋n⦌).symm x))))) :
    HasCofaceBasis f :=
  hasCofaceBasis_of_equiv_restrictScalars eF eD e
    (fun n x => by
      have hx := h0 n (eF n x)
      rw [LinearEquiv.symm_apply_apply] at hx
      exact (e n).eq_symm_apply.mp hx)
    (fun n i s x => (e ⦋n + 1⦌).eq_symm_apply.mp (hδ n i s x))

/-- Criterion for `HasCofaceBasis` over `B` from degreewise `R n`-module bases `b n` of fibre
modules `V n`, identified `B`-linearly with `F.obj n` and `D.obj n`. Matches
`rootBasisCurry` and `map_smul_rootBasisCurry_of_injective` in `Sec5_RootBasis`. -/
theorem hasCofaceBasis_of_basis {f : F ⟶ D}
    {M : Type u} [AddCommMonoid M]
    {R V : SimplexCategory → Type u}
    [∀ n, Semiring (R n)] [∀ n, Algebra B (R n)]
    [∀ n, AddCommMonoid (V n)] [∀ n, Module B (V n)] [∀ n, Module (R n) (V n)]
    [∀ n, IsScalarTower B (R n) (V n)]
    (eF : ∀ n : SimplexCategory, F.obj n ≃ₗ[B] R n)
    (eD : ∀ n : SimplexCategory, D.obj n ≃ₗ[B] V n)
    (b : ∀ n : SimplexCategory, Module.Basis (Fin (n.len + 1) →₀ M) (R n) (V n))
    (h0 : ∀ (n : SimplexCategory) (r : R n),
      eD n ((f.app n) ((eF n).symm r)) = r • b n 0)
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)) (s : Fin (n + 1) →₀ M) (r : R ⦋n⦌),
      eD ⦋n + 1⦌ ((D.δ i) ((eD ⦋n⦌).symm (r • b ⦋n⦌ s))) =
        eF ⦋n + 1⦌ ((F.δ i) ((eF ⦋n⦌).symm r)) •
          b ⦋n + 1⦌ (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s)) :
    HasCofaceBasis f :=
  hasCofaceBasis_of_equiv_restrictScalars_symm eF eD (fun n => (b n).repr)
    (fun n r => by rw [(b n).repr_symm_single, h0 n r])
    (fun n i s r => by
      rw [(b ⦋n⦌).repr_symm_single, (b ⦋n + 1⦌).repr_symm_single, hδ n i s r])

end Criteria

section TransportHelpers

private def isColimitCofan_comp_iso {C : Type*} [Category C] {ι : Type*}
    {X X' Y Y' : C} {g : ι → (X ⟶ Y)}
    (col : IsColimit (Cofan.mk (f := fun _ : ι => X) Y g))
    (eX : X' ≅ X) (eY : Y ≅ Y') :
    IsColimit (Cofan.mk (f := fun _ : ι => X') Y' fun s => eX.hom ≫ g s ≫ eY.hom) where
  desc c := eY.inv ≫ col.desc (Cofan.mk c.pt fun s => eX.inv ≫ c.ι.app ⟨s⟩)
  fac c j := by
    rcases j with ⟨s⟩
    change (eX.hom ≫ g s ≫ eY.hom) ≫ eY.inv ≫
      col.desc (Cofan.mk c.pt fun t => eX.inv ≫ c.ι.app ⟨t⟩) = c.ι.app ⟨s⟩
    rw [Category.assoc, Category.assoc, eY.hom_inv_id_assoc]
    have hfac := col.fac (Cofan.mk c.pt fun t => eX.inv ≫ c.ι.app ⟨t⟩) ⟨s⟩
    change g s ≫ col.desc (Cofan.mk c.pt fun t => eX.inv ≫ c.ι.app ⟨t⟩) =
      eX.inv ≫ c.ι.app ⟨s⟩ at hfac
    rw [hfac, eX.hom_inv_id_assoc]
  uniq c m hm := by
    rw [Iso.eq_inv_comp]
    apply col.uniq (Cofan.mk c.pt fun t => eX.inv ≫ c.ι.app ⟨t⟩) (eY.hom ≫ m)
    rintro ⟨s⟩
    change g s ≫ eY.hom ≫ m = eX.inv ≫ c.ι.app ⟨s⟩
    rw [Iso.eq_inv_comp]
    have hs := hm ⟨s⟩
    change (eX.hom ≫ g s ≫ eY.hom) ≫ m = c.ι.app ⟨s⟩ at hs
    simpa only [Category.assoc] using hs

private def isColimitCofan_of_preserves {C D : Type*} [Category C] [Category D]
    {ι : Type*} {X Y : C} {g : ι → (X ⟶ Y)}
    (G : C ⥤ D) [PreservesColimit (Discrete.functor fun _ : ι => X) G]
    (col : IsColimit (Cofan.mk (f := fun _ : ι => X) Y g)) :
    IsColimit (Cofan.mk (f := fun _ : ι => G.obj X) (G.obj Y) fun s => G.map (g s)) := by
  have hpres : IsColimit (G.mapCocone (Cofan.mk (f := fun _ : ι => X) Y g)) :=
    isColimitOfPreserves G col
  let α : (Discrete.functor fun _ : ι => G.obj X) ≅
      (Discrete.functor fun _ : ι => X) ⋙ G :=
    Discrete.natIso fun _ => Iso.refl _
  refine IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv α _).symm hpres) ?_
  exact Cocone.ext (Iso.refl _) fun j => by
    change (𝟙 (G.obj X) ≫ G.map (g j.as)) ≫ 𝟙 (G.obj Y) = G.map (g j.as)
    rw [Category.id_comp, Category.comp_id]

end TransportHelpers

section Transport

variable {B : Type u} [CommRing B]
variable {F F' D D' : CosimplicialObject (ModuleCat.{u} B)}

/-- Build a natural isomorphism of cosimplicial `B`-modules from degreewise `B`-linear
equivalences commuting with all cosimplicial maps. -/
def cosimplicialIsoOfLinearEquiv
    (e : ∀ n : SimplexCategory, F.obj n ≃ₗ[B] F'.obj n)
    (h : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (x : F.obj m),
      e n ((F.map θ) x) = (F'.map θ) (e m x)) :
    F ≅ F' :=
  NatIso.ofComponents (fun n => (e n).toModuleIso) fun {m n} θ => by
    apply ModuleCat.hom_ext
    ext x
    exact h θ x

theorem cosimplicialIsoOfLinearEquiv_hom_apply
    (e : ∀ n : SimplexCategory, F.obj n ≃ₗ[B] F'.obj n)
    (h : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (x : F.obj m),
      e n ((F.map θ) x) = (F'.map θ) (e m x))
    (n : SimplexCategory) (x : F.obj n) :
    ((cosimplicialIsoOfLinearEquiv e h).hom.app n) x = e n x := by
  rfl

theorem cosimplicialIsoOfLinearEquiv_inv_apply
    (e : ∀ n : SimplexCategory, F.obj n ≃ₗ[B] F'.obj n)
    (h : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (x : F.obj m),
      e n ((F.map θ) x) = (F'.map θ) (e m x))
    (n : SimplexCategory) (y : F'.obj n) :
    ((cosimplicialIsoOfLinearEquiv e h).inv.app n) y = (e n).symm y := by
  rfl

/-- The identity morphism admits a coface basis (indexed by the trivial monoid `PUnit`). -/
theorem HasCofaceBasis.id (F : CosimplicialObject (ModuleCat.{u} B)) :
    HasCofaceBasis (𝟙 F) := by
  refine ⟨PUnit.{u + 1}, inferInstance, fun n _ => 𝟙 (F.obj n), fun n => ⟨?_⟩,
    fun _ => rfl, fun n i s => by rw [Category.id_comp, Category.comp_id]⟩
  exact
    { desc := fun c => c.ι.app ⟨0⟩
      fac := fun c j => by
        rcases j with ⟨s⟩
        change 𝟙 (F.obj n) ≫ c.ι.app ⟨0⟩ = c.ι.app ⟨s⟩
        rw [Category.id_comp, Subsingleton.elim (0 : Fin (n.len + 1) →₀ PUnit.{u + 1}) s]
      uniq := fun c m hm => by
        have h0 := hm ⟨0⟩
        change 𝟙 (F.obj n) ≫ m = c.ι.app ⟨0⟩ at h0
        rwa [Category.id_comp] at h0 }

/-- Transport `HasCofaceBasis` along degreewise isomorphisms commuting with `f` and cofaces
(without requiring compatibility with codegeneracies). -/
theorem HasCofaceBasis.of_cofaceIso {f : F ⟶ D} {f' : F' ⟶ D'}
    (eF : ∀ n : SimplexCategory, F.obj n ≅ F'.obj n)
    (eD : ∀ n : SimplexCategory, D.obj n ≅ D'.obj n)
    (hf : ∀ n : SimplexCategory, f.app n ≫ (eD n).hom = (eF n).hom ≫ f'.app n)
    (hFδ : ∀ (n : ℕ) (i : Fin (n + 2)),
      F.δ i ≫ (eF ⦋n + 1⦌).hom = (eF ⦋n⦌).hom ≫ F'.δ i)
    (hDδ : ∀ (n : ℕ) (i : Fin (n + 2)),
      D.δ i ≫ (eD ⦋n + 1⦌).hom = (eD ⦋n⦌).hom ≫ D'.δ i)
    (hb : HasCofaceBasis f) :
    HasCofaceBasis f' := by
  obtain ⟨M, _, ι, hcol, h0, hδ⟩ := hb
  refine ⟨M, inferInstance, fun n s => (eF n).inv ≫ ι n s ≫ (eD n).hom,
    fun n => ⟨isColimitCofan_comp_iso (hcol n).some (eF n).symm (eD n)⟩, ?_, ?_⟩
  · intro n
    dsimp only
    rw [← h0 n, hf n, Iso.inv_hom_id_assoc]
  · intro n i s
    have hFδ' : (eF ⦋n⦌).inv ≫ F.δ i = F'.δ i ≫ (eF ⦋n + 1⦌).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hFδ n i, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    calc
      ((eF ⦋n⦌).inv ≫ ι ⦋n⦌ s ≫ (eD ⦋n⦌).hom) ≫ D'.δ i
          = (eF ⦋n⦌).inv ≫ ι ⦋n⦌ s ≫ (eD ⦋n⦌).hom ≫ D'.δ i := by
            simp only [Category.assoc]
      _ = (eF ⦋n⦌).inv ≫ (ι ⦋n⦌ s ≫ D.δ i) ≫ (eD ⦋n + 1⦌).hom := by
            rw [← hDδ n i]; simp only [Category.assoc]
      _ = ((eF ⦋n⦌).inv ≫ F.δ i) ≫
            ι ⦋n + 1⦌ (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s) ≫
            (eD ⦋n + 1⦌).hom := by
            rw [hδ n i s]; simp only [Category.assoc]
      _ = F'.δ i ≫ (eF ⦋n + 1⦌).inv ≫
            ι ⦋n + 1⦌ (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s) ≫
            (eD ⦋n + 1⦌).hom := by
            rw [hFδ', Category.assoc]

/-- Equivalence form of `HasCofaceBasis.of_cofaceIso`. -/
theorem HasCofaceBasis.cofaceIso_iff {f : F ⟶ D} {f' : F' ⟶ D'}
    (eF : ∀ n : SimplexCategory, F.obj n ≅ F'.obj n)
    (eD : ∀ n : SimplexCategory, D.obj n ≅ D'.obj n)
    (hf : ∀ n : SimplexCategory, f.app n ≫ (eD n).hom = (eF n).hom ≫ f'.app n)
    (hFδ : ∀ (n : ℕ) (i : Fin (n + 2)),
      F.δ i ≫ (eF ⦋n + 1⦌).hom = (eF ⦋n⦌).hom ≫ F'.δ i)
    (hDδ : ∀ (n : ℕ) (i : Fin (n + 2)),
      D.δ i ≫ (eD ⦋n + 1⦌).hom = (eD ⦋n⦌).hom ≫ D'.δ i) :
    HasCofaceBasis f ↔ HasCofaceBasis f' := by
  refine ⟨HasCofaceBasis.of_cofaceIso eF eD hf hFδ hDδ,
    HasCofaceBasis.of_cofaceIso (fun n => (eF n).symm) (fun n => (eD n).symm) ?_ ?_ ?_⟩
  · intro n
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hf n,
      Iso.inv_hom_id_assoc]
  · intro n i
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hFδ n i,
      Iso.inv_hom_id_assoc]
  · intro n i
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hDδ n i,
      Iso.inv_hom_id_assoc]

/-- Transport `HasCofaceBasis` across a commuting square with natural isomorphisms on both
source and target diagrams. -/
theorem HasCofaceBasis.of_iso {f : F ⟶ D} {f' : F' ⟶ D'}
    (eF : F ≅ F') (eD : D ≅ D') (h : f ≫ eD.hom = eF.hom ≫ f') (hb : HasCofaceBasis f) :
    HasCofaceBasis f' :=
  hb.of_cofaceIso (fun n => eF.app n) (fun n => eD.app n)
    (fun n => NatTrans.congr_app h n)
    (fun _ i => eF.hom.naturality (SimplexCategory.δ i))
    (fun _ i => eD.hom.naturality (SimplexCategory.δ i))

/-- Equivalence of `HasCofaceBasis` across a commuting square of natural isomorphisms. -/
theorem HasCofaceBasis.iso_iff {f : F ⟶ D} {f' : F' ⟶ D'}
    (eF : F ≅ F') (eD : D ≅ D') (h : f ≫ eD.hom = eF.hom ≫ f') :
    HasCofaceBasis f ↔ HasCofaceBasis f' :=
  ⟨HasCofaceBasis.of_iso eF eD h,
    HasCofaceBasis.of_iso eF.symm eD.symm (by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h,
        Iso.inv_hom_id_assoc])⟩

/-- Precomposing with a natural isomorphism preserves `HasCofaceBasis`. -/
theorem HasCofaceBasis.comp_iso_left (e : F' ≅ F) {f : F ⟶ D} (hb : HasCofaceBasis f) :
    HasCofaceBasis (e.hom ≫ f) :=
  hb.of_iso e.symm (Iso.refl D) (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom,
    Iso.inv_hom_id_assoc])

/-- Postcomposing with a natural isomorphism preserves `HasCofaceBasis`. -/
theorem HasCofaceBasis.comp_iso_right {f : F ⟶ D} (hb : HasCofaceBasis f) (e : D ≅ D') :
    HasCofaceBasis (f ≫ e.hom) :=
  hb.of_iso (Iso.refl F) e (by rw [Iso.refl_hom, Category.id_comp])

/-- Precomposing with an isomorphism preserves `HasCofaceBasis`. -/
theorem HasCofaceBasis.comp_isIso_left {g : F' ⟶ F} [IsIso g] {f : F ⟶ D}
    (hb : HasCofaceBasis f) : HasCofaceBasis (g ≫ f) :=
  hb.comp_iso_left (asIso g)

/-- Postcomposing with an isomorphism preserves `HasCofaceBasis`. -/
theorem HasCofaceBasis.comp_isIso_right {f : F ⟶ D} (hb : HasCofaceBasis f)
    {g : D ⟶ D'} [IsIso g] : HasCofaceBasis (f ≫ g) :=
  hb.comp_iso_right (asIso g)

/-- Any isomorphism of cosimplicial `B`-modules admits a coface basis. -/
theorem HasCofaceBasis.of_isIso {f : F ⟶ D} [IsIso f] : HasCofaceBasis f := by
  simpa only [Category.id_comp] using (HasCofaceBasis.id F).comp_isIso_right (g := f)

/-- Every map admitting a coface basis trivially admits a coface factorization. -/
theorem HasCofaceBasis.toFactorization {f : F ⟶ D} (hb : HasCofaceBasis f) :
    HasCofaceFactorization f :=
  ⟨D, f, 𝟙 D, 𝟙 D, hb, HasCofaceBasis.id D, Category.comp_id _, Category.comp_id _⟩

/-- Precomposing with a natural isomorphism preserves `HasCofaceFactorization`. -/
theorem HasCofaceFactorization.comp_iso_left (e : F' ≅ F) {f : F ⟶ D}
    (hf : HasCofaceFactorization f) : HasCofaceFactorization (e.hom ≫ f) := by
  obtain ⟨L, j, s, q, hj, hs, hr, hq⟩ := hf
  exact ⟨L, e.hom ≫ j, s, q, hj.comp_iso_left e, hs, hr, by rw [Category.assoc, hq]⟩

/-- Postcomposing with a natural isomorphism preserves `HasCofaceFactorization`. -/
theorem HasCofaceFactorization.comp_iso_right {f : F ⟶ D}
    (hf : HasCofaceFactorization f) (e : D ≅ D') : HasCofaceFactorization (f ≫ e.hom) := by
  obtain ⟨L, j, s, q, hj, hs, hr, hq⟩ := hf
  exact ⟨L, j, e.inv ≫ s, q ≫ e.hom, hj, hs.comp_iso_left e.symm,
    by rw [Category.assoc, ← Category.assoc s q e.hom, hr, Category.id_comp, e.inv_hom_id],
    by rw [← Category.assoc, hq]⟩

/-- Precomposing with an isomorphism preserves `HasCofaceFactorization`. -/
theorem HasCofaceFactorization.comp_isIso_left {g : F' ⟶ F} [IsIso g] {f : F ⟶ D}
    (hf : HasCofaceFactorization f) : HasCofaceFactorization (g ≫ f) :=
  hf.comp_iso_left (asIso g)

/-- Postcomposing with an isomorphism preserves `HasCofaceFactorization`. -/
theorem HasCofaceFactorization.comp_isIso_right {f : F ⟶ D}
    (hf : HasCofaceFactorization f) {g : D ⟶ D'} [IsIso g] : HasCofaceFactorization (f ≫ g) :=
  hf.comp_iso_right (asIso g)

/-- Transport `HasCofaceFactorization` across a commuting square of natural isomorphisms. -/
theorem HasCofaceFactorization.of_iso {f : F ⟶ D} {f' : F' ⟶ D'}
    (eF : F ≅ F') (eD : D ≅ D') (h : f ≫ eD.hom = eF.hom ≫ f')
    (hf : HasCofaceFactorization f) : HasCofaceFactorization f' := by
  have heq : f' = eF.inv ≫ f ≫ eD.hom := by
    rw [h, Iso.inv_hom_id_assoc]
  rw [heq]
  exact (hf.comp_iso_right eD).comp_iso_left eF.symm

/-- Equivalence of `HasCofaceFactorization` across a commuting square of natural isomorphisms. -/
theorem HasCofaceFactorization.iso_iff {f : F ⟶ D} {f' : F' ⟶ D'}
    (eF : F ≅ F') (eD : D ≅ D') (h : f ≫ eD.hom = eF.hom ≫ f') :
    HasCofaceFactorization f ↔ HasCofaceFactorization f' :=
  ⟨HasCofaceFactorization.of_iso eF eD h,
    HasCofaceFactorization.of_iso eF.symm eD.symm (by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h,
        Iso.inv_hom_id_assoc])⟩

/-- Construct `HasCofaceFactorization` when the two intermediate models `U` and `L` are linked by
a natural isomorphism `e : U ≅ L`. -/
theorem HasCofaceFactorization.of_iso_middle {f : F ⟶ D}
    {U L : CosimplicialObject (ModuleCat.{u} B)}
    (j : F ⟶ U) (e : U ≅ L) (s : D ⟶ L) (q : L ⟶ D)
    (hj : HasCofaceBasis j) (hs : HasCofaceBasis s)
    (hr : s ≫ q = 𝟙 D) (hf : j ≫ e.hom ≫ q = f) :
    HasCofaceFactorization f :=
  ⟨L, j ≫ e.hom, s, q, hj.comp_iso_right e, hs, hr, by rw [Category.assoc, hf]⟩

/-- Construct `HasCofaceFactorization` on `f : F ⟶ D` from a factorization on isomorphic diagrams
`F ≅ F'` and `D ≅ D'` with an intermediate natural isomorphism `U ≅ L`. -/
theorem HasCofaceFactorization.of_square {f : F ⟶ D}
    {U L : CosimplicialObject (ModuleCat.{u} B)}
    (eF : F ≅ F') (eD : D ≅ D')
    (j : F' ⟶ U) (e : U ≅ L) (s : D' ⟶ L) (q : L ⟶ D')
    (hj : HasCofaceBasis j) (hs : HasCofaceBasis s)
    (hr : s ≫ q = 𝟙 D') (hsq : f ≫ eD.hom = eF.hom ≫ j ≫ e.hom ≫ q) :
    HasCofaceFactorization f :=
  (HasCofaceFactorization.of_iso_middle j e s q hj hs hr rfl).of_iso eF.symm eD.symm (by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hsq,
      Iso.inv_hom_id_assoc])

end Transport

section ScalarRestriction

variable {B S : Type u} [CommRing B] [CommRing S]

/-- Any functor `ModuleCat S ⥤ ModuleCat B` preserving small coproducts preserves
`HasCofaceBasis`. -/
theorem HasCofaceBasis.whiskerRight (G : ModuleCat.{u} S ⥤ ModuleCat.{u} B)
    [∀ (J : Type u) (K : Discrete J ⥤ ModuleCat.{u} S), PreservesColimit K G]
    {F D : CosimplicialObject (ModuleCat.{u} S)} {f : F ⟶ D}
    (hb : HasCofaceBasis f) :
    HasCofaceBasis (Functor.whiskerRight f G) := by
  obtain ⟨M, _, ι, hcol, h0, hδ⟩ := hb
  refine ⟨M, inferInstance, fun n s => G.map (ι n s),
    fun n => ⟨isColimitCofan_of_preserves G (hcol n).some⟩, ?_, ?_⟩
  · intro n
    exact congrArg G.map (h0 n)
  · intro n i s
    change G.map (ι ⦋n⦌ s) ≫ G.map (D.δ i) =
      G.map (F.δ i) ≫ G.map (ι ⦋n + 1⦌ (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s))
    rw [← G.map_comp, ← G.map_comp, hδ n i s]

/-- Any functor `ModuleCat S ⥤ ModuleCat B` preserving small coproducts preserves
`HasCofaceFactorization`. -/
theorem HasCofaceFactorization.whiskerRight (G : ModuleCat.{u} S ⥤ ModuleCat.{u} B)
    [∀ (J : Type u) (K : Discrete J ⥤ ModuleCat.{u} S), PreservesColimit K G]
    {F D : CosimplicialObject (ModuleCat.{u} S)} {f : F ⟶ D}
    (hf : HasCofaceFactorization f) :
    HasCofaceFactorization (Functor.whiskerRight f G) := by
  obtain ⟨L, j, s, q, hj, hs, hr, hq⟩ := hf
  exact ⟨L ⋙ G, Functor.whiskerRight j G, Functor.whiskerRight s G, Functor.whiskerRight q G,
    hj.whiskerRight G, hs.whiskerRight G,
    by rw [← Functor.whiskerRight_comp, hr]; exact NatTrans.ext (funext fun n => G.map_id _),
    by rw [← Functor.whiskerRight_comp, hq]⟩

/-- Global restriction of scalars along `φ : B →+* S` preserves `HasCofaceBasis`. -/
theorem HasCofaceBasis.restrictScalars (φ : B →+* S)
    {F D : CosimplicialObject (ModuleCat.{u} S)} {f : F ⟶ D}
    (hb : HasCofaceBasis f) :
    HasCofaceBasis (Functor.whiskerRight f (ModuleCat.restrictScalars.{u} φ)) :=
  hb.whiskerRight (ModuleCat.restrictScalars.{u} φ)

/-- Global restriction of scalars along `φ : B →+* S` preserves `HasCofaceFactorization`. -/
theorem HasCofaceFactorization.restrictScalars (φ : B →+* S)
    {F D : CosimplicialObject (ModuleCat.{u} S)} {f : F ⟶ D}
    (hf : HasCofaceFactorization f) :
    HasCofaceFactorization (Functor.whiskerRight f (ModuleCat.restrictScalars.{u} φ)) :=
  hf.whiskerRight (ModuleCat.restrictScalars.{u} φ)

end ScalarRestriction

end Masullo.ADIV.PrimeComparison
