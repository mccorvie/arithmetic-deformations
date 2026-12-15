module

public import Masullo.PartI.Chapter3.HodgeTate.DecalageAndBockstein
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein

/-! Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5596–5618,
5646–5660). Compare ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`,
lines 2906–2920, 2951–2958, 3062–3084).

For the passage from the original envelope to an enlargement at prime powers,
the map over the base ring preserves the divided differential. Its specialization
only needs to induce isomorphisms on cohomology. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory HomologicalComplex
open scoped TensorProduct ChangeOfRings

variable {R k : Type} [CommRing R] [CommRing k] (t : R)
    {K L : CochainComplex (ModuleCat.{0} R) ℤ}

local notation "G[" f "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ))

/-- A cochain map sends a lift of a cocycle modulo `t` to another such lift. -/
theorem map_mem_decalageCycles (u : K ⟶ L) (i : ℤ) (x : decalageCycles t K i) :
    u.f i x.val ∈ decalageCycles t L i := by
  obtain ⟨y, hy⟩ := (mem_decalageCycles_iff t K i x.val).mp x.property
  refine (mem_decalageCycles_iff t L i _).mpr ⟨(u.f (i + 1)).hom y, ?_⟩
  rw [← map_smul, hy]
  exact (ConcreteCategory.congr_hom (u.comm i (i + 1)) x.val).symm

namespace PrimeBockstein

section Representatives

private def onCycles (u : K ⟶ L) (i : ℤ) :
    decalageCycles t K i →ₗ[R] decalageCycles t L i :=
  (u.f i).hom.restrict fun x hx => map_mem_decalageCycles t u i ⟨x, hx⟩

private theorem onRel (u : K ⟶ L) (i : ℤ) :
    bocksteinRel t K i ≤ (bocksteinRel t L i).comap (onCycles t u i) := by
  let B (M : CochainComplex (ModuleCat.{0} R) ℤ) :=
    LinearMap.range (LinearMap.lsmul R (M.X i) t) ⊔ ⨆ j : ℤ, LinearMap.range (M.d j i).hom
  suffices h : B K ≤ (B L).comap (u.f i).hom from fun _ hx => h hx
  refine sup_le ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨z, rfl⟩
    exact Submodule.mem_sup_left ⟨(u.f i).hom z, (map_smul (u.f i).hom t z).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j
      ⟨(u.f j).hom z, ConcreteCategory.congr_hom (u.comm j i) z⟩)

/-- Regularity in the target makes the two lifts of the divided differential equal. -/
private theorem onCycles_d (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (u : K ⟶ L) (i : ℤ) (x : decalageCycles t K i) :
    decalageD t L hL i (onCycles t u i x) = onCycles t u (i + 1) (decalageD t K hK i x) := by
  apply Subtype.ext
  apply hL (i + 1)
  change t • decalageDiv t L hL i (onCycles t u i x) =
    t • (u.f (i + 1)).hom (decalageDiv t K hK i x)
  rw [smul_decalageDiv, ← map_smul, smul_decalageDiv]
  exact ConcreteCategory.congr_hom (u.comm i (i + 1)) x.val

private def onBockstein (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (u : K ⟶ L) :
    bockstein t K hK ⟶ bockstein t L hL where
  f i := ModuleCat.ofHom ((bocksteinRel t K i).mapQ _ (onCycles t u i) (onRel t u i))
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [bockstein_d, bockstein_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t K i) q
    exact congrArg (Submodule.Quotient.mk (p := bocksteinRel t L (i + 1)))
      (onCycles_d t hK hL u i x)

end Representatives

section Specialization

/-- Under the two flat specialization isomorphisms the component is the map on
cohomology. It suffices to check the square on the classes of lifted cocycles. -/
private theorem isIso_component (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (f : R →+* k)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* k, g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    (u : K ⟶ L) (hu : QuasiIso (G[f].map u)) (i : ℤ) :
    IsIso ((G[f].map (onBockstein t hK hL u)).f i) := by
  obtain ⟨a, ha⟩ := bockstein_flat_specialization t K hK f hf i
  obtain ⟨b, hb⟩ := bockstein_flat_specialization t L hL f hf i
  let v := G[f].map u
  have : IsIso (homologyMap v i) :=
    (quasiIsoAt_iff_isIso_homologyMap v i).mp (hu.quasiIsoAt i)
  have square : (G[f].map (onBockstein t hK hL u)).f i ≫ b.hom =
      a.hom ≫ homologyMap v i := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t K i) q
    obtain ⟨z, hz, hπ⟩ := ha x
    obtain ⟨w, hw, hπ'⟩ := hb (onCycles t u i x)
    have he : cyclesMap v i z = w := by
      apply (ModuleCat.mono_iff_injective ((G[f].obj L).iCycles i)).mp inferInstance
      refine (ConcreteCategory.congr_hom (cyclesMap_i v i) z).trans ?_
      rw [ModuleCat.comp_apply, hz, hw]
      exact ModuleCat.ExtendScalars.map_tmul f (u.f i) 1 x.val
    have h := ConcreteCategory.congr_hom (homologyπ_naturality v i) z
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, he] at h
    exact hπ'.trans (h.symm.trans (congrArg (homologyMap v i) hπ.symm))
  exact IsIso.of_isIso_fac_right square

end Specialization

end PrimeBockstein

open PrimeBockstein

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 76, lines 5646–5660.
For termwise `t`-regular complexes, a cochain map that becomes a quasi-isomorphism
after extension to a flat algebra over `R/(t)` induces an isomorphism of the
extended Bockstein complexes. -/
def bocksteinIsoOfQuasiIso (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (f : R →+* k)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* k, g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    (u : K ⟶ L) (hu : QuasiIso (G[f].map u)) :
    G[f].obj (bockstein t K hK) ≅ G[f].obj (bockstein t L hL) := by
  let v := G[f].map (onBockstein t hK hL u)
  have : ∀ i, IsIso (v.f i) := isIso_component t hK hL f hf u hu
  have : IsIso v := HomologicalComplex.Hom.isIso_of_components v
  exact asIso v

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), pp. 76–78, lines 5657–5660,
5767–5773. The isomorphism sends `a ⊗ [x]` to `a ⊗ [u x]` in every degree.
Take `y = ⟨u.f i x.val, map_mem_decalageCycles t u i x⟩` or supply a lift
already obtained from the formula for symbols. -/
theorem bocksteinIsoOfQuasiIso_hom_tmul (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (f : R →+* k)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* k, g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    (u : K ⟶ L) (hu : QuasiIso (G[f].map u)) (i : ℤ) (a : k)
    (x : decalageCycles t K i) (y : decalageCycles t L i) (hy : y.val = u.f i x.val) :
    (bocksteinIsoOfQuasiIso t hK hL f hf u hu).hom.f i
        (a ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t K i) x)) =
      a ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t L i) y) := by
  have h : y = onCycles t u i x := Subtype.ext hy
  subst y
  exact ModuleCat.ExtendScalars.map_tmul f ((onBockstein t hK hL u).f i) a
    (Submodule.Quotient.mk x)

end Masullo.ADII.Hab
