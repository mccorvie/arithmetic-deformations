module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Classical.ArtinSchreier.Affine
public import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The characteristic-p calculation in the finite fixed-point model

The unconditional Artin–Schreier comparison is `ArtinSchreier.affineIso`,
with the termwise lift in `ArtinSchreier.affineUliftIso`. Here we relate
it to `finiteFixedPoints` whenever the derived reduction, with its
endomorphism, has been identified with the characteristic-p ring.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ArtinSchreier

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedCategory
open Stacks.ArtinSchreier

attribute [local instance] HasDerivedCategory.standard

universe u

private def liftIso {K L : CochainComplex AddCommGrpCat.{u} ℤ} (e : Q.obj K ≅ Q.obj L) :
    let V := AddCommGrpCat.uliftFunctor.{u+1,u}
    Q.obj ((V.mapHomologicalComplex _).obj K) ≅ Q.obj ((V.mapHomologicalComplex _).obj L) := by
  intro V
  exact (V.mapDerivedCategoryFactors.app K).symm ≪≫ V.mapDerivedCategory.mapIso e ≪≫
    V.mapDerivedCategoryFactors.app L

variable (R : Type u) [CommRing R] {p : ℕ}

local notation "X" => Spec (CommRingCat.of R)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. For the mod p fixed-point complex it
suffices to identify the derived reduction with the characteristic-p
ring in degree zero, compatibly with Frobenius. The étale side here
is still the affine in characteristic p. -/
def affineFiniteFixedPointsIso (hp : p.Prime) (hR : (p : R) = 0)
    (K : CochainComplex AddCommGrpCat.{u} ℤ) (φ : K ⟶ K)
    (e : Q.obj (CochainComplex.mappingCone (p • 𝟙 K)) ≅
      Q.obj ((CochainComplex.singleFunctor _ 0).obj (AddCommGrpCat.of R)))
    (he : let t := p • 𝟙 K
          Q.map (CochainComplex.mappingCone.map t t φ φ (by simp [t])) ≫ e.hom =
            e.hom ≫ Q.map ((CochainComplex.singleFunctor _ 0).map
              (AddCommGrpCat.ofHom (frobeniusRingHom R hp hR).toAddMonoidHom)))
    (I : InjectiveResolution ((constantSheaf (Scheme.smallEtaleTopology X)
      AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod p)))))
    (U : (X).Etale) (hU : IsTerminal U) :
    let sections := sheafToPresheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u+1} ⋙
      (evaluation _ _).obj (op U)
    Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat) ≅ Q.obj
      ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _).obj
        (finiteFixedPoints K φ p)) := by
  let t := p • 𝟙 K
  let f := CochainComplex.mappingCone.map t t φ φ (by simp [t])
  let F := (CochainComplex.singleFunctor _ 0).map
    (AddCommGrpCat.ofHom (frobeniusRingHom R hp hR).toAddMonoidHom)
  have a := affineUliftIso R hp hR I U hU
  have hf : (CochainComplex.singleFunctor _ 0).map (oneSubFrobenius R hp hR) = 𝟙 _ - F := by
    rw [oneSubFrobenius, Functor.map_sub, CategoryTheory.Functor.map_id]
  rw [hf] at a
  exact a ≪≫ liftIso (fixedPointsIso f F e he).symm

section Reduction

open CochainComplex

private theorem single_shortExact {A B : AddCommGrpCat.{u}} (π : A ⟶ B)
    (w : (p • 𝟙 A) ≫ π = 0) (h : (ShortComplex.mk _ _ w).ShortExact)
    (E : AddCommGrpCat.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℤ)
    [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (w' : (p • 𝟙 (E.obj A)) ≫ E.map π = 0) :
    (ShortComplex.mk _ _ w').ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (h.map_of_exact E)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, ShortComplex.map_f,
      Functor.map_nsmul, CategoryTheory.Functor.map_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, ShortComplex.map_g]

private theorem reduction_shortExact {A : Type u} [CommRing A] (π : A →+* R)
    (hpA : Function.Injective fun x : A => (p : A) * x)
    (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {(p : A)})
    (w : (p • 𝟙 (AddCommGrpCat.of A)) ≫ AddCommGrpCat.ofHom π.toAddMonoidHom = 0) :
    (ShortComplex.mk _ _ w).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ((AddCommGrpCat.mono_iff_injective _).mpr ?_)
    ((AddCommGrpCat.epi_iff_surjective _).mpr hs)
  · rw [ShortComplex.ab_exact_iff]
    intro x hx
    have hx' : x ∈ Ideal.span {(p : A)} := hk ▸ (RingHom.mem_ker.mpr hx : x ∈ RingHom.ker π)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx'
    refine ⟨y, ?_⟩
    change p • y = (x : A)
    exact (nsmul_eq_mul p y).trans hy.symm
  · intro x y h
    change p • (x : A) = p • (y : A) at h
    rw [nsmul_eq_mul, nsmul_eq_mul] at h
    exact hpA h

/-- For a p-torsion-free lift of the ring with a Frobenius lift, the
canonical projection of the inner cone to the quotient identifies the
mod p fixed points with the étale complex. -/
def affineIsoOfFrobeniusLift (hp : p.Prime) (hR : (p : R) = 0)
    {A : Type u} [CommRing A] (π : A →+* R) (φ : A →+* A)
    (hpA : Function.Injective fun x : A => (p : A) * x)
    (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {(p : A)})
    (hφ : ∀ x, π (φ x) = π x ^ p)
    (I : InjectiveResolution ((constantSheaf (Scheme.smallEtaleTopology X)
      AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod p)))))
    (U : (X).Etale) (hU : IsTerminal U) :
    let sections := sheafToPresheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u+1} ⋙
      (evaluation _ _).obj (op U)
    let K := (CochainComplex.singleFunctor _ 0).obj (AddCommGrpCat.of A)
    let f := (CochainComplex.singleFunctor _ 0).map (AddCommGrpCat.ofHom φ.toAddMonoidHom)
    Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat) ≅ Q.obj
      ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _).obj
        (finiteFixedPoints K f p)) := by
  intro sections K f
  let E := CochainComplex.singleFunctor AddCommGrpCat.{u} 0
  let q := AddCommGrpCat.ofHom π.toAddMonoidHom
  let F := AddCommGrpCat.ofHom (frobeniusRingHom R hp hR).toAddMonoidHom
  have hw : (p • 𝟙 (AddCommGrpCat.of A)) ≫ q = 0 := by
    ext x
    change π (p • (x : A)) = 0
    rw [nsmul_eq_mul, map_mul, map_natCast, hR, zero_mul]
  have hw' : (p • 𝟙 K) ≫ E.map q = 0 := by
    simpa only [Functor.map_comp, Functor.map_nsmul, CategoryTheory.Functor.map_id,
      Functor.map_zero] using congrArg E.map hw
  let S := ShortComplex.mk _ _ hw'
  have hS : S.ShortExact :=
    single_shortExact q hw (reduction_shortExact R π hpA hs hk hw) E hw'
  let m : S ⟶ S := ShortComplex.homMk f f (E.map F)
    (by simp [S]) (by
      have h : AddCommGrpCat.ofHom φ.toAddMonoidHom ≫ q = q ≫ F := by
        ext x
        exact hφ x
      exact (E.map_comp _ _).symm.trans ((congrArg E.map h).trans (E.map_comp _ _)))
  have := mappingCone.quasiIso_descShortComplex hS
  let e := asIso (Q.map (mappingCone.descShortComplex S))
  refine affineFiniteFixedPointsIso R hp hR K f e ?_ I U hU
  exact (Q.map_comp _ _).symm.trans
    ((congrArg Q.map (mappingCone.descShortComplex_naturality m)).trans (Q.map_comp _ _))

end Reduction

section Witt

variable [Fact p.Prime] [CharP R p] [PerfectRing R p]

private theorem witt_injective :
    Function.Injective fun x : WittVector p R => (p : WittVector p R) * x := by
  intro x y h
  apply sub_eq_zero.mp
  apply WittVector.eq_zero_of_p_mul_eq_zero
  rw [mul_comm, mul_sub]
  exact sub_eq_zero.mpr h

/-- Paper: Complete Example II.3.8.4.2, p. 211. For a perfect characteristic-p ring
the mod p fixed points of Witt Frobenius on its Witt vectors compute
the étale complex. Reduction is given by the zeroth Witt coefficient. -/
def affineWittIso
    (I : InjectiveResolution ((constantSheaf (Scheme.smallEtaleTopology X)
      AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod p)))))
    (U : (X).Etale) (hU : IsTerminal U) :
    let sections := sheafToPresheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u+1} ⋙
      (evaluation _ _).obj (op U)
    let K := (CochainComplex.singleFunctor _ 0).obj (AddCommGrpCat.of (WittVector p R))
    let f := (CochainComplex.singleFunctor _ 0).map (AddCommGrpCat.ofHom
      (WittVector.frobenius (p := p) (R := R)).toAddMonoidHom)
    Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat) ≅ Q.obj
      ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _).obj
        (finiteFixedPoints K f p)) :=
  affineIsoOfFrobeniusLift R (Fact.out : p.Prime) (CharP.cast_eq_zero R p)
    WittVector.constantCoeff WittVector.frobenius (witt_injective R)
    (WittVector.constantCoeff_surjective p) WittVector.ker_constantCoeff
    (fun x => WittVector.coeff_frobenius_charP p x 0) I U hU

end Witt

end Masullo.ADIV.PrimeComparison.ArtinSchreier
