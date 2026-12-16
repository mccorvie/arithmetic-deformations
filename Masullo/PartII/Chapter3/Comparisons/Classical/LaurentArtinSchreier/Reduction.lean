module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Localization
public import Masullo.PartII.Chapter3.Comparisons.Classical.ArtinSchreier.Affine
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# A natural map from derived reduction to the cosimplicial quotient

ADIV v1, Theorem 5.5.1, p. 32 (`eq:p-et`, lines 1816–1838).
Complete, II.3.8.4.1, p. 211 (`2:eq:p-etale-affine`, lines 17494–17521).

The chain map is the canonical descent from the scalar cone. We keep
naturality for all ring diagrams separate from the proof that the map
is a quasi-isomorphism for termwise p-torsion-free diagrams.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ArtinSchreier

open CategoryTheory Limits CochainComplex FiniteFixed
open scoped Simplicial

universe u

variable (p : Nat.Primes)

local notation:max "modI" X:arg => Ideal.span {(p.val : X)}

/-- Reduction of rings by the principal ideal (p), including the zero ring. -/
@[expose] def modPrime : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (X ⧸ modI X)
  map {X Y} f := CommRingCat.ofHom
    (Ideal.quotientMap (modI Y) f.hom Ideal.span_natCast_le_comap)
  map_id X := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := modI X) x
    rfl
  map_comp {X Y Z} f g := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := modI X) x
    rfl

/-- Characteristic condition in the form needed by Artin–Schreier. -/
theorem prime_zero (X : CommRingCat.{u}) : (p.val : (modPrime p).obj X) = 0 := by
  change (p.val : X ⧸ modI X) = 0
  rw [← map_natCast (Ideal.Quotient.mk (modI X))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- The absolute p-power Frobenius on the quotient, natural in the ring. -/
@[expose] def absoluteFrobenius : modPrime.{u} p ⟶ modPrime p where
  app X := CommRingCat.ofHom (Stacks.ArtinSchreier.frobeniusRingHom _
    p.property (prime_zero p X))
  naturality X Y f := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact (map_pow ((modPrime p).map f).hom x p.val).symm

/-- Quotient diagram, retaining every simplex operator. -/
@[expose] def reduced :
    CosimplicialObject CommRingCat.{u} ⥤ CosimplicialObject CommRingCat.{u} :=
  (Functor.whiskeringRight _ _ _).obj (modPrime p)

/-- The alternating complex, extended to integer degrees as in `affine_etale`. -/
@[expose] def cochains :
    CosimplicialObject CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℤ :=
  (Functor.whiskeringRight _ _ _).obj
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex _ ⋙ ComplexShape.embeddingUpNat.extendFunctor _

variable (X : CosimplicialObject CommRingCat.{u})

/-- The Frobenius used for the Artin–Schreier differential in every column. -/
@[expose] def power : (reduced p).obj X ⟶ (reduced p).obj X :=
  Functor.whiskerLeft X (absoluteFrobenius p)

/-- Frobenius on the alternating complex of the quotient rings. -/
@[expose] def powerMap : cochains.obj ((reduced p).obj X) ⟶ cochains.obj ((reduced p).obj X) :=
  cochains.map (power p X)

/-- The endomorphism on the alternating complex commutes with every map
of diagrams, without an equivariance assumption in characteristic p. -/
theorem powerMap_naturality {X Y : CosimplicialObject CommRingCat.{u}} (f : X ⟶ Y) :
    powerMap p X ≫ cochains.map ((reduced p).map f) =
      cochains.map ((reduced p).map f) ≫ powerMap p Y := by
  rw [powerMap, powerMap, ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg cochains.map
  exact NatTrans.ext (funext fun a => ((absoluteFrobenius p).naturality (f.app a)).symm)

section Projection

local notation "U" => forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
local notation "Alt" => AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat
local notation "Ext" => ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat

/-- The objectwise quotient map, as a map of cosimplicial rings. -/
@[expose] def quotientMap : X ⟶ (reduced p).obj X where
  app a := CommRingCat.ofHom (Ideal.Quotient.mk (modI (X.obj a)))
  naturality _ _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

private def projNat : (Alt).obj (X ⋙ U) ⟶ (Alt).obj ((reduced p).obj X ⋙ U) :=
  (Alt).map (Functor.whiskerRight (quotientMap p X) U)

private theorem killed_apply (R : CommRingCat.{u}) (x : R) :
    Ideal.Quotient.mk (modI R) (p.val • x) = 0 := by
  rw [nsmul_eq_mul, map_mul, map_natCast]
  have h : (p.val : R ⧸ modI R) = 0 := prime_zero p R
  rw [h, zero_mul]

private theorem kernel_apply (R : CommRingCat.{u}) (x : R)
    (hx : Ideal.Quotient.mk (modI R) x = 0) : ∃ y : R, p.val • y = x := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  exact ⟨y, (nsmul_eq_mul p.val y).trans hy.symm⟩

private theorem mono_apply (R : CommRingCat.{u}) (h : IsLeftRegular (p.val : R))
    (x y : R) (hxy : p.val • x = p.val • y) : x = y := by
  rw [nsmul_eq_mul, nsmul_eq_mul] at hxy
  exact h hxy

private theorem killed : (p.val • 𝟙 _) ≫ projNat p X = 0 := by
  ext n x
  rw [HomologicalComplex.comp_f, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]
  exact killed_apply p (X.obj ⦋n⦌) x

private theorem exactNat (h : ∀ a, IsLeftRegular (p.val : X.obj a)) :
    (ShortComplex.mk _ _ (killed p X)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let R := X.obj ⦋n⦌
  refine ShortComplex.ShortExact.mk' ?_ ((AddCommGrpCat.mono_iff_injective _).mpr ?_)
    ((AddCommGrpCat.epi_iff_surjective _).mpr (Ideal.Quotient.mk_surjective (I := modI R)))
  · rw [ShortComplex.ab_exact_iff]
    intro x hx
    obtain ⟨y, hy⟩ := kernel_apply p R x hx
    refine ⟨y, ?_⟩
    change (p.val • 𝟙 ((Alt).obj (X ⋙ U))).f n y = x
    rw [HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]
    exact hy
  · intro x y hxy
    change (p.val • 𝟙 ((Alt).obj (X ⋙ U))).f n x =
      (p.val • 𝟙 ((Alt).obj (X ⋙ U))).f n y at hxy
    rw [HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f] at hxy
    exact mono_apply p R (h ⦋n⦌) x y hxy

private theorem extend_exact {S : ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ)}
    (hS : S.ShortExact) : (S.map Ext).ShortExact := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    exact ShortComplex.shortExact_of_iso
      (S.mapNatIso (e.extendFunctorCompEvalIso AddCommGrpCat.{u} (i := i) rfl).symm)
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS i)
  · have hz (K : CochainComplex AddCommGrpCat.{u} ℕ) : IsZero ((K.extend e).X j) :=
      K.isZero_extend_X e j (fun i hi => hj ⟨i, hi⟩)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz _))
      ⟨fun _ _ _ => (hz _).eq_of_tgt _ _⟩ ⟨fun _ _ _ => (hz _).eq_of_src _ _⟩

private def projSequence : ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ) :=
  ShortComplex.mk (p.val • 𝟙 (cochains.obj X)) (cochains.map (quotientMap p X)) (by
    have w := congrArg (Ext).map (killed p X)
    simp only [Functor.map_comp, Functor.map_nsmul, CategoryTheory.Functor.map_id,
      Functor.map_zero] at w
    exact w)

private theorem sequence_exact (h : ∀ a, IsLeftRegular (p.val : X.obj a)) :
    (projSequence p X).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (extend_exact (exactNat p X h))
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ (p.val • 𝟙 _) = (Ext).map (p.val • 𝟙 ((Alt).obj (X ⋙ U))) ≫ 𝟙 _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl
  · exact (Category.id_comp ((Ext).map (projNat p X))).trans (Category.comp_id _).symm

/-- Canonical projection from the inner cone, natural for all morphisms
of cosimplicial rings. On the unshifted summand it is termwise reduction. -/
def project : cochains.{u} ⋙ reduction p.val ⟶ reduced p ⋙ cochains where
  app X := mappingCone.descShortComplex (projSequence p X)
  naturality X Y f := by
    let g := cochains.map f
    have h : f ≫ quotientMap p Y = quotientMap p X ≫ (reduced p).map f :=
      NatTrans.ext (funext fun _ => CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
    let m : projSequence p X ⟶ projSequence p Y :=
      ShortComplex.homMk g g (cochains.map ((reduced p).map f))
        (by simp [projSequence])
        ((cochains.map_comp _ _).symm.trans ((congrArg cochains.map h).trans
          (cochains.map_comp _ _)))
    exact mappingCone.descShortComplex_naturality m

/-- The unshifted summand maps by the quotient in every degree. -/
theorem inr_project :
    mappingCone.inr (p.val • 𝟙 (cochains.obj X)) ≫ (project p).app X =
      cochains.map (quotientMap p X) :=
  mappingCone.inr_descShortComplex (projSequence p X)

/-- The shifted summand maps to zero in every degree. -/
theorem inl_project (i j : ℤ) (h : i + (-1) = j) :
    (mappingCone.inl (p.val • 𝟙 (cochains.obj X))).v i j h ≫
      ((project p).app X).f j = 0 :=
  mappingCone.inl_v_descShortComplex_f (projSequence p X) i j h

/-- The comparison to ordinary reduction is a quasi-isomorphism for
termwise p-regular cochains. -/
theorem quasiIso_project (h : ∀ a, IsLeftRegular (p.val : X.obj a)) :
    QuasiIso ((project p).app X) :=
  mappingCone.quasiIso_descShortComplex (sequence_exact p X h)

end Projection

end Masullo.ADIV.PrimeComparison.ArtinSchreier
