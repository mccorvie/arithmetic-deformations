module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Derived
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Layers
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27. Compare the principal Koszul model of
reduction with derived extension of scalars along a regular quotient.
The proof uses the degreewise quotient and K-flat resolution arguments
of §7.3 over an arbitrary pair of coefficient rings. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars
open PrincipalTorsionTower
attribute [local instance] HasDerivedCategory.standard
local notation "upZ" => ComplexShape.up ℤ

variable {A : Type} [CommRing A] (t : A)

section Projection

variable {R : Type} [CommRing R] (π : A →+* R)

/-- The cochain projection to the ordinary extension of scalars. -/
@[expose] def scalarProjection (P : CochainComplex (ModuleCat.{0} A) ℤ) :
    P ⟶ ((ModuleCat.extendScalars π ⋙ ModuleCat.restrictScalars π).mapHomologicalComplex
      upZ).obj P where
  f n := (ModuleCat.extendRestrictScalarsAdj π).unit.app (P.X n)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj π).unit.naturality (P.d i j)).symm

/-- For a principal quotient and a termwise regular complex, ordinary
extension of scalars is the cokernel of multiplication by the generator. -/
theorem scalarProjection_exact (hs : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span {t}) (P : CochainComplex (ModuleCat.{0} A) ℤ)
    (hP : ∀ n, IsSMulRegular (P.X n) t) :
    let q := scalarProjection π P
    ∃ w : (t • 𝟙 P) ≫ q = 0, (ShortComplex.mk (t • 𝟙 P) q w).ShortExact := by
  let q := scalarProjection π P
  have hq (n : ℤ) (x : P.X n) : q.f n x = 0 ↔ ∃ y : P.X n, t • y = x := by
    obtain ⟨e, he⟩ := scalar_quotient π hs (P.X n)
    change (ModuleCat.extendRestrictScalarsAdj π).unit.app (P.X n) x = 0 ↔ _
    rw [← e.injective.eq_iff, map_zero, he, Submodule.Quotient.mk_eq_zero, hk,
      Submodule.ideal_span_singleton_smul]
    exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩⟩
  have w : (t • 𝟙 P) ≫ q = 0 := by
    apply HomologicalComplex.Hom.ext
    exact funext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => (hq n _).mpr ⟨x, rfl⟩)
  refine ⟨w, shortExact_of_degreewise_shortExact _ fun n => ?_⟩
  let s := (ShortComplex.mk (t • 𝟙 P) q w).map (HomologicalComplex.eval _ _ n)
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective s.f).mpr (hP n)) ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (hq n x).mp hx
  · apply (ModuleCat.epi_iff_surjective s.g).mpr
    obtain ⟨e, he⟩ := scalar_quotient π hs (P.X n)
    intro y
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

end Projection

section ChangeRepresentative

variable {C D : CochainComplex (ModuleCat.{0} A) ℤ} (g : C ⟶ D)

private def systemMap : principalComplexSystem A t C ⟶ principalComplexSystem A t D :=
  NatTrans.ofOpSequence
    (fun n => mappingCone.map (t ^ (n+1) • 𝟙 C) (t ^ (n+1) • 𝟙 D) g g
      (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])) (by
        intro n
        simp only [principalComplexSystem, Functor.ofOpSequence_map_homOfLE_succ]
        erw [← mappingCone.map_comp, ← mappingCone.map_comp]
        congr 1
        simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])

private theorem systemMap_iso [IsIso (Q.map g)] :
    IsIso (Functor.whiskerRight (systemMap t g) Q) := by
  have hi (n : ℕᵒᵖ) : IsIso ((Functor.whiskerRight (systemMap t g) Q).app n) := by
    let φ := Q.mapTriangle.map (mappingCone.triangleMap (t ^ (n.unop+1) • 𝟙 C)
      (t ^ (n.unop+1) • 𝟙 D) g g (by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]))
    exact isIso₃_of_isIso₁₂ φ (mappingCone_triangle_distinguished _)
      (mappingCone_triangle_distinguished _) (inferInstanceAs (IsIso (Q.map g)))
      (inferInstanceAs (IsIso (Q.map g)))
  exact NatIso.isIso_of_isIso_app _

/-- The principal tower in the derived category is independent of the
chosen complex representing its argument, compatibly in all precisions. -/
theorem change_representative (K : DerivedCategory (ModuleCat.{0} A)) (e : Q.obj C ≅ K) :
    Nonempty (principalDerivedTensorSystem A t K ≅ principalComplexSystem A t C ⋙ Q) := by
  let i := e ≪≫ (Q.objObjPreimageIso K).symm
  obtain ⟨X, s, hs, f, hf⟩ := right_fac i.hom
  have : IsIso (Q.map f) := by
    rw [show Q.map f = Q.map s ≫ i.hom by rw [hf, IsIso.hom_inv_id_assoc]]
    infer_instance
  have := systemMap_iso t s
  have := systemMap_iso t f
  exact ⟨(asIso (Functor.whiskerRight (systemMap t f) Q)).symm ≪≫
    asIso (Functor.whiskerRight (systemMap t s) Q)⟩

/-- Any object with regular base parameter has a representative on which
the parameter is regular term by term. No boundedness is required. -/
theorem exists_regular_representative (hr : IsRegular t)
    (K : DerivedCategory (ModuleCat.{0} A)) :
    ∃ C : CochainComplex (ModuleCat.{0} A) ℤ, Nonempty (Q.obj C ≅ K) ∧
      ∀ i, IsSMulRegular (C.X i) t := by
  obtain ⟨P, q, _, hp, hq, _⟩ := KFlat.exists_kFlat_resolution (Q.objPreimage K)
  refine ⟨P, ⟨asIso (Q.map q) ≪≫ Q.objObjPreimageIso K⟩, fun i => ?_⟩
  have := hp i
  exact Module.Flat.isSMulRegular_of_isRegular hr

/-- On a termwise regular model the ordinary special fibre comparison
gives the required derived fibre comparison. -/
theorem FibreComparison.of_regular {R : Type} [CommRing R]
    (π : A →+* R) (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {t})
    (h : ∀ i, IsSMulRegular (C.X i) t)
    (K : DerivedCategory (ModuleCat.{0} A)) (L : DerivedCategory (ModuleCat.{0} R))
    (e : Q.obj C ≅ K)
    (u : Q.obj (((ModuleCat.extendScalars π).mapHomologicalComplex (.up ℤ)).obj C) ≅ L) :
    FibreComparison t K L π := by
  obtain ⟨a⟩ := change_representative t K e
  obtain ⟨w, he⟩ := scalarProjection_exact t π hs hk C h
  have := mappingCone.quasiIso_descShortComplex he
  let s := ShortComplex.mk _ _ w
  let U := ModuleCat.restrictScalars.{0,0,0} π
  let E := ModuleCat.extendScalars.{0,0,0} π
  let i : Q.obj (mappingCone (t • 𝟙 C)) ≅
      Q.obj ((U.mapHomologicalComplex (.up ℤ)).obj ((E.mapHomologicalComplex (.up ℤ)).obj C)) :=
    asIso (Q.map (mappingCone.descShortComplex s))
  refine ⟨a.app ⟨0⟩ ≪≫ ?_⟩
  change Q.obj (mappingCone (t ^ (0+1 : ℕ) • 𝟙 C)) ≅ U.mapDerivedCategory.obj L
  rw [pow_one]
  exact i ≪≫ (U.mapDerivedCategoryFactors.app _).symm ≪≫ U.mapDerivedCategory.mapIso u

end ChangeRepresentative

variable {R : Type} [CommRing R] (π : A →+* R)

/-- A derived comparison along a surjection with regular principal kernel
supplies the special fibre comparison in the Koszul tower. -/
theorem fibreComparison_of_derived (hs : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span {t}) (hr : IsRegular t)
    (K : DerivedCategory (ModuleCat.{0} A)) (L : DerivedCategory (ModuleCat.{0} R))
    (e : (totalDerivedExtensionScalars.{0,0,0} π).functor.obj K ≅ L) :
    FibreComparison t K L π := by
  let T := totalDerivedExtensionScalars.{0,0,0} π
  obtain ⟨P, q, hK, hp, hq, _⟩ := KFlat.exists_kFlat_resolution (Q.objPreimage K)
  have := T.comparison_isIso_of_kFlat P hK
  let a := asIso (Q.map q) ≪≫ Q.objObjPreimageIso K
  have hP (i : ℤ) : IsSMulRegular (P.X i) t := by
    have := hp i
    exact Module.Flat.isSMulRegular_of_isRegular hr
  exact FibreComparison.of_regular t π hs hk hP K L a
    ((asIso (T.comparison.app P)).symm ≪≫ T.functor.mapIso a ≪≫ e)

end Masullo.ADII.Scholze.Projectivity
