module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Coefficients
public import StacksFrontier.Algebra.Homology.KFlat
import StacksFrontier.Homology.KFlat.BaseChange
import StacksFrontier.Homology.KFlat.Bifunctor
import StacksFrontier.Homology.Tor.DerivedTensorLargeUniverse
import StacksFrontier.Homology.Tor.DerivedTensorBoundedAbove
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import StacksFrontier.Homology.TensorComplex.SingleTensor
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import StacksFrontier.RingTheory.Flat.Prod
import StacksFrontier.Homology.PseudoCoherent.Relative.Composition

/-!
# Detecting the derived comparison on a regular closed fibre

Apply the ordinary reduction to a termwise flat K-flat resolution. Two
regular elements suffice to make the reduced resolution a quasi-isomorphism.
Over a regular ring, tensoring with any further module preserves this. Over a
general closed fibre, K-flatness of the reduced cochains suffices.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CochainComplex HomologicalComplex DerivedCategory
open CochainComplex.DerivedExtensionScalars TotalTensorComplex.SingleTensor

attribute [local instance] HasDerivedCategory.standard

universe u
variable {S : Type u} [CommRing S]

private theorem flat_cone {X Y : CochainComplex (ModuleCat.{u} S) ℤ} (f : X ⟶ Y)
    (hX : ∀ i, Module.Flat S (X.X i)) (hY : ∀ i, Module.Flat S (Y.X i)) (i : ℤ) :
    Module.Flat S ((mappingCone f).X i) := by
  let a := homotopyCofiber.XIsoBiprod f i (i+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
  have := hX (i + 1)
  have := hY i
  have : Module.Flat S (X.X (i+1) × Y.X i) := Module.Flat.prod
  exact Module.Flat.of_linearEquiv (M := X.X (i+1) × Y.X i) a.toLinearEquiv

private theorem tensor_kflat (M : ModuleCat.{u} S)
    {X Y : CochainComplex (ModuleCat.{u} S) ℤ} (f : X ⟶ Y) [QuasiIso f]
    (hX : KFlat.{u,u} X) (hY : KFlat.{u,u} Y) :
    QuasiIso (((tensorLeft M).mapHomologicalComplex (.up ℤ)).map f) := by
  let L := TleftCochain ((single _ (ComplexShape.up ℤ) 0).obj M)
  have ht : QuasiIso (L.map f) :=
    DerivedTensor.quasiIso_tleftCochain_map.{u,u} f hX hY _
  have h := (quasiIso_iff_comp_left (singleTensorIso M X).inv _).mpr ht
  rw [singleTensorIso_naturality] at h
  exact (quasiIso_iff_comp_right _ (singleTensorIso M Y).inv).mp h

section Upper

variable {X Y : CochainComplex (ModuleCat.{u} S) ℤ} {n : ℤ}

local notation "F(" M ")" => Functor.mapHomologicalComplex (tensorLeft M) (ComplexShape.up ℤ)

private theorem upper_cone (f : X ⟶ Y) (hX : X.IsLE n) (hY : Y.IsLE n) :
    (mappingCone f).IsLE n := by
  apply (isLE_Q_obj_iff _ _).mp
  let T := Q.mapTriangle.obj (mappingCone.triangle f)
  have ht := mappingCone_triangle_distinguished f
  have h₃ : (Q.obj X⟦(1 : ℤ)⟧).IsLE n := by
    have := DerivedCategory.TStructure.t.isLE_shift (Q.obj X) n 1 (n-1)
    exact DerivedCategory.TStructure.t.isLE_of_le _ (n-1) n
  exact DerivedCategory.TStructure.t.isLE₂ T.rotate
    (Pretriangulated.rot_of_distTriang _ ht) n ((isLE_Q_obj_iff _ _).mpr hY) h₃

private theorem upper_tensor_kflat (hX : KFlat.{u,u} X) (ha : X.IsLE n) (M : ModuleCat.{u} S) :
    CochainComplex.IsLE ((F(M)).obj X) n := by
  let W : ObjectProperty (ModuleCat.{u} S) := fun V => Projective V
  let : W.ContainsZero := ⟨ModuleCat.of S (Fin 0 → S), ModuleCat.isZero_of_subsingleton _,
    inferInstance⟩
  obtain ⟨P, f, hf, hp, hP⟩ := (CochainComplex.exists_quasiIso_prop W
    (fun V => ⟨Projective.over V, inferInstance, Projective.π V, inferInstance⟩) n).2 X
  have hk := DerivedTensor.kFlat_of_projective_isStrictlyLE P n hp
  have ht := tensor_kflat M f hk hX
  have hb : CochainComplex.IsStrictlyLE ((F(M)).obj P) n :=
    (CochainComplex.isStrictlyLE_iff _ n).mpr fun i hi =>
      (tensorLeft M).map_isZero (P.isZero_of_isStrictlyLE n i hi)
  rw [CochainComplex.isLE_iff]
  intro i hi
  have : QuasiIsoAt ((F(M)).map f) i := (quasiIso_iff _).mp ht i
  exact (exactAt_iff_of_quasiIsoAt ((F(M)).map f) i).mp
    (CochainComplex.exactAt_of_isLE _ n i hi)

private theorem upper_unit (h : ∀ M : ModuleCat.{u} S,
    CochainComplex.IsLE ((F(M)).obj X) n) : X.IsLE n := by
  let e : (F(𝟙_ (ModuleCat.{u} S))).obj X ≅ X :=
    Hom.isoOfComponents (fun i => λ_ (X.X i))
      (fun i j _ => (leftUnitor_naturality (X.d i j)).symm)
  have := h (𝟙_ (ModuleCat.{u} S))
  exact CochainComplex.isLE_of_iso e n

/-- A bounded cohomological dimension for ordinary prime-quotient
coefficients ensures that a termwise flat K-flat resolution remains
a resolution after any change of module coefficients. -/
theorem acyclic_cone_of_primeQuotientBound [IsNoetherianRing S]
    (f : X ⟶ Y) (ha : (mappingCone f).Acyclic) (hK : ∀ i, Module.Flat S ((mappingCone f).X i))
    (hX : KFlat.{u,u} X) (hY : ∀ i, Module.Flat S (Y.X i))
    (h : PrimeQuotientBound Y n) (M : ModuleCat.{u} S) :
    ((F(M)).obj (mappingCone f)).Acyclic := by
  have : QuasiIso f := (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone f).mpr ha
  have hb := PrimeQuotientBound.tensor Y h hY
  have hc := upper_unit hb
  have hd : X.IsLE n := (CochainComplex.isLE_iff _ n).mpr fun i hi =>
    (exactAt_iff_of_quasiIsoAt f i).mpr (Y.exactAt_of_isLE n i hi)
  refine acyclic_tensor_of_bound _ hK ha n (fun V => ?_) M
  have := upper_cone ((F(V)).map f) (upper_tensor_kflat hX hd V) (hb V)
  exact CochainComplex.isLE_of_iso (mappingCone.mapHomologicalComplexIso f (tensorLeft V)).symm n

end Upper

section Quotient

variable (I : Ideal S)
local notation "π" => Ideal.Quotient.mk I
local notation "E" => CochainComplex.extendScalars π
local notation "U" => CochainComplex.restrictScalars π

private theorem reduced_cone (K : CochainComplex (ModuleCat.{u} S) ℤ)
    (h : ((tensorLeft (ModuleCat.of S (S ⧸ I))).mapHomologicalComplex (.up ℤ) |>.obj K).Acyclic) :
    ((E).obj K).Acyclic := by
  apply (restrictScalars_acyclic_iff (π) _).mp
  exact h

private theorem project_coeff (K : CochainComplex (ModuleCat.{u} S) ℤ)
    (M : ModuleCat.{u} (S ⧸ I))
    (h : ((tensorLeft M).mapHomologicalComplex (.up ℤ) |>.obj ((E).obj K)).Acyclic) :
    ((tensorLeft ((ModuleCat.restrictScalars π).obj M)).mapHomologicalComplex (.up ℤ)
      |>.obj K).Acyclic := by
  let F := ((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj ((E).obj K)
  let G := ((tensorLeft ((ModuleCat.restrictScalars π).obj M)).mapHomologicalComplex
    (.up ℤ)).obj K
  let a : (U).obj F ≅ G := Hom.isoOfComponents (fun i => projectionFormulaIso π M (K.X i))
    (fun i j _ => (projectionFormulaIso_natural_right π M (K.d i j)).symm)
  have hF := (restrictScalars_acyclic_iff (π) F).mpr h
  exact fun i => (hF i).of_iso a

private theorem flat_quotient (M : ModuleCat.{u} S) (h : Module.Flat S M) :
    Module.Flat (S ⧸ I) ((ModuleCat.extendScalars π).obj M) := by
  have : Module.Flat (S ⧸ I) (TensorProduct S (S ⧸ I) M) := Module.Flat.baseChange _ _ _
  let a : (ModuleCat.extendScalars π).obj M ≅ ModuleCat.of (S ⧸ I) (TensorProduct S (S ⧸ I) M) :=
    PseudoCoherence.extendScalarsAlgebraMapObjIso M
  exact Module.Flat.of_linearEquiv a.toLinearEquiv

private theorem acyclic_coeff [IsNoetherianRing (S ⧸ I)] (M : ModuleCat.{u} (S ⧸ I))
    {X Y : CochainComplex (ModuleCat.{u} S) ℤ} (f : X ⟶ Y)
    (hK : ∀ i, Module.Flat S ((mappingCone f).X i))
    (hy : ∀ i, Module.Flat S (Y.X i)) (hX : KFlat.{u,u} X)
    (hY : IsRegularRing (S ⧸ I) ∨ KFlat.{u,u} ((E).obj Y) ∨
      ∃ n, PrimeQuotientBound ((E).obj Y) n)
    (ha : ((E).obj (mappingCone f)).Acyclic) :
    ((tensorLeft M).mapHomologicalComplex (.up ℤ) |>.obj ((E).obj (mappingCone f))).Acyclic := by
  rcases hY with h | h
  · exact acyclic_tensor_of_regular _ (fun i => flat_quotient I _ (hK i)) ha M
  let : (ModuleCat.extendScalars.{u,u,u} π).Additive :=
    (ModuleCat.extendRestrictScalarsAdj π).left_adjoint_additive
  let a : (E).obj (mappingCone f) ≅ mappingCone ((E).map f) :=
    mappingCone.mapHomologicalComplexIso f (ModuleCat.extendScalars π)
  have hc : (mappingCone ((E).map f)).Acyclic := fun i => (ha i).of_iso a
  rcases h with h | ⟨n, hn⟩
  · have : QuasiIso ((E).map f) :=
      (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mpr hc
    have ht := tensor_kflat M ((E).map f) (kFlat_baseChange π X hX) h
    have ht' := (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mp ht
    let b := ((tensorLeft M).mapHomologicalComplex (.up ℤ)).mapIso a ≪≫
      mappingCone.mapHomologicalComplexIso ((E).map f) (tensorLeft M)
    exact fun i => (ht' i).of_iso b.symm
  · have hf : ∀ i, Module.Flat (S ⧸ I) ((mappingCone ((E).map f)).X i) := by
      intro i
      have : Module.Flat (S ⧸ I) (((E).obj (mappingCone f)).X i) := flat_quotient I _ (hK i)
      exact Module.Flat.of_linearEquiv (Hom.isoApp a.symm i).toLinearEquiv
    have ht := acyclic_cone_of_primeQuotientBound _ hc hf (kFlat_baseChange π X hX)
      (fun i => flat_quotient I _ (hy i)) hn M
    let b := ((tensorLeft M).mapHomologicalComplex (.up ℤ)).mapIso a
    exact fun i => (ht i).of_iso b.symm

end Quotient

section DerivedComparison

variable {Z : Type u} [CommRing Z] (q : S →+* Z) (e : Z) (r : S)
    (D : Ideal S) (Y : CochainComplex (ModuleCat.{u} S) ℤ)

local notation "J" => D ⊔ Ideal.span {(r : S)}
local notation "π" => Ideal.Quotient.mk (J)
local notation "E" => CochainComplex.extendScalars π

private theorem cone_closed [IsNoetherianRing (S ⧸ (J))] (hy : ∀ i, Module.Flat S (Y.X i))
    (hd : D = ⊥ ∨ ∃ d, IsLeftRegular d ∧ D = Ideal.span {d})
    (hr : IsSMulRegular (S ⧸ D) r)
    (h : IsRegularRing (S ⧸ (J)) ∨ KFlat.{u,u} ((E).obj Y) ∨
      ∃ n, PrimeQuotientBound ((E).obj Y) n)
    {X : CochainComplex (ModuleCat.{u} S) ℤ} (f : X ⟶ Y) (hf : QuasiIso f)
    (hX : KFlat.{u,u} X) (hK : ∀ i, Module.Flat S ((mappingCone f).X i))
    (M : ModuleCat.{u} S) (hm : (J) ≤ Module.annihilator S M) :
    ((tensorLeft M).mapHomologicalComplex (.up ℤ) |>.obj (mappingCone f)).Acyclic := by
  have hc := (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone f).mp hf
  have ha := reduced_cone (J) _ (acyclic_tensor_quotient _ hK hc D hd r hr)
  have hM : Module.IsTorsionBySet S M ((J) : Ideal S) :=
    fun x a => Module.mem_annihilator.mp (hm a.property) x
  let := hM.module
  let V := ModuleCat.of (S ⧸ (J)) M
  exact project_coeff (J) _ V (acyclic_coeff (J) V f hK hy hX h ha)

/-- The canonical comparison from derived to ordinary scalar extension
passes the two-scalar test if the closed fibre is regular, if ordinary
reduction is K-flat, or if its prime quotients have uniformly bounded
cohomology above. -/
theorem koszul_comparison_of_closed [IsNoetherianRing (S ⧸ (J))]
    (hd : D = ⊥ ∨ ∃ d, IsLeftRegular d ∧ D = Ideal.span {d})
    (hr : IsSMulRegular (S ⧸ D) r) (he : IsRegular e)
    (hi : ∃ n : ℕ, (J) ^ n ≤ (Ideal.span {q r, e}).comap q)
    (hY : ∀ i, Module.Flat S (Y.X i))
    (h : IsRegularRing (S ⧸ (J)) ∨ KFlat.{u,u} ((E).obj Y) ∨
      ∃ n, PrimeQuotientBound ((E).obj Y) n) :
    KoszulAcyclic e (q r) ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app Y) := by
  obtain ⟨n, hn⟩ := hi
  obtain ⟨X, f, hX, hP, hf, _⟩ := KFlat.exists_kFlat_resolution.{u,u} Y
  have hK := flat_cone f hP hY
  have ha := koszul_extendScalars_of_closed q e r f hK (J)
    (cone_closed r D Y hY hd hr h f hf hX hK) n hn he
  let L := totalDerivedExtensionScalars.{u,u,0} q
  have hb : IsIso (L.comparison.app X) := L.comparison_isIso_of_kFlat X hX
  have ht := @KoszulAcyclic.precomp_iso _ _ _ _ _ _ _ _ ha _ hb
  let b := (Q ⋙ L.functor).map f
  have : IsIso b := L.functor.map_isIso (Q.map f)
  have hn' : b ≫ L.comparison.app Y = L.comparison.app X ≫
      (extensionOfScalarsComplexGeneral.{u,0,u} q).map f := L.comparison.naturality f
  rw [← hn'] at ht
  have ht' := ht.precomp_iso (inv b)
  rwa [IsIso.inv_hom_id_assoc] at ht'

end DerivedComparison

end Masullo.ADIV.PrimeComparison.LaurentChart
