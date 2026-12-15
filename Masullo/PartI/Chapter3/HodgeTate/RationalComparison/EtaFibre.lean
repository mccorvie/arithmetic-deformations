module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.CyclotomicBaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Mathlib.Algebra.Homology.Linear
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2895–2936, 3083–3094).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5596–5636, 5771–5784).

The Bockstein projection gives a comparison over the quotient ring. We can
therefore apply *derived* extension along any map from the quotient, including
the map from the full q-integer quotient to the primitive cyclotomic field. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits HomologicalComplex
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

namespace EtaFibre

variable {R : Type} [CommRing R] (t : R)
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))
local notation "G" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "U" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars q) (ComplexShape.up ℤ)
local notation "u" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)

section Projection

private theorem unit_exact (M : ModuleCat.{0} R) :
    Function.Exact (fun x : M => t • x) ((u).app M) ∧ Function.Surjective ((u).app M) := by
  let I : Ideal R := Ideal.span {t}
  let e : ((ModuleCat.extendScalars q ⋙ ModuleCat.restrictScalars q).obj M) ≃ₗ[R]
      (M ⧸ (I • (⊤ : Submodule R M))) := TensorProduct.quotTensorEquivQuotSMul M I
  have he (x : M) : e ((u).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero]
    unfold I
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def reduction (K : CochainComplex (ModuleCat.{0} R) ℤ) : K ⟶ (U).obj ((G).obj K) where
  f i := (u).app (K.X i)
  comm' i j _ := ((u).naturality (K.d i j)).symm

private theorem quotient_iso (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    ∃ e : cokernel (t • 𝟙 K) ≅ (U).obj ((G).obj K),
      cokernel.π (t • 𝟙 K) ≫ e.hom = reduction t K := by
  have w : (t • 𝟙 K) ≫ reduction t K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => ((unit_exact t (K.X i)).1 _).mpr ⟨x, rfl⟩
  have h : (ShortComplex.mk _ _ w).ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    obtain ⟨hex, hs⟩ := unit_exact t (K.X i)
    exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs
  let a := cokernelIsCokernel (t • 𝟙 K)
  exact ⟨a.coconePointUniqueUpToIso h.gIsCokernel,
    a.comp_coconePointUniqueUpToIso_hom h.gIsCokernel WalkingParallelPair.one⟩

private theorem reduction_iso_of_annihilated (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i (x : K.X i), t • x = 0) : IsIso (reduction t K) := by
  have hi (i : ℤ) : IsIso ((reduction t K).f i) := by
    obtain ⟨hex, hs⟩ := unit_exact t (K.X i)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(injective_iff_map_eq_zero ((u).app (K.X i)).hom).mpr ?_, hs⟩
    intro x hx
    obtain ⟨y, hy⟩ := (hex x).mp hx
    exact hy.symm.trans (hK i y)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem bockstein_annihilated (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) (x : (bockstein t K hK).X i) :
    t • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t K i) x
  apply (Submodule.Quotient.mk_eq_zero (bocksteinRel t K i)).mpr
  exact Submodule.mem_sup_left ⟨y.val, rfl⟩

/-- Restriction to the original ring detects quasi-isomorphisms. Under that
restriction the map on the quotient is the given projection conjugated by
the two unit comparisons. -/
private theorem reduce_projection {K W : CochainComplex (ModuleCat.{0} R) ℤ}
    (hK : ∀ i, IsSMulRegular (K.X i) t) (hW : ∀ i (x : W.X i), t • x = 0)
    (π : cokernel (t • 𝟙 K) ⟶ W) (hπ : QuasiIso π) :
    QuasiIso ((G).map (cokernel.π (t • 𝟙 K) ≫ π)) := by
  let f := cokernel.π (t • 𝟙 K) ≫ π
  obtain ⟨e, he⟩ := quotient_iso t K hK
  have hw := reduction_iso_of_annihilated t W hW
  have hnat : reduction t K ≫ (U).map ((G).map f) = f ≫ reduction t W := by
    ext i : 1
    exact ((u).naturality (f.f i)).symm
  have h : (U).map ((G).map f) = e.inv ≫ π ≫ reduction t W := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply (cancel_epi (cokernel.π (t • 𝟙 K))).mp
    rw [← Category.assoc, he, hnat, ← Category.assoc]
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q)).mp
  rw [h]
  infer_instance

private theorem eta_quotient (ht : IsSMulRegular R t)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    Nonempty (DerivedCategory.Q.obj ((G).obj (decalage t K hK)) ≅
      DerivedCategory.Q.obj ((G).obj (bockstein t K hK))) := by
  obtain ⟨π, hπ, -⟩ := bockstein_projection ht K hK
  have hreg : ∀ i, IsSMulRegular ((decalage t K hK).X i) t :=
    fun i => IsSMulRegular.submodule (decalageCycles t K i) t (hK i)
  have hp := reduce_projection t hreg (bockstein_annihilated t K hK) π hπ
  exact ⟨asIso (DerivedCategory.Q.map ((G).map (cokernel.π (t • 𝟙 (decalage t K hK)) ≫ π)))⟩

end Projection

section Naturality

variable {K N : CochainComplex (ModuleCat.{0} R) ℤ}

/-- The class in the reduction of the Bockstein complex represented by a
lift of a cocycle modulo `t`. -/
private def residue (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) (x : decalageCycles t K i) :
    ((G).obj (bockstein t K hK)).X i :=
  (u).app ((bockstein t K hK).X i) (Submodule.Quotient.mk (p := bocksteinRel t K i) x)

private theorem residue_surjective (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) :
    Function.Surjective (residue t K hK i) := by
  intro y
  obtain ⟨z, hz⟩ := (unit_exact t ((bockstein t K hK).X i)).2 y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t K i) z
  exact ⟨x, hz⟩

private theorem d_residue (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) (x : decalageCycles t K i) :
    ((G).obj (bockstein t K hK)).d i (i + 1) (residue t K hK i x) =
      residue t K hK (i + 1) (decalageD t K hK i x) := by
  let W := bockstein t K hK
  let y : W.X i := Submodule.Quotient.mk (p := bocksteinRel t K i) x
  exact (ConcreteCategory.congr_hom ((reduction t W).comm i (i + 1)) y).trans
    (congrArg ((u).app (W.X (i + 1))) (bockstein_d_mk t K hK i x))

private def mapLift (f : K ⟶ N) (i : ℤ) (x : decalageCycles t K i) :
    decalageCycles t N i :=
  ⟨f.f i x.val, by
    obtain ⟨y, hy⟩ := (mem_decalageCycles_iff t K i x.val).mp x.property
    apply (mem_decalageCycles_iff t N i _).mpr
    refine ⟨f.f (i + 1) y, ?_⟩
    rw [← map_smul, hy]
    exact (ConcreteCategory.congr_hom (f.comm i (i + 1)) x.val).symm⟩

private theorem mapLift_d (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hN : ∀ i, IsSMulRegular (N.X i) t) (f : K ⟶ N) (i : ℤ) (x : decalageCycles t K i) :
    decalageD t N hN i (mapLift t f i x) =
      mapLift t f (i + 1) (decalageD t K hK i x) := by
  apply Subtype.ext
  apply hN (i + 1)
  change t • decalageDiv t N hN i (mapLift t f i x) =
    t • (f.f (i + 1)).hom (decalageDiv t K hK i x)
  rw [smul_decalageDiv, ← map_smul, smul_decalageDiv]
  exact ConcreteCategory.congr_hom (f.comm i (i + 1)) x.val

private theorem residue_homology (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) :
    let X := (G).obj K
    ∃ ρ : ((G).obj (bockstein t K hK)).X i ≅ X.homology i,
      ∀ x : decalageCycles t K i, ∃ z : X.cycles i,
        X.iCycles i z = (u).app (K.X i) x.val ∧
        ρ.hom (residue t K hK i x) = X.homologyπ i z :=
  bockstein_flat_specialization t K hK q
    ⟨RingHom.id _, RingHom.Flat.id _, rfl⟩ i

/-- On each term the induced map on cohomology sends a lift to its image
under the original chain map. This specifies the isomorphism on generators. -/
private theorem residue_iso (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hN : ∀ i, IsSMulRegular (N.X i) t) (f : K ⟶ N) (hf : QuasiIso ((G).map f)) (i : ℤ) :
    ∃ e : ((G).obj (bockstein t K hK)).X i ≅ ((G).obj (bockstein t N hN)).X i,
      ∀ x : decalageCycles t K i,
        e.hom (residue t K hK i x) = residue t N hN i (mapLift t f i x) := by
  obtain ⟨a, ha⟩ := residue_homology t K hK i
  obtain ⟨b, hb⟩ := residue_homology t N hN i
  let g := (G).map f
  have h : IsIso (homologyMap g i) :=
    (quasiIsoAt_iff_isIso_homologyMap g i).mp ((quasiIso_iff g).mp hf i)
  refine ⟨a ≪≫ asIso (homologyMap g i) ≪≫ b.symm, fun x => ?_⟩
  obtain ⟨z, hz, hza⟩ := ha x
  obtain ⟨w, hw, hwb⟩ := hb (mapLift t f i x)
  have he : cyclesMap g i z = w := by
    apply (ModuleCat.mono_iff_injective (((G).obj N).iCycles i)).mp inferInstance
    refine (ConcreteCategory.congr_hom (cyclesMap_i g i) z).trans ?_
    rw [ModuleCat.comp_apply, hz, hw]
    exact (ConcreteCategory.congr_hom ((u).naturality (f.f i)) x.val).symm
  change b.inv (homologyMap g i (a.hom (residue t K hK i x))) = _
  rw [hza]
  have hc := ConcreteCategory.congr_hom (homologyπ_naturality g i) z
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, he, ← hwb] at hc
  rw [hc, ModuleCat.inv_hom_apply]

/-- A quasi-isomorphism after reduction induces a chain isomorphism of the
Bockstein complexes over the quotient. The lifted map commutes with division
of the differential by `t`, by regularity in the target. -/
private theorem bockstein_iso (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hN : ∀ i, IsSMulRegular (N.X i) t) (f : K ⟶ N) (hf : QuasiIso ((G).map f)) :
    Nonempty ((G).obj (bockstein t K hK) ≅ (G).obj (bockstein t N hN)) := by
  choose e he using residue_iso t hK hN f hf
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_⟩
  rintro i j (rfl : i + 1 = j)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective t K hK i y
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, he, d_residue, d_residue,
    he, mapLift_d t hK hN]

end Naturality

section Derived

private theorem comparison (ht : IsRegular t) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} q).comparison.app K) :=
  Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht K hK

/-- The comparison square identifies the reduction of the actual chain
map with the derived map on the quotient. -/
private theorem quasiIso_reduction (ht : IsRegular t)
    {K N : CochainComplex (ModuleCat.{0} R) ℤ}
    (hK : ∀ i, IsSMulRegular (K.X i) t) (hN : ∀ i, IsSMulRegular (N.X i) t)
    (f : K ⟶ N)
    (hf : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} q).functor.map (DerivedCategory.Q.map f))) :
    QuasiIso ((G).map f) := by
  let D := derivedExtensionScalarsGeneral.{0, 0, 0} q
  have h₁ := comparison t ht K hK
  have h₂ := comparison t ht N hN
  have h₃ : IsIso ((DerivedCategory.Q ⋙ D.functor).map f) := hf
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  change IsIso ((extensionOfScalarsComplexGeneral.{0, 0, 0} q).map f)
  rw [← isIso_comp_left_iff (D.comparison.app K), ← D.comparison.naturality]
  infer_instance

private theorem eta_comparison (ht : IsRegular t)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    Nonempty (derivedBaseChange q (DerivedCategory.Q.obj (decalage t K hK)) ≅
      DerivedCategory.Q.obj ((G).obj (bockstein t K hK))) := by
  have hη := comparison t ht (decalage t K hK)
    (fun i => IsSMulRegular.submodule (decalageCycles t K i) t (hK i))
  obtain ⟨e⟩ := eta_quotient t ht.left.isSMulRegular K hK
  exact ⟨@asIso _ _ _ _ _ hη ≪≫ e⟩

/-- Resolve the source of a right fraction to make the comparison an actual
map between complexes with termwise regular scalar action. -/
private theorem regular_map (ht : IsRegular t)
    {X : DerivedCategory (ModuleCat.{0} R)} {N : CochainComplex (ModuleCat.{0} R) ℤ}
    (a : X ⟶ DerivedCategory.Q.obj N) :
    ∃ (P : CochainComplex (ModuleCat.{0} R) ℤ) (_ : ∀ i, IsSMulRegular (P.X i) t)
      (e : DerivedCategory.Q.obj P ≅ X) (f : P ⟶ N),
        DerivedCategory.Q.map f = e.hom ≫ a := by
  let e := DerivedCategory.Q.objObjPreimageIso X
  obtain ⟨V, s, hs, g, hfac⟩ := DerivedCategory.right_fac (e.hom ≫ a)
  obtain ⟨P, r, -, hflat, hr, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution V
  have hp : ∀ i, IsSMulRegular (P.X i) t := fun i =>
    have := hflat i
    Module.Flat.isSMulRegular_of_isRegular ht
  refine ⟨P, hp, asIso (DerivedCategory.Q.map r) ≪≫ asIso (DerivedCategory.Q.map s) ≪≫ e,
    r ≫ g, ?_⟩
  rw [Functor.map_comp, Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom, Category.assoc,
    Category.assoc, hfac, IsIso.hom_inv_id_assoc]

/-- An isomorphism on derived reductions induced by a morphism gives an
isomorphism on the derived reductions of any two décalage models. -/
private theorem eta_reduction_iso {X Y L M : DerivedCategory (ModuleCat.{0} R)}
    (a : X ⟶ Y) (ha : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} q).functor.map a))
    (hL : IsLEta t X L) (hM : IsLEta t Y M) :
    Nonempty (derivedBaseChange q L ≅ derivedBaseChange q M) := by
  have ht : IsRegular t :=
    (Commute.isRegular_iff (fun b => mul_comm t b)).mpr hL.1.isLeftRegular
  obtain ⟨-, N, hN, ⟨eN⟩, ⟨eM⟩⟩ := hM
  obtain ⟨P, hP, eP, f, hf⟩ := regular_map t ht (a ≫ eN.inv)
  let F := (derivedExtensionScalarsGeneral.{0, 0, 0} q).functor
  have h : IsIso (F.map (DerivedCategory.Q.map f)) := by
    rw [hf, Functor.map_comp, Functor.map_comp]
    infer_instance
  obtain ⟨b⟩ := bockstein_iso t hP hN f (quasiIso_reduction t ht hP hN f h)
  obtain ⟨eL⟩ := IsLEta.nonempty_iso hL.1 hL
    (show IsLEta t X (DerivedCategory.Q.obj (decalage t P hP)) from
      ⟨hL.1, P, hP, ⟨eP⟩, ⟨Iso.refl _⟩⟩)
  obtain ⟨v⟩ := eta_comparison t ht P hP
  obtain ⟨w⟩ := eta_comparison t ht N hN
  exact ⟨F.mapIso eL ≪≫ v ≪≫ DerivedCategory.Q.mapIso b ≪≫ w.symm ≪≫ F.mapIso eM⟩

end Derived

end EtaFibre

section ChangeOfBase

variable {R T : Type} [CommRing R] [CommRing T]

private theorem baseChange_iso_of_factor (f : R →+* T) {t : R} (hf : f t = 0)
    {L M : DerivedCategory (ModuleCat.{0} R)}
    (e : derivedBaseChange (Ideal.Quotient.mk (Ideal.span {t})) L ≅
      derivedBaseChange (Ideal.Quotient.mk (Ideal.span {t})) M) :
    Nonempty (derivedBaseChange f L ≅ derivedBaseChange f M) := by
  let I : Ideal R := Ideal.span {t}
  have hI : I ≤ RingHom.ker f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hf))
  let g := Ideal.Quotient.lift I f (fun _ hx => RingHom.mem_ker.mp (hI hx))
  have he : g.comp (Ideal.Quotient.mk I) = f := RingHom.ext (fun _ => rfl)
  let α := totalDerivedExtensionScalarsComp.{0, 0} (Ideal.Quotient.mk I) g
  rw [← he]
  exact ⟨(α.app L).symm ≪≫ (derivedExtensionScalarsGeneral.{0, 0, 0} g).functor.mapIso e ≪≫
    α.app M⟩

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. If a morphism induces
an isomorphism on derived quotients by `t`, then the two derived décalages
have isomorphic derived fibres along every ring map killing `t`. The further
extension from `R/(t)` is derived, so no flatness hypothesis on it is needed. -/
theorem IsLEta.baseChange_iso_of_quotient {t : R}
    {X Y L M : DerivedCategory (ModuleCat.{0} R)}
    (hL : IsLEta t X L) (hM : IsLEta t Y M) (a : X ⟶ Y)
    (ha : IsIso (((canonicalDerivedTensorProductFunctor R).map a).app
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj
        (ModuleCat.of R (R ⧸ Ideal.span {t})))))
    (f : R →+* T) (hf : f t = 0) :
    Nonempty (derivedBaseChange f L ≅ derivedBaseChange f M) := by
  have h := isIso_baseChange_of_quotient (Ideal.span {t}) (RingHom.id _)
    (RingHom.Flat.id _) a ha
  obtain ⟨e⟩ := EtaFibre.eta_reduction_iso t a h hL hM
  exact baseChange_iso_of_factor f hf e

end ChangeOfBase

section Specialization

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem eta_zeta_zero {m : ℕ} [NeZero m] (hm : 1 < m) {c : S}
    (hc : IsCyclOrQInt m c) : zetaHom m (algebraMap S Habiro c) = 0 := by
  rw [← RingHom.mem_ker, zetaHom_ker hm, Ideal.mem_span_singleton]
  apply map_dvd
  rcases hc with rfl | rfl
  · exact dvd_rfl
  · rw [qInt_eq_prod_cycl (by omega)]
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self m (by omega)⟩)

/-- Independently of which scalar defines décalage, its terms are submodules
of the original terms, so the primitive divisor is still regular. -/
private theorem eta_zeta_comparison {m : ℕ} [NeZero m] (hm : 1 < m) (t : Habiro)
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hprim : ∀ i, IsSMulRegular (K.X i) (algebraMap S Habiro (cycl m))) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app
      (decalage t K hK)) := by
  obtain ⟨g, hg, he⟩ := zetaHom_flat_factor hm
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat _ g hg
  have ht := isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht _
    (fun i => IsSMulRegular.submodule (decalageCycles t K i) _ (hprim i))

/-- Paper: ADII Theorem 10.5.1, pp. 37–38 (Complete, Theorem I.3.1.3.1,
pp. 76–78). The derived clause of `rational_natural` for `m > 1`. For either
enlargement and either scalar, the termwise cyclotomic fibre of the décalage
of the nerve represents the derived fibre of the derived décalage of every
cyclotomic completion. -/
theorem rational_natural_derived (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) :
    let t := algebraMap S Habiro c
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ C L, IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C →
      IsLEta t C L → Nonempty (DerivedCategory.Q.obj
        (G.obj (decalage t E[ν,A] (nerve_regular ν A hm hc))) ≅
        derivedBaseChange (zetaHom m) L) := by
  intro t G C L hC hL
  let reg := nerve_regular ν A hm hc
  have hE : IsLEta t (derivedTotal (enlargedData ν) A)
      (DerivedCategory.Q.obj (decalage t E[ν,A] reg)) :=
    ⟨hL.1, E[ν,A], reg, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨a, ha⟩ := enlarged_cyclotomic_quotient ν A hC
  have h := ha hm hc (s := 1) le_rfl
  rw [pow_one] at h
  obtain ⟨e⟩ := hE.baseChange_iso_of_quotient hL a h (zetaHom m) (eta_zeta_zero hm hc)
  have hcomp := eta_zeta_comparison hm t E[ν,A] reg (nerve_regular ν A hm (isCyclOrQInt_cycl m))
  exact ⟨(@asIso _ _ _ _ _ hcomp).symm ≪≫ e⟩

end Specialization

end Masullo.ADII.Hab
