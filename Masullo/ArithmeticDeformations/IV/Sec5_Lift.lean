module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.KFlat.Bifunctor

/-! ADIV §5.1. Lifting an ordinary fibre comparison through a regular element.
This generalizes the specialization argument of ADII §6.2 to arbitrary scalars
and universes, keeping both reductions in the category of modules over the base. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory HomologicalComplex Limits
open scoped Pointwise

universe u

section

variable {S : Type u} [CommRing S] (r : S)

/-- Ordinary reduction modulo r, retaining the original scalar ring. -/
@[expose] def scalarReduction : ModuleCat.{u} S ⥤ ModuleCat.{u} S where
  obj M := ModuleCat.of S (QuotSMulTop r M)
  map f := ModuleCat.ofHom (QuotSMulTop.map r f.hom)
  map_id M := ModuleCat.hom_ext (QuotSMulTop.map_id r M)
  map_comp f g := ModuleCat.hom_ext (QuotSMulTop.map_comp r g.hom f.hom)

instance sec5_scalarReduction_additive : (scalarReduction r).Additive where
  map_add {_M _N} f g := ModuleCat.hom_ext (map_add (QuotSMulTop.map r) f.hom g.hom)

local notation "Ir" => Ideal.span (singleton r : Set S)

private theorem sec5_exact_of_reduced (T : ShortComplex (ModuleCat.{u} S))
    (hX : TauCeti.IsDerivedComplete Ir T.X₁) (hY : TauCeti.IsDerivedComplete Ir T.X₂)
    (hreg : IsSMulRegular T.X₃ r) (hmod : (T.map (scalarReduction r)).Exact) : T.Exact := by
  let q (M : ModuleCat.{u} S) := (r • (⊤ : Submodule S M)).mkQ
  apply (ShortComplex.moduleCat_exact_iff T).mpr
  intro x hx
  apply hX.subset_range_of_subset_range_add_smul hY (Ideal.mem_span_singleton_self r)
    T.f.hom (S := (LinearMap.ker T.g.hom : Set T.X₂)) _ hx
  intro y hy
  have hgy : T.g y = 0 := hy
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp hmod (q _ y)
    (show q _ (T.g y) = 0 from (congrArg (q _) hgy).trans (map_zero _))
  obtain ⟨a, rfl⟩ := (r • (⊤ : Submodule S T.X₁)).mkQ_surjective z
  have hz' : q _ (y - T.f a) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hz.symm
  obtain ⟨b, _, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((Submodule.Quotient.mk_eq_zero _).mp hz')
  have hgb : T.g b = 0 := hreg (by
    change r • T.g b = r • (0 : T.X₃)
    rw [smul_zero, ← map_smul, hb, map_sub, hgy,
      show T.g (T.f a) = 0 from ConcreteCategory.congr_hom T.zero a, sub_self])
  exact ⟨T.f a, ⟨a, rfl⟩, r • b, ⟨b, hgb, rfl⟩, by rw [hb]; exact add_sub_cancel _ _⟩

private def sec5_regularTerm (M : ModuleCat.{u} S) : Prop :=
  TauCeti.IsDerivedComplete Ir M ∧ IsSMulRegular M r

private theorem sec5_regularTerm_iso {M N : ModuleCat.{u} S} (e : M ≅ N) (hN : sec5_regularTerm r N) :
    sec5_regularTerm r M := by
  refine ⟨hN.1.of_linearEquiv e.symm.toLinearEquiv, fun x y eq => e.toLinearEquiv.injective (hN.2 ?_)⟩
  exact (map_smul e.toLinearEquiv r x).symm.trans ((congrArg e.toLinearEquiv eq).trans (map_smul e.toLinearEquiv r y))

private theorem sec5_regularTerm_prod {M N : ModuleCat.{u} S} (hm : sec5_regularTerm r M) (hn : sec5_regularTerm r N) :
    sec5_regularTerm r (ModuleCat.of S (M × N)) := by
  have hdc : TauCeti.IsDerivedComplete Ir (M × N) :=
    TauCeti.IsDerivedComplete.of_exact (g := LinearMap.inl S M N) (g' := LinearMap.snd S M N)
      LinearMap.inl_injective (fun z => ⟨fun hz => ⟨z.1, Prod.ext rfl hz.symm⟩,
      fun ⟨x, hx⟩ => hx ▸ (rfl : (LinearMap.inl S M N x).2 = 0)⟩) (fun n => ⟨(0,n), rfl⟩) hm.1 hn.1
  exact ⟨hdc, fun x y eq => Prod.ext (hm.2 (congrArg Prod.fst eq)) (hn.2 (congrArg Prod.snd eq))⟩

private theorem sec5_regularTerm_extend (C : CochainComplex (ModuleCat.{u} S) ℕ)
    (hC : ∀ n, TauCeti.IsDerivedComplete Ir (C.X n) ∧ IsSMulRegular (C.X n) r) (j : ℤ) :
    sec5_regularTerm r ((C.extend ComplexShape.embeddingUpNat).X j) := by
  let e := ComplexShape.embeddingUpNat
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n, hn⟩ := hj
    exact sec5_regularTerm_iso r (C.extendXIso e hn) (hC n)
  · have : Subsingleton ((C.extend e).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (C.isZero_extend_X e j (fun n eq => hj ⟨n, eq⟩))
    exact ⟨TauCeti.isDerivedComplete_iff.mpr (fun _ _ =>
      ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩),
      fun _ _ _ => Subsingleton.elim ..⟩

/-- Apply the lifting criterion to the mapping cone, extending by zero to include
the kernel on degree-zero cohomology. -/
theorem quasiIso_of_scalarReduction {C D : CochainComplex (ModuleCat.{u} S) ℕ} (f : C ⟶ D)
    (hC : ∀ n, TauCeti.IsDerivedComplete Ir (C.X n) ∧ IsSMulRegular (C.X n) r)
    (hD : ∀ n, TauCeti.IsDerivedComplete Ir (D.X n) ∧ IsSMulRegular (D.X n) r)
    (hred : QuasiIso (((scalarReduction r).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso f := by
  let g := extendMap f ComplexShape.embeddingUpNat
  let K := CochainComplex.mappingCone g
  have hK (n : ℤ) : sec5_regularTerm r (K.X n) := sec5_regularTerm_iso r
    (HomologicalComplex.homotopyCofiber.XIsoBiprod g n (n+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _)
    (sec5_regularTerm_prod r (sec5_regularTerm_extend r C hC _) (sec5_regularTerm_extend r D hD _))
  apply (quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mp
  apply (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone g).mpr
  have hz : QuasiIso (((scalarReduction r).mapHomologicalComplex (.up ℤ)).map g) := by
    apply (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (mapHomologicalComplexExtendIso (scalarReduction r) C ComplexShape.embeddingUpNat).symm
        (mapHomologicalComplexExtendIso (scalarReduction r) D ComplexShape.embeddingUpNat).symm
        (mapHomologicalComplexExtendIso_inv_naturality (scalarReduction r) C f ComplexShape.embeddingUpNat).symm)).2
    exact (quasiIso_extendMap_iff _ _).2 hred
  have ha := (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mp hz
  intro n
  apply sec5_exact_of_reduced r (K.sc n) (hK _).1 (hK n).1 (hK _).2
  exact (ha n).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso g (scalarReduction r)).symm

open AlgebraicTopology

/-- A comparison of cosimplicial modules lifts from the ordinary quotient by r.
The reduction is taken on the diagram before forming the alternating complex. -/
theorem quasiIso_coface_of_reduction {F D : CosimplicialObject (ModuleCat.{u} S)}
    (α : F ⟶ D)
    (hF : ∀ n, TauCeti.IsDerivedComplete Ir (F.obj n) ∧ IsSMulRegular (F.obj n) r)
    (hD : ∀ n, TauCeti.IsDerivedComplete Ir (D.obj n) ∧ IsSMulRegular (D.obj n) r)
    (hred : QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} S)).map
      (Functor.whiskerRight α (scalarReduction r)))) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} S)).map α) := by
  apply quasiIso_of_scalarReduction r _ (fun n => hF (SimplexCategory.mk n))
    (fun n => hD (SimplexCategory.mk n))
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (scalarReduction r)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app F) (e.app D) (e.hom.naturality α).symm)).mpr hred

private theorem sec5_quotient_complete {M : ModuleCat.{u} S} {I : Ideal S}
    (hc : TauCeti.IsDerivedComplete I M) : TauCeti.IsDerivedComplete I (QuotSMulTop r M) := by
  suffices TauCeti.IsDerivedComplete I (M ⧸ r • (⊤ : Submodule S M)) from this
  rw [Submodule.pointwise_smul_def, ← LinearMap.range_eq_map]
  exact hc.quotient_range hc (DistribSMul.toLinearMap S M r)

/-- Lift a comparison from the closed fibre, first through p and then through r.
Derived p-completeness of the intermediate quotient follows from that of the terms. -/
theorem quasiIso_coface_of_double_reduction (p : S)
    {F D : CosimplicialObject (ModuleCat.{u} S)} (α : F ⟶ D)
    (hF : ∀ n, TauCeti.IsDerivedComplete Ir (F.obj n) ∧ IsSMulRegular (F.obj n) r ∧
      TauCeti.IsDerivedComplete (Ideal.span {p}) (F.obj n) ∧ IsSMulRegular (QuotSMulTop r (F.obj n)) p)
    (hD : ∀ n, TauCeti.IsDerivedComplete Ir (D.obj n) ∧ IsSMulRegular (D.obj n) r ∧
      TauCeti.IsDerivedComplete (Ideal.span {p}) (D.obj n) ∧ IsSMulRegular (QuotSMulTop r (D.obj n)) p)
    (hred : QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} S)).map
      (Functor.whiskerRight (Functor.whiskerRight α (scalarReduction r)) (scalarReduction p)))) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} S)).map α) := by
  apply quasiIso_coface_of_reduction r α (fun n => ⟨(hF n).1, (hF n).2.1⟩)
    (fun n => ⟨(hD n).1, (hD n).2.1⟩)
  exact quasiIso_coface_of_reduction p _
    (fun n => ⟨sec5_quotient_complete r (hF n).2.2.1, (hF n).2.2.2⟩)
    (fun n => ⟨sec5_quotient_complete r (hD n).2.2.1, (hD n).2.2.2⟩) hred

end

end Masullo.ADIV.PrimeComparison
