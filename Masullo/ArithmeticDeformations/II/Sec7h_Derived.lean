module

public import Masullo.ArithmeticDeformations.II.Sec7h_Base
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! ADII v1, §7.3. Perfect scalar extension and evaluation of injective resolutions. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open CategoryTheory.Pretriangulated
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "t₀" => algebraMap S Sh h
local notation "U₀" => ModuleCat.restrictScalars (algebraMap ℤ Sh)
local notation "E₀" => ModuleCat.extendScalars completedBaseAug
local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat
attribute [local instance] HasDerivedCategory.standard

section Derived

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private def coneIso {X Y : CochainComplex C ℤ} (f : X ⟶ X) (g : Y ⟶ Y)
    (u : X ⟶ Y) [QuasiIso u] (h : f ≫ u = u ≫ g) :
    Q.obj (mappingCone f) ≅ Q.obj (mappingCone g) :=
  Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (mappingCone_triangle_distinguished f)
    (mappingCone_triangle_distinguished g) (asIso (Q.map u)) (asIso (Q.map u))
      ((Q.map_comp _ _).symm.trans ((congrArg Q.map h).trans (Q.map_comp _ _))))

private def homotopyIso {X Y : CochainComplex C ℤ} [X.IsKInjective] [Y.IsKInjective]
    (e : Q.obj X ≅ Q.obj Y) :
    (HomotopyCategory.quotient C upZ).obj X ≅ (HomotopyCategory.quotient C upZ).obj Y := by
  let a := quotientCompQhIso C
  let i := a.app X ≪≫ e ≪≫ (a.app Y).symm
  let f := Equiv.ofBijective _ (IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C upZ).obj X) Y)
  let g := Equiv.ofBijective _ (IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C upZ).obj Y) X)
  have hf : Qh.map (f.symm i.hom) = i.hom := f.apply_symm_apply i.hom
  have hg : Qh.map (g.symm i.inv) = i.inv := g.apply_symm_apply i.inv
  refine ⟨f.symm i.hom, g.symm i.inv, ?_, ?_⟩
  · apply (IsKInjective.Qh_map_bijective _ X).injective
    rw [Functor.map_comp, hf, hg, i.hom_inv_id, Qh.map_id]
    rfl
  · apply (IsKInjective.Qh_map_bijective _ Y).injective
    rw [Functor.map_comp, hf, hg, i.inv_hom_id, Qh.map_id]
    rfl

private def evalIso (G : C ⥤ D) [G.Additive]
    {X Y : CochainComplex C ℤ} [X.IsKInjective] [Y.IsKInjective]
    (e : Q.obj X ≅ Q.obj Y) :
    Q.obj ((G.mapHomologicalComplex upZ).obj X) ≅ Q.obj ((G.mapHomologicalComplex upZ).obj Y) :=
  (quotientCompQhIso D).symm.app _ ≪≫
    Qh.mapIso ((G.mapHomotopyCategory upZ).mapIso (homotopyIso e)) ≪≫
    (quotientCompQhIso D).app _

private theorem coneKInjective {I : CochainComplex C ℤ} [I.IsKInjective] (f : I ⟶ I) :
    (mappingCone f).IsKInjective :=
  (isKInjective_two_out_of_three_of_distTriang (K := I) (L := I) (M := mappingCone f)
    _ _ _ (HomotopyCategory.mappingCone_triangleh_distinguished f)).2.2 inferInstance inferInstance

/-- On bounded-below complexes of injectives, applying an additive functor preserves
isomorphism in the derived category. -/
theorem eval_injective_iso (G : C ⥤ D) [G.Additive]
    {X Y : CochainComplex C ℕ} [∀ n, Injective (X.X n)] [∀ n, Injective (Y.X n)]
    (e : Q.obj (X.extend extN) ≅ Q.obj (Y.extend extN)) :
    Nonempty (Q.obj (((G.mapHomologicalComplex upN).obj X).extend extN) ≅
      Q.obj (((G.mapHomologicalComplex upN).obj Y).extend extN)) :=
  ⟨Q.mapIso (mapHomologicalComplexExtendIso G X extN) ≪≫ evalIso G e ≪≫
    Q.mapIso (mapHomologicalComplexExtendIso G Y extN).symm⟩

end Derived

section Tensor

open CochainComplex.DerivedExtensionScalars

private theorem cone_of_flat (P : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (hp : ∀ n, Module.Flat Sh (P.X n)) :
    Nonempty (Q.obj (((E₀).mapHomologicalComplex upZ).obj P) ≅
      Q.obj (mappingCone ((parameterAction.mapHomologicalComplex upZ).app P))) := by
  let a := (parameterAction.mapHomologicalComplex upZ).app P
  let b := (reductionProjection.mapHomologicalComplex upZ).app P
  let s := ShortComplex.mk a b (by ext n : 1; exact parameter_reduction_zero _)
  have hs : s.ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro n
    have := hp n
    exact reduction_shortExact _ (Module.Flat.isSMulRegular_of_isRegular completed_parameter_regular)
  have := mappingCone.quasiIso_descShortComplex hs
  exact ⟨(asIso (Q.map (mappingCone.descShortComplex s))).symm⟩

private theorem tensor_cone (K : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    Nonempty ((totalDerivedExtensionScalars.{0,0,0} completedBaseAug).functor.obj (Q.obj K) ≅
      Q.obj (mappingCone ((parameterAction.mapHomologicalComplex upZ).app K))) := by
  let T := totalDerivedExtensionScalars.{0,0,0} completedBaseAug
  obtain ⟨P, q, hK, hp, hq, _⟩ := KFlat.exists_kFlat_resolution K
  have := T.comparison_isIso_of_kFlat P hK
  obtain ⟨e⟩ := cone_of_flat P hp
  let a := parameterAction.mapHomologicalComplex upZ
  let u := ((U₀).mapHomologicalComplex upZ).map q
  have : QuasiIso u := by unfold u; infer_instance
  exact ⟨T.functor.mapIso (asIso (Q.map q)).symm ≪≫ asIso (T.comparison.app P) ≪≫
    e ≪≫ coneIso _ _ u (a.naturality q).symm⟩

private lemma extend_action {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} [F.PreservesZeroMorphisms] (a : F ⟶ F) (K : CochainComplex C ℕ) :
    extendMap ((a.mapHomologicalComplex upN).app K) extN ≫
        (mapHomologicalComplexExtendIso F K extN).hom =
      (mapHomologicalComplexExtendIso F K extN).hom ≫
        (a.mapHomologicalComplex upZ).app (K.extend extN) := by
  ext n : 1
  by_cases hn : ∃ k, (extN).f k = n
  · obtain ⟨k, hk⟩ := hn
    rw [comp_f, comp_f, extendMap_f _ _ hk, mapHomologicalComplexExtendIso_hom_f _ _ _ hk]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, NatTrans.mapHomologicalComplex_app_f,
      a.naturality]
  · exact (((F.mapHomologicalComplex upN).obj K).isZero_extend_X extN n
      (fun k hk => hn ⟨k, hk⟩)).eq_of_src _ _

/-- Derived extension of scalars is the cone of the parameter on the integral complex.
No flatness is required on the complex of sections. -/
theorem tensor_cone_nat (K : CochainComplex (ModuleCat.{0} Sh) ℕ) :
    Nonempty ((totalDerivedExtensionScalars.{0,0,0} completedBaseAug).functor.obj
      (Q.obj (K.extend extN)) ≅
      Q.obj (mappingCone (extendMap ((parameterAction.mapHomologicalComplex upN).app K) extN))) := by
  obtain ⟨e⟩ := tensor_cone (K.extend extN)
  exact ⟨e ≪≫ (coneIso _ _ (mapHomologicalComplexExtendIso (U₀) K extN).hom
    (extend_action parameterAction K)).symm⟩

end Tensor

section EvalCone

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private lemma extended_shortExact {s : ShortComplex (CochainComplex C ℕ)} (hs : s.ShortExact) :
    (s.map ((extN).extendFunctor C)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  by_cases hn : ∃ k, (extN).f k = n
  · obtain ⟨k, hk⟩ := hn
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (s.X₁.extendXIso extN hk).symm (s.X₂.extendXIso extN hk).symm
      (s.X₃.extendXIso extN hk).symm ?_ ?_) ((shortExact_iff_degreewise_shortExact s).mp hs k)
    · change (s.X₁.extendXIso extN hk).inv ≫ (extendMap s.f extN).f n = s.f.f k ≫ _
      rw [extendMap_f _ _ hk, Iso.inv_hom_id_assoc]
      rfl
    · change (s.X₂.extendXIso extN hk).inv ≫ (extendMap s.g extN).f n = s.g.f k ≫ _
      rw [extendMap_f _ _ hk, Iso.inv_hom_id_assoc]
      rfl
  · have hz (X : CochainComplex C ℕ) := X.isZero_extend_X extN n (fun k hk => hn ⟨k, hk⟩)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz s.X₂))
      ⟨fun _ _ _ => (hz s.X₁).eq_of_tgt _ _⟩ ⟨fun _ _ _ => (hz s.X₃).eq_of_src _ _⟩

/-- Evaluate an endomorphism's cone on a resolution. The quotient of the original
degreewise exact sequence may be replaced by any isomorphic object in the derived category. -/
theorem eval_cone (G : C ⥤ D) [G.Additive] {P L I J : CochainComplex C ℕ}
    (f : P ⟶ P) (π : P ⟶ L) (w : f ≫ π = 0) (hs : (ShortComplex.mk f π w).ShortExact)
    (g : I ⟶ I) (u : P ⟶ I) [QuasiIso u] (h : f ≫ u = u ≫ g)
    [∀ n, Injective (I.X n)] [∀ n, Injective (J.X n)]
    (e : Q.obj (L.extend extN) ≅ Q.obj (J.extend extN)) :
    Nonempty (Q.obj (mappingCone (extendMap ((G.mapHomologicalComplex upN).map g) extN)) ≅
      Q.obj (((G.mapHomologicalComplex upN).obj J).extend extN)) := by
  let F := (extN).extendFunctor C
  let s := (ShortComplex.mk f π w).map F
  have hs' : s.ShortExact := extended_shortExact hs
  have := mappingCone.quasiIso_descShortComplex hs'
  have : QuasiIso (F.map u) := (quasiIso_extendMap_iff u extN).mpr inferInstance
  let b := coneIso (F.map f) (F.map g) (F.map u)
    ((F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_comp _ _)))
  have := coneKInjective (extendMap g extN)
  let a : Q.obj (mappingCone (extendMap g extN)) ≅ Q.obj (J.extend extN) :=
    b.symm ≪≫ asIso (Q.map (mappingCone.descShortComplex s)) ≪≫ e
  let v := (mapHomologicalComplexExtendIso G I extN).inv
  exact ⟨(coneIso _ _ v (mapHomologicalComplexExtendIso_inv_naturality G I g extN)).symm ≪≫
    Q.mapIso (mappingCone.mapHomologicalComplexIso (extendMap g extN) G).symm ≪≫
    evalIso G a ≪≫ Q.mapIso (mapHomologicalComplexExtendIso G J extN).symm⟩

end EvalCone

end Masullo.ADII.Descent
