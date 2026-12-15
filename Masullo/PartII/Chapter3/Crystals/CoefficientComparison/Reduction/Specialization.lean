module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Diagram
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The prescribed reduction on completed projective coefficients

ADIV v1, Theorem 4.1.4, p. 20 and Complete II.3.4.1.3.
Taking summands must establish invertibility of the prescribed map,
so that the result can be used with maps between different charts.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ModuleCat ChartDescent
open scoped TensorProduct ChangeOfRings
attribute [local instance] CrystalSpace.smooth HasDerivedCategory.standard reduction_additive
universe u

section

private theorem iso_on_projectives {S : Type u} [CommRing S]
    {V : Type*} [Category V] [Preadditive V]
    {F G : ModuleCat.{u} S ⥤ V} [F.Additive] [G.Additive] (τ : F ⟶ G)
    (h : IsIso (τ.app (ModuleCat.of S S))) (M : ModuleCat.{u} S)
    (hf : Module.Finite S M ∧ Module.Projective S M) : IsIso (τ.app M) := by
  obtain ⟨_, _⟩ := hf
  obtain ⟨n, b, d, hd⟩ := dual_frame M
  let L := ModuleCat.of S S
  let i (j : Fin n) : L ⟶ M := ofHom (LinearMap.toSpanSingleton S M (b j))
  have he : ∑ j, d j ≫ i j = 𝟙 M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.sum_apply, LinearMap.comp_apply]
    exact hd x
  let g (j : Fin n) := G.map (d j) ≫ inv (τ.app L) ≫ F.map (i j)
  refine ⟨⟨∑ j, g j, ?_, ?_⟩⟩
  · rw [Preadditive.comp_sum, ← F.map_id, ← he, F.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    rw [← Category.assoc, ← τ.naturality, Category.assoc, IsIso.hom_inv_id_assoc, F.map_comp]
  · rw [Preadditive.sum_comp, ← G.map_id, ← he, G.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    rw [Category.assoc, Category.assoc, τ.naturality, IsIso.inv_hom_id_assoc, G.map_comp]

variable {A : Type u} [CommRing A] (G : GlobalPrism A)
local notation "q" => Ideal.Quotient.mk G.I
local notation "A₀" => A ⧸ G.I

private def singleReduction :
    DerivedCategory.singleFunctor (ModuleCat.{u} A) 0 ⋙ derivedReduction G ⟶
      extendScalars q ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} (A₀)) 0 :=
  let E := extendScalars.{u,u,u} q
  let δ := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q).comparison
  Functor.whiskerLeft (CochainComplex.singleFunctor _ 0) δ ≫
    Functor.whiskerRight (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).hom
      DerivedCategory.Q

/-- Natural lift of a map of ordinary diagrams to derived reduction. -/
theorem lift_diagram {C : Type u} [SmallCategory C]
    {P : C ⥤ ModuleCat.{u} A} {N : C ⥤ ModuleCat.{u} (A₀)}
    (k : P ⋙ extendScalars q ⟶ N) (h : ∀ i, IsIso (liftReduction (G := G) (k.app i))) :
    ∃ e : P ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} A) 0 ⋙ derivedReduction G ≅
        N ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} (A₀)) 0,
      ∀ i, e.hom.app i = liftReduction (G := G) (k.app i) := by
  let τ : P ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} A) 0 ⋙ derivedReduction G ⟶
      N ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} (A₀)) 0 :=
    Functor.whiskerLeft P (singleReduction G) ≫ Functor.whiskerRight k
      (DerivedCategory.singleFunctor (ModuleCat.{u} (A₀)) 0)
  have he (i : C) : τ.app i = liftReduction (G := G) (k.app i) := Category.assoc _ _ _
  have hi (i : C) : IsIso (τ.app i) := (he i).symm ▸ h i
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact ⟨asIso τ, he⟩

/-- Changing the two module identifications preserves invertibility of the derived lift. -/
theorem lift_conjugate {M M' : ModuleCat.{u} A} {N N' : ModuleCat.{u} (A₀)}
    (k : (extendScalars q).obj M ⟶ N) (hk : IsIso (liftReduction (G := G) k))
    (v : M' ≅ M) (w : N ≅ N') :
    IsIso (liftReduction (G := G) ((extendScalars q).map v.hom ≫ k ≫ w.hom)) := by
  let T := DerivedCategory.singleFunctor (ModuleCat.{u} (A₀)) 0
  let U := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0 ⋙ derivedReduction G
  let δ := singleReduction G
  have he {L : ModuleCat.{u} A} {P : ModuleCat.{u} (A₀)} (m : (extendScalars q).obj L ⟶ P) :
      liftReduction (G := G) m = δ.app L ≫ T.map m := (Category.assoc _ _ _).symm
  have hn : U.map v.hom ≫ δ.app M = δ.app M' ≫ T.map ((extendScalars q).map v.hom) :=
    δ.naturality v.hom
  rw [he] at hk ⊢
  rw [T.map_comp, ← Category.assoc, ← hn, Category.assoc, T.map_comp, ← Category.assoc (δ.app M)]
  infer_instance

end

section

/-- The scalar change map is characterized by the unit of extension of
scalars. This works with an arbitrary presentation of the first quotient. -/
private theorem scalar_change {A R S T : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T]
    (i : A →+* S) (q : A →+* R) (p : S →+* T) (j : R →+* T) (h : p.comp i = j.comp q) :
    ∃ k : restrictScalars.{u} i ⋙ extendScalars q ⟶ extendScalars p ⋙ restrictScalars j,
      ∀ (M : ModuleCat.{u} S) (x : M),
        k.app M ((1 : R) ⊗ₜ[A,q] (x : (restrictScalars i).obj M)) =
          ((1 : T) ⊗ₜ[S,p] x : (extendScalars p).obj M) := by
  let V := restrictScalars.{u} i
  let W := extendScalars.{u,u,u} p ⋙ restrictScalars j
  let s : restrictScalars.{u} p ⋙ V ≅ restrictScalars j ⋙ restrictScalars q :=
    (restrictScalarsComp i p).symm ≪≫ restrictScalarsComp' q j _ h
  let a := (extendRestrictScalarsAdj q).whiskerRight (ModuleCat.{u} S)
  let η : V ⟶ W ⋙ restrictScalars q :=
    Functor.whiskerRight (extendRestrictScalarsAdj p).unit V ≫
      Functor.whiskerLeft (extendScalars p) s.hom
  refine ⟨(a.homEquiv V W).symm η, fun M x => ?_⟩
  have hh := (a.homEquiv V W).apply_symm_apply η
  rw [Adjunction.homEquiv_unit] at hh
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app hh M)) x

end

private theorem extend_additive {S T : Type u} [CommRing S] [CommRing T] (p : S →+* T) :
    (extendScalars.{u,u,u} p).Additive :=
  (extendRestrictScalarsAdj.{u} p).left_adjoint_additive

section Chart

variable {B : CrystalSpace.{u}} (D : AdicCharts B)
local notation "Pairs" => DiagonalChart B.toBase × SimplexCategory
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "q" => Ideal.Quotient.mk B.prism.I
local notation "π" i:max => AdicCharts.project D (Functor.obj (adicFirst B) i)

private theorem scalar_square (hc : B.prism.IsICrystalline) (i : Pairs) :
    (π i).comp (algebraMap B.ring _) = (firstScalar D i).comp q := by
  let S := i.1.completedEnvelope i.2.len B.normalization
  obtain ⟨e, he⟩ := i.1.completed_fibre i.2.len B.normalization hc
  apply RingHom.ext
  intro z
  apply (D.fibre i).injective
  have h := Algebra.TensorProduct.tmul_one_eq_one_tmul (A := A₀) (B := S) z
  exact (RingHom.congr_fun (D.reduce i) (algebraMap B.ring S z)).trans
    ((he (algebraMap B.ring S z)).symm.trans
      ((congrArg e h.symm).trans ((e.commutes (q z)).trans
        ((D.fibre i).apply_symm_apply _).symm)))

private theorem regular_change (i : Pairs) :
    let S := i.1.completedEnvelope i.2.len B.normalization
    let T := i.1.completedPD i.2.len
    let U := ModuleCat.of S S
    ∃ d : (restrictScalars (firstScalar D i)).obj ((extendScalars (π i)).obj U) ≅
        ModuleCat.of (A₀) T,
      ∀ x : S, d.hom (gen (π i) (M := U) x) = i.1.completedReduction i.2.len B.normalization x := by
  intro S T U
  let W := D.rings.obj (op (op ((adicFirst B).obj i)))
  let e : (extendScalars (π i)).obj U ≅ ModuleCat.of W W :=
    let _ : Algebra S W := (π i).toAlgebra
    (TensorProduct.AlgebraTensorModule.rid S W W).toModuleIso
  let L := (restrictScalars (firstScalar D i)).obj (ModuleCat.of W W)
  let g : L ≃ₗ[ A₀ ] T :=
    { __ := (D.fibre i).toAddEquiv
      map_smul' := fun z x => (map_mul (D.fibre i) (firstScalar D i z) x).trans
        ((congrArg (· * D.fibre i x) ((D.fibre i).apply_symm_apply _)).trans
          (Algebra.smul_def _ _).symm) }
  refine ⟨(restrictScalars (firstScalar D i)).mapIso e ≪≫ g.toModuleIso, fun x => ?_⟩
  exact (congrArg (D.fibre i) (mul_one ((π i) x))).trans (RingHom.congr_fun (D.reduce i) x)

private def restrict_regular (A S : Type u) [CommRing A] [CommRing S] [Algebra A S] :
    (restrictScalars (algebraMap A S)).obj (ModuleCat.of S S) ≅ ModuleCat.of A S :=
  (AddEquiv.toLinearEquiv
    (M := ↑((restrictScalars (algebraMap A S)).obj (ModuleCat.of S S))) (M₂ := S)
    (by rfl) (fun s x => (Algebra.smul_def s (show S from x)).symm)).toModuleIso

private theorem change_isIso (hc : B.prism.IsICrystalline) (i : Pairs) :
    let S := i.1.completedEnvelope i.2.len B.normalization
    let U := ModuleCat.of S S
    let V := restrictScalars.{u} (algebraMap B.ring S)
    let E := extendScalars.{u,u,u} q
    let W := extendScalars.{u,u,u} (π i) ⋙ restrictScalars (firstScalar D i)
    ∀ k : V ⋙ E ⟶ W, (∀ x : U, k.app U (gen q (M := V.obj U) x) = gen (π i) x) →
      IsIso (k.app U) ∧ IsIso ((singleReduction B.prism).app (V.obj U)) := by
  intro S U V E W k hk
  let N := ModuleCat.of B.ring S
  let T := DerivedCategory.singleFunctor (ModuleCat.{u} (A₀)) 0
  let a : V.obj U ≅ N := restrict_regular B.ring S
  let δ := singleReduction B.prism
  let l := (i.1.tensorMap_exists i.2.len B.normalization).exists.choose
  have hd : IsIso (δ.app N) := by
    let Z := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q
    have hZ : IsIso (Z.comparison.app ((CochainComplex.singleFunctor _ 0).obj N)) :=
      i.1.completed_derived i.2.len B.normalization hc
    change IsIso (Z.comparison.app ((CochainComplex.singleFunctor _ 0).obj N) ≫
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).hom.app N))
    exact IsIso.comp_isIso' hZ (Functor.map_isIso _ _)
  have hl : IsIso (δ.app N ≫ T.map l) := by
    rw [show δ.app N ≫ T.map l = i.1.derivedFibreMap i.2.len B.normalization from Category.assoc _ _ _]
    exact i.1.derivedFibreMap_isIso i.2.len B.normalization hc
  have := (isIso_comp_left_iff (δ.app N) _).mp hl
  have : IsIso l := isIso_of_reflects_iso l T
  obtain ⟨d, hd'⟩ := regular_change D i
  have h : k.app U ≫ d.hom = E.map a.hom ≫ l := by
    apply AdicComparison.ext_gen q
    intro x
    exact (congrArg d.hom (hk x)).trans ((hd' x).trans
      (((i.1.tensorMap_exists i.2.len B.normalization).exists.choose_spec (a.hom x)).symm.trans
        (congrArg l (AdicComparison.map_gen q a.hom x).symm)))
  exact ⟨IsIso.of_isIso_fac_right h, IsIso.of_isIso_fac_right (δ.naturality a.hom).symm⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The isomorphism on a projective
coefficient sends the residue of x to the first adic projection of x.
Its *specified* derived lift is invertible. -/
theorem projective_specialization (hc : B.prism.IsICrystalline) (i : Pairs)
    (M : ModuleCat.{u} (i.1.completedEnvelope i.2.len B.normalization))
    (hf : Module.Finite (i.1.completedEnvelope i.2.len B.normalization) M ∧
      Module.Projective (i.1.completedEnvelope i.2.len B.normalization) M) :
    let S := i.1.completedEnvelope i.2.len B.normalization
    let V := (restrictScalars (algebraMap B.ring S)).obj M
    ∃ k : (extendScalars q).obj V ≅ (restrictScalars (firstScalar D i)).obj
        ((extendScalars (π i)).obj M),
      (∀ x : M, k.hom (gen q (M := V) x) = gen (π i) x) ∧
        IsIso (liftReduction (G := B.prism) k.hom) := by
  intro S V
  let U := restrictScalars.{u} (algebraMap B.ring S)
  let T := DerivedCategory.singleFunctor (ModuleCat.{u} (A₀)) 0
  obtain ⟨k, hk⟩ := scalar_change (algebraMap B.ring S) q (π i)
    (firstScalar D i) (scalar_square D hc i)
  obtain ⟨h₁, h₂⟩ := change_isIso D hc i k (hk _)
  have : (extendScalars.{u,u,u} (R := S) (π i)).Additive :=
    extend_additive (π i)
  have : (derivedReduction B.prism).Additive :=
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q).additive
  have hkM : IsIso (k.app M) := iso_on_projectives k h₁ M hf
  have hδ : IsIso ((singleReduction B.prism).app V) :=
    iso_on_projectives (Functor.whiskerLeft U (singleReduction B.prism)) h₂ M hf
  let v := asIso (k.app M)
  refine ⟨v, hk M, ?_⟩
  have hid : liftReduction (G := B.prism) v.hom =
      (singleReduction B.prism).app V ≫ T.map v.hom := (Category.assoc _ _ _).symm
  exact (congrArg IsIso hid).mpr (IsIso.comp_isIso' hδ (T.map_isIso v.hom))

end Chart
end Masullo.ADIV.CoefficientReduction
