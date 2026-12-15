module

public import Masullo.PartII.Chapter3.Crystals.SpecialFibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.Over
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Basis
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Horizontal
import Masullo.GeneralBases.Sec6_Forms
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamWedge

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.5. The inverse-image action on the twisted complex. -/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory Opposite GlobalCris TopologicalSpace
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth
universe u

section
variable {H : Situation.{u}} {M : H.X.Modules} {conn : ZariskiConnection M}
  (T : TwistedDeRham conn) (c : Chart H)

/-- On a chart the sections admit the whole action of the structure ring. -/
@[expose] def scale (k : ℕ) (r : c.base.R) :
    (T.complex.X k).obj.obj (op c.U.1) ⟶ (T.complex.X k).obj.obj (op c.U.1) :=
  AddCommGrpCat.ofHom ((T.sections c k).symm.toAddMonoidHom.comp
    ((DistribSMul.toAddMonoidHom (c.forms M k) r).comp (T.sections c k).toAddMonoidHom))

/-- Multiplication on exterior monomials acts on the coefficient. -/
theorem scale_monomial (k : ℕ) (r : c.base.R) (m : c.sections M) (t : Fin k → c.base.R) :
    scale T c k r ((T.sections c k).symm (c.monomial M m t)) =
      (T.sections c k).symm (c.monomial M (r • m) t) := by
  change (T.sections c k).symm (r • (T.sections c k) _) = _
  rw [AddEquiv.apply_symm_apply]
  exact congrArg (T.sections c k).symm (TensorProduct.smul_tmul' _ _ _).symm

/-- Affine restrictions intertwine the chart actions. -/
theorem scale_restrict {d : Chart H} (h : d.U.1 ≤ c.U.1) (hv : d.V.1 ≤ c.V.1)
    (k : ℕ) (r : c.base.R) :
    scale T c k r ≫ (T.complex.X k).obj.map (homOfLE h).op =
      (T.complex.X k).obj.map (homOfLE h).op ≫
        scale T d k (H.X.presheaf.map (homOfLE h).op r) := by
  apply T.section_ext c k
  intro m t
  have res (m' : c.sections M) :=
    (T.sections d k).eq_symm_apply.mpr (T.laws.restrict h hv k m' t)
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, scale_monomial, res, res]
  erw [scale_monomial T d k]
  exact congrArg (fun x => (T.sections d k).symm (d.monomial M x _))
    (M.val.map_smul (homOfLE h).op r m)

/-- The wedge map appearing in the differential law is linear on one-forms. -/
theorem wedge_smul (M : H.X.Modules) (k : ℕ) (t : Fin k → c.base.R)
    (w : c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R →+ c.forms M (k+1))
    (hw : ∀ m b, w (m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R b) =
      c.monomial M m (Fin.cons b t)) (r : c.base.R) (x) :
    w (r • x) = r • w x := by
  have he : w.comp (DistribSMul.toAddMonoidHom
      (c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R) r) =
      (DistribSMul.toAddMonoidHom (c.forms M (k+1)) r).comp w := by
    apply FibreConnection.tensor_addHom_ext_of_span _
      (KaehlerDifferential.span_range_derivation c.A c.base.R)
    intro m b
    simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
    rw [TensorProduct.smul_tmul', hw, hw]
    exact (TensorProduct.smul_tmul' _ _ _).symm
  exact DFunLike.congr_fun he x

/-- The Leibniz term vanishes for a scalar with zero relative differential. -/
theorem scale_d (k : ℕ) (r : c.base.R) (hr : KaehlerDifferential.D c.A c.base.R r = 0) :
    scale T c k r ≫ (T.complex.d k (k+1)).hom.app (op c.U.1) =
      (T.complex.d k (k+1)).hom.app (op c.U.1) ≫ scale T c (k+1) r := by
  apply T.section_ext c k
  intro m t
  obtain ⟨w, hw, hd⟩ := T.laws.differential c k t
  have form (m' : c.sections M) := (T.sections c (k+1)).eq_symm_apply.mpr (hd m')
  have hn : conn.nabla c (r • m) = r • conn.nabla c m := by
    rw [TauCeti.ModuleConnection.leibniz, hr, TensorProduct.tmul_zero, add_zero]
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, scale_monomial, form, form, hn,
    wedge_smul c M k t w hw]
  change _ = (T.sections c (k+1)).symm (r • (T.sections c (k+1)) _)
  rw [AddEquiv.apply_symm_apply]

open Stacks.AlgebraicGeometry.AffineOpenDeRham in
/-- The actual inverse-image scalars have zero differential, even for sections
which need not come from global functions on the base. -/
theorem inverseImage_d (g : H.X ⟶ H.S.scheme) (hg : H.f = g)
    (r : ((TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj
    H.S.scheme.sheaf).obj.obj (op c.U.1)) :
    KaehlerDifferential.D c.A c.base.R
      ((inverseImageStructureMap g).hom.app (op c.U.1) r) = 0 := by
  subst g
  let e := kaehlerSectionsEquiv H.f c.U.2 c.V.2 c.over
  apply e.injective
  refine Eq.trans ?_ (map_zero e).symm
  exact (kaehlerSectionsEquiv_d H.f c.U.2 c.V.2 c.over _).trans
    ((Scheme.Hom.universalRelativeDerivation H.f).d_app r)

end

section
variable (B : CrystalSpace.{u})


/-- The opens of the diagonal charts contain the whole affine basis. -/
theorem diagonalBasis :
    Opens.IsBasis (Set.range (fun C : DiagonalChart B.toBase => C.U)) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  obtain ⟨V, hV, hxV, h⟩ := exists_isAffineOpen_mem_and_subset hx
  exact ⟨V, diagonalChart_exists B.normalization V hV, hxV, h⟩

variable {B} {M : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  (T : TwistedDeRham conn)

/-- Restrict the chart action to sections of the inverse-image ring. -/
@[instance_reducible, expose] def chartModule (k : ℕ) (C : DiagonalChart B.toBase) :
    Module ((deRhamBaseRing B.toBase).obj.obj (op C.U)) ((T.complex.X k).obj.obj (op C.U)) :=
  let c := specialFibreChart B C
  letI : Module ((deRhamBaseRing B.toBase).obj.obj (op C.U)) (c.forms M k) :=
    Module.compHom (c.forms M k) (show _ →+* c.base.R from
      ((inverseImageStructureMap B.toBase).hom.app (op C.U)).hom)
  (T.sections c k).module ((deRhamBaseRing B.toBase).obj.obj (op C.U))

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Enrich the twisted complex over the
inverse image of the base structure sheaf. -/
theorem enrich :
    let f := B.toBase
    let V := SheafOfModules.toSheaf.{u} (deRhamBaseRing f)
    letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    ∃ (Ω : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ)
      (ψ : (V.mapHomologicalComplex _).obj Ω ≅ T.complex),
      ∀ k (C : DiagonalChart f) r x,
        (ψ.inv.f k).hom.app (op C.U) ((chartModule T k C).smul r x) =
          r • (show (Ω.X k).val.obj (op C.U) from (ψ.inv.f k).hom.app (op C.U) x) := by
  apply enrichBasis (diagonalBasis B) (deRhamBaseRing B.toBase) T.complex (chartModule T)
  · intro k C D g r x
    let a := (inverseImageStructureMap B.toBase).hom
    have h := scale_restrict T (specialFibreChart B C) (d := specialFibreChart B D)
      (leOfHom g.unop) le_rfl k (a.app (op C.U) r)
    exact (ConcreteCategory.congr_hom h x).trans
      (congrArg (fun b => scale T (specialFibreChart B D) k b ((T.complex.X k).obj.map g x))
        (ConcreteCategory.congr_hom (a.naturality g).symm r))
  · intro k C r x
    have hf : (specialFibreSituation B).f = B.toBase := by
      change B.toBase ≫ Spec.map (𝟙 _) = _
      rw [Spec.map_id, Category.comp_id]
    exact ConcreteCategory.congr_hom (scale_d T (specialFibreChart B C) k _
      (inverseImage_d (specialFibreChart B C) B.toBase hf r)) x

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Base scalars on an open, before applying the structural map. -/
def baseSection (U : X.Opens) : (A ⧸ G.I) →+* (deRhamBaseRing f).obj.obj (op U) :=
  let S := Spec (CommRingCat.of (A ⧸ G.I))
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).unit.app S.sheaf
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  (B.presheaf.map i).hom.comp (((B.presheaf.map (𝟙 (op ⊤))).hom.comp
    (η.hom.app (op ⊤)).hom).comp (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv.hom)

/-- The scalar action in the prescribed underlying presheaf is restriction
along the inverse-image unit. -/
theorem baseSection_smul (U : X.Opens) (P : _root_.SheafOfModules.{u} (deRhamBaseRing f))
    (z : A ⧸ G.I) (x : P.val.obj (op U)) :
    baseSection f U z • x =
      z • (show ((baseModulePresheaf f).obj P).obj (op U) from x) := by rfl

/-- Composing the unit with the structural map gives the chart algebra map. -/
theorem baseSection_image (U : X.Opens) (z : A ⧸ G.I) :
    (inverseImageStructureMap f).hom.app (op U) (baseSection f U z) = openScalars f U z := by
  let S := Spec (CommRingCat.of (A ⧸ G.I))
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  let q := (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv
  let t := (adj.unit.app S.sheaf).hom.app (op ⊤)
  let a := (inverseImageStructureMap f).hom
  have h : t ≫ a.app (op ⊤) = f.appTop :=
    congrArg (fun g => g.hom.app (op ⊤))
      ((adj.homEquiv_unit S.sheaf X.sheaf (inverseImageStructureMap f)).symm.trans
        ((adj.homEquiv S.sheaf X.sheaf).apply_symm_apply ⟨f.c⟩))
  have h' : q ≫ t ≫ B.presheaf.map (𝟙 (op ⊤)) ≫ B.presheaf.map i ≫ a.app (op U) =
      q ≫ f.appTop ≫ X.presheaf.map i := by
    erw [B.presheaf.map_id, Category.id_comp, ← h, Category.assoc]
    exact congrArg (fun k => q ≫ t ≫ k) (a.naturality i)
  exact ConcreteCategory.congr_hom h' z

end

section
variable {B : CrystalSpace.{u}} {M : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  (T : TwistedDeRham conn)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The underlying presheaf over the residue ring
acts through the coefficient factor in every degree on every diagonal chart. -/
theorem enrichedDeRham :
    let f := B.toBase
    let U := baseModulePresheaf f
    let V := SheafOfModules.toSheaf.{u} (deRhamBaseRing f)
    letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    ∃ (Ω : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ)
      (ψ : (V.mapHomologicalComplex _).obj Ω ≅ T.complex),
      ∀ (C : DiagonalChart f) (k : ℕ) (m : (specialFibreChart B C).sections M)
        (t : Fin k → Γ(B.scheme, C.U)) (z : B.ring ⧸ B.prism.I),
        let c := specialFibreChart B C
        let readForm := fun m' => ((ψ.inv.f k).hom.app (op C.U)) ((T.sections c k).symm (c.monomial M m' t))
        readForm ((show c.base.R from openScalars f C.U z) • m) =
          z • (show (U.obj (Ω.X k)).obj (op C.U) from readForm m) := by
  intro f U V
  obtain ⟨Ω, ψ, hψ⟩ := enrich T
  refine ⟨Ω, ψ, ?_⟩
  intro C k m t z c readForm
  let r := baseSection f C.U z
  let x := (T.sections c k).symm (c.monomial M m t)
  have hx : (chartModule T k C).smul r x =
      (T.sections c k).symm (c.monomial M ((show c.base.R from openScalars f C.U z) • m) t) := by
    have e := scale_monomial T c k ((inverseImageStructureMap f).hom.app (op C.U) r) m t
    exact e.trans (congrArg (fun b : c.base.R => (T.sections c k).symm
      (c.monomial M (b • m) t)) (baseSection_image f C.U z))
  exact (congrArg ((ψ.inv.f k).hom.app (op C.U)) hx.symm).trans
    ((hψ k C r x).trans (baseSection_smul f C.U (Ω.X k) z _))

end

section
variable {H : Situation.{u}} {M : H.X.Modules} {conn : ZariskiConnection M}
  (T T' : TwistedDeRham conn)

/-- The identity on the actual module of forms, in the two sets of coordinates. -/
def chartIso (c : Chart H) (k : ℕ) :
    (T.complex.X k).obj.obj (op c.U.1) ≅ (T'.complex.X k).obj.obj (op c.U.1) :=
  ((T.sections c k).trans (T'.sections c k).symm).toAddCommGrpIso

/-- Both choices give the same value on every chart form. -/
theorem chartIso_apply (c : Chart H) (k : ℕ) (x : c.forms M k) :
    (chartIso T T' c k).hom ((T.sections c k).symm x) = (T'.sections c k).symm x :=
  congrArg (T'.sections c k).symm ((T.sections c k).apply_symm_apply x)

/-- The change of coordinates respects restriction to smaller chart opens. -/
theorem chartIso_natural (c d : Chart H) (h : d.U.1 ≤ c.U.1) (hv : d.V.1 ≤ c.V.1) (k : ℕ) :
    (T.complex.X k).obj.map (homOfLE h).op ≫ (chartIso T T' d k).hom =
      (chartIso T T' c k).hom ≫ (T'.complex.X k).obj.map (homOfLE h).op := by
  apply T.section_ext c k
  intro m t
  have r := (T.sections d k).eq_symm_apply.mpr (T.laws.restrict h hv k m t)
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, r, chartIso_apply, chartIso_apply]
  exact ((T'.sections d k).eq_symm_apply.mpr (T'.laws.restrict h hv k m t)).symm

/-- The differential is independent of the chosen wedge map, by generation
of the source by tensors of coefficients and exact one-forms. -/
theorem chartIso_d (c : Chart H) (k : ℕ) :
    (chartIso T T' c k).hom ≫ (T'.complex.d k (k+1)).hom.app (op c.U.1) =
      (T.complex.d k (k+1)).hom.app (op c.U.1) ≫ (chartIso T T' c (k+1)).hom := by
  apply T.section_ext c k
  intro m t
  obtain ⟨w, hw, hd⟩ := T.laws.differential c k t
  obtain ⟨w', hw', hd'⟩ := T'.laws.differential c k t
  have he : w = w' := FibreConnection.tensor_addHom_ext_of_span _
    (KaehlerDifferential.span_range_derivation c.A c.base.R)
    (fun x z => (hw x z).trans (hw' x z).symm)
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, chartIso_apply,
    (T.sections c (k+1)).eq_symm_apply.mpr (hd m), chartIso_apply, he]
  exact (T'.sections c (k+1)).eq_symm_apply.mpr (hd' m)

end

section
variable {B : CrystalSpace.{u}} {M : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  (T T' : TwistedDeRham conn)

/-- Glue the chart comparisons in a fixed degree. -/
theorem termIso (k : ℕ) :
    ∃ e : T.complex.X k ≅ T'.complex.X k, ∀ C : DiagonalChart B.toBase,
      e.hom.hom.app (op C.U) = (chartIso T T' (specialFibreChart B C) k).hom := by
  let P := T.complex.X k
  let Q := T'.complex.X k
  let D := inducedFunctor (fun C : DiagonalChart B.toBase => C.U)
  let α : D.op ⋙ P.obj ⟶ D.op ⋙ Q.obj :=
    { app := fun i => (chartIso T T' (specialFibreChart B i.unop) k).hom
      naturality := fun i j g =>
        chartIso_natural T T' (specialFibreChart B i.unop) (specialFibreChart B j.unop)
          (leOfHom (D.map g.unop)) le_rfl k }
  let f : P ⟶ Q := ⟨TopCat.Sheaf.restrictHomEquivHom P.obj Q (diagonalBasis B) α⟩
  have hf (C : DiagonalChart B.toBase) :
      f.hom.app (op C.U) = (chartIso T T' (specialFibreChart B C) k).hom :=
    TopCat.Sheaf.extend_hom_app P.obj Q (diagonalBasis B) α C
  have : IsIso f := TopCat.Sheaf.isIso_iff_isIso_basis (diagonalBasis B) fun C => by
    exact (congrArg IsIso (hf C)).mpr (chartIso T T' (specialFibreChart B C) k).isIso_hom
  exact ⟨asIso f, hf⟩

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Any two twisted complexes for the same
connection are isomorphic by the identity in every chart coordinate system. -/
theorem twistedIso :
    ∃ e : T.complex ≅ T'.complex, ∀ (k : ℕ) (C : DiagonalChart B.toBase),
      let c := specialFibreChart B C
      ∀ x : c.forms M k, (e.hom.f k).hom.app (op C.U) ((T.sections c k).symm x) =
        (T'.sections c k).symm x := by
  choose e he using termIso T T'
  have hd (i j : ℕ) (h : (ComplexShape.up ℕ).Rel i j) :
      (e i).hom ≫ T'.complex.d i j = T.complex.d i j ≫ (e j).hom := by
    obtain rfl : j = i + 1 := h.symm
    apply Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext _ _ (diagonalBasis B)
    intro C
    exact (congrArg (· ≫ (T'.complex.d i (i+1)).hom.app (op C.U)) (he i C)).trans
      ((chartIso_d T T' (specialFibreChart B C) i).trans
        (congrArg ((T.complex.d i (i+1)).hom.app (op C.U) ≫ ·) (he (i+1) C).symm))
  refine ⟨HomologicalComplex.Hom.isoOfComponents e hd, ?_⟩
  intro k C c x
  change (e k).hom.hom.app (op C.U) _ = _
  rw [he]
  exact chartIso_apply T T' c k x

end
end Masullo.ADIV.CoefficientReduction
