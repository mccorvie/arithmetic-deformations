module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Gluing
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Sheaf
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! Underlying quasi-coherent module of a crystal over an affine base. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris ModuleCat
open scoped AlgebraicGeometry TensorProduct
universe u

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}

private theorem bijective (f : R →+* S) (hf : Function.Bijective f)
    (g : M ⟶ (restrictScalars f).obj N)
    (hg : IsIso (((extendRestrictScalarsAdj f).homEquiv M N).symm g)) : Function.Bijective g := by
  let e := RingEquiv.ofBijective f hf
  let adj := extendRestrictScalarsAdj e.toRingHom
  let a := adj.homEquiv M N
  have : IsIso (a.symm g) := hg
  have h : IsIso (adj.unit.app M ≫ (restrictScalars e.toRingHom).map (a.symm g)) := by infer_instance
  have h' : IsIso (a (a.symm g)) := h
  have hi : IsIso g := (congrArg (fun u : M ⟶ (restrictScalars e.toRingHom).obj N =>
    IsIso u) (a.apply_symm_apply g)).mp h'
  exact ConcreteCategory.bijective_of_isIso g

private theorem away (f : R →+* S) (b : R) (hl : letI := f.toAlgebra; IsLocalization.Away b S)
    (g : M ⟶ (restrictScalars f).obj N)
    (hg : IsIso (((extendRestrictScalarsAdj f).homEquiv M N).symm g)) :
    (∀ y : N, ∃ (n : ℕ) (x : M), g x = f (b ^ n) • y) ∧
      ∀ x y, g x = g y → ∃ n : ℕ, b ^ n • x = b ^ n • y := by
  let := f.toAlgebra
  have : IsLocalization.Away b S := hl
  let : Module R N := Module.compHom N f
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let l : M →ₗ[R] N := g.hom
  let a := (extendRestrictScalarsAdj f).homEquiv M N
  have hloc : IsLocalizedModule (.powers b) l := by
    rw [isLocalizedModule_iff_isBaseChange (.powers b) S]
    exact IsBaseChange.of_equiv (asIso (a.symm g)).toLinearEquiv fun x =>
      congrArg (fun k : M ⟶ (restrictScalars f).obj N => k x) (a.apply_symm_apply g)
  constructor
  · intro y
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (.powers b) l y
    exact ⟨n, x, hx.symm⟩
  · intro x y h
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := .powers b) (f := l) h
    exact ⟨n, hn⟩

end BaseChange

section Basis
variable {H : Situation.{u}} (G : GlobalCris.Crystal H) [IsAffine H.S.scheme]

private def whole (U : H.X.affineOpens) : GlobalCris.Object H :=
  closed ⟨⟨⊤, isAffineOpen_top _⟩, U, fun _ _ => trivial⟩

private theorem dp {B C : DividedPowerRing.{u}} (f : B →+* C)
    (h : B.ideal = ⊥) : B.dividedPowers.IsDPMorphism C.dividedPowers f := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_
  · exact fun x hx => (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private def arrow {X Y : GlobalCris.Object H}
    (hX : Function.Bijective X.D.augmentation) (hY : Function.Bijective Y.D.augmentation)
    (hv : X.chart.V.1 ≤ Y.chart.V.1) (hu : X.chart.U.1 ≤ Y.chart.U.1) : X ⟶ Y := by
  let e := RingEquiv.ofBijective X.D.augmentation.toRingHom hX
  let w := (H.X.presheaf.map (homOfLE hu).op).hom
  let v := (H.S.scheme.presheaf.map (homOfLE hv).op).hom
  let u := e.symm.toRingHom.comp (w.comp Y.D.augmentation.toRingHom)
  have ht : Y.D.B.ideal = ⊥ := Y.D.ker_eq.symm.trans
    ((RingHom.injective_iff_ker_eq_bot Y.D.augmentation.toRingHom).mp hY.1)
  have eq : (algebraMap X.chart.A X.chart.base.R).comp v = w.comp (algebraMap Y.chart.A Y.chart.base.R) :=
    congrArg CommRingCat.Hom.hom ((H.f.map_appLE X.chart.over (homOfLE hv).op).trans
      (H.f.appLE_map Y.chart.over (homOfLE hu).op).symm)
  refine ⟨hv, hu, u, dp u ht, ?_, fun b => e.apply_symm_apply _⟩
  intro x
  exact e.injective ((e.apply_symm_apply _).trans ((congrArg w (Y.D.augmentation.commutes x)).trans
    ((RingHom.congr_fun eq x).symm.trans (X.D.augmentation.commutes _).symm)))

private theorem unique {X Y : GlobalCris.Object H} (hX : Function.Bijective X.D.augmentation)
    (f g : X ⟶ Y) : f = g :=
  GlobalCris.Hom.ext (RingHom.ext fun b => hX.1 ((f.aug_comm b).trans (g.aug_comm b).symm))

private def incl (U V : H.X.affineOpens) (h : V.1 ≤ U.1) : whole (H := H) V ⟶ whole U :=
  let w := (H.X.presheaf.map (homOfLE h).op).hom
  ⟨le_rfl, h, w, dp (B := (whole (H := H) U).D.B) (C := (whole (H := H) V).D.B) w rfl, fun a => ConcreteCategory.congr_hom
    ((H.f.appLE_map (whole (H := H) U).chart.over (homOfLE h).op).trans
      (H.f.map_appLE (whole (H := H) V).chart.over (𝟙 (op ⊤))).symm) a, fun _ => rfl⟩

private def moduleOn (U : H.X.affineOpens) : ModuleCat.{u} Γ(H.X, U.1) :=
  moduleAt G (whole U)

private def affine : AffineModule H.X where
  val U := moduleOn G U
  res {U V} h := {
    toFun := ((coefficients H).obj G).map (incl (H := H) U V h).op
    map_add' := map_add _
    map_smul' := ((coefficients H).obj G).map_smul (incl (H := H) U V h).op }
  identity U x := (((coefficients H).obj G).congr_map_apply (congrArg Quiver.Hom.op
    (unique Function.bijective_id (incl U U le_rfl) (𝟙 _))) x).trans
      (((coefficients H).obj G).map_id_apply _ _)
  comp {U V W} h k x := (((coefficients H).obj G).map_comp_apply
    (incl (H := H) U V h).op (incl V W k).op x).symm.trans
      (((coefficients H).obj G).congr_map_apply (congrArg Quiver.Hom.op
        (unique Function.bijective_id _ (incl U W (k.trans h)))) _)
  away U b := by
    let V : H.X.affineOpens := ⟨H.X.basicOpen b, U.2.basicOpen b⟩
    let f := incl (H := H) U V (H.X.basicOpen_le b)
    exact away (M := moduleOn G U) (N := moduleOn G V)
      (R := Γ(H.X, U.1)) (S := Γ(H.X, V.1))
      (H.X.presheaf.map (homOfLE (H.X.basicOpen_le b)).op).hom b (U.2.isLocalization_basicOpen b)
      (((coefficients H).obj G).map f.op) ((coefficients_isCrystal G).2 f)

private def compare (T : GlobalCris.Object H) (hT : Function.Bijective T.D.augmentation) :
    T ⟶ whole (H := H) T.chart.U := arrow hT Function.bijective_id le_top le_rfl

private theorem compare_ring (T : GlobalCris.Object H) (hT : Function.Bijective T.D.augmentation)
    (x : T.chart.base.R) : T.D.augmentation ((compare T hT).ring x) = x :=
  ((compare T hT).aug_comm x).trans (ConcreteCategory.congr_hom (H.X.presheaf.map_id (op T.chart.U.1)) x)

private theorem compare_bijective (T : GlobalCris.Object H) (hT : Function.Bijective T.D.augmentation) :
    Function.Bijective (((coefficients H).obj G).map (compare T hT).op) := by
  refine bijective (R := (whole (H := H) T.chart.U).D.B) (S := T.D.B)
    (M := moduleOn G T.chart.U) (N := moduleAt G T) (compare T hT).ring ?_
    (((coefficients H).obj G).map (compare T hT).op) ((coefficients_isCrystal G).2 _)
  exact ⟨(show Function.LeftInverse T.D.augmentation (compare T hT).ring from
    compare_ring T hT).injective, fun x => ⟨T.D.augmentation x, hT.1 (compare_ring T hT _)⟩⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Over an affine base, a crystal gives a
quasi-coherent module with natural identifications at all trivial thickenings,
also over smaller base opens. -/
theorem closedSections_exists :
    ∃ M : H.X.Modules, M.IsQuasicoherent ∧ Nonempty (ClosedSections G M) := by
  obtain ⟨M, hM, e, he⟩ := (affine G).realize
  let L := (coefficients H).obj G
  let v (T : GlobalCris.Object H) (hT : Function.Bijective T.D.augmentation) :
      (affine G).val T.chart.U ≃+ moduleAt G T :=
    AddEquiv.ofBijective (L.map (compare T hT).op).hom.toAddMonoidHom (compare_bijective G T hT)
  let z (T : GlobalCris.Object H) (hT : Function.Bijective T.D.augmentation) :
      T.chart.sections M ≃+ moduleAt G T := (e T.chart.U).toAddEquiv.trans (v T hT)
  refine ⟨M, hM, ⟨⟨fun T hT => (z T hT).symm, ?_, ?_⟩⟩⟩
  · intro T hT b m
    obtain ⟨x, rfl⟩ := (z T hT).surjective m
    rw [(z T hT).symm_apply_apply]
    apply (z T hT).symm_apply_eq.mpr
    have hb : (compare T hT).ring (T.D.augmentation b) = b := hT.1 (compare_ring T hT _)
    exact (congrArg (fun r : T.D.B => r • z T hT x) hb.symm).trans
      ((L.map_smul (compare T hT).op (T.D.augmentation b) (e T.chart.U x)).symm.trans
        (congrArg (v T hT) ((e T.chart.U).map_smul (T.D.augmentation b) x).symm))
  · intro X Y hX hY f m
    obtain ⟨x, rfl⟩ := (z Y hY).surjective m
    rw [(z Y hY).symm_apply_apply]
    apply (z X hX).symm_apply_eq.mpr
    let g := incl (H := H) Y.chart.U X.chart.U f.openLE
    have h := unique hX (f ≫ compare Y hY) (compare X hX ≫ g)
    exact (L.map_comp_apply (compare Y hY).op f.op (e Y.chart.U x)).symm.trans
      ((L.congr_map_apply (congrArg Quiver.Hom.op h) _).trans
        ((L.map_comp_apply g.op (compare X hX).op _).trans
          (congrArg (v X hX) (he Y.chart.U X.chart.U f.openLE x).symm)))

end Basis
end Masullo.ADIV.FibreConnection
