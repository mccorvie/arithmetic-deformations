module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Basis
import StacksFrontier.AlgebraicGeometry.TorsionQuasicoherent.Local

/-! Extend the affine module to all opens by compatible families. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection.AffineModule
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry
universe u

variable {X : Scheme.{u}} (M : AffineModule X)

private def piece (U : X.Opens) (V : X.affineOpens) (h : V.1 ≤ U) : ModuleCat.{u} Γ(X, U) :=
  (ModuleCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom).obj (M.val V)

private def families (U : X.Opens) :
    Submodule Γ(X, U) (∀ V : {V : X.affineOpens // V.1 ≤ U}, M.piece U V.val V.property) where
  carrier := {x | ∀ V W (h : W.1 ≤ V.1) (k : V.1 ≤ U), M.toOpen V W h (x ⟨V, k⟩) = x ⟨W, h.trans k⟩}
  zero_mem' := fun V W h _ => (M.toOpen V W h).map_zero
  add_mem' := fun {x y} hx hy V W h k =>
    ((M.toOpen V W h).map_add (x ⟨V, k⟩) (y ⟨V, k⟩)).trans (congrArg₂ (· + ·) (hx V W h k) (hy V W h k))
  smul_mem' := by
    intro r x hx V W h k
    exact ((M.toOpen V W h).map_smulₛₗ (X.presheaf.map (homOfLE k).op r) (x ⟨V, k⟩)).trans
      (congrArg₂ HSMul.hSMul
        (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE k).op (homOfLE h).op) r).symm
        (hx V W h k))

private def restrict {U V : X.Opens} (h : V ≤ U) :
    M.families U →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] M.families V where
  toFun x := ⟨fun W => x.val ⟨W.val, W.property.trans h⟩, fun A B l k => x.property A B l (k.trans h)⟩
  map_add' := fun _ _ => rfl
  map_smul' r x := by
    apply Subtype.ext
    funext ⟨W, k⟩
    exact congrArg (fun a : Γ(X, W.1) => a • (show M.val W from x.val ⟨W, k.trans h⟩))
      (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE h).op (homOfLE k).op) r)

private def restriction {U V : X.Opens} (h : V ≤ U) :
    ModuleCat.of Γ(X, U) (M.families U) ⟶
      (ModuleCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom).obj
        (ModuleCat.of Γ(X, V) (M.families V)) := by
  let N := (ModuleCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom).obj
    (ModuleCat.of Γ(X, V) (M.families V))
  let f : M.families U →ₗ[Γ(X, U)] N :=
    { toFun := M.restrict h
      map_add' := (M.restrict h).map_add
      map_smul' := (M.restrict h).map_smulₛₗ }
  let g := ModuleCat.ofHom (Y := N) f
  exact g

private def presheaf : PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj U := ModuleCat.of _ (M.families U.unop)
  map f := M.restriction (leOfHom f.unop)
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private theorem sheaf : Presheaf.IsSheaf (Opens.grothendieckTopology X.carrier) M.presheaf.presheaf := by
  refine ((Presheaf.isSheaf_iff_isSheaf_forget _ M.presheaf.presheaf
    (forget AddCommGrpCat.{u})).trans (isSheaf_iff_isSheaf_of_type _ _)).mpr ?_
  intro O S hS x hx
  let P := fun V : X.Opens => ∃ h : V ≤ O, S (homOfLE h)
  have down {V W : X.Opens} (h : W ≤ V) : P V → P W :=
    fun ⟨k, hk⟩ => ⟨h.trans k, S.downward_closed hk (homOfLE h)⟩
  have cover (U : X.affineOpens) (h : U.1 ≤ O) : ∀ p ∈ U.1, ∃ V, P V ∧ p ∈ V := by
    intro p hp
    obtain ⟨V, f, hf, hpV⟩ := hS p (h hp)
    exact ⟨V, ⟨leOfHom f, hf⟩, hpV⟩
  let y := fun (V : X.affineOpens) (hv : P V.1) =>
    (show M.families V.1 from x (homOfLE hv.choose) hv.choose_spec).val ⟨V, le_rfl⟩
  have hy (V W : X.affineOpens) (h : W.1 ≤ V.1) (hv : P V.1) (hw : P W.1) :
      M.toOpen V W h (y V hv) = y W hw := by
    let z : M.families V.1 := x (homOfLE hv.choose) hv.choose_spec
    exact (z.property V W h le_rfl).trans (congrArg (fun t : M.families W.1 => t.val ⟨W, le_rfl⟩)
      (hx (homOfLE h) (𝟙 W.1) hv.choose_spec hw.choose_spec rfl))
  choose z hz using fun (U : X.affineOpens) (h : U.1 ≤ O) => M.amalgamate U P down (cover U h) y hy
  have hz' (V W : X.affineOpens) (h : W.1 ≤ V.1) (k : V.1 ≤ O) :
      M.toOpen V W h (z V k) = z W (h.trans k) := by
    refine M.separate W P down (cover W (h.trans k)) _ _ fun A l ha => ?_
    exact (M.comp (U := V) (V := W) (W := A) h l (z V k)).trans
      ((hz V k A (l.trans h) ha).trans (hz W _ A l ha).symm)
  let w : M.families O := ⟨fun A => z A.val A.property, hz'⟩
  refine ⟨w, ?_, ?_⟩
  · intro V f hf
    apply Subtype.ext
    funext ⟨A, h⟩
    have ha : P A.1 := down h ⟨leOfHom f, hf⟩
    exact (hz A (h.trans (leOfHom f)) A le_rfl ha |>.symm.trans
      (M.identity A _)).symm.trans (congrArg (fun t : M.families A.1 => t.val ⟨A, le_rfl⟩)
        (hx (𝟙 A.1) (homOfLE h) ha.choose_spec hf rfl))
  · intro w' hw'
    let t : M.families O := w'
    apply Subtype.ext
    funext ⟨A, h⟩
    refine M.separate A P down (cover A h) (t.val ⟨A, h⟩) (z A h) fun V k hv => ?_
    exact (t.property A V k h).trans ((congrArg (fun u : M.families V.1 => u.val ⟨V, le_rfl⟩)
      (hw' (homOfLE hv.choose) hv.choose_spec)).trans (hz A h V k hv).symm)

open Stacks.AlgebraicGeometry.QuasicoherentBaseChange
open Stacks.AlgebraicGeometry.TorsionQuasicoherent

private theorem qc (N : X.Modules)
    (e : ∀ U : X.affineOpens, Γ(N, U.1) ≃ₗ[Γ(X, U.1)] M.val U)
    (he : ∀ U V h x, e V (N.val.map (homOfLE h).op x) = M.toOpen U V h (e U x)) :
    N.IsQuasicoherent := by
  apply isQuasicoherent_of_isLocalizedModule_restrictₗ
  intro U hU b
  let V : X.affineOpens := ⟨U, hU⟩
  let W : X.affineOpens := ⟨X.basicOpen b, hU.basicOpen b⟩
  let h := X.basicOpen_le b
  let := moduleOfLE N h
  have : IsLocalization.Away b Γ(X, X.basicOpen b) := hU.isLocalization_basicOpen b
  have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen b) Γ(N, X.basicOpen b) := isScalarTowerOfLE N h
  constructor
  · intro r
    rw [← (Algebra.lsmul Γ(X, U) (A := Γ(X, X.basicOpen b)) Γ(X, U) Γ(N, X.basicOpen b)).commutes]
    exact (IsLocalization.map_units Γ(X, X.basicOpen b) r).map _
  · intro y
    obtain ⟨n, x, hx⟩ := (M.away V b).1 (e W y)
    obtain ⟨z, rfl⟩ := (e V).surjective x
    refine ⟨⟨z, ⟨b^n, n, rfl⟩⟩, (e W).injective ?_⟩
    exact ((e W).map_smul (X.presheaf.map (homOfLE h).op (b^n)) y).trans
      (hx.symm.trans (he V W h z).symm)
  · intro x y heq
    obtain ⟨n, hn⟩ := (M.away V b).2 (e V x) (e V y)
      ((he V W h x).symm.trans ((congrArg (e W) heq).trans (he V W h y)))
    exact ⟨⟨b^n, n, rfl⟩, (e V).injective (((e V).map_smul (b^n) x).trans
      (hn.trans ((e V).map_smul (b^n) y).symm))⟩

/-- Extend to a quasi-coherent module, retaining the identifications of
sections on all affine opens and their compatibility with restriction. -/
theorem realize :
    ∃ N : X.Modules, N.IsQuasicoherent ∧
      ∃ e : ∀ U : X.affineOpens, Γ(N, U.1) ≃ₗ[Γ(X, U.1)] M.val U,
        ∀ U V h x, e V (N.val.map (homOfLE h).op x) = M.toOpen U V h (e U x) := by
  let N : X.Modules := ⟨M.presheaf, M.sheaf⟩
  let e (U : X.affineOpens) : Γ(N, U.1) ≃ₗ[Γ(X, U.1)] M.val U :=
    { toFun := fun z => (show M.families U.1 from z).val ⟨U, le_rfl⟩
      invFun := fun y => (show M.families U.1 from
        ⟨fun V => M.toOpen U V.val V.property y,
          fun V W h k => M.comp (U := U) (V := V) (W := W) k h y⟩)
      left_inv := fun z => Subtype.ext (funext fun V =>
        (show M.families U.1 from z).property U V.val V.property le_rfl)
      right_inv := M.identity U
      map_add' := fun _ _ => rfl
      map_smul' := fun a z => congrArg (fun r : Γ(X, U.1) => r •
        (show M.val U from (show M.families U.1 from z).val ⟨U, le_rfl⟩))
        (ConcreteCategory.congr_hom (X.presheaf.map_id (op U.1)) a) }
  have he (U V : X.affineOpens) (h : V.1 ≤ U.1) (x : Γ(N, U.1)) :
      e V (N.val.map (homOfLE h).op x) = M.toOpen U V h (e U x) :=
    ((show M.families U.1 from x).property U V h le_rfl).symm
  exact ⟨N, M.qc N e he, e, he⟩

end Masullo.ADIV.FibreConnection.AffineModule
