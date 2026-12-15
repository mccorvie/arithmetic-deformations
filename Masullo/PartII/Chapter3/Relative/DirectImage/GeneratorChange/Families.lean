module

public import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Precision
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Category.GaloisConnection

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Recover completed envelopes and their
substitutions from finite coefficients, retaining both precision indices. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Substitution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

private def diag : ℕᵒᵈ ⥤ Prec where
  obj n := ((OrderDual.ofDual n).succPNat, (OrderDual.ofDual n).succPNat)
  map f := homOfLE ⟨Nat.succPNat_mono (leOfHom f), Nat.succPNat_mono (leOfHom f)⟩

private theorem diag_initial : diag.Initial := by
  let r (p : Prec) : ℕᵒᵈ := OrderDual.toDual (max p.1.natPred p.2.natPred)
  have h : GaloisConnection diag.obj r := by
    intro n p
    change (p.1.val ≤ OrderDual.ofDual n + 1 ∧ p.2.val ≤ OrderDual.ofDual n + 1) ↔
      max p.1.natPred p.2.natPred ≤ OrderDual.ofDual n
    dsimp only [PNat.natPred]
    omega
  exact Functor.initial_of_adjunction h.adjunction

attribute [local instance] diag_initial

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Z : Scheme.{u}}
    {f : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
    (N : Normalization G) (C : DiagonalChart f) (j : Δ)

private def residue (n : ℕᵒᵈ) : (completed N C).obj j ⟶
    ModuleCat.of A (C.coefficient j.len N (OrderDual.ofDual n).succPNat (OrderDual.ofDual n).succPNat) :=
  ModuleCat.ofHom
    { toFun := fun (x : C.completedEnvelope j.len N) => x.val (OrderDual.ofDual n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem lower {p q : Prec} (d : p ⟶ q) (z : C.coefficient j.len N p.1 p.2) :
    DiagonalChart.coefficientMap N C.refines_refl (𝟙 j) (leOfHom d).1 (leOfHom d).2 z =
      Ideal.Quotient.factor (C.precisionIdeal_le j.len N (leOfHom d).1 (leOfHom d).2) z := by
  let i : PrecisionIndex f := ((C, j), q)
  have h : CommRingCat.ofHom (DiagonalChart.coefficientMap N C.refines_refl (𝟙 j)
      (le_refl q.1) (le_refl q.2)) = 𝟙 _ :=
    Spec.map_eq_id.mp (PrecisionIndex.schemeMap_id N i)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ConcreteCategory.congr_hom h (Ideal.Quotient.mk _ x)

section
variable (R : Prec ⥤ ModuleCat.{u} A)
    (e : ∀ p : Prec, R.obj p ≅ ModuleCat.of A (C.coefficient j.len N p.1 p.2))

private theorem assemble
    (he : ∀ {p q : Prec} (d : p ⟶ q) (z : R.obj p),
      (e q).hom (R.map d z) =
        DiagonalChart.coefficientMap N C.refines_refl (𝟙 j) (leOfHom d).1 (leOfHom d).2
          ((e p).hom z)) :
    ∃ t : limit R ⟶ (completed N C).obj j,
      ∀ n, t ≫ residue N C j n = limit.π R (diag.obj n) ≫ (e (diag.obj n)).hom := by
  let b (n : ℕᵒᵈ) := limit.π R (diag.obj n) ≫ (e (diag.obj n)).hom
  let t : limit R ⟶ (completed N C).obj j := ModuleCat.ofHom
    { toFun := fun z =>
        (⟨fun n => b (OrderDual.toDual n) z, by
          erw [System.limit, TauCeti.mem_ringTowerLimit]
          intro n
          let d : diag.obj (OrderDual.toDual (n+1)) ⟶ diag.obj (OrderDual.toDual n) :=
            diag.map (homOfLE (Nat.le_succ n))
          exact ((he d _).trans (lower N C j d _)).symm.trans
            (congrArg (e _).hom (ConcreteCategory.congr_hom (limit.w R d) z))⟩ :
              C.completedEnvelope j.len N)
      map_add' := fun z w => Subtype.ext (funext fun n => map_add (b (OrderDual.toDual n)).hom z w)
      map_smul' := fun r z => Subtype.ext (funext fun n => map_smul (b (OrderDual.toDual n)).hom r z) }
  exact ⟨t, fun _ => rfl⟩

private theorem compatible
    (he : ∀ {p q : Prec} (d : p ⟶ q) (z : R.obj p),
      (e q).hom (R.map d z) =
        DiagonalChart.coefficientMap N C.refines_refl (𝟙 j) (leOfHom d).1 (leOfHom d).2
          ((e p).hom z)) :
    ∃ v : (completed N C).obj j ⟶ limit R,
      ∀ n, v ≫ limit.π R (diag.obj n) ≫ (e (diag.obj n)).hom = residue N C j n := by
  let S := C.precisionSystem j.len N
  let b (n : ℕᵒᵈ) := limit.π R (diag.obj n) ≫ (e (diag.obj n)).hom
  let c : Cone (diag ⋙ R) :=
    { pt := (completed N C).obj j
      π :=
        { app := fun n => residue N C j n ≫ (e (diag.obj n)).inv
          naturality := fun {p q} d => by
            dsimp only [Functor.const_obj_map, Functor.comp_map]
            erw [Category.id_comp]
            apply (cancel_mono (e (diag.obj q)).hom).mp
            erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
            erw [ModuleCat.comp_apply, ModuleCat.comp_apply, he, lower N C j (diag.map d),
              ← ModuleCat.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
            exact (S.compat z (show OrderDual.ofDual q ≤ OrderDual.ofDual p from leOfHom d)).symm } }
  let v := limit.lift (diag ⋙ R) c ≫ inv (limit.pre R diag)
  have hv (n : ℕᵒᵈ) : v ≫ b n = residue N C j n := by
    dsimp only [b, v]
    rw [← limit.pre_π R diag n, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc,
      limit.lift_π_assoc]
    change (residue N C j n ≫ (e (diag.obj n)).inv) ≫ _ = _
    erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨v, hv⟩

private theorem component
    (he : ∀ {p q : Prec} (d : p ⟶ q) (z : R.obj p),
      (e q).hom (R.map d z) =
        DiagonalChart.coefficientMap N C.refines_refl (𝟙 j) (leOfHom d).1 (leOfHom d).2
          ((e p).hom z)) :
    ∃ t : limit R ≅ (completed N C).obj j,
      ∀ n, t.hom ≫ residue N C j n = limit.π R (diag.obj n) ≫ (e (diag.obj n)).hom := by
  obtain ⟨t, ht⟩ := assemble N C j R e he
  obtain ⟨v, hv⟩ := compatible N C j R e he
  refine ⟨⟨t, v, ?_, ?_⟩, ht⟩
  · apply (cancel_mono (limit.pre R diag)).mp
    refine limit.hom_ext fun n => ?_
    rw [Category.id_comp, Category.assoc (t ≫ v), limit.pre_π]
    apply (cancel_mono (e (diag.obj n)).hom).mp
    erw [Category.assoc (t ≫ v), Category.assoc t, hv, ht]
  · refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    apply Subtype.ext
    funext n
    exact ConcreteCategory.congr_hom
      ((Category.assoc v t _).trans ((congrArg (v ≫ ·) (ht (OrderDual.toDual n))).trans
        (hv _))) z

end

private theorem square {D : DiagonalChart f} {k : Δ} (h : C.Refines D)
    (θ : j ⟶ k) {R S : Prec ⥤ ModuleCat.{u} A} (α : R ⟶ S)
    (e : ∀ p : Prec, R.obj p ≅ ModuleCat.of A (C.coefficient j.len N p.1 p.2))
    (e' : ∀ p : Prec, S.obj p ≅ ModuleCat.of A (D.coefficient k.len N p.1 p.2))
    (t : limit R ≅ (completed N C).obj j) (u : limit S ≅ (completed N D).obj k)
    (ht : ∀ n, t.hom ≫ residue N C j n = limit.π R (diag.obj n) ≫ (e (diag.obj n)).hom)
    (hu : ∀ n, u.hom ≫ residue N D k n = limit.π S (diag.obj n) ≫ (e' (diag.obj n)).hom)
    (ha : ∀ (p : Prec) (z : R.obj p), (e' p).hom (α.app p z) =
      DiagonalChart.coefficientMap N h θ (le_refl p.1) (le_refl p.2) ((e p).hom z)) :
    limMap α ≫ u.hom = t.hom ≫ (PrismaticOpen.completedDiagram f N).map
      (X := (C, j)) (Y := (D, k)) (homOfLE h, θ) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  apply Subtype.ext
  funext n
  let p := OrderDual.toDual n
  have hl := ConcreteCategory.congr_hom
    ((Category.assoc (limMap α) u.hom _).trans
      ((congrArg (limMap α ≫ ·) (hu p)).trans (limMap_π_assoc α _ _))) z
  refine hl.trans ((ha (diag.obj p) _).trans ?_)
  exact congrArg (DiagonalChart.coefficientMap N h θ (le_refl (diag.obj p).1)
    (le_refl (diag.obj p).2)) (ConcreteCategory.congr_hom (ht p).symm z)


private theorem family (M : Orders ⥤ ModuleCat.{u} A)
    (e : ∀ (i : Δ) (p : Prec), M.obj (i, p) ≅ ModuleCat.of A (C.coefficient i.len N p.1 p.2))
    (he : ∀ {i k : Δ} {p q : Prec} (θ : i ⟶ k) (d : p ⟶ q) (z : M.obj (i, p)),
      (e k q).hom (M.map (Y := (k, q)) (θ, d) z) =
        DiagonalChart.coefficientMap N C.refines_refl θ (leOfHom d).1 (leOfHom d).2
          ((e i p).hom z)) :
    ∃ t : (fibreLimit Δ (Prec) A).obj M ≅ completed N C, ∀ i n,
      t.hom.app i ≫ residue N C i n =
        limit.π ((Functor.curry.obj M).obj i) (diag.obj n) ≫ (e i (diag.obj n)).hom := by
  choose t ht using fun i => component N C i ((Functor.curry.obj M).obj i) (e i) (he (𝟙 i))
  refine ⟨NatIso.ofComponents t ?_, ht⟩
  intro i k θ
  exact square N C i C.refines_refl θ ((Functor.curry.obj M).map θ) (e i) (e k)
    (t i) (t k) (ht i) (ht k) (fun p => he θ (𝟙 p))

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Finite coefficient identifications
compatible with the polynomial maps identify the entire arrow on precision
limits with the change of generators on completed envelopes. -/
public theorem families {D : DiagonalChart f} (h : C.Refines D)
    {M M' : Orders ⥤ ModuleCat.{u} A} (α : M ⟶ M')
    (e : ∀ (i : Δ) (p : Prec), M.obj (i, p) ≅ ModuleCat.of A (C.coefficient i.len N p.1 p.2))
    (e' : ∀ (i : Δ) (p : Prec), M'.obj (i, p) ≅ ModuleCat.of A (D.coefficient i.len N p.1 p.2))
    (he : ∀ {i k : Δ} {p q : Prec} (θ : i ⟶ k) (d : p ⟶ q) (z : M.obj (i, p)),
      (e k q).hom (M.map (Y := (k, q)) (θ, d) z) =
        DiagonalChart.coefficientMap N C.refines_refl θ (leOfHom d).1 (leOfHom d).2
          ((e i p).hom z))
    (he' : ∀ {i k : Δ} {p q : Prec} (θ : i ⟶ k) (d : p ⟶ q) (z : M'.obj (i, p)),
      (e' k q).hom (M'.map (Y := (k, q)) (θ, d) z) =
        DiagonalChart.coefficientMap N D.refines_refl θ (leOfHom d).1 (leOfHom d).2
          ((e' i p).hom z))
    (ha : ∀ (i : Δ) (p : Prec) (z : M.obj (i, p)), (e' i p).hom (α.app (i, p) z) =
      DiagonalChart.coefficientMap N h (𝟙 i) (le_refl p.1) (le_refl p.2) ((e i p).hom z)) :
    ∃ (t : completed N C ≅ (fibreLimit Δ (Prec) A).obj M)
      (u : completed N D ≅ (fibreLimit Δ (Prec) A).obj M'),
      changeMap N h ≫ u.hom = t.hom ≫ (fibreLimit Δ (Prec) A).map α := by
  obtain ⟨t, ht⟩ := family N C M e he
  obtain ⟨u, hu⟩ := family N D M' e' he'
  refine ⟨t.symm, u.symm, ?_⟩
  have hw : (fibreLimit Δ (Prec) A).map α ≫ u.hom = t.hom ≫ changeMap N h := by
    refine NatTrans.ext (funext fun i => ?_)
    exact square N C i h (𝟙 i) ((Functor.curry.map α).app i) (e i) (e' i)
      (t.app i) (u.app i) (ht i) (hu i) (ha i)
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_mono u.hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, hw, Iso.inv_hom_id_assoc]

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Substitution
