module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Etale
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Operators
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Exterior

/-! Complete I.3.5.5.1. The map from the relative Jackson complex to
the total of the augmented chart, with the common variables of the
total frame. Both complexes are over the original completed base. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" T ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] T) h}) (S ⊗[ℤ] T)
variable {d : ℕ} {R : Type} [CommRing R]

open HomologicalComplex HomologicalComplex₂ Limits Preadditive
attribute [local instance] AffineCris.cochainSigns HasDerivedCategory.standard
local notation "A" => Ah(R)
variable {e : ℕ} {B : Type} [CommRing B] [Algebra R B] (L : RelFrame d e R B)
local notation "Y" => Functor.obj (relativeModules L.total) (baseObject B)
local notation "upN" => ComplexShape.up ℕ
local notation "J" => RelFrame.relCoeff R B

local notation "I[" p "]" => Fin p ↪o Fin e
local notation "single" => CochainComplex.single₀
local notation "row" => Functor.mapHomologicalComplex (single (ModuleCat (A))) upN
local notation "Z" => (Functor.obj (Functor.obj (RelativeTotal.relativeNerve L.total) (baseObject B)) ⦋0⦌ : CommAlgCat Ah(B))
local notation "emb" => ComplexShape.embeddingUpNat

section

private def unitMap :
    (single _).obj (RelFrame.relCoeff B B) ⟶ normalized (Y) := by
  let := generators_filtered L.total (baseObject B)
  let V := Classical.choice (IsFiltered.nonempty (C := generators L.total (baseObject B)))
  exact augmentation L.total (baseObject B) ⟨L.total, fun _ => rfl⟩ V ≫
    (relativeNormalizationIso L.total).inv.app (baseObject B)

private theorem unitMap_val (x : Ah(B)) :
    (show term (Y) 0 from (unitMap L).f 0 x).val = algebraMap Ah(B) (Z) x := by
  let := generators_filtered L.total (baseObject B)
  let V := Classical.choice (IsFiltered.nonempty (C := generators L.total (baseObject B)))
  exact (augmentation_val L.total (baseObject B) ⟨L.total, fun _ => rfl⟩ V x).trans
    (lift_identity L.total V ⦋0⦌ x)

private theorem unitMap_quasiIso : QuasiIso (unitMap L) := by
  let := generators_filtered L.total (baseObject B)
  let V := Classical.choice (IsFiltered.nonempty (C := generators L.total (baseObject B)))
  let f := augmentation L.total (baseObject B) ⟨L.total, fun _ => rfl⟩ V
  exact (quasiIso_iff_comp_right f ((relativeNormalizationIso L.total).inv.app (baseObject B))).mpr
    (identity_quasiIso L.total V)

private def baseUnit : J ⟶ (horizontal L).X 0 :=
  ModuleCat.ofHom (X := J) («Y» := (horizontal L).X 0)
    { toFun := (unitMap L).f 0
      map_add' := fun x y => map_add ((unitMap L).f 0).hom x y
      map_smul' := fun r x => by
        apply Subtype.ext
        change (show term (Y) 0 from (unitMap L).f 0
          (baseMap R B r * (show Ah(B) from x))).val =
          baseMap R B r • (show term (Y) 0 from (unitMap L).f 0 x).val
        refine (unitMap_val L _).trans ?_
        rw [map_mul]
        exact (congrArg (fun y : (Z) => algebraMap Ah(B) (Z) (baseMap R B r) * y)
          (unitMap_val L x).symm) }

private theorem cycle {T : Type} [CommRing T] {P : ModuleCat.{0} T}
    {K : CochainComplex (ModuleCat.{0} T) ℕ} (g : (single _).obj P ⟶ K) (x : P) :
    K.d 0 1 (g.f 0 x) = 0 := by
  have h : g.f 0 ≫ K.d 0 1 = 0 := (g.comm 0 1).trans (by
    rw [show ((single _).obj P).d 0 1 = 0 from rfl, zero_comp])
  exact ConcreteCategory.congr_hom h x

private theorem baseUnit_cycle : baseUnit L ≫ (horizontal L).d 0 1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact cycle (unitMap L) x

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Augmentation of the
horizontal complex at exterior degree zero, over the specified base. -/
def horizontalAug : (single _).obj J ⟶ horizontal L :=
  (CochainComplex.fromSingle₀Equiv (horizontal L) (J)).symm ⟨baseUnit L, baseUnit_cycle L⟩

private theorem horizontalAug_f : (horizontalAug L).f 0 = baseUnit L := by
  erw [horizontalAug, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]

theorem horizontalAug_val (x : Ah(B)) :
    (show term (Y) 0 from (horizontalAug L).f 0 x).val = algebraMap Ah(B) (Z) x := by
  rw [horizontalAug_f]
  exact unitMap_val L x

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The augmented common
block has no higher horizontal cohomology. -/
theorem horizontalAug_quasiIso : QuasiIso (horizontalAug L) := by
  rw [augmented_iff, horizontalAug_f]
  exact (augmented_iff (unitMap L)).mp (unitMap_quasiIso L)

theorem horizontalAug_partial (i : Fin e) :
    L.relPartialBase i ≫ (horizontalAug L).f 0 = (horizontalAug L).f 0 ≫ (fibreOp L i).f 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine (horizontalAug_val L (L.relPartial i x)).trans ?_
  exact ((derivative_scalar L.total (baseObject B) ⦋0⦌ (Fin.natAdd d i) x).symm.trans
    (congrArg (derivative L.total (baseObject B) ⦋0⦌ (Fin.natAdd d i))
      (horizontalAug_val L x).symm)).trans (fibreOp_apply L i 0 _).symm

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. In bidegree (p,n)
take p-forms in the common fibre coordinates on the normalized degree
n of the Taylor expansion of the total chart. -/
@[expose] def doubleComplex : HomologicalComplex₂ (ModuleCat.{0} (A)) upN upN :=
  exterior (fibreOp L) (fibreOp_commute L)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The completed horizontal
augmentation in all exterior degrees, with the relative Jackson differential. -/
def horizontalComparison : (row).obj L.relComplex ⟶ doubleComplex L := by
  refine CochainComplex.ofHom (fun p => familyMap I[p] (horizontalAug L)) (fun p => ?_)
  apply from_single_hom_ext
  erw [comp_f, comp_f]
  have hd : L.relComplex.d p (p+1) = L.relDifferential p :=
    CochainComplex.of_d _ L.relDifferential p
  change ((single _).map (L.relComplex.d p (p+1))).f 0 ≫ _ = _ ≫
    ((exterior (fibreOp L) (fibreOp_commute L)).d p (p+1)).f 0
  erw [CochainComplex.single₀_map_f_zero, hd, exterior_d, exteriorStep_f]
  have h (q : ℕ) : (familyMap I[q] (horizontalAug L)).f 0 = copies I[q] ((horizontalAug L).f 0) :=
    ModuleCat.hom_ext (LinearMap.ext fun x => funext (familyMap_apply _ _ x))
  erw [h, h]
  exact wedge_natural _ _ _ (horizontalAug_partial L) p

theorem horizontalComparison_quasiIso (p : ℕ) :
    QuasiIso ((horizontalComparison L).f p) :=
  familyMap_quasiIso I[p] (horizontalAug L) (horizontalAug_quasiIso L)

section
variable {T : Type} [CommRing T] {K : CochainComplex (ModuleCat.{0} T) ℕ}
  {D : HomologicalComplex₂ (ModuleCat.{0} T) upN upN}
local notation "r₀" => Functor.mapHomologicalComplex (single (ModuleCat T)) upN

private def edge (u : (r₀).obj K ⟶ D) : K ⟶ D.total upN :=
  CochainComplex.ofHom (fun p => (u.f p).f 0 ≫ D.ιTotal upN p 0 p rfl) (fun p => by
    have he := HomologicalComplex.congr_hom (u.comm p (p+1)) 0
    rw [comp_f, comp_f] at he
    change _ = ((single _).map (K.d p (p+1))).f 0 ≫ _ at he
    rw [CochainComplex.single₀_map_f_zero] at he
    have hz : (u.f p).f 0 ≫ (D.X p).d 0 1 = 0 := ((u.f p).comm 0 1).trans (by
      rw [show ((r₀).obj K |>.X p).d 0 1 = 0 from rfl, zero_comp])
    rw [total_d, Category.assoc, comp_add, D.ι_D₁, D.ι_D₂,
      D.d₁_eq upN (show (upN).Rel p (p+1) from rfl) 0 (p+1) rfl,
      D.d₂_eq upN p (show (upN).Rel 0 1 from rfl) (p+1) rfl,
      show ComplexShape.ε₁ upN upN upN (p,0) = 1 from rfl, one_smul, comp_add,
      Linear.comp_units_smul, ← Category.assoc ((u.f p).f 0), he, Category.assoc,
      ← Category.assoc ((u.f p).f 0), hz, zero_comp, smul_zero, add_zero])

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The total complex on
the chart with one common block and the original moving labels. -/
@[expose] def totalComplex : CochainComplex (ModuleCat.{0} (A)) ℕ :=
  (doubleComplex L).total upN

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The chain map from the
framed relative complex, in horizontal degree zero. -/
def toTotal : L.relComplex ⟶ totalComplex L := edge (horizontalComparison L)

theorem toTotal_f (p : ℕ) : (toTotal L).f p =
    ((horizontalComparison L).f p).f 0 ≫ (doubleComplex L).ιTotal upN p 0 p rfl := by rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The horizontal
augmentation is a quasi-isomorphism for every relative frame. -/
theorem toTotal_quasiIso : QuasiIso (toTotal L) :=
  AffineCris.quasiIso_of_rowEdge _ (horizontalComparison L)
    (horizontalComparison_quasiIso L) _ (toTotal_f L)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Derived comparison on
the framed side of the double complex. -/
def totalIso :
    DerivedCategory.Q.obj ((totalComplex L).extend emb) ≅
      DerivedCategory.Q.obj (L.relComplex.extend emb) := by
  have := toTotal_quasiIso L
  exact (asIso (DerivedCategory.Q.map (extendMap (toTotal L) emb))).symm

end Masullo.ADII.Scholze.RelativeTotal.Framed
