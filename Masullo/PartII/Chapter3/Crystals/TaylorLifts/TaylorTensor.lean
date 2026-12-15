module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Monoidal

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

# Taylor transport on the affine-open special fibre

For the concrete choice of completed diagonal rings use `taylorModel B hc`.
For any choice `F` of the Taylor objects, `F.monoidal` and `F.symmetric`
put the tensor connection and the ordinary differential on `TaylorBundle B`.
The comparison maps are the unique identifications over the identity.
All the assertions here concern the first adic level. Coefficient reduction
in the derived category and extension to arbitrary affine étale objects
are separate questions.
-/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris TaylorIdentification
open scoped MonoidalCategory TensorProduct
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

variable {B : CrystalSpace.{u}} {D : AdicCharts B}
local notation "Sp" => specialFibreSituation B
local notation "R" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings)
local notation "Strat" => ObjectProperty.FullSubcategory
  (FiniteCartesian (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings))
local notation "Emb" => EmbeddedChart (selfEmbedding (specialFibreSituation B))

open scoped BraidedCategory

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Taylor transport on the actual first
adic level of the joint diagram of completed diagonal charts. -/
def taylorModel (B : CrystalSpace.{u}) (hc : B.prism.IsICrystalline) :
    TaylorModel (adicCharts B hc) :=
  (taylorModel_exists _ hc).some

namespace TaylorModel
attribute [local instance] finiteCartesian_isMonoidal
variable (F : TaylorModel D)

/-- The tensor of the monoidal category carries the ordinary tensor connection
under the affine tensor isomorphism, on every chart of the special fibre. -/
theorem tensor_nabla (X Y : TaylorBundle B) (c : Chart Sp)
    (x : c.sections X.sheaf) (y : c.sections Y.sheaf) :
    letI := F.monoidal
    let p := (F.product X Y).pair (selfChart c)
    let Ω := KaehlerDifferential (selfChart c).A (selfChart c).base.R
    (X ⊗ Y).conn.nabla c (p x y) =
      (p.flip y).rTensor Ω (X.conn.nabla c x) + (p x).rTensor Ω (Y.conn.nabla c y) :=
  (F.product X Y).nabla (selfChart c) x y

/-- The monoidal unit has connection d on every chart. -/
theorem unit_nabla (c : Chart Sp) (r : c.base.R) :
    letI := F.monoidal
    (𝟙_ (TaylorBundle B)).conn.nabla c r =
      (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R r :=
  (unitData D).nabla c r

/-- A morphism between two tensor connections can be read using the product
identifications at both ends. This cancels the choices of Taylor objects. -/
private theorem via_product {X Y Z W : TaylorBundle B}
    (f : F.tensor X Y ⟶ F.tensor Z W)
    (k : F.diagram X ⊗ F.diagram Y ⟶ F.diagram Z ⊗ F.diagram W)
    (hk : (F.functor.map f).hom = (F.tensorIso X Y).inv ≫ k ≫ (F.tensorIso Z W).hom)
    (U : Emb) (v : U.sections (F.tensor X Y).sheaf) :
    f.val.val.app (op U.U.1) v =
      (F.product X Y).identification.onSections (F.product Z W).identification k U v := by
  let A := (F.product X Y).identification
  let A' := (F.product Z W).identification
  let C := F.identification (F.tensor X Y)
  let C' := F.identification (F.tensor Z W)
  have hu := (C.homEquiv_symm_val_eq_iff A (F.tensorIso X Y).inv (𝟙 _)).mpr
    (A.inducesIdentity_inv C (F.tensorIso X Y) (F.tensorIso_identity X Y))
  have hv := (A'.homEquiv_symm_val_eq_iff C' (F.tensorIso Z W).hom (𝟙 _)).mpr
    (F.tensorIso_identity Z W)
  have he : (C.homEquiv C') f = (F.tensorIso X Y).inv ≫ k ≫ (F.tensorIso Z W).hom := hk
  have h := congrArg Subtype.val ((C.homEquiv C').symm_apply_apply f)
  rw [he, C.homEquiv_symm_comp A C', A.homEquiv_symm_comp A' C', hu, hv] at h
  exact congrArg (fun j => j.val.app (op U.U.1) v) h.symm

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The tensor of horizontal maps acts by
tensoring their affine sections, even for independently chosen Taylor objects. -/
theorem tensorHom_sections {X Y Z W : TaylorBundle B} (f : X ⟶ Z) (g : Y ⟶ W)
    (U : Emb) (x : U.sections X.sheaf) (y : U.sections Y.sheaf) :
    letI := F.monoidal
    (f ⊗ₘ g).val.val.app (op U.U.1) ((F.product X Y).pair U x y) =
      (F.product Z W).pair U (f.val.val.app (op U.U.1) x) (g.val.val.app (op U.U.1) y) := by
  let := F.monoidal
  refine (F.via_product (f ⊗ₘ g) ((F.functor.map f).hom ⊗ₘ (F.functor.map g).hom)
    ?_ U _).trans ((F.product X Y).homEquiv_tensor (F.product Z W) f g U x y)
  exact congrArg (fun j => j.hom) (F.inducingData.tensorHom_eq f g)

/-- The categorical symmetry acts by swapping the sections. -/
theorem braiding_sections (X Y : TaylorBundle B)
    (U : Emb) (x : U.sections X.sheaf) (y : U.sections Y.sheaf) :
    letI := F.monoidal
    letI := F.symmetric
    (β_ X Y).hom.val.val.app (op U.U.1) ((F.product X Y).pair U x y) =
      (F.product Y X).pair U y x := by
  let := F.monoidal
  let := F.symmetric
  let := F.braided
  refine (F.via_product (β_ X Y).hom (β_ (F.diagram X) (F.diagram Y)).hom
    ?_ U _).trans ((F.product X Y).onSections_braiding (F.product Y X) U x y)
  exact congrArg (fun j => j.hom) (F.functor.map_braiding X Y)

section Specialization

variable {U : EmbeddedChart (selfEmbedding (specialFibreSituation B))} (s : Test U)
local notation "at₀" i:max => op (op i)

/-- Evaluate the Taylor lift of a horizontal map on a common affine test. -/
theorem map_specialize {X Y : TaylorBundle B} (f : X ⟶ Y) (x : (F.diagram X).obj (at₀ s.i.1)) :
    f.val.val.app (op U.U.1) ((F.identification X).specialize s x) =
      (F.identification Y).specialize s ((F.functor.map f).hom.app (at₀ s.i.1) x) :=
  ((F.identification X).homEquiv_induces (F.identification Y) f U s.i
    (s.arrow _ _) (s.arrow _ _) (s.agree _ _ _ _) x).symm

/-- The actual tensor comparison specializes to the universal tensor pairing. -/
theorem tensorIso_specialize (X Y : TaylorBundle B)
    (x : (F.diagram X).obj (at₀ s.i.1)) (y : (F.diagram Y).obj (at₀ s.i.1)) :
    (F.identification (F.tensor X Y)).specialize s
      ((F.tensorIso X Y).hom.app (at₀ s.i.1) (x ⊗ₜ[(R).obj (at₀ s.i.1)] y)) =
      (F.product X Y).pair U ((F.identification X).specialize s x)
        ((F.identification Y).specialize s y) :=
  (F.tensorIso_identity X Y U s.i (s.arrow _ _) (s.arrow _ _) (s.agree _ _ _ _) _).trans
    ((F.product X Y).specialize s x y)

/-- The unit comparison carries the scalar one to the horizontal section one. -/
theorem unitIso_specialize :
    (F.identification (unit D)).specialize s
        (F.unitIso.hom.app (at₀ s.i.1) (1 : (R).obj (at₀ s.i.1))) =
      (1 : U.base.R) :=
  (F.unitIso_identity U s.i (s.arrow _ _) (s.arrow _ _) (s.agree _ _ _ _) _).trans
    ((unitData D).specialize_one s)

end Specialization

open Functor.LaxMonoidal

/-- The inverse left unitor of the Taylor category inserts one on affine sections. -/
theorem leftUnitor_sections (X : TaylorBundle B) (U : Emb) (x : U.sections X.sheaf) :
    letI := F.monoidal
    (λ_ X).inv.val.val.app (op U.U.1) x = (F.product (unit D) X).pair U (1 : U.base.R) x := by
  let := F.monoidal
  let := F.strong
  obtain ⟨s⟩ := test_exists U
  refine (F.identification X).specialize_ext s (W := U.sections (F.tensor (unit D) X).sheaf)
    ((λ_ X).inv.val.val.app (op U.U.1)).hom ((F.product (unit D) X).pair U (1 : U.base.R)) ?_ x
  intro v
  let j := op (op s.i.1)
  have h := congrArg (fun g => g.hom.app j v) (left_unitality_inv F.functor X).symm
  exact (F.map_specialize s (λ_ X).inv v).trans
    ((congrArg ((F.identification (unit D ⊗ X)).specialize s) h).trans
      ((F.tensorIso_specialize s (unit D) X (F.unitIso.hom.app j (1 : (R).obj j)) v).trans
        (congrArg (((F.product (unit D) X).pair U).flip ((F.identification X).specialize s v))
          (F.unitIso_specialize s))))

/-- The inverse right unitor of the Taylor category inserts one on affine sections. -/
theorem rightUnitor_sections (X : TaylorBundle B) (U : Emb) (x : U.sections X.sheaf) :
    letI := F.monoidal
    (ρ_ X).inv.val.val.app (op U.U.1) x = (F.product X (unit D)).pair U x (1 : U.base.R) := by
  let := F.monoidal
  let := F.strong
  obtain ⟨s⟩ := test_exists U
  refine (F.identification X).specialize_ext s (W := U.sections (F.tensor X (unit D)).sheaf)
    ((ρ_ X).inv.val.val.app (op U.U.1)).hom (((F.product X (unit D)).pair U).flip (1 : U.base.R))
    ?_ x
  intro v
  let j := op (op s.i.1)
  have h := congrArg (fun g => g.hom.app j v) (right_unitality_inv F.functor X).symm
  exact (F.map_specialize s (ρ_ X).inv v).trans
    ((congrArg ((F.identification (X ⊗ unit D)).specialize s) h).trans
      ((F.tensorIso_specialize s X (unit D) v (F.unitIso.hom.app j (1 : (R).obj j))).trans
        (congrArg ((F.product X (unit D)).pair U ((F.identification X).specialize s v))
          (F.unitIso_specialize s))))

/-- The associator for the independently chosen transports is the usual
reassociation under the affine tensor identifications. -/
theorem associator_sections (X Y Z : TaylorBundle B) (U : Emb)
    (x : U.sections X.sheaf) (y : U.sections Y.sheaf) (z : U.sections Z.sheaf) :
    letI := F.monoidal
    (α_ X Y Z).hom.val.val.app (op U.U.1)
        ((F.product (X ⊗ Y) Z).pair U ((F.product X Y).pair U x y) z) =
      (F.product X (Y ⊗ Z)).pair U x ((F.product Y Z).pair U y z) := by
  let := F.monoidal
  let := F.strong
  obtain ⟨s⟩ := test_exists U
  let k : U.sections ((X ⊗ Y) ⊗ Z).sheaf →ₗ[U.base.R] U.sections (X ⊗ (Y ⊗ Z)).sheaf :=
    ((α_ X Y Z).hom.val.val.app (op U.U.1)).hom
  let a := (F.product X Y).pair U
  let b := (F.product Y Z).pair U
  let p := (F.product (X ⊗ Y) Z).pair U
  let q := (F.product X (Y ⊗ Z)).pair U
  let W := U.sections (F.tensor X (Y ⊗ Z)).sheaf
  let kz := k.comp (p.flip z)
  refine (F.identification X).specialize_ext s (W := W) (kz.comp (a.flip y))
    (q.flip (b y z)) ?_ x
  intro u
  let m := (F.identification X).specialize s u
  refine (F.identification Y).specialize_ext s (W := W) (kz.comp (a m))
    ((q m).comp (b.flip z)) ?_ y
  intro v
  let n := (F.identification Y).specialize s v
  refine (F.identification Z).specialize_ext s (W := W) (k.comp (p (a m n)))
    ((q m).comp (b n)) ?_ z
  intro w
  let j := op (op s.i.1)
  let S := (R).obj j
  let uv := (F.tensorIso X Y).hom.app j (u ⊗ₜ[S] v)
  let vw := (F.tensorIso Y Z).hom.app j (v ⊗ₜ[S] w)
  have h₁ := (F.tensorIso_specialize s (X ⊗ Y) Z uv w).trans
    (congrArg (p.flip ((F.identification Z).specialize s w)) (F.tensorIso_specialize s X Y u v))
  have h₂ := (F.tensorIso_specialize s X (Y ⊗ Z) u vw).trans
    (congrArg (q m) (F.tensorIso_specialize s Y Z v w))
  have h := congrArg (fun g => g.hom.app j ((u ⊗ₜ[S] v) ⊗ₜ[S] w))
    (associativity F.functor X Y Z)
  exact (congrArg k h₁.symm).trans
    ((F.map_specialize s (α_ X Y Z).hom _).trans
      ((congrArg ((F.identification (X ⊗ (Y ⊗ Z))).specialize s) h).trans h₂))

section Inverse

open Functor.OplaxMonoidal

/-- Check preservation of the braiding after applying the equivalence and
postcomposing with the counit. -/
private theorem inverse_braiding {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] [BraidedCategory C] [BraidedCategory E]
    (e : C ≌ E) [e.functor.Braided] [e.inverse.Monoidal] [e.IsMonoidal] (X Y : E) :
    μ e.inverse X Y ≫ e.inverse.map (β_ X Y).hom =
      (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫ μ e.inverse Y X := by
  apply e.functor.map_injective
  apply (cancel_mono (e.counitIso.hom.app (Y ⊗ X))).mp
  have h : e.functor.map (e.inverse.map (β_ X Y).hom) ≫ e.counitIso.hom.app (Y ⊗ X) =
      e.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom :=
    e.counitIso.hom.naturality (β_ X Y).hom
  erw [Functor.map_comp, Functor.map_comp, Category.assoc, h, ← Category.assoc,
    e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor, Category.assoc,
    BraidedCategory.braiding_naturality (e.counitIso.hom.app X) (e.counitIso.hom.app Y),
    Category.assoc,
    e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor, Functor.map_braiding,
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rfl

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The inverse equivalence also preserves symmetry. -/
@[expose, instance_reducible] def inverseSymmetry :
    letI := F.monoidal
    letI := F.symmetric
    F.equivalence.inverse.Braided :=
  letI := F.monoidal
  letI := F.symmetric
  letI : F.equivalence.functor.Braided := F.braided
  letI := F.equivalence.inverseMonoidal
  { braided := by exact inverse_braiding F.equivalence }

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Symmetric monoidal Taylor equivalence
in the special-fibre model on affine opens. The unit and counit are monoidal
with the specified tensor and unit comparisons over the identity. -/
theorem symmetricMonoidalEquivalence :
    letI := F.monoidal
    letI := F.symmetric
    letI : F.equivalence.functor.Braided := F.braided
    letI := F.inverseSymmetry
    F.equivalence.IsMonoidal ∧
      (∀ X Y, (μ F.equivalence.functor X Y).hom = (F.tensorIso X Y).hom) ∧
      (ε F.equivalence.functor).hom = F.unitIso.hom := by
  let := F.monoidal
  let := F.symmetric
  let _ : F.equivalence.functor.Braided := F.braided
  let := F.equivalence.inverseMonoidal
  exact ⟨inferInstanceAs F.equivalence.IsMonoidal, fun _ _ => rfl, rfl⟩

/-- The inverse functor carries a Taylor identification on the input diagram
itself. Pull the comparison at every positive order back along the counit. -/
def inverseIdentification (T : Strat) :
    TaylorIdentification D (F.equivalence.inverse.obj T).sheaf
      (F.equivalence.inverse.obj T).conn T.obj :=
  let A := F.identification (F.equivalence.inverse.obj T)
  let P := factorialTower D A.charts A.compatible
  let e := (ObjectProperty.ι (FiniteCartesian (R))).mapIso (F.equivalence.counitIso.app T)
  ⟨T.property, A.crystal, A.assoc, A.charts, A.compatible, P.reduction.mapIso e.symm ≪≫ A.iso⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The connection produced by the inverse
has the input diagram as its Taylor transport in the existing sense. -/
theorem inverse_isTaylorFibre (T : Strat) :
    IsTaylorFibre D (F.equivalence.inverse.obj T).sheaf (F.equivalence.inverse.obj T).conn T.obj :=
  (isTaylorFibre_iff_nonempty_identification D _ _ _).mpr ⟨F.inverseIdentification T⟩

variable {U : EmbeddedChart (selfEmbedding (specialFibreSituation B))} (s : Test U)
local notation "at₀" i:max => op (op i)

/-- Specialization of the inverse identification is computed by the inverse counit. -/
theorem inverse_specialize (T : Strat) (x : T.obj.obj (at₀ s.i.1)) :
    (F.inverseIdentification T).specialize s x =
      (F.identification (F.equivalence.inverse.obj T)).specialize s
        ((F.equivalence.counitIso.inv.app T).hom.app (at₀ s.i.1) x) := by
  let A := F.identification (F.equivalence.inverse.obj T)
  let i := s.i
  let P := factorialTower D A.charts A.compatible
  let p := s.arrow A.charts A.compatible
  exact congrArg (fun v => read A.assoc U
    ((coeff A.crystal).map p.op (A.iso.hom.app (at₀ i) v)))
    (P.reduction_map_residue (F.equivalence.counitIso.inv.app T).hom i x)

/-- The inverse takes each morphism of diagrams to its map on specialized sections. -/
theorem inverse_map_specialize {T T' : Strat} (f : T ⟶ T') (x : T.obj.obj (at₀ s.i.1)) :
    (F.equivalence.inverse.map f).val.val.app (op U.U.1)
        ((F.inverseIdentification T).specialize s x) =
      (F.inverseIdentification T').specialize s (f.hom.app (at₀ s.i.1) x) := by
  rw [F.inverse_specialize, F.inverse_specialize]
  refine (F.map_specialize s (F.equivalence.inverse.map f) _).trans ?_
  exact congrArg ((F.identification (F.equivalence.inverse.obj T')).specialize s)
    (congrArg (fun g => g.hom.app (at₀ s.i.1) x) (F.equivalence.counitIso.inv.naturality f).symm)

private theorem inverse_counit {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] (e : C ≌ E)
    [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] :
    (∀ X Y, e.counitIso.inv.app (X ⊗ Y) =
      (e.counitIso.inv.app X ⊗ₘ e.counitIso.inv.app Y) ≫
        μ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫ e.functor.map (μ e.inverse X Y)) ∧
    e.counitIso.inv.app (𝟙_ E) = ε e.functor ≫ e.functor.map (ε e.inverse) := by
  have : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
  constructor
  · intro X Y
    have h := NatTrans.IsMonoidal.tensor (τ := e.counitIso.inv) X Y
    rw [id_μ, Category.id_comp] at h
    exact h
  · have h := NatTrans.IsMonoidal.unit (τ := e.counitIso.inv)
    rw [id_ε, Category.id_comp] at h
    exact h

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The tensor comparison in the direction
from completed diagrams to connections specializes pure tensors to the
pairs of specialized sections, via the inverse functor's tensor isomorphism. -/
theorem inverse_tensor_specialize (T T' : Strat)
    (x : T.obj.obj (at₀ s.i.1)) (y : T'.obj.obj (at₀ s.i.1)) :
    letI := F.monoidal
    letI := F.symmetric
    letI := F.inverseSymmetry
    (μ F.equivalence.inverse T T').val.val.app (op U.U.1)
        ((F.product (F.equivalence.inverse.obj T) (F.equivalence.inverse.obj T')).pair U
          ((F.inverseIdentification T).specialize s x)
          ((F.inverseIdentification T').specialize s y)) =
      (F.inverseIdentification (T ⊗ T')).specialize s (x ⊗ₜ[(R).obj (at₀ s.i.1)] y) := by
  let := F.monoidal
  let := F.symmetric
  let _ : F.equivalence.functor.Braided := F.braided
  let := F.inverseSymmetry
  have := F.symmetricMonoidalEquivalence.1
  let e := F.equivalence
  let j := at₀ s.i.1
  let v := (e.counitIso.inv.app T).hom.app j x
  let w := (e.counitIso.inv.app T').hom.app j y
  let f := μ F.equivalence.inverse T T'
  have h := congrArg (fun g => g.hom.app j (x ⊗ₜ[(R).obj j] y))
    ((inverse_counit F.equivalence).1 T T').symm
  rw [F.inverse_specialize, F.inverse_specialize]
  refine Eq.trans ?_ (F.inverse_specialize s (T ⊗ T') (x ⊗ₜ[(R).obj j] y)).symm
  exact (congrArg (f.val.val.app (op U.U.1))
    (F.tensorIso_specialize s (e.inverse.obj T) (e.inverse.obj T') v w).symm).trans
      ((F.map_specialize s f _).trans
        (congrArg ((F.identification (e.inverse.obj (T ⊗ T'))).specialize s) h))

/-- Paper: Complete Example II.3.4.2.2, p. 185. The inverse functor's unit comparison
sends one to the actual specialized section of the unit diagram. -/
theorem inverse_unit_specialize :
    letI := F.monoidal
    letI := F.symmetric
    letI := F.inverseSymmetry
    (ε F.equivalence.inverse).val.val.app (op U.U.1) (1 : U.base.R) =
      (F.inverseIdentification (𝟙_ (Strat))).specialize s (1 : (R).obj (at₀ s.i.1)) := by
  let := F.monoidal
  let := F.symmetric
  let _ : F.equivalence.functor.Braided := F.braided
  let := F.inverseSymmetry
  have := F.symmetricMonoidalEquivalence.1
  let f := ε F.equivalence.inverse
  let j := at₀ s.i.1
  have h := congrArg (fun g => g.hom.app j (1 : (R).obj j))
    (inverse_counit F.equivalence).2.symm
  refine Eq.trans ?_ (F.inverse_specialize s (𝟙_ (Strat)) (1 : (R).obj j)).symm
  exact (congrArg (f.val.val.app (op U.U.1)) (F.unitIso_specialize s).symm).trans
    ((F.map_specialize s f _).trans
      (congrArg ((F.identification (F.equivalence.inverse.obj (𝟙_ (Strat)))).specialize s) h))

end Inverse
end TaylorModel
end Masullo.ADIV
