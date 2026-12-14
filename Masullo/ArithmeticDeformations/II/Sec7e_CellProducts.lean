module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.CellDiagram
public import Masullo.PartI.Chapter1.TaylorModel.Weights.CellPairing
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.WeightUnit

/-! Theorem I.1.6.4.3, p. 46. Joining cells in block order
and then changing the order on the union gives the product of weights. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory

namespace Pairing

variable {R : Type} [CommRing R]
  {K L M N : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
  (P : Pairing K L M) (e : M ≅ N)

private theorem post_cast (a : SimplexCategory) (i j : ℤ) (h : i = j) (z : (M.X i).obj a) :
    (e.hom.f j).app a ((M.XIsoOfEq h).hom.app a z) =
      (N.XIsoOfEq h).hom.app a ((e.hom.f i).app a z) := by
  subst j
  rfl

/-- Transport the target of a pairing through an isomorphism. -/
@[expose] def post : Pairing K L N where
  mul a i j := (P.mul a i j).compr₂ ((e.hom.f (i+j)).app a).hom
  natural {a b} f i j u v := by
    change (N.X (i+j)).map f ((e.hom.f (i+j)).app a (P.mul a i j u v)) = _
    rw [← ModuleCat.comp_apply, ← NatTrans.naturality, ModuleCat.comp_apply, P.natural]
    rfl
  leibniz a i j u v := by
    change (N.d _ _).app a ((e.hom.f (i+j)).app a (P.mul a i j u v)) = _
    rw [← ModuleCat.comp_apply, ← NatTrans.comp_app, HomologicalComplex.Hom.comm,
      NatTrans.comp_app, ModuleCat.comp_apply, P.leibniz, map_add, Units.smul_def,
      map_zsmul, post_cast, post_cast]
    rfl

theorem post_mulAt (a : SimplexCategory) (i j n : ℤ) (h : i + j = n)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    (P.post e).mulAt a i j n h u v = (e.hom.f n).app a (P.mulAt a i j n h u v) := by
  subst n
  rfl

/-- The tensor universal property is preserved by change of order. -/
def universalPost (U : P.Universal) : (P.post e).Universal where
  lift a n T f := (e.inv.f n).app a ≫ U.lift a n T f
  lift_mulAt a n T f i j h u v := by
    rw [post_mulAt, ← ModuleCat.comp_apply, ← Category.assoc, ← NatTrans.comp_app,
      ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f,
      NatTrans.id_app, Category.id_comp, U.lift_mulAt]
  hom_ext {a n T g g'} h := by
    have eq : (e.hom.f n).app a ≫ g = (e.hom.f n).app a ≫ g' := by
      apply U.hom_ext
      intro i j eij u v
      simpa only [post_mulAt, ModuleCat.comp_apply] using h i j eij u v
    have hi := congrArg ((e.inv.f n).app a ≫ ·) eq
    rw [← Category.assoc, ← Category.assoc, ← NatTrans.comp_app, ← HomologicalComplex.comp_f,
      Iso.inv_hom_id, HomologicalComplex.id_f, NatTrans.id_app, Category.id_comp,
      Category.id_comp] at hi
    exact hi

end Pairing

namespace Cell
attribute [local instance] FintypeCat.fintype
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
variable (B : CommRingCat.{0}) (o : Orders)

/-- Transport the canonical block order to the chosen order of a disjoint union. -/
@[expose] def blockIso (I J : FintypeCat.{0}) :
    (chains B (sumLexOrder (o I) (o J))).extend ComplexShape.embeddingDownNat ≅
      (diagram B o).K sumI(I,J) :=
  orderIso B (sumLexOrder (o I) (o J)) (o sumI(I,J)) _ _

/-- The universal pairings of the cell diagram. -/
@[expose] def products : (diagram B o).Products where
  pair I J := (pairing B (o I) (o J)).post (blockIso B o I J)
  rep I J := (pairing B (o I) (o J)).universalPost (blockIso B o I J)
    (pairingUniversal B (o I) (o J))

end Cell
end Masullo.ADII.Higher.Weighted
