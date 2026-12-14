module

public import Masullo.ArithmeticDeformations.II.Sec7d_WeightedHom
public import Masullo.ArithmeticDeformations.II.Sec7d_DoubleHom

/-! Interchange for iterated weighted totalization, ADII v1, Theorem 7.2.1, pp. 14–15. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory CochainComplex CochainComplex.HomComplex Interchange

variable {R : Type} [CommRing R]
local notation "Δ" => SimplexCategory
local notation "Ch" => CochainComplex (ModuleCat R) ℤ
local notation "Wt" => CochainComplex (Δ ⥤ (ModuleCat R : Type 1)) ℤ

private theorem homMap_eq (K : Wt) {X Y : Wt} (f : X ⟶ Y) :
    homMap R (𝟙 K) f = homPostcomp R K f := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  refine Cochain.ext _ _ fun i j h => ?_
  rw [homPostcomp_f_v]
  exact (cochainMap_v _ f n z i j h).trans (Category.id_comp _)

private def rowIso (L : Wt) (B : Δ ⥤ Δ ⥤ Ch) :
    rowHom L B ≅ B ⋙ total L :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro a b f
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact homMap_eq L ((transpose R).map (B.map f)))

/-- The iterated total functor is the double Hom complex, naturally in the diagram. -/
def doubleHomTotalIso (K L : Wt) :
    doubleHom K L ≅ (Functor.whiskeringRight _ _ _).obj (total L) ⋙ total K :=
  NatIso.ofComponents (fun B => (total K).mapIso (rowIso L B)) (by
    intro B B' t
    let g : rowHom L B ⟶ rowHom L B' :=
      (rowIso L B).hom ≫ Functor.whiskerRight t (total L) ≫ (rowIso L B').inv
    have he : rowsMap (𝟙 L) t = (transpose R).map g := by
      refine HomologicalComplex.hom_ext _ _ fun n => NatTrans.ext (funext fun a => ?_)
      change (homMap R (𝟙 L) ((transpose R).map (t.app a))).f n = (g.app a).f n
      rw [homMap_eq]
      dsimp only [g, NatTrans.comp_app, rowIso, NatIso.ofComponents_hom_app,
        NatIso.ofComponents_inv_app, Iso.refl_hom, Iso.refl_inv]
      erw [Category.id_comp, Category.comp_id]
      rfl
    change homMap R (𝟙 K) (rowsMap (𝟙 L) t) ≫ (total K).map (rowIso L B').hom =
      (total K).map (rowIso L B).hom ≫ (total K).map (Functor.whiskerRight t (total L))
    rw [homMap_eq, he]
    change (total K).map g ≫ _ = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp only [g, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Switching the two directions gives an isomorphism, including for unbounded coefficients. -/
def totalSwap (K L : Wt) :
    (Functor.whiskeringRight _ _ _).obj (total L) ⋙ total K ≅
      flipFunctor _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (total K) ⋙ total L :=
  (doubleHomTotalIso K L).symm ≪≫ swapNatIso K L ≪≫
    Functor.isoWhiskerLeft _ (doubleHomTotalIso L K)

/-- The interchange test for the ordinal sum construction. -/
theorem quasiIso_total_of_flip (K : Wt) {X Y : Δ ⥤ Δ ⥤ Ch} (f : X ⟶ Y)
    (hf : QuasiIso ((total K).map
      (Functor.whiskerRight ((flipFunctor _ _ _).map f) (total K)))) :
    QuasiIso ((total K).map (Functor.whiskerRight f (total K))) := by
  let e := totalSwap K K
  have h := e.hom.naturality f
  rw [← quasiIso_iff_comp_right _ (e.hom.app Y)]
  erw [h]
  exact quasiIso_comp (e.hom.app X) _ (hφ' := hf)

end Masullo.ADII.Higher.Weighted
