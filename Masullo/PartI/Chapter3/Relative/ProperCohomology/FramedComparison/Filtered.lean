module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Test
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Expanded

/-! Complete I.3.5.5.1. Lift finite systems of equations and
divisibilities in the actual filtered nerve to a simultaneous stage. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R]
variable (E : (smoothAlgebras R).FullSubcategory)

variable {e : ℕ} (L : RelFrame d e R E.obj)
local notation "F" => RelFrame.base L
local notation "G" => RelFrame.total L
local notation "B" => baseObject E.obj

open CategoryTheory.Limits
local notation "H" => algebraMap S Habiro h

section

variable (P : ZFrame d R) (a : SimplexCategory)
local notation "Y₀" => (Functor.obj (nerve P E) a : CommAlgCat Habiro)
local notation "Y(" V ")" => ToricPresentation.habiroEnvelope (toric P V a)
local notation "ι(" V ")" => NatTrans.app (RelativeNerve.inclusion P V) a
local notation "τ(" u ")" => NatTrans.app (CategoryTheory.Functor.map (stages P E) u) a

private theorem upper {I : Type} [Finite I] (V : I → generators P E) :
    ∃ W, ∀ i, Nonempty (V i ⟶ W) := by
  classical
  let := generators_filtered P E
  let := Fintype.ofFinite I
  obtain ⟨W,hw⟩ := IsFiltered.sup_objs_exists (Finset.univ.image V)
  exact ⟨W, fun i => hw (Finset.mem_image_of_mem V (Finset.mem_univ i))⟩

private theorem representatives {I : Type} [Finite I] (x : I → (Y₀)) :
    ∃ (V : generators P E) (z : I → Y(V)), ∀ i, ι(V) (z i) = x i := by
  choose V y hy using fun i => exists_representative P a (x i)
  obtain ⟨W,hw⟩ := upper E P V
  exact ⟨W,fun i => τ((hw i).some) (y i),fun i =>
    (transition_inclusion_apply P (hw i).some a _).trans (hy i)⟩

private theorem stage_divisor (V : generators P E) (x : Y(V))
    (hx : ∃ y : (Y₀), ι(V) x = H • y) :
    ∃ (W : generators P E) (u : V ⟶ W) (z : Y(W)), τ(u) x = H • z := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨W,z,rfl⟩ := exists_representative P a y
  have he : ι(V) x = ι(W) (H • z) :=
    hy.trans (((RelativeNerve.inclusion P W).app a).hom.toLinearMap.map_smul (H) z).symm
  obtain ⟨Z,u,v,hz⟩ := (inclusion_eq_iff P V W a _ _).mp he
  exact ⟨Z,u,τ(v) z,hz.trans ((τ(v)).hom.toLinearMap.map_smul (H) z)⟩

private theorem simultaneous_divisors {I : Type} [Finite I] (V : generators P E) (x : I → Y(V))
    (hx : ∀ i, ∃ y : (Y₀), ι(V) (x i) = H • y) :
    ∃ (W : generators P E) (u : V ⟶ W), ∀ i, ∃ z : Y(W), τ(u) (x i) = H • z := by
  let := generators_filtered P E
  choose W u z hz using fun i => stage_divisor E P a V (x i) (hx i)
  obtain ⟨Q,hQ⟩ := upper E P W
  let Z := IsFiltered.max V Q
  let w : V ⟶ Z := IsFiltered.leftToMax V Q
  refine ⟨Z,w,fun i => ?_⟩
  let v : W i ⟶ Z := (hQ i).some ≫ IsFiltered.rightToMax V Q
  have hw : τ(w) = τ(u i) ≫ τ(v) := by
    rw [← NatTrans.comp_app, ← (stages P E).map_comp, Subsingleton.elim (u i ≫ v) w]
  refine ⟨τ(v) (z i), (ConcreteCategory.congr_hom hw (x i)).trans ?_⟩
  exact (congrArg (τ(v)) (hz i)).trans ((τ(v)).hom.toLinearMap.map_smul (H) (z i))

end

variable (a : SimplexCategory)
local notation "U" => (Functor.obj (nerve F E) a : CommAlgCat Habiro)
local notation "U'" => (Functor.obj (nerve G (B)) a : CommAlgCat Habiro)
local notation "Env(" V ")" => ToricPresentation.habiroEnvelope (toric G V a)
local notation "W₀(" V ")" => ToricPresentation.habiroEnvelope (toric F V a)
local notation "ι(" V ")" => NatTrans.app (RelativeNerve.inclusion G V) a
local notation "ι₀(" V ")" => NatTrans.app (RelativeNerve.inclusion F V) a
local notation "τ(" u ")" => NatTrans.app (CategoryTheory.Functor.map (stages G (B)) u) a
local notation "I[" n "]" => Fin n ↪o Fin e
local notation "D(" V ")" => (fun (j : Fin e) x => (stagePartial G V a (Fin.natAdd d j)) x)
local notation "D'" => (fun (j : Fin e) x => (nervePartial G (B) a (Fin.natAdd d j)) x)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The finite single-simplex
test is the exterior complex of precisely the inserted variables on the
actual finite envelopes, modulo h. -/
@[expose] def stageTest (V : generators F E) : Prop :=
  FibreExact (insertStage E L V a) D(labels E L V) (H • ·) (H • ·)

/-- The colimit test before expansion. -/
@[expose] def nerveTest : Prop :=
  FibreExact ((insertNerve E L).app a) (D') (H • ·) (H • ·)

private theorem diff_transition {V W : generators L.total (baseObject E.obj)}
    (u : V ⟶ W) (n : ℕ) (x : I[n] → Env(V)) (i : I[n+1]) :
    τ(u) (diff D(V) n x i) = diff D(W) n (fun j => τ(u) (x j)) i :=
  diff_map _ _ (τ(u)).hom.toRingHom.toAddMonoidHom
    (fun j y => envelopeMap_partial G (𝟙 (B)) V W (fun _ hv => leOfHom u hv)
      (𝟙 a) (Fin.natAdd d j) y) n x i

private theorem diff_inclusion (V : generators G (B)) (n : ℕ) (x : I[n] → Env(V)) (i : I[n+1]) :
    ι(V) (diff D(V) n x i) = diff (D') n (fun j => ι(V) (x j)) i :=
  diff_map _ _ (ι(V)).hom.toRingHom.toAddMonoidHom
    (fun j y => (nervePartial_inclusion G V a (Fin.natAdd d j) y).symm) n x i

private theorem good_labels (V : generators F E) (W : generators G (B))
    (hc : ∀ V : generators F E, ∃ Z : generators F E, V ≤ Z ∧ stageTest E L a Z) :
    ∃ Z : generators F E, V ≤ Z ∧ W ≤ labels E L Z ∧ stageTest E L a Z := by
  classical
  let Q : generators F E :=
    ⟨V.val ∪ (show Finset E.obj from W.val), top_unique (V.property.ge.trans
      (Algebra.adjoin_mono (Set.union_subset_union (Set.Subset.refl _)
        (fun _ hx => Finset.mem_union_left _ hx))))⟩
  obtain ⟨Z,hz,ht⟩ := hc Q
  exact ⟨Z, fun _ hx => hz (Finset.mem_union_left _ hx),
    fun _ hx => hz (Finset.mem_union_right _ hx), ht⟩

private theorem lift_cocycle
    (hc : ∀ V : generators F E, ∃ Z : generators F E, V ≤ Z ∧ stageTest E L a Z)
    (n : ℕ) (x : I[n] → (U')) (hx : ∀ i, ∃ y, diff (D') n x i = H • y) :
    ∃ (V : generators F E) (z : I[n] → Env(labels E L V)), stageTest E L a V ∧
      (∀ j, ι(labels E L V) (z j) = x j) ∧
      ∀ i, ∃ y, diff D(labels E L V) n z i = H • y := by
  classical
  let := generators_filtered F E
  obtain ⟨P⟩ := IsFiltered.nonempty (C := generators F E)
  obtain ⟨V,y,hy⟩ := representatives (B) G a x
  have hd (i : I[n+1]) : ∃ u : (U'), ι(V) (diff D(V) n y i) = H • u := by
    rw [diff_inclusion, show (fun j => ι(V) (y j)) = x from funext hy]
    exact hx i
  obtain ⟨W,u,hu⟩ := simultaneous_divisors (B) G a V _ hd
  obtain ⟨Z, -, hZ, ht⟩ := good_labels E L a P W hc
  let v := homOfLE hZ
  let z := fun j => τ(u) (y j)
  refine ⟨Z,fun j => τ(v) (z j),ht,?_,?_⟩
  · exact fun j => (transition_inclusion_apply G v a (z j)).trans
      ((transition_inclusion_apply G u a (y j)).trans (hy j))
  · intro i
    obtain ⟨b,hb⟩ := hu i
    have hw : diff D(W) n z i = H • b := (diff_transition E L a u n y i).symm.trans hb
    exact ⟨τ(v) b, (diff_transition E L a v n z i).symm.trans
      ((congrArg (τ(v)) hw).trans ((τ(v)).hom.toLinearMap.map_smul (H) b))⟩

private theorem insert_apply (V : generators F E) (x : W₀(V)) :
    (insertNerve E L).app a (ι₀(V) x) = ι(labels E L V) (insertStage E L V a x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (inclusion_insertNerve E L V) a) x

private theorem lift_kernel (hc : ∀ V : generators F E,
    ∃ Z : generators F E, V ≤ Z ∧ stageTest E L a Z)
    (x : U) (hx : ∃ y : (U'), (insertNerve E L).app a x = H • y) :
    ∃ z : U, H • z = x := by
  obtain ⟨V,z,rfl⟩ := exists_representative F a x
  erw [insert_apply] at hx
  obtain ⟨W,u,y,hy⟩ := stage_divisor (B) G a (labels E L V) _ hx
  obtain ⟨Z,hZ,hw,ht⟩ := good_labels E L a V W hc
  let v := homOfLE hw
  let t := homOfLE hZ
  let z' := ((stages F E).map t).app a z
  have eq : insertStage E L Z a z' = τ(v) (τ(u) (insertStage E L V a z)) := by
    let w : labels E L V ⟶ labels E L Z := homOfLE (show labels E L V ≤ labels E L Z from hZ)
    have he : τ(w) = τ(u) ≫ τ(v) := by
      rw [← NatTrans.comp_app, ← (stages G (B)).map_comp, Subsingleton.elim (u ≫ v) w]
    have hh : insertStage E L Z a z' = τ(w) (insertStage E L V a z) :=
      ConcreteCategory.congr_hom (insertStage_natural E L t (𝟙 a)) z
    exact hh.trans (ConcreteCategory.congr_hom he _)
  obtain ⟨b,hb⟩ := ht.1 z' ⟨τ(v) y, eq.trans ((congrArg (τ(v)) hy).trans
    ((τ(v)).hom.toLinearMap.map_smul (H) y))⟩
  exact ⟨ι₀(Z) b, ((ι₀(Z)).hom.toLinearMap.map_smul (H) b).symm.trans
    ((congrArg (ι₀(Z)) hb).trans (transition_inclusion_apply F t a z))⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. It suffices to solve
the fibre equations on a cofinal collection of finite stages. -/
theorem nerveTest_of_stages (hc : ∀ V : generators F E,
    ∃ Z : generators F E, V ≤ Z ∧ stageTest E L a Z) : nerveTest E L a := by
  refine ⟨lift_kernel E L a hc, ?_, ?_⟩
  · intro x hx
    obtain ⟨V,z,ht,hz,hd⟩ := lift_cocycle E L a hc 0 x hx
    obtain ⟨w,hw⟩ := ht.2.1 z hd
    refine ⟨ι₀(V) w,fun i => ?_⟩
    obtain ⟨y,hy⟩ := hw i
    let j := (ι(labels E L V)).hom.toLinearMap
    have he := (congrArg j hy).trans (j.map_smul (H) y)
    erw [map_sub] at he
    exact ⟨j y, (congrArg₂ (· - ·) (insert_apply E L a V w) (hz i).symm).trans he⟩
  · intro n x hx
    obtain ⟨V,z,ht,hz,hd⟩ := lift_cocycle E L a hc (n+1) x hx
    obtain ⟨w,hw⟩ := ht.2.2 n z hd
    refine ⟨fun j => ι(labels E L V) (w j),fun i => ?_⟩
    obtain ⟨y,hy⟩ := hw i
    let j := (ι(labels E L V)).hom.toLinearMap
    have he := (congrArg j hy).trans (j.map_smul (H) y)
    erw [map_sub] at he
    exact ⟨j y, (congrArg₂ (· - ·) (diff_inclusion E L a (labels E L V) n w i).symm
      (hz i).symm).trans he⟩

end Masullo.ADII.Scholze.RelativeTotal.Framed
