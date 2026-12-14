module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-! Rowwise quasi-isomorphisms and the diagonal, for ADII §7.3.
We use décalage in the outer variable. The extra degeneracy contracts the
diagonal of the shifted object onto the zeroth row. The kernel of the
zeroth face is a retract in each row, so the homology sequence gives the
comparison by induction, without constructing a shuffle map. -/

noncomputable section
namespace Masullo.ADII.Descent
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

section Shift
open SimplexCategory

-- Adjoin a new initial vertex using the extra degeneracy of the standard simplex.
private def addVertex : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len + 1⦌
  map {a b} f := SSet.Augmented.StandardSimplex.shift (f ≫ δ (n := b.len) 0)
  map_id a := by
    ext i : 3
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    · exact Fin.zero_succAbove j
  map_comp {a b c} f g := by
    ext i : 3
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    · change (0 : Fin (c.len + 2)).succAbove (g.toOrderHom (f.toOrderHom j)) =
        SSet.Augmented.StandardSimplex.shiftFun (g ≫ δ (n := c.len) 0).toOrderHom
          ((0 : Fin (b.len + 2)).succAbove (f.toOrderHom j))
      rw [Fin.zero_succAbove (f.toOrderHom j)]
      rfl

private lemma addVertex_succ {a b : SimplexCategory} (f : a ⟶ b) (j : Fin (a.len + 1)) :
    (addVertex.map f).toOrderHom j.succ = (f.toOrderHom j).succ :=
  Fin.zero_succAbove _

private lemma addVertex_δ {n : ℕ} (i : Fin (n + 2)) : addVertex.map (δ i) = δ i.succ := by
  ext j : 3
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · exact (Fin.succ_succAbove_zero i).symm
  · exact (addVertex_succ (δ i) k).trans (Fin.succ_succAbove_succ i k).symm

private lemma addVertex_σ {n : ℕ} (i : Fin (n + 1)) : addVertex.map (σ i) = σ i.succ := by
  ext j : 3
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · exact (Fin.predAbove_right_zero (i := i.succ)).symm
  · exact (addVertex_succ (σ i) k).trans (Fin.succ_predAbove_succ i k).symm

private def dropVertex : addVertex.op ⟶ 𝟭 _ where
  app a := (δ (n := a.unop.len) 0).op
  naturality a b f := by
    apply Quiver.Hom.unop_inj
    ext j : 3
    change (addVertex.map f.unop).toOrderHom ((0 : Fin (b.unop.len + 2)).succAbove j) =
      (0 : Fin (a.unop.len + 2)).succAbove (f.unop.toOrderHom j)
    rw [Fin.zero_succAbove, addVertex_succ, Fin.zero_succAbove]

private def shifted : SimplicialObject.Augmented SimplexCategoryᵒᵖ where
  left := addVertex.op
  right := op ⦋0⦌
  hom :=
    { app := fun a ↦ (SimplexCategory.const ⦋0⦌ (addVertex.obj a.unop) 0).op
      naturality := by
        intro a b f
        rw [show ((SimplicialObject.const _).obj _).map f = 𝟙 _ from rfl, Category.comp_id]
        apply Quiver.Hom.unop_inj
        ext i : 3
        rfl }

private def contraction : shifted.ExtraDegeneracy where
  s' := (σ 0).op
  s _ := (σ 0).op
  s'_comp_ε := by
    apply Quiver.Hom.unop_inj
    change (_ : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 _
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  s₀_comp_δ₁ := by
    apply Quiver.Hom.unop_inj
    change addVertex.map (δ (n := 0) 1) ≫ σ 0 = σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
    rw [addVertex_δ]
    exact (δ_comp_σ_of_gt (j := 0) (i := (1 : Fin 2)) (by decide)).trans (by
      ext i : 3
      fin_cases i <;> rfl)
  s_comp_δ₀ n := by
    apply Quiver.Hom.unop_inj
    change addVertex.map (δ (n := n) 0) ≫ σ 0 = 𝟙 _
    rw [addVertex_δ]
    exact δ_comp_σ_succ
  s_comp_δ n i := by
    apply Quiver.Hom.unop_inj
    change addVertex.map (δ i.succ) ≫ σ 0 = σ 0 ≫ addVertex.map (δ i)
    rw [addVertex_δ, addVertex_δ]
    exact δ_comp_σ_of_gt (j := 0) (i := i.succ) (Fin.succ_pos i)
  s_comp_σ n i := by
    apply Quiver.Hom.unop_inj
    change addVertex.map (σ i.succ) ≫ σ 0 = σ 0 ≫ addVertex.map (σ i)
    rw [addVertex_σ, addVertex_σ]
    exact (σ_comp_σ (i := 0) (j := i.succ) (Fin.zero_le _)).symm

end Shift

section Homotopy
open SimplicialObject
local notation "SH" => SimplicialObject.Homotopy

private def pairHomotopy {A B : Type*} [Category* A] [Category* B]
    {X Y : SimplicialObject A} {X' Y' : SimplicialObject B}
    {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (H : SH f g) (K : SH f' g') :
    SH (NatTrans.prod' f f') (NatTrans.prod' g g') where
  h i := (H.h i, K.h i)
  h_zero_comp_δ_zero n := _root_.Prod.ext (H.h_zero_comp_δ_zero n) (K.h_zero_comp_δ_zero n)
  h_last_comp_δ_last n := _root_.Prod.ext (H.h_last_comp_δ_last n) (K.h_last_comp_δ_last n)
  h_succ_comp_δ_castSucc_of_lt i j h := _root_.Prod.ext
    (H.h_succ_comp_δ_castSucc_of_lt i j h) (K.h_succ_comp_δ_castSucc_of_lt i j h)
  h_succ_comp_δ_castSucc_succ j := _root_.Prod.ext
    (H.h_succ_comp_δ_castSucc_succ j) (K.h_succ_comp_δ_castSucc_succ j)
  h_castSucc_comp_δ_succ_of_lt i j h := _root_.Prod.ext
    (H.h_castSucc_comp_δ_succ_of_lt i j h) (K.h_castSucc_comp_δ_succ_of_lt i j h)
  h_comp_σ_castSucc_of_le i j h := _root_.Prod.ext
    (H.h_comp_σ_castSucc_of_le i j h) (K.h_comp_σ_castSucc_of_le i j h)
  h_comp_σ_succ_of_lt i j h := _root_.Prod.ext
    (H.h_comp_σ_succ_of_lt i j h) (K.h_comp_σ_succ_of_lt i j h)

end Homotopy

local notation "Δop" => SimplexCategoryᵒᵖ
local notation:max "Bi" C:arg => SimplicialObject (SimplicialObject C)
local notation:max "K" C:max => alternatingFaceMapComplex C

variable {C : Type*} [Category* C] [Abelian C]

private def augIndex := NatTrans.prod' shifted.hom (𝟙 (𝟭 Δop))
private def secIndex := NatTrans.prod' contraction.section_ (𝟙 (𝟭 Δop))

private lemma augIndex_quasiIso (F : Δop × Δop ⥤ C) :
    QuasiIso ((K C).map (Functor.whiskerRight augIndex F)) := by
  let G := (Functor.whiskeringRight _ _ _).obj F ⋙ K C
  have ht : SimplicialObject.Homotopy (augIndex ≫ secIndex) (𝟙 _) :=
    pairHomotopy contraction.homotopy (SimplicialObject.Homotopy.refl (𝟙 (𝟭 Δop)))
  have hs : secIndex ≫ augIndex = 𝟙 _ := by
    apply NatTrans.ext
    funext n
    exact _root_.Prod.ext (NatTrans.congr_app contraction.section_comp_hom n) (Category.id_comp _)
  let e : HomotopyEquiv (G.obj _) (G.obj _) :=
    { hom := G.map augIndex
      inv := G.map secIndex
      homotopyHomInvId := by
        rw [← G.map_comp, ← G.map_id]
        exact (ht.whiskerRight F).toChainHomotopy
      homotopyInvHomId := Homotopy.ofEq (by rw [← G.map_comp, hs, G.map_id]) }
  exact e.quasiIso_hom

private def diagChains (C : Type*) [Category* C] [Abelian C] : Bi C ⥤ ChainComplex C ℕ :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _) ⋙ K C

private def rowZero (X : Bi C) :
    (((SimplicialObject.const _).obj (op ⦋0⦌)).prod' (𝟭 Δop) ⋙ Functor.uncurry.obj X) ≅
      X.obj (op ⦋0⦌) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro a b f
    change ((X.map (𝟙 _)).app a ≫ (X.obj _).map f) ≫ 𝟙 _ = 𝟙 _ ≫ (X.obj _).map f
    rw [X.map_id, NatTrans.id_app, Category.comp_id])

private def toRowZero (X : Bi C) :
    (diagChains C).obj (addVertex.op ⋙ X) ⟶ (K C).obj (X.obj (op ⦋0⦌)) :=
  (K C).map (Functor.whiskerRight augIndex (Functor.uncurry.obj X)) ≫ (K C).map (rowZero X).hom

private lemma toRowZero_quasiIso (X : Bi C) : QuasiIso (toRowZero X) := by
  exact quasiIso_comp (hφ := augIndex_quasiIso (Functor.uncurry.obj X)) _ ((K C).map (rowZero X).hom)

private lemma toRowZero_f (X : Bi C) (n : ℕ) :
    (toRowZero X).f n = (Functor.uncurry.obj X).map (augIndex.app (op ⦋n⦌)) :=
  Category.comp_id _

private lemma shift_quasiIso {X Y : Bi C} (f : X ⟶ Y)
    (hf : QuasiIso ((K C).map (f.app (op ⦋0⦌)))) :
    QuasiIso ((diagChains C).map (Functor.whiskerLeft addVertex.op f)) := by
  have hX := toRowZero_quasiIso X
  have hY := toRowZero_quasiIso Y
  rw [← quasiIso_iff_comp_right _ (toRowZero Y)]
  have he : (diagChains C).map (Functor.whiskerLeft addVertex.op f) ≫ toRowZero Y =
      toRowZero X ≫ (K C).map (f.app (op ⦋0⦌)) := by
    ext n
    let u := (Functor.uncurry.map f).naturality (augIndex.app (op ⦋n⦌))
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, toRowZero_f, toRowZero_f]
    exact u.symm
  rw [he]
  infer_instance

section Resolution

private def face (X : Bi C) : addVertex.op ⋙ X ⟶ X :=
  Functor.whiskerRight dropVertex X

private def resolution (X : Bi C) : ShortComplex (Bi C) :=
  ShortComplex.mk _ _ (kernel.condition (face X))

private lemma section_face (X : Bi C) (a : Δop) :
    X.σ (n := a.unop.len) 0 ≫ (face X).app a = 𝟙 _ :=
  X.δ_comp_σ_self' (by simp)

private lemma exact_resolution (X : Bi C) : (resolution X).ShortExact := by
  have : ∀ a, Epi ((face X).app a) := fun a ↦ epi_of_epi_fac (section_face X a)
  have := NatTrans.epi_of_epi_app (face X)
  unfold resolution
  exact { exact := ShortComplex.exact_kernel (face X) }

private def resolutionMap {X Y : Bi C} (f : X ⟶ Y) : resolution X ⟶ resolution Y :=
  let w : face X ≫ f = Functor.whiskerLeft addVertex.op f ≫ face Y :=
    NatTrans.ext (funext fun a ↦ f.naturality (dropVertex.app a))
  ShortComplex.Hom.mk (kernel.map _ _ _ _ w) (Functor.whiskerLeft addVertex.op f) f
    (by exact kernel.lift_ι _ _ _) w.symm

private def splitRow (X : Bi C) (a : Δop) :
    ((resolution X).map ((evaluation _ _).obj a)).Splitting :=
  let h := (exact_resolution X).map_of_exact ((evaluation _ _).obj a)
  ShortComplex.Splitting.ofExactOfSection _ h.exact _ (section_face X a) h.mono_f

private def retractKernel {D : Type*} [Category* D] [Preadditive D]
    {S T : ShortComplex D} (u : S ⟶ T) (s : S.Splitting) (t : T.Splitting)
    (h : s.s ≫ u.τ₂ = u.τ₃ ≫ t.s) : RetractArrow u.τ₁ u.τ₂ where
  i := Arrow.homMk S.f T.f u.comm₁₂.symm
  r := Arrow.homMk s.r t.r (by
    change s.r ≫ u.τ₁ = u.τ₂ ≫ t.r
    have : Mono T.f := mono_of_mono_fac t.f_r
    rw [← cancel_mono T.f, Category.assoc, u.comm₁₂, ← Category.assoc,
      s.r_f, Category.assoc, t.r_f, Preadditive.sub_comp, Preadditive.comp_sub,
      Category.id_comp, Category.comp_id, Category.assoc, h, ← Category.assoc, ← u.comm₂₃, Category.assoc])
  retract := Arrow.hom_ext _ _ s.f_r t.f_r

private lemma kernel_row {X Y : Bi C} (f : X ⟶ Y)
    (hf : ∀ a, QuasiIso ((K C).map (f.app a))) (a : Δop) :
    QuasiIso ((K C).map ((resolutionMap f).τ₁.app a)) := by
  let E := (evaluation Δop (SimplicialObject C)).obj a
  let r := retractKernel (E.mapShortComplex.map (resolutionMap f)) (splitRow X a) (splitRow Y a)
    (f.naturality (SimplexCategory.σ (n := a.unop.len) 0).op)
  have : QuasiIso ((K C).map (E.mapShortComplex.map (resolutionMap f)).τ₂) :=
    hf (addVertex.op.obj a)
  exact quasiIso_of_retractArrow (RetractArrow.map r (K C))

private instance diagChainsZero : (diagChains C).PreservesZeroMorphisms where
  map_zero X Y := by ext n; rfl

private lemma diagChains_exact (X : Bi C) :
    ((resolution X).map (diagChains C)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact (((splitRow X (op ⦋n⦌)).map ((evaluation _ _).obj (op ⦋n⦌))).shortExact)

end Resolution

open HomologicalComplex HomologicalComplex.HomologySequence

private lemma diag_epi (n : ℕ) {X Y : Bi C} (f : X ⟶ Y)
    (hf : ∀ a, QuasiIso ((K C).map (f.app a))) :
    Epi (homologyMap ((diagChains C).map f) n) := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | ind n ih =>
    let u := (diagChains C).mapShortComplex.map (resolutionMap f)
    have : QuasiIso u.τ₂ := shift_quasiIso f (hf _)
    refine epi_homologyMap_τ₃ u (diagChains_exact X) (diagChains_exact Y) n
      inferInstance (fun j hj ↦ ?_) (fun _ _ ↦ inferInstance)
    exact ih j (by simp only [ComplexShape.down_Rel] at hj; omega)
      (resolutionMap f).τ₁ (kernel_row f hf)

private lemma diag_quasiIso {X Y : Bi C} (f : X ⟶ Y)
    (hf : ∀ a, QuasiIso ((K C).map (f.app a))) :
    QuasiIso ((diagChains C).map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  induction n using Nat.strong_induction_on generalizing X Y with
  | ind n ih =>
    let u := (diagChains C).mapShortComplex.map (resolutionMap f)
    have : QuasiIso u.τ₂ := shift_quasiIso f (hf _)
    refine isIso_homologyMap_τ₃ u (diagChains_exact X) (diagChains_exact Y) n
      (diag_epi n (resolutionMap f).τ₁ (kernel_row f hf)) inferInstance
      (fun j hj ↦ ?_) (fun _ _ ↦ inferInstance)
    exact ih j (by simp only [ComplexShape.down_Rel] at hj; omega)
      (resolutionMap f).τ₁ (kernel_row f hf)

section Duality

local notation "A" => alternatingCofaceMapComplex C

private def dualIso (X : CosimplicialObject C) :
    (K (Cᵒᵖ)).obj (Functor.op X) ≅ (opFunctor C (.up ℕ)).obj (op ((A).obj X)) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    apply Quiver.Hom.unop_inj
    change ((A).obj X).d j (j + 1) = (((K (Cᵒᵖ)).obj (Functor.op X)).d (j + 1) j).unop
    rw [alternatingFaceMapComplex_obj_d]
    exact (CochainComplex.of_d (fun n ↦ X.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD X) j).trans
      (AlternatingCofaceMapComplex.d_eq_unop_d X j))

private lemma op_quasiIso {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    QuasiIso ((K (Cᵒᵖ)).map (NatTrans.op f)) ↔ QuasiIso ((A).map f) := by
  have he : (K (Cᵒᵖ)).map (NatTrans.op f) ≫ (dualIso X).hom =
      (dualIso Y).hom ≫ (opFunctor C (.up ℕ)).map ((A).map f).op := by
    ext n : 1
    exact (Category.comp_id ((f.app ⦋n⦌).op)).trans (Category.id_comp _).symm
  rw [← quasiIso_iff_comp_right _ (dualIso X).hom, he, quasiIso_iff_comp_left,
    quasiIso_opFunctor_map_iff]

local notation "Dual" => CategoryTheory.Equivalence.functor (cosimplicialSimplicialEquiv C)

private def diagDualIso (X : CosimplicialObject (CosimplicialObject C)) :
    Functor.diag Δop ⋙ Functor.uncurry.obj ((Functor.op X) ⋙ Dual) ≅
      (Functor.diag _ ⋙ Functor.uncurry.obj X).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro a b u
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    apply Quiver.Hom.unop_inj
    exact (X.map u.unop).naturality u.unop)

/-- Rowwise quasi-isomorphisms of bicosimplicial objects in an abelian category
induce quasi-isomorphisms on the alternating cochains of their diagonals. -/
public theorem quasiIso_diagonal_of_rows
    {X Y : CosimplicialObject (CosimplicialObject C)} (f : X ⟶ Y)
    (hf : ∀ a, QuasiIso ((alternatingCofaceMapComplex C).map (f.app a))) :
    QuasiIso ((alternatingCofaceMapComplex C).map
      (Functor.whiskerLeft (Functor.diag _) (Functor.uncurry.map f))) := by
  let u := Functor.whiskerRight (NatTrans.op f) Dual
  have hu : QuasiIso ((diagChains Cᵒᵖ).map u) :=
    diag_quasiIso u fun a ↦ (op_quasiIso (f.app a.unop)).mpr (hf _)
  let g := Functor.whiskerLeft (Functor.diag _) (Functor.uncurry.map f)
  have he : (K (Cᵒᵖ)).map (diagDualIso Y).hom ≫ (K (Cᵒᵖ)).map (NatTrans.op g) =
      (diagChains Cᵒᵖ).map u ≫ (K (Cᵒᵖ)).map (diagDualIso X).hom := by
    ext n : 1
    exact (Category.id_comp ((g.app ⦋n⦌).op)).trans (Category.comp_id _).symm
  rw [← op_quasiIso g, ← quasiIso_iff_comp_left ((K (Cᵒᵖ)).map (diagDualIso Y).hom), he]
  exact quasiIso_comp (hφ := hu) _ ((K (Cᵒᵖ)).map (diagDualIso X).hom)

open DoldKan in
/-- The idempotent dual to the Dold–Kan projector is a
quasi-isomorphism. It kills the codegeneracies on the right and fixes every
map into their joint kernel. -/
public theorem exists_normalization_projector (X : CosimplicialObject C) :
    ∃ p : (alternatingCofaceMapComplex C).obj X ⟶ (alternatingCofaceMapComplex C).obj X,
      QuasiIso p ∧
      (∀ n (i : Fin (n + 1)), p.f (n + 1) ≫ X.σ i = 0) ∧
      (∀ {Z : C} (f : Z ⟶ X.obj ⦋0⦌), f ≫ p.f 0 = f) ∧
      (∀ n {Z : C} (f : Z ⟶ X.obj ⦋n + 1⦌), (∀ i : Fin (n + 1), f ≫ X.σ i = 0) →
        f ≫ p.f (n + 1) = f) := by
  let Y := Functor.op X
  let P := PInfty (X := Y)
  let q := (dualIso X).inv ≫ P ≫ (dualIso X).hom
  let p : (A).obj X ⟶ (A).obj X := (unopFunctor C (.down ℕ)).map q.op
  have hp (n : ℕ) : p.f n = (P.f n).unop := by
    apply congrArg Quiver.Hom.unop
      (show q.f n = P.f n from (Category.id_comp (P.f n ≫ 𝟙 _)).trans (Category.comp_id _))
  have fix {n : ℕ} {Z : C} (f : Z ⟶ X.obj ⦋n⦌)
      (hf : DegeneraciesVanish (X := Y) (n := n) f.op) : f ≫ p.f n = f := by
    rw [hp]
    have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := Y) (n := n) f.op).mp hf
    have h := congrArg (fun u ↦ u ≫ f.op) (PInfty_f_add_QInfty_f (X := Y) n)
    simp only [Preadditive.add_comp, hq, add_zero, Category.id_comp] at h
    exact congrArg Quiver.Hom.unop h
  refine ⟨p, ?_, ?_, fun f ↦ fix (n := 0) f ((degeneraciesVanish_zero_iff_true (X := Y) _).mpr trivial), ?_⟩
  · have hP : QuasiIso P := by
      rw [quasiIso_iff]
      intro n
      rw [quasiIsoAt_iff_isIso_homologyMap, (homotopyPInftyToId Y).homologyMap_eq,
        homologyMap_id]
      infer_instance
    exact (quasiIso_unopFunctor_map_iff q).mpr (by unfold q; infer_instance)
  · intro n i
    rw [hp]
    exact (congrArg Quiver.Hom.unop (σ_comp_PInfty Y i)).trans (unop_zero _ _)
  · intro n Z f hf
    apply fix (n := n + 1)
    rw [degeneraciesVanish_succ_iff]
    intro i
    exact (congrArg Quiver.Hom.op (hf i)).trans (op_zero _ _)

end Duality
end Masullo.ADII.Descent
