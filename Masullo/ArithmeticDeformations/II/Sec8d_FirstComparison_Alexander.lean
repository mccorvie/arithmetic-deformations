module

public import Masullo.GeneralBases.Sec5
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Tactic.Abel

/-!
# Resolving the whole cosimplicial tower

For a resolution in diagrams the two-variable derived limit maps by
a quasi-isomorphism to the resolved Čech–Alexander total complex of GB.
The extra degeneracy argument below follows the private contraction in
`Masullo.ArithmeticDeformations.IV.Sec3`, kept local to avoid importing
the later chapter into ADII.
-/

public section
noncomputable section
namespace Masullo.ADII.Site.FirstComparison
open CategoryTheory Limits Opposite
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ

section
open AlgebraicTopology SimplexCategory
open scoped Simplicial

/-- Adjoin a new least vertex to a simplex. -/
private def addVertex {a b : SimplexCategory} (g : a ⟶ b) : ⦋a.len+1⦌ ⟶ ⦋b.len+1⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 (fun i => (g.toOrderHom i).succ), by
      intro i j h
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (not_lt_of_ge h (Fin.succ_pos i))
        | succ j =>
          exact Fin.succ_le_succ_iff.mpr (g.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

private def decalage : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len+1⦌
  map g := addVertex g
  map_id a := by
    ext i : 3
    cases i using Fin.cases <;> rfl
  map_comp g h := by
    ext i : 3
    cases i using Fin.cases <;> rfl

private theorem decalage_delta {n : ℕ} (i : Fin (n+2)) :
    decalage.map (δ i) = δ i.succ := by
  ext j : 3
  cases j using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero i).symm
  | succ j => exact (Fin.succ_succAbove_succ i j).symm

private def skipVertex : 𝟭 SimplexCategory ⟶ decalage where
  app a := δ (0 : Fin (a.len+2))
  naturality {a b} g := by
    ext i : 3
    change (0 : Fin (b.len+2)).succAbove (g.toOrderHom i) =
      (addVertex g).toOrderHom ((0 : Fin (a.len+2)).succAbove i)
    rw [Fin.succAbove_zero, Fin.succAbove_zero]
    rfl

variable {V : Type*} [Category* V] [Abelian V]

/-- Restriction to the old vertices is split in each degree by a codegeneracy.
For an injective cosimplicial object we can choose a natural retraction. -/
private theorem extra_degeneracy (L : SimplexCategory ⥤ V) [Injective L] :
    ∃ s : decalage ⋙ L ⟶ L, Functor.whiskerRight skipVertex L ≫ s = 𝟙 L := by
  let v : L ⟶ decalage ⋙ L := Functor.whiskerRight skipVertex L
  have : Mono v := by
    apply (NatTrans.mono_iff_mono_app' _ _).mpr
    intro a
    apply mono_of_mono_fac (f := L.map (σ (0 : Fin (a.len+1)))) (h := 𝟙 (L.obj a))
    change L.map (δ (Fin.castSucc (0 : Fin (a.len+1)))) ≫ L.map (σ _) = _
    rw [← L.map_comp, δ_comp_σ_self, L.map_id]
  exact ⟨Injective.factorThru (𝟙 L) v, Injective.comp_factorThru _ _⟩

private theorem contraction_quasi {D : Type*} [Category D] [Abelian D]
    (K : CochainComplex D ℕ) (M : D)
    (ε : K.X 0 ⟶ M) (η : M ⟶ K.X 0) (s : ∀ n, K.X (n + 1) ⟶ K.X n)
    (hη : η ≫ K.d 0 1 = 0) (hsplit : η ≫ ε = 𝟙 M)
    (hz : K.d 0 1 ≫ s 0 + ε ≫ η = 𝟙 (K.X 0))
    (hs : ∀ n, K.d (n + 1) (n + 2) ≫ s (n + 1) + s n ≫ K.d n (n + 1) = 𝟙 _) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩) := by
  let p := (CochainComplex.toSingle₀Equiv K M).symm ε
  let q := (CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩
  have hp : p.f 0 = ε := CochainComplex.toSingle₀Equiv_symm_apply_f_zero _
  have hq : q.f 0 = η := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have hinv : q ≫ p = 𝟙 _ := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, hp, hq]
    exact hsplit
  let H : Homotopy (𝟙 K) (p ≫ q) :=
    { hom i := match i with
        | 0 => fun _ => 0
        | n + 1 => Pi.single (M := fun j => K.X (n + 1) ⟶ K.X j) n (s n)
      zero i j hij := by
        cases i with
        | zero => rfl
        | succ n =>
          exact Pi.single_eq_of_ne (fun h : j = n => hij (by subst j; rfl)) _
      comm i := by
        cases i with
        | zero =>
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hp, hq,
            Pi.single_eq_same, add_zero] using hz.symm
        | succ n =>
          have hpn : p.f (n + 1) = 0 := CochainComplex.toSingle₀Equiv_symm_apply_f_succ _ _
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hpn, zero_comp,
            Pi.single_eq_same, add_zero] using (hs n).symm }
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨⟨q, p, Homotopy.ofEq hinv, H.symm⟩, rfl⟩

private theorem alternating_d (L : SimplexCategory ⥤ V) (n : ℕ) :
    ((alternatingCofaceMapComplex V).obj L).d n (n+1) = AlternatingCofaceMapComplex.objD L n := by
  exact CochainComplex.of_d (fun k => L.obj ⦋k⦌) _ n

private theorem alternating_zero (L : SimplexCategory ⥤ V) :
    ((alternatingCofaceMapComplex V).obj L).d 0 1 = L.map (δ (0 : Fin 2)) - L.map (δ (1 : Fin 2)) := by
  erw [alternating_d L 0, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    sub_eq_add_neg]
  rfl

/-- The retraction supplies the contracting homotopy for alternating cofaces.
The component at the new vertex gives the augmentation in degree zero. -/
private theorem cone_quasi (L : SimplexCategory ⥤ V) [Injective L] (M : V)
    (η : M ⟶ L.obj ⦋0⦌) [Mono η]
    (he : η ≫ L.map (δ (0 : Fin 2)) = η ≫ L.map (δ (1 : Fin 2)))
    (h : η ≫ ((alternatingCofaceMapComplex V).obj L).d 0 1 = 0)
    (hl : ∀ s : decalage ⋙ L ⟶ L, ∃ ε : L.obj ⦋0⦌ ⟶ M,
      ε ≫ η = L.map (δ (1 : Fin 2)) ≫ s.app ⦋0⦌) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv ((alternatingCofaceMapComplex V).obj L) M).symm ⟨η, h⟩) := by
  obtain ⟨s, hs⟩ := extra_degeneracy L
  obtain ⟨ε, hε⟩ := hl s
  have hz (n : ℕ) : CosimplicialObject.δ L (0 : Fin (n+2)) ≫ s.app ⦋n⦌ = 𝟙 _ :=
    NatTrans.congr_app hs ⦋n⦌
  have hu (n : ℕ) (i : Fin (n+2)) :
      CosimplicialObject.δ L i.succ ≫ s.app ⦋n+1⦌ = s.app ⦋n⦌ ≫ CosimplicialObject.δ L i := by
    have hn := s.naturality (δ i)
    rw [Functor.comp_map, decalage_delta] at hn
    exact hn
  refine contraction_quasi ((alternatingCofaceMapComplex V).obj L) M ε η (fun n => s.app ⦋n⦌) h ?_ ?_ ?_
  · apply (cancel_mono η).mp
    erw [Category.assoc, hε, ← Category.assoc, ← he, Category.assoc, hz, Category.comp_id, Category.id_comp]
  · erw [alternating_zero L, Preadditive.sub_comp, hz, hε, sub_add_cancel]
    rfl
  · intro n
    erw [alternating_d L (n+1), alternating_d L n]
    let r (k : ℕ) : L.obj ⦋k+1⦌ ⟶ L.obj ⦋k⦌ := s.app ⦋k⦌
    change AlternatingCofaceMapComplex.objD L (n+1) ≫ r (n+1) +
      r n ≫ AlternatingCofaceMapComplex.objD L n = 𝟙 (L.obj ⦋n+1⦌)
    simp only [AlternatingCofaceMapComplex.objD, Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    erw [Fin.sum_univ_succ fun i : Fin (n+3) =>
      (-1 : ℤ) ^ i.val • (CosimplicialObject.δ L i ≫ r (n+1))]
    have h₀ : CosimplicialObject.δ L (0 : Fin (n+3)) ≫ r (n+1) = 𝟙 _ := hz _
    have h₁ (i : Fin (n+2)) : CosimplicialObject.δ L i.succ ≫ r (n+1) =
        r n ≫ CosimplicialObject.δ L i := hu _ i
    simp only [Fin.val_zero, pow_zero, one_zsmul, h₀, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, h₁, Finset.sum_neg_distrib]
    abel

private def otherVertex (L : SimplexCategory ⥤ V) :
    (Functor.const _).obj (L.obj ⦋0⦌) ⟶ decalage ⋙ L where
  app n := L.map (SimplexCategory.const _ _ 0)
  naturality {i j} g := by
    erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, ← L.map_comp]
    rfl

private theorem cone_killed {L : SimplexCategory ⥤ V} (c : Cone L) :
    c.π.app ⦋0⦌ ≫ ((alternatingCofaceMapComplex V).obj L).d 0 1 = 0 := by
  erw [alternating_zero, Preadditive.comp_sub, c.w, c.w, sub_self]

private theorem cone_edge {L : SimplexCategory ⥤ V} [Injective L] (c : Cone L) (hc : IsLimit c) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv ((alternatingCofaceMapComplex V).obj L) c.pt).symm
      ⟨_, cone_killed c⟩) := by
  have : Mono (c.π.app ⦋0⦌) := by
    constructor
    intro Z a b e
    apply hc.hom_ext
    intro n
    rw [← c.w (SimplexCategory.const ⦋0⦌ n 0), ← Category.assoc, e, Category.assoc]
  apply cone_quasi L _ _ (by rw [c.w, c.w])
  intro s
  let d : Cone L := ⟨L.obj ⦋0⦌, otherVertex L ≫ s⟩
  refine ⟨hc.lift d, (hc.fac d ⦋0⦌).trans ?_⟩
  change L.map (SimplexCategory.const _ _ 0) ≫ _ = _
  erw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = δ (1 : Fin 2) from SimplexCategory.Hom.ext_zero_left _ _]
  rfl

variable [HasLimitsOfShape ℕᵒᵖ V] [HasLimitsOfShape SimplexCategory V]
  [HasLimitsOfShape Idx V]

private theorem tower_injective (D : Idx ⥤ V) [Injective D] :
    Injective (Functor.curry.obj D ⋙ lim) :=
  ((constLimAdj (J := ℕᵒᵖ) (C := V)).whiskerRight SimplexCategory).map_injective _
    (Functor.currying.symm.functor.injective_obj D)

private def aug (D : Idx ⥤ V) :
    (CochainComplex.single₀ _).obj (limit D) ⟶ (AffineCris.cechAlexander V).obj D :=
  let c := limit.cone (Functor.curry.obj D ⋙ lim)
  (CochainComplex.single₀ _).map (limitIsoLimitCurryCompLim D).hom ≫
    (CochainComplex.fromSingle₀Equiv ((alternatingCofaceMapComplex V).obj (Functor.curry.obj D ⋙ lim)) c.pt).symm
      ⟨_, cone_killed c⟩

private theorem aug_quasiIso (D : Idx ⥤ V) [Injective D] : QuasiIso (aug D) := by
  have := tower_injective D
  exact (quasiIso_iff_comp_left ((CochainComplex.single₀ _).map
    (limitIsoLimitCurryCompLim D).hom) _).mpr
      (cone_edge _ (limit.isLimit (Functor.curry.obj D ⋙ lim)))

private theorem aug_zero (D : Idx ⥤ V) :
    (aug D).f 0 = limit.lift ((Functor.curry.obj D).obj ⦋0⦌)
      ⟨limit D, Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) (limit.cone D).π⟩ := by
  dsimp only [aug]
  erw [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  apply limit.hom_ext
  intro n
  erw [Category.assoc, limit.lift_π]
  exact limitIsoLimitCurryCompLim_hom_π_π D

attribute [local instance] AffineCris.cochainSigns

/-- For an injective resolution of the full diagram the edge from the
ordinary limit of the resolution to the resolved GB total complex is
a quasi-isomorphism. -/
theorem resolved_limit [HasCountableCoproducts V] (K : CochainComplex (Idx ⥤ V) ℕ)
    (hK : ∀ p, Injective (K.X p)) :
    let G := (lim.mapHomologicalComplex upN).obj K
    let r : ((Functor.const Idx).mapHomologicalComplex upN).obj G ⟶ K :=
      { f p := (limit.cone (K.X p)).π
        comm' p q _ := NatTrans.ext (funext fun i => (limit.map_π (K.d p q) i).symm) }
    QuasiIso (AffineCris.sectionEdge G K r) := by
  intro G r
  let B : HomologicalComplex₂ V upN upN :=
    ((AffineCris.cechAlexander V).mapHomologicalComplex upN).obj K
  let f : ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G ⟶ B :=
    { f p := aug (K.X p)
      comm' p q _ := by
        apply HomologicalComplex.from_single_hom_ext
        change (aug (K.X p)).f 0 ≫ lim.map _ =
          ((CochainComplex.single₀ V).map _).f 0 ≫ (aug (K.X q)).f 0
        rw [CochainComplex.single₀_map_f_zero, aug_zero, aug_zero]
        apply limit.hom_ext
        intro n
        erw [Category.assoc, limit.map_π, limit.lift_π_assoc, Category.assoc, limit.lift_π]
        exact NatTrans.congr_app (r.comm p q) (⦋0⦌, n) }
  let e := AffineCris.sectionEdge G K r
  have he := (AffineCris.exists_sectionEdge G K r).choose_spec
  have hh (p : ℕ) : e.f p = (aug (K.X p)).f 0 ≫ B.ιTotal upN p 0 p rfl := by
    rw [aug_zero]
    exact he p
  exact AffineCris.quasiIso_of_rowEdge G f (fun p => aug_quasiIso _) e hh

/-- Any compatible restriction to an injective resolution which gives a
quasi-isomorphism into the GB total complex gives a quasi-isomorphism to
the actual limit complex. Its projections are the given restrictions. -/
theorem resolved_restriction [HasCountableCoproducts V] (G : CochainComplex V ℕ)
    (K : CochainComplex (Idx ⥤ V) ℕ) (hK : ∀ p, Injective (K.X p))
    (r : ((Functor.const Idx).mapHomologicalComplex upN).obj G ⟶ K)
    (hr : QuasiIso (AffineCris.sectionEdge G K r)) :
    ∃ f : G ⟶ (lim.mapHomologicalComplex upN).obj K,
      QuasiIso f ∧ ∀ p i, f.f p ≫ limit.π (K.X p) i = (r.f p).app i := by
  let H := (lim.mapHomologicalComplex upN).obj K
  let s : ((Functor.const Idx).mapHomologicalComplex upN).obj H ⟶ K :=
    { f p := (limit.cone (K.X p)).π
      comm' p q _ := NatTrans.ext (funext fun i => (limit.map_π (K.d p q) i).symm) }
  let f : G ⟶ H :=
    { f p := limit.lift _ ⟨G.X p, r.f p⟩
      comm' p q _ := by
        apply limit.hom_ext
        intro i
        erw [Category.assoc, limit.map_π, limit.lift_π_assoc, Category.assoc, limit.lift_π]
        exact NatTrans.congr_app (r.comm p q) i }
  have hf (p i) : f.f p ≫ limit.π (K.X p) i = (r.f p).app i :=
    limit.lift_π ⟨G.X p, r.f p⟩ i
  have h := AffineCris.sectionEdge_natural r s f (𝟙 K) (by
    rw [Category.comp_id]
    apply HomologicalComplex.hom_ext
    intro p
    exact NatTrans.ext (funext fun i => (hf p i).symm))
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  have : QuasiIso (AffineCris.sectionEdge H K s) := resolved_limit K hK
  refine ⟨f, (quasiIso_iff_comp_right f (AffineCris.sectionEdge H K s)).mp ?_, hf⟩
  rw [← h]
  exact hr

end

end Masullo.ADII.Site.FirstComparison
