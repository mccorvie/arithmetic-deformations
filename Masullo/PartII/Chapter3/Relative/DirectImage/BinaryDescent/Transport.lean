module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Realization
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Passage from a short exact
sequence on the simplex category to excision on resolved cochains. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard charts simplex_add
universe u
local notation "Δ" => SimplexCategory
open ComplexShape (embeddingUpNat)

variable {A : Type u} [CommRing A]

section
variable {C : Type (u+1)} [Category.{u} C] {D : Type*} [Category* D] [Abelian D]
    [HasCoproducts.{u} D] {x y z w : C}

-- Extend the identity section on the representable generated at w.
private theorem section_exists (M : C ⥤ D) [Injective M] (q : z ⟶ w) [Epi q] :
    ∃ r, r ≫ M.map q = 𝟙 _ := by
  let L (v : C) := (evaluationLeftAdjoint D v).obj (M.obj w)
  let e : L w ⟶ L z :=
    { app j := Sigma.desc fun f : w ⟶ j => Sigma.ι (fun _ : z ⟶ j => M.obj w) (q ≫ f)
      naturality i j k := by
        apply Sigma.hom_ext
        intro f
        dsimp only [L, evaluationLeftAdjoint]
        erw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.assoc] }
  have (j : C) : Mono (e.app j) := by
    let k := fun f : w ⟶ j => q ≫ f
    have hk : Function.Injective k := fun _ _ h => (cancel_epi q).mp h
    let d : (L z).obj j ⟶ (L w).obj j :=
      Sigma.desc (Function.extend k (Sigma.ι (fun _ : w ⟶ j => M.obj w)) (fun _ => 0))
    have he : e.app j ≫ d = 𝟙 _ := by
      apply Sigma.hom_ext
      intro f
      dsimp only [e, d, L, evaluationLeftAdjoint]
      erw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]
      exact hk.extend_apply _ _ f
    exact mono_of_mono_fac he
  have : Mono e := NatTrans.mono_of_mono_app _
  obtain ⟨t, ht⟩ := Injective.factors ((evaluationAdjunctionRight D w).counit.app M) e
  refine ⟨Sigma.ι (fun _ : z ⟶ z => M.obj w) (𝟙 z) ≫ t.app z, ?_⟩
  have h := congrArg (fun l => Sigma.ι (fun _ : w ⟶ w => M.obj w) (𝟙 w) ≫ l)
    (NatTrans.congr_app ht w)
  dsimp only [NatTrans.comp_app, e, L, evaluationLeftAdjoint, evaluationAdjunctionRight_counit_app_app] at h
  erw [Sigma.ι_comp_desc_assoc, Category.comp_id, Sigma.ι_comp_desc, M.map_id] at h
  erw [Category.assoc, ← t.naturality]
  dsimp only [L, evaluationLeftAdjoint]
  erw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (Category.id_comp _)

private theorem pullback_injective {X Y Z W : D} {s : X ⟶ Y} {t : X ⟶ Z} {f : Y ⟶ W}
    {g : Z ⟶ W} (sq : IsPullback s t f g) [Injective Y] [Injective Z]
    (hg : ∃ r, r ≫ g = 𝟙 _) : Injective X := by
  obtain ⟨r, hr⟩ := hg
  constructor
  intro P Q m d hd
  obtain ⟨y, hy⟩ := Injective.factors (m ≫ s) d
  obtain ⟨z, hz⟩ := Injective.factors (m ≫ t) d
  refine ⟨sq.lift y (z + (y ≫ f - z ≫ g) ≫ r) ?_, ?_⟩
  · rw [Preadditive.add_comp, Category.assoc, hr, Category.comp_id, add_sub_cancel]
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, hy]
    · rw [Category.assoc, sq.lift_snd, Preadditive.comp_add, ← Category.assoc,
        Preadditive.comp_sub, ← Category.assoc, ← Category.assoc d z, hy, hz,
        Category.assoc, Category.assoc m t, sq.w, sub_self, zero_comp, add_zero]

end

private theorem map_biprod_iso {D E : Type*} [Category* D] [Category* E]
    [Preadditive D] [Preadditive E] (F : D ⥤ E) [F.Additive]
    {X Y X' Y' : D} [HasBinaryBiproduct X Y] [HasBinaryBiproduct X' Y']
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : IsIso (F.map f)) (hg : IsIso (F.map g)) :
    IsIso (F.map (biprod.map f g)) := by
  refine ⟨⟨F.map biprod.fst ≫ inv (F.map f) ≫ F.map biprod.inl +
    F.map biprod.snd ≫ inv (F.map g) ≫ F.map biprod.inr, ?_, ?_⟩⟩
  · rw [Preadditive.comp_add, ← F.map_comp_assoc, ← F.map_comp_assoc, biprod.map_fst,
      biprod.map_snd, F.map_comp, F.map_comp, Category.assoc, Category.assoc,
      IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, ← F.map_comp,
      ← F.map_add, biprod.total, F.map_id]
  · simp only [Preadditive.add_comp, Category.assoc, ← F.map_comp, biprod.inl_map,
      biprod.inr_map]
    rw [F.map_comp, F.map_comp, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc,
      ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]


private theorem compare_squares {B D E : Type*} [Category* B] [Category* D] [Category* E]
    [Abelian B] [Abelian D] [Preadditive E]
    (S : B ⥤ D) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (F : D ⥤ E) [F.Additive]
    (hf : ∀ {P Q : ShortComplex D} (φ : P ⟶ Q), P.ShortExact → Q.ShortExact →
      IsIso (F.map φ.τ₂) → IsIso (F.map φ.τ₃) → IsIso (F.map φ.τ₁))
    {X Y Z W : B} {a : X ⟶ Y} {b : X ⟶ Z} {p : Y ⟶ W} {q : Z ⟶ W}
    {X' Y' Z' W' : D} {a' : X' ⟶ Y'} {b' : X' ⟶ Z'} {p' : Y' ⟶ W'} {q' : Z' ⟶ W'}
    (l : CommSq a b p q) (r : CommSq a' b' p' q')
    (hl : l.shortComplex'.ShortExact) (hr : r.shortComplex'.ShortExact)
    (x : S.obj X ⟶ X') (y : S.obj Y ⟶ Y') (z : S.obj Z ⟶ Z') (w : S.obj W ⟶ W')
    (ha : x ≫ a' = S.map a ≫ y) (hb : x ≫ b' = S.map b ≫ z)
    (hp : y ≫ p' = S.map p ≫ w) (hq : z ≫ q' = S.map q ≫ w)
    (hy : IsIso (F.map y)) (hz : IsIso (F.map z)) (hw : IsIso (F.map w)) :
    IsIso (F.map x) := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts S
  let φ : l.shortComplex'.map S ⟶ r.shortComplex' :=
    { τ₁ := x
      τ₂ := (S.mapBiprod Y Z).hom ≫ biprod.map y z
      τ₃ := w
      comm₁₂ := by
        change x ≫ biprod.lift a' b' = S.map (biprod.lift a b) ≫ _
        rw [← Category.assoc, biprod.map_lift_mapBiprod]
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst,
            biprod.lift_fst_assoc, ha]
        · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd,
            biprod.lift_snd_assoc, hb]
      comm₂₃ := by
        change _ ≫ biprod.desc p' (-q') = S.map (biprod.desc p (-q)) ≫ w
        rw [← biprod.mapBiprod_hom_desc, Category.assoc, Category.assoc]
        apply congrArg (fun k => (S.mapBiprod Y Z).hom ≫ k)
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, hp]
        · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
            S.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, hq] }
  refine hf φ (hl.map_of_exact S) hr ?_ hw
  change IsIso (F.map (_ ≫ biprod.map y z))
  rw [F.map_comp]
  exact IsIso.comp_isIso' inferInstance (map_biprod_iso F y z hy hz)


section
variable {C : Type (u+1)} [Category.{u} C] {B : Type*} [Category* B] [Abelian B]
    {M : C ⥤ B} (J : InjectiveResolution M)

private def inc (x : C) : (single B (.up ℕ) 0).obj (M.obj x) ⟶ J.cocomplex.asFunctor.obj x :=
  let E := (evaluation C B).obj x
  (singleMapHomologicalComplex E (.up ℕ) 0).inv.app _ ≫ (E.mapHomologicalComplex _).map J.ι

private theorem inc_quasi (x : C) : QuasiIso (inc J x) := by
  let E := (evaluation C B).obj x
  exact inferInstanceAs (QuasiIso ((singleMapHomologicalComplex E (.up ℕ) 0).inv.app M ≫
    (E.mapHomologicalComplex _).map J.ι))

private theorem inc_nat {x y : C} (a : x ⟶ y) :
    (single B (.up ℕ) 0).map (M.map a) ≫ inc J y = inc J x ≫ J.cocomplex.asFunctor.map a := by
  apply from_single_hom_ext
  simp only [inc, comp_f, single_map_f_self]
  change (𝟙 _ ≫ M.map a ≫ 𝟙 _) ≫ 𝟙 _ ≫ (J.ι.f 0).app y =
    (𝟙 _ ≫ (J.ι.f 0).app x) ≫ (J.cocomplex.X 0).map a
  simp only [Category.id_comp, Category.comp_id]
  exact (J.ι.f 0).naturality a

variable [HasCoproducts.{u} B] [∀ (i : Type u), HasExactColimitsOfShape (Discrete i) B]

private theorem terms (x : C) (n : ℕ) : Injective ((J.cocomplex.asFunctor.obj x).X n) := by
  have := evaluation_preserves (B := B) x
  exact ((evaluation C B).obj x).injective_obj_of_injective (J.injective n)

private theorem resolved_pullback {y z w : C} (p : y ⟶ w) (q : z ⟶ w) [Epi q]
    {U : CochainComplex B ℕ} {s : U ⟶ J.cocomplex.asFunctor.obj y}
    {t : U ⟶ J.cocomplex.asFunctor.obj z}
    (sq : IsPullback s t (J.cocomplex.asFunctor.map p) (J.cocomplex.asFunctor.map q)) :
    sq.shortComplex'.ShortExact ∧ ∀ n, Injective (U.X n) := by
  have hr (n : ℕ) : ∃ r, r ≫ (J.cocomplex.asFunctor.map q).f n = 𝟙 _ := by
    have := J.injective n
    exact section_exists (J.cocomplex.X n) q
  constructor
  · have : Epi (J.cocomplex.asFunctor.map q) := epi_of_epi_f _ fun n => by
      obtain ⟨_, h⟩ := hr n
      exact epi_of_epi_fac h
    exact shortExact_of_pullback_epi sq
  · intro n
    have : Injective ((eval B (.up ℕ) n).obj (J.cocomplex.asFunctor.obj y)) := terms J y n
    have : Injective ((eval B (.up ℕ) n).obj (J.cocomplex.asFunctor.obj z)) := terms J z n
    exact pullback_injective (sq.map (eval B (.up ℕ) n)) (hr n)

end


private theorem square_iso {C : Type (u+1)} [Category.{u} C] {B E : Type*}
    [Category* B] [Abelian B] [Category* E] [Preadditive E]
    {M : C ⥤ B} (J : InjectiveResolution M)
    (F : CochainComplex B ℕ ⥤ E) [F.Additive]
    (hf : ∀ {P Q : ShortComplex (CochainComplex B ℕ)} (φ : P ⟶ Q), P.ShortExact →
      Q.ShortExact → IsIso (F.map φ.τ₂) → IsIso (F.map φ.τ₃) → IsIso (F.map φ.τ₁))
    (hi : ∀ {P Q : CochainComplex B ℕ} (f : P ⟶ Q), QuasiIso f → IsIso (F.map f))
    {x y z w : C} {a : x ⟶ y} {b : x ⟶ z} {p : y ⟶ w} {q : z ⟶ w}
    {Y Z W : B} {d : M.obj x ⟶ Y} {e : M.obj x ⟶ Z} {f : Y ⟶ W} {k : Z ⟶ W}
    (l : CommSq d e f k) (hl : l.shortComplex'.ShortExact)
    (r : Y ⟶ M.obj y) (s : Z ⟶ M.obj z) (t : W ⟶ M.obj w)
    (h₁ : d ≫ r = M.map a) (h₂ : e ≫ s = M.map b)
    (h₃ : r ≫ M.map p = f ≫ t) (h₄ : s ≫ M.map q = k ≫ t)
    {U : CochainComplex B ℕ} {u : U ⟶ J.cocomplex.asFunctor.obj y}
    {v : U ⟶ J.cocomplex.asFunctor.obj z}
    (o : IsPullback u v (J.cocomplex.asFunctor.map p) (J.cocomplex.asFunctor.map q))
    (ho : o.shortComplex'.ShortExact)
    (m : J.cocomplex.asFunctor.obj x ⟶ U)
    (hu : m ≫ u = J.cocomplex.asFunctor.map a) (hv : m ≫ v = J.cocomplex.asFunctor.map b)
    (hr : IsIso (F.map ((single B (.up ℕ) 0).map r)))
    (hs : IsIso (F.map ((single B (.up ℕ) 0).map s)))
    (ht : IsIso (F.map ((single B (.up ℕ) 0).map t))) : IsIso (F.map m) := by
  let S := single B (.up ℕ) 0
  have hj (i : C) := hi (inc J i) (inc_quasi J i)
  rw [← isIso_comp_left_iff (F.map (inc J x)), ← F.map_comp]
  refine compare_squares S F hf l o.toCommSq hl ho (inc J x ≫ m)
    (S.map r ≫ inc J y) (S.map s ≫ inc J z) (S.map t ≫ inc J w) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Category.assoc, hu, ← Category.assoc (S.map d), ← S.map_comp, h₁, inc_nat]
  · rw [Category.assoc, hv, ← Category.assoc (S.map e), ← S.map_comp, h₂, inc_nat]
  · rw [Category.assoc, ← inc_nat, ← Category.assoc, ← S.map_comp, h₃, S.map_comp,
      Category.assoc]
  · rw [Category.assoc, ← inc_nat, ← Category.assoc, ← S.map_comp, h₄, S.map_comp,
      Category.assoc]
  · rw [F.map_comp]
    exact IsIso.comp_isIso' hr (hj y)
  · rw [F.map_comp]
    exact IsIso.comp_isIso' hs (hj z)
  · rw [F.map_comp]
    exact IsIso.comp_isIso' ht (hj w)

variable {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

/-- Compare the resolved chart square to a short exact sequence on the
simplex category. A block homotopy equivalence at each of the three
restrictions suffices for excision on the actual kernel complexes. -/
public theorem pd_excision_of_square (J : InjectiveResolution (special g))
    {x y z w : SmoothChart g} {a : x ⟶ y} {b : x ⟶ z} [Epi a]
    {p : y ⟶ w} {q : z ⟶ w} (sq : IsPushout a b p q)
    {U V W : Δ ⥤ ModuleCat.{u} A}
    {d : (special g).obj x ⟶ U} {e : (special g).obj x ⟶ V} {f : U ⟶ W} {k : V ⟶ W}
    (l : CommSq d e f k) (hl : l.shortComplex'.ShortExact)
    (r : U ⟶ (special g).obj y) (s : V ⟶ (special g).obj z) (t : W ⟶ (special g).obj w)
    (h₁ : d ≫ r = (special g).map a) (h₂ : e ≫ s = (special g).map b)
    (h₃ : r ≫ (special g).map p = f ≫ t) (h₄ : s ≫ (special g).map q = k ≫ t)
    (hr : HasBlockInverse r) (hs : HasBlockInverse s) (ht : HasBlockInverse t) :
    QuasiIso (testKernelMap (pdTotals J) sq) := by
  have := sq.epi_inr_of_epi
  let K := J.cocomplex.asFunctor
  have o := IsPullback.of_hasPullback (K.map p) (K.map q)
  let m := o.lift (K.map a) (K.map b) (by rw [← K.map_comp, ← K.map_comp, sq.w])
  have hu : m ≫ pullback.fst _ _ = K.map a := o.lift_fst _ _ _
  have hv : m ≫ pullback.snd _ _ = K.map b := o.lift_snd _ _ _
  obtain ⟨ho, hinj⟩ := resolved_pullback J p q o
  obtain ⟨F, hf, hb, hi, hd, he⟩ := realization A
  have hm := square_iso J F he hi l hl r s t h₁ h₂ h₃ h₄ o ho m hu hv
    (hb r hr) (hb s hs) (hb t ht)
  have hm' := hd m (terms J x) hinj hm
  let L := lim (J := Δ) (C := ModuleCat.{u} A)
  let : L.Additive := Functor.additive_of_preserves_binary_products L
  let D := L.mapHomologicalComplex (.up ℕ)
  have : Epi (D.map (K.map a)) := epi_test_restriction (pdTotals J) a (pdTotals_terms J)
  have h := isIso_toPullback_iff_kernelMap (𝟭 _) (o.map D) (D.map m)
    (D.map (K.map a)) (D.map (K.map b))
    ((D.map_comp _ _).symm.trans (congrArg D.map hu))
    ((D.map_comp _ _).symm.trans (congrArg D.map hv))
    (show D.map (K.map a) ≫ D.map (K.map p) = D.map (K.map b) ≫ D.map (K.map q) by
      rw [← D.map_comp, ← D.map_comp, ← K.map_comp, ← K.map_comp, sq.w])
  exact (isIso_chartQ_map_iff _).mp (h.mp ((isIso_chartQ_map_iff (D.map m)).mpr hm'))

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
