module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
public import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Masullo.ForMathlib.Algebra.Homology.Embedding.MapExtend
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! # Contractible index categories and derived limits

A zigzag of natural transformations from the identity to a constant
endofunctor kills higher limits of a constant diagram. We use the action
on an injective resolution, so none of the endofunctors has to preserve
injectives.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u v w
variable {I : Type u} [Category.{v} I] {A : Type*} [Category* A] [Abelian A]
  [HasLimitsOfShape I A]

section
local notation "L" => lim (J := I) (C := A)
local notation "W" H:max => Functor.obj (Functor.whiskeringLeft I I A) H
local notation "C" => Functor.const I (C := A)
local notation "upZ" => ComplexShape.up ℤ
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

private def cones (J : CochainComplex (I ⥤ A) ℤ) (H : I ⥤ I) :
    ((L).mapHomologicalComplex upZ).obj J ⟶ ((L).mapHomologicalComplex upZ).obj
      (((W H).mapHomologicalComplex upZ).obj J) where
  f n := limit.pre (J.X n) H
  comm' i j _ := (limit.map_pre (J.d i j) H).symm

variable {K : CochainComplex A ℤ} {J : CochainComplex (I ⥤ A) ℤ}

private def liftEnd (a : ((C).mapHomologicalComplex upZ).obj K ⟶ J) [QuasiIso a]
    [CochainComplex.IsKInjective J] (H : I ⥤ I) :
    (((W H).mapHomologicalComplex upZ).obj J) ⟶ J :=
  by
    have : QuasiIso (((W H).mapHomologicalComplex upZ).map a) :=
      quasiIso_map_of_preservesHomology a (W H)
    exact (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
      (((W H).mapHomologicalComplex upZ).map a) a).1.choose

private def endAction (a : ((C).mapHomologicalComplex upZ).obj K ⟶ J) [QuasiIso a]
    [CochainComplex.IsKInjective J]
    (H : I ⥤ I) (n : ℤ) :
    (((L).mapHomologicalComplex upZ).obj J).homology n ⟶
      (((L).mapHomologicalComplex upZ).obj J).homology n :=
  homologyMap (cones J H ≫ ((L).mapHomologicalComplex upZ).map (liftEnd a H)) n

private theorem lift_unique (a : ((C).mapHomologicalComplex upZ).obj K ⟶ J) [QuasiIso a]
    [CochainComplex.IsKInjective J]
    (H : I ⥤ I)
    (b : (((W H).mapHomologicalComplex upZ).obj J) ⟶ J)
    (h : Homotopy (((W H).mapHomologicalComplex upZ).map a ≫ b) a) (n : ℤ) :
    endAction a H n = homologyMap (cones J H ≫ ((L).mapHomologicalComplex upZ).map b) n := by
  obtain ⟨g⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (((W H).mapHomologicalComplex upZ).map a) a).1.choose_spec
  obtain ⟨k⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso
    (((W H).mapHomologicalComplex upZ).map a) (g.trans h.symm)
  exact (Homotopy.compLeft ((L).mapHomotopy k) (cones J H)).homologyMap_eq n

private theorem action_eq (a : ((C).mapHomologicalComplex upZ).obj K ⟶ J) [QuasiIso a]
    [CochainComplex.IsKInjective J]
    {H G : I ⥤ I} (p : H ⟶ G) (n : ℤ) :
    endAction a H n = endAction a G n := by
  let t : (((W H).mapHomologicalComplex upZ).obj J) ⟶
      (((W G).mapHomologicalComplex upZ).obj J) :=
    (NatTrans.mapHomologicalComplex ((Functor.whiskeringLeft I I A).map p) upZ).app J
  have ht : ((W H).mapHomologicalComplex upZ).map a ≫ t =
      ((W G).mapHomologicalComplex upZ).map a := by
    ext i X
    exact ((a.f i).naturality (p.app X)).symm.trans (Category.id_comp _)
  have hc : cones J H ≫ ((L).mapHomologicalComplex upZ).map t = cones J G := by
    ext i : 1
    exact (limit.map_pre' (J.X i) p).symm
  have h : Nonempty (Homotopy (((W G).mapHomologicalComplex upZ).map a ≫ liftEnd a G) a) :=
    (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
      (((W G).mapHomologicalComplex upZ).map a) a).1.choose_spec
  rw [lift_unique a H (t ≫ liftEnd a G) (by rw [← Category.assoc, ht]; exact h.some) n,
    Functor.map_comp, ← Category.assoc, hc]
  rfl

private theorem action_id (a : ((C).mapHomologicalComplex upZ).obj K ⟶ J) [QuasiIso a]
    [CochainComplex.IsKInjective J] (n : ℤ) : endAction a (𝟭 I) n = 𝟙 _ := by
  have he : ((W (𝟭 I)).mapHomologicalComplex upZ).map a ≫ 𝟙 J = a := Category.comp_id _
  rw [lift_unique a (𝟭 I) (𝟙 J) (Homotopy.ofEq he)]
  erw [((L).mapHomologicalComplex upZ).map_id J, Category.comp_id]
  have e : cones J (𝟭 I) = 𝟙 _ := by
    ext i : 1
    apply limit.hom_ext
    intro x
    exact (limit.pre_π (J.X i) (𝟭 I) x).trans (Category.id_comp _).symm
  rw [e, homologyMap_id]

private theorem action_zero (a : ((C).mapHomologicalComplex upZ).obj K ⟶ J) [QuasiIso a]
    [CochainComplex.IsKInjective J] (o : I) (n : ℤ) (hn : K.ExactAt n) :
    endAction a ((Functor.const I).obj o) n = 0 := by
  let H := (Functor.const I).obj o
  let E := (evaluation I A).obj o
  let X := (E.mapHomologicalComplex upZ).obj J
  let f : ((L).mapHomologicalComplex upZ).obj J ⟶ X :=
    { f := fun i => limit.π (J.X i) o
      comm' := fun i j _ => (limit.map_π (J.d i j) o).symm }
  let s (i : ℤ) : Cone (H ⋙ J.X i) :=
    { pt := (J.X i).obj o
      π := { app := fun _ => 𝟙 _
             naturality := by
               intro x y f
               change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (J.X i).map (𝟙 o)
               rw [Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_id] } }
  let g : X ⟶ ((L).mapHomologicalComplex upZ).obj (((W H).mapHomologicalComplex upZ).obj J) :=
    { f := fun i => limit.lift _ (s i)
      comm' := by
        intro i j _
        apply limit.hom_ext
        intro x
        erw [Category.assoc, limit.map_π, limit.lift_π_assoc, Category.assoc, limit.lift_π]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
  have e : cones J H = f ≫ g := by
    ext i : 1
    apply limit.hom_ext
    intro x
    erw [comp_f, Category.assoc, limit.pre_π]
    have hg : g.f i ≫ limit.π (H ⋙ J.X i) x = 𝟙 _ := limit.lift_π (s i) x
    erw [hg, Category.comp_id]
    rfl
  have hx : IsZero (X.homology n) := by
    have : QuasiIso ((E.mapHomologicalComplex upZ).map a) := quasiIso_map_of_preservesHomology a E
    exact (exactAt_iff_isZero_homology X n).mp
      ((exactAt_iff_of_quasiIsoAt ((E.mapHomologicalComplex upZ).map a) n).mp hn)
  unfold endAction
  rw [e, homologyMap_comp, homologyMap_comp, hx.eq_of_tgt (homologyMap f n) 0,
    zero_comp, zero_comp]

private theorem contracted (a : ((C).mapHomologicalComplex upZ).obj K ⟶ J) [QuasiIso a]
    [CochainComplex.IsKInjective J] (o : I)
    (h : Zigzag (𝟭 I) ((Functor.const I).obj o)) (n : ℤ) (hn : K.ExactAt n) :
    IsZero ((((L).mapHomologicalComplex upZ).obj J).homology n) := by
  have he {F G : I ⥤ I} (p : Zigzag F G) : endAction a F n = endAction a G n := by
    induction p with
    | refl => rfl
    | tail _ f ih =>
      rcases f with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact ih.trans (action_eq a f n)
      · exact ih.trans (action_eq a f n).symm
  exact (IsZero.iff_id_eq_zero _).mpr
    ((action_id a n).symm.trans ((he h).trans (action_zero a o n hn)))

/-- A contraction by natural transformations annihilates positive
cohomology of the limit of any injective resolution of a constant diagram. -/
theorem contracted_limit (o : I) (h : Zigzag (𝟭 I) ((Functor.const I).obj o))
    (M : A) (R : InjectiveResolution ((C).obj M)) (n : ℕ) (hn : 0 < n) :
    IsZero ((((L).mapHomologicalComplex (.up ℕ)).obj R.cocomplex).homology n) := by
  let a := (singleMapHomologicalComplex C upZ 0).hom.app M ≫ R.ι'
  have h0 : (n : ℤ) ≠ 0 := by omega
  have : R.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  have hz := contracted a o h n (ExactAt.of_isZero (isZero_single_obj_X upZ 0 M _ h0))
  let e := mapExtendIso L R.cocomplex ComplexShape.embeddingUpNat
  exact hz.of_iso (((homologyFunctor _ upZ (n : ℤ)).mapIso e) ≪≫
    (((L).mapHomologicalComplex (.up ℕ)).obj R.cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) rfl).symm

end
end Masullo.ADIV.CoefficientReduction
