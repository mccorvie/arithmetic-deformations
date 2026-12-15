module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Basis
public import Mathlib.Algebra.Homology.Homotopy
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Gluing with a cochain endomorphism
homotopic to the identity which kills locally zero cochains. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (U V : C ⥤ D) [U.Additive] [V.Additive]
    (a : U ⟶ V) (K : CochainComplex C ℕ) (p : K ⟶ K)

private theorem inverse_up_to_homotopy
    (h : Homotopy p (𝟙 K))
    (f : (U.mapHomologicalComplex _).obj K ⟶ (V.mapHomologicalComplex _).obj K)
    (hf : ∀ n, f.f n = a.app (K.X n))
    (hker : ∀ n (Z : D) (l k : Z ⟶ U.obj (K.X n)), l ≫ a.app _ = k ≫ a.app _ →
      l ≫ U.map (p.f n) = k ≫ U.map (p.f n))
    (hsur : ∀ n, ∃ b : V.obj (K.X n) ⟶ U.obj (K.X n), b ≫ a.app _ = V.map (p.f n)) :
    QuasiIso f := by
  choose b hb using hsur
  let g : (V.mapHomologicalComplex _).obj K ⟶ (U.mapHomologicalComplex _).obj K :=
    { f n := b n ≫ U.map (p.f n)
      comm' n m _ := by
        change (b n ≫ U.map (p.f n)) ≫ U.map (K.d n m) =
          V.map (K.d n m) ≫ b m ≫ U.map (p.f m)
        rw [Category.assoc, ← U.map_comp, p.comm, U.map_comp,
          ← Category.assoc, ← Category.assoc]
        apply hker
        rw [Category.assoc, a.naturality, ← Category.assoc, hb, Category.assoc, hb,
          ← V.map_comp, p.comm, V.map_comp] }
  have hu : f ≫ g = (U.mapHomologicalComplex _).map (p ≫ p) := by
    ext1 n
    rw [comp_f, hf]
    change a.app _ ≫ b n ≫ U.map (p.f n) = U.map (p.f n ≫ p.f n)
    rw [U.map_comp, ← Category.assoc]
    apply hker
    rw [Category.assoc, hb, a.naturality]
  have hv : g ≫ f = (V.mapHomologicalComplex _).map (p ≫ p) := by
    ext1 n
    rw [comp_f, hf]
    change (b n ≫ U.map (p.f n)) ≫ a.app _ = V.map (p.f n ≫ p.f n)
    rw [Category.assoc, a.naturality, ← Category.assoc, hb, V.map_comp]
  have hh : Homotopy (p ≫ p) (𝟙 K) := (h.compRightId p).trans h
  apply homotopyEquivalences_le_quasiIso _ _
  refine ⟨⟨f, g, ?_, ?_⟩, rfl⟩
  · rw [hu, ← (U.mapHomologicalComplex _).map_id]
    exact U.mapHomotopy hh
  · rw [hv, ← (V.mapHomologicalComplex _).map_id]
    exact V.mapHomotopy hh

end

attribute [local instance] sliceLimits

section
variable {A : Type u} [CommRing A] {C : Type (u+1)} [Category.{u} C]
    [EssentiallySmall.{u} C] {B : Type u} [SmallCategory B] (P : B → ObjectProperty C)

private def sliceAction (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    {M L : C ⥤ ModuleCat.{u} A} (a : M ⟶ L) : slices P r M ⟶ slices P r L where
  app i := limMap (Functor.whiskerLeft (P i).ι a)
  naturality _ _ f := (limit.map_pre (Functor.whiskerLeft _ a)
    (ObjectProperty.ιOfLE (r f))).symm

private def assemble (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i) :
    (C ⥤ ModuleCat.{u} A) ⥤ B ⥤ ModuleCat.{u} A where
  obj M := slices P r M
  map a := sliceAction P r a
  map_id M := by
    refine NatTrans.ext (funext fun i => ?_)
    let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (P i).ι ⋙ lim
    exact L.map_id M
  map_comp a b := by
    refine NatTrans.ext (funext fun i => ?_)
    let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (P i).ι ⋙ lim
    exact L.map_comp a b

private theorem assemble_additive (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i) :
    (assemble (A := A) P r).Additive := by
  constructor
  intro M L a b
  refine NatTrans.ext (funext fun i => ?_)
  let R := lim (J := (P i).FullSubcategory) (C := ModuleCat.{u} A)
  have : (Functor.const (P i).FullSubcategory (C := ModuleCat.{u} A)).Additive :=
    ⟨by intros; rfl⟩
  have : R.Additive := constLimAdj.right_adjoint_additive
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (P i).ι ⋙ R
  exact F.map_add

variable [HasLimitsOfShape C (ModuleCat.{u} A)]

private def augment (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i) :
    lim ⟶ assemble (A := A) P r ⋙ lim where
  app M := limit.lift _ (basisCone P r M)
  naturality M L a := by
    apply limit.hom_ext
    intro i
    change (limMap a ≫ limit.lift _ (basisCone P r L)) ≫ _ =
      (limit.lift _ (basisCone P r M) ≫ limMap (sliceAction P r a)) ≫ _
    erw [Category.assoc, limit.lift_π, Category.assoc, limMap_π, limit.lift_π_assoc]
    exact limit.map_pre a (P i).ι

private theorem extend_cone (D : ObjectProperty C)
    (hs : ∀ {x y : C} (_ : x ⟶ y), D x → D y)
    {M : C ⥤ ModuleCat.{u} A} [Injective M] (Z : ModuleCat.{u} A)
    (f : ∀ x, D x → (Z ⟶ M.obj x))
    (hf : ∀ {x y : C} (a : x ⟶ y) (h : D x), f x h ≫ M.map a = f y (hs a h)) :
    ∃ l : Z ⟶ limit M, ∀ x (h : D x), l ≫ limit.π M x = f x h := by
  classical
  let S (x : C) : Submodule A Z :=
    { carrier := {z | ¬ D x → z = 0}
      zero_mem' := fun _ => rfl
      add_mem' := fun {z w} hz hw h => by rw [hz h, hw h, add_zero]
      smul_mem' := fun r z hz h => by rw [hz h, smul_zero] }
  have le {x y : C} (a : x ⟶ y) : S x ≤ S y := fun _ hz h => hz (fun hx => h (hs a hx))
  let E : C ⥤ ModuleCat.{u} A :=
    { obj x := ModuleCat.of A (S x)
      map a := ModuleCat.ofHom (Submodule.inclusion (le a))
      map_id _ := rfl
      map_comp _ _ := rfl }
  let j : E ⟶ (Functor.const C).obj Z :=
    { app x := ModuleCat.ofHom (S x).subtype
      naturality _ _ _ := rfl }
  have hj (x : C) : Mono (j.app x) :=
    (ModuleCat.mono_iff_injective _).mpr (S x).injective_subtype
  have : Mono j := NatTrans.mono_of_mono_app _
  let k : E ⟶ M :=
    { app x := if h : D x then j.app x ≫ f x h else 0
      naturality := fun {x y} a => by
        by_cases hx : D x
        · erw [dite_eq_left hx, dite_eq_left (hs a hx), ← Category.assoc, j.naturality a,
            Functor.const_obj_map, Category.comp_id, Category.assoc, hf]
        · have hz : 𝟙 (E.obj x) = 0 := by
            apply ModuleCat.hom_ext
            exact LinearMap.ext fun z => Subtype.ext (z.property hx)
          exact ((IsZero.iff_id_eq_zero _).mpr hz).eq_of_src _ _ }
  obtain ⟨w, hw⟩ := Injective.factors k j
  refine ⟨limit.lift M ⟨Z, w⟩, fun x h => ?_⟩
  rw [limit.lift_π]
  have he := NatTrans.congr_app hw x
  change j.app x ≫ w.app x = (if hx : D x then j.app x ≫ f x hx else 0) at he
  rw [dite_eq_left h] at he
  have : Epi (j.app x) := (ModuleCat.epi_iff_surjective _).mpr fun z =>
    ⟨⟨z, fun hn => False.elim (hn h)⟩, rfl⟩
  exact (cancel_epi (j.app x)).mp he

private theorem lift_basis (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    {M : C ⥤ ModuleCat.{u} A} [Injective M] (p : M ⟶ M)
    (h : ∀ (x : C) (i j : B), P i x → P j x → ∀ (Z : ModuleCat.{u} A) (l k : Z ⟶ M.obj x),
      (∀ (y : C) (a : x ⟶ y) (t : B) (_ : i ⟶ t) (_ : j ⟶ t), P t y →
        l ≫ M.map a = k ≫ M.map a) → l ≫ p.app x = k ≫ p.app x) :
    ∃ b : limit (slices P r M) ⟶ limit M,
      b ≫ (augment P r).app M = limMap (sliceAction P r p) := by
  let L := slices P r M
  let Z := limit L
  let π (i : B) (x : C) (hx : P i x) : Z ⟶ M.obj x :=
    limit.π L i ≫ limit.π ((P i).ι ⋙ M) ⟨x, hx⟩
  have nat (i : B) {x y : C} (a : x ⟶ y) (hx : P i x) :
      π i x hx ≫ M.map a = π i y (s i a hx) := by
    dsimp only [π]
    erw [Category.assoc]
    exact congrArg (limit.π L i ≫ ·) (limit.w ((P i).ι ⋙ M)
      (show (⟨x, hx⟩ : (P i).FullSubcategory) ⟶ ⟨y, s i a hx⟩ from ⟨a⟩))
  have res (i t : B) (a : i ⟶ t) (x : C) (hx : P t x) :
      π i x (r a x hx) = π t x hx := by
    dsimp only [π]
    erw [← limit.w L a, Category.assoc]
    exact (congrArg (limit.π L i ≫ ·)
      (limit.pre_π ((P i).ι ⋙ M) (ObjectProperty.ιOfLE (r a)) ⟨x, hx⟩)).symm
  have eq (x : C) (i j : B) (hx : P i x) (hy : P j x) :
      π i x hx ≫ p.app x = π j x hy ≫ p.app x := by
    apply h x i j hx hy
    intro y a t u v ht
    rw [nat, nat, res i t u y ht, res j t v y ht]
  let D : ObjectProperty C := fun x => ∃ i, P i x
  have hs {x y : C} (a : x ⟶ y) : D x → D y := fun ⟨i, h⟩ => ⟨i, s i a h⟩
  let f (x : C) (hx : D x) := π hx.choose x hx.choose_spec ≫ p.app x
  have hf {x y : C} (a : x ⟶ y) (hx : D x) : f x hx ≫ M.map a = f y (hs a hx) := by
    dsimp only [f]
    rw [Category.assoc, ← p.naturality a, ← Category.assoc, nat]
    exact eq _ _ _ _ _
  obtain ⟨b, hb⟩ := extend_cone D hs Z f hf
  refine ⟨b, limit.hom_ext fun i => ?_⟩
  change (b ≫ limit.lift _ (basisCone P r M)) ≫ limit.π L i =
    limMap (sliceAction P r p) ≫ limit.π L i
  erw [Category.assoc, limMap_π, limit.lift_π]
  refine limit.hom_ext (F := (P i).ι ⋙ M) fun x => ?_
  change (b ≫ limit.pre M (P i).ι) ≫ _ =
    (limit.π L i ≫ limMap (Functor.whiskerLeft (P i).ι p)) ≫ _
  erw [Category.assoc, limit.pre_π, Category.assoc, limMap_π, hb x.obj ⟨i, x.property⟩,
    ← Category.assoc]
  exact eq _ _ _ _ _

/-- A diagram of injectives satisfies descent if an endomorphism homotopic
to the identity equalizes sections agreeing over the basis and over
the common refinements of any two neighborhoods. -/
public theorem cover_quasi_of_homotopy (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) (hK : ∀ n, Injective (K.X n))
    (p : K ⟶ K) (hp : Homotopy p (𝟙 K))
    (h₀ : ∀ n (x : C) (Z : ModuleCat.{u} A) (l k : Z ⟶ (K.X n).obj x),
      (∀ (y : C) (a : x ⟶ y) (t : B), P t y → l ≫ (K.X n).map a = k ≫ (K.X n).map a) →
      l ≫ (p.f n).app x = k ≫ (p.f n).app x)
    (h₁ : ∀ n (x : C) (i j : B), P i x → P j x →
      ∀ (Z : ModuleCat.{u} A) (l k : Z ⟶ (K.X n).obj x),
      (∀ (y : C) (a : x ⟶ y) (t : B) (_ : i ⟶ t) (_ : j ⟶ t), P t y →
        l ≫ (K.X n).map a = k ≫ (K.X n).map a) →
      l ≫ (p.f n).app x = k ≫ (p.f n).app x) :
    QuasiIso (coverMap P r K) := by
  let U := lim (J := C) (C := ModuleCat.{u} A)
  have : (Functor.const C (C := ModuleCat.{u} A)).Additive := ⟨by intros; rfl⟩
  have : U.Additive := constLimAdj.right_adjoint_additive
  have := assemble_additive (A := A) P r
  have : (lim (J := B) (C := ModuleCat.{u} A)).Additive :=
    Functor.additive_of_preserves_binary_products _
  let V := assemble (A := A) P r ⋙ lim
  refine inverse_up_to_homotopy U V (augment P r) K p hp (coverMap P r K) (fun _ => rfl)
    ?_ (fun n => lift_basis P r s (p.f n) (h₁ n))
  intro n Z l k he
  let M := K.X n
  change l ≫ limMap (p.f n) = k ≫ limMap (p.f n)
  apply limit.hom_ext
  intro x
  rw [Category.assoc, Category.assoc, limMap_π, ← Category.assoc, ← Category.assoc]
  apply h₀
  intro y a i hi
  rw [Category.assoc, Category.assoc, limit.w]
  have e := congrArg (· ≫ limit.π (slices P r M) i) he
  change (l ≫ limit.lift _ (basisCone P r M)) ≫ _ =
    (k ≫ limit.lift _ (basisCone P r M)) ≫ _ at e
  erw [Category.assoc, Category.assoc, limit.lift_π] at e
  have e' := congrArg (· ≫ limit.π ((P i).ι ⋙ M) ⟨y, hi⟩) e
  change (l ≫ limit.pre M (P i).ι) ≫ _ = (k ≫ limit.pre M (P i).ι) ≫ _ at e'
  erw [Category.assoc, Category.assoc, limit.pre_π] at e'
  exact e'

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
