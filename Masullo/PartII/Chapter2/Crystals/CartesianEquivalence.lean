module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Diagrams

/-! Complete, Part II, Chapter 2.

ADIV v1 §4.1. Descent of finite cartesian coefficients and extension from faces. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry MonoidalCategory
attribute [local instance] HasDerivedCategory.standard
universe u v w

section
open scoped TensorProduct
variable {C : Type v} [Category.{w} C] (R : Cᵒᵖ ⥤ CommRingCat.{u})

/-- Express the chart map as the adjoint of the restriction map. -/
theorem chartPullback_eq (M : PresheafOfModulesOfCommRing.{u} R) {i j : Cᵒᵖ} (g : i ⟶ j) :
    chartPullback R M g =
      ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _).symm (M.map g) := by
  apply ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _).injective
  exact (chartPullback_homEquiv R M g).trans (Equiv.apply_symm_apply _ _).symm

private theorem chartPullback_tensor (M N : PresheafOfModulesOfCommRing.{u} R) {i j : Cᵒᵖ}
    (g : i ⟶ j) :
    chartPullback R (M ⊗ N) g =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (R.map g).hom) (M.obj i) (N.obj i) ≫
        (chartPullback R M g ⊗ₘ chartPullback R N g) := by
  apply ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _).injective
  rw [chartPullback_homEquiv]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  have hM := chartPullback_one_tmul R M g m
  have hN := chartPullback_one_tmul R N g n
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hM hN
  exact (congrArg₂ (fun a b => a ⊗ₜ b) hM hN).symm

/-- Tensor products preserve finite projectivity and cartesian restriction. -/
theorem finiteCartesian_tensor {M N : PresheafOfModulesOfCommRing.{u} R}
    (hM : FiniteCartesian R M) (hN : FiniteCartesian R N) : FiniteCartesian R (M ⊗ N) := by
  refine ⟨fun i => ?_, fun {i j} g => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hM.1 i
    obtain ⟨h₃, h₄⟩ := hN.1 i
    exact ⟨inferInstanceAs (Module.Finite (R.obj i) (M.obj i ⊗[R.obj i] N.obj i)),
      inferInstanceAs (Module.Projective (R.obj i) (M.obj i ⊗[R.obj i] N.obj i))⟩
  · have h₁ := hM.2 g
    have h₂ := hN.2 g
    have h₃ : IsIso (chartPullback R M g ⊗ₘ chartPullback R N g) := inferInstance
    have hδ : IsIso (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (R.map g).hom)
        (M.obj i) (N.obj i)) := by
      rw [← Functor.Monoidal.μIso_inv]
      infer_instance
    rw [chartPullback_tensor]
    exact IsIso.comp_isIso' hδ h₃

/-- Finite cartesian coefficients form a monoidal subcategory. -/
theorem finiteCartesian_isMonoidal :
    ObjectProperty.IsMonoidal (C := PresheafOfModulesOfCommRing.{u} R) (FiniteCartesian R) where
  prop_unit := finiteCartesian_unit R
  prop_tensor _ _ h₁ h₂ := finiteCartesian_tensor R h₁ h₂
end

section
open ModuleCat
variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

private theorem extend_component {M M' : PresheafOfModulesOfCommRing.{u} R} (hM : FiniteCartesian R M)
    {i j : Cᵒᵖ} (p : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i) :
    ∃! χ : M.obj j ⟶ M'.obj j, ∀ x, χ (M.map p x) = M'.map p (ψ x) := by
  let _ := hM.2 p
  have eq (χ : M.obj j ⟶ M'.obj j) : (∀ x, χ (M.map p x) = M'.map p (ψ x)) ↔
      chartPullback R M p ≫ χ =
        (extendScalars (R.map p).hom).map ψ ≫ chartPullback R M' p := by
    constructor
    · intro h
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      have h₁ := chartPullback_one_tmul R M p x
      have h₂ := chartPullback_one_tmul R M' p (ψ x)
      rw [extendRestrictScalarsAdj_unit_app_apply] at h₁ h₂
      exact (congrArg χ h₁).trans ((h x).trans h₂.symm)
    · intro h x
      exact (congrArg χ (chartPullback_one_tmul R M p x).symm).trans
        ((congrArg (fun k => k ((extendRestrictScalarsAdj (R.map p).hom).unit.app _ x)) h).trans
          (chartPullback_one_tmul R M' p (ψ x)))
  refine ⟨inv (chartPullback R M p) ≫ (extendScalars (R.map p).hom).map ψ ≫
    chartPullback R M' p, (eq _).mpr (by rw [IsIso.hom_inv_id_assoc]), fun χ hχ => ?_⟩
  rw [← cancel_epi (chartPullback R M p), IsIso.hom_inv_id_assoc, (eq χ).mp hχ]

/-- A finite projective module has a finite dual frame. -/
theorem dual_frame {A : Type u} [CommRing A] (P : ModuleCat.{u} A)
    [Module.Finite A P] [Module.Projective A P] :
    ∃ (n : ℕ) (b : Fin n → P) (d : Fin n → (P ⟶ ModuleCat.of A A)), ∀ x : P,
      ∑ l, (d l x : A) • b l = x := by
  classical
  obtain ⟨n, p, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  refine ⟨n, fun j => p (Pi.single j (1 : A)),
    fun j => ofHom ((LinearMap.proj j).comp i), fun x => ?_⟩
  have h : ∑ j, i x j • Pi.single j (1 : A) = i x := by
    ext k
    simp [Pi.single_apply]
  change ∑ j, i x j • p (Pi.single j (1 : A)) = x
  simp only [← map_smul, ← map_sum, h]
  exact DFunLike.congr_fun hi x

private theorem dual_restrict {M : PresheafOfModulesOfCommRing.{u} R}
    (hM : FiniteCartesian R M) {i j : Cᵒᵖ} (f : i ⟶ j)
    {n : ℕ} (b : Fin n → M.obj i) (d : Fin n → (M.obj i ⟶ ModuleCat.of (R.obj i) (R.obj i)))
    (h : ∀ x : M.obj i, ∑ l, (d l x : R.obj i) • b l = x)
    (d' : Fin n → (M.obj j ⟶ ModuleCat.of (R.obj j) (R.obj j)))
    (hd : ∀ l x, d' l (M.map f x) = R.map f (d l x)) (x : M.obj j) :
    ∑ l, (d' l x : R.obj j) • M.map f (b l) = x := by
  let t : M.obj j ⟶ M.obj j :=
    ofHom (∑ l, (d' l).hom.smulRight (M.map f (b l)))
  have ht (y : M.obj j) : t y = ∑ l, (d' l y : R.obj j) • M.map f (b l) := by
    simp only [t, ModuleCat.hom_ofHom, LinearMap.sum_apply]
    rfl
  have ht' : t = 𝟙 _ := by
    refine (extend_component (M' := M) hM f (𝟙 _)).unique ?_ (fun _ => rfl)
    intro y
    refine (ht (M.map f y)).trans ?_
    have hh : M.map f (∑ l, (d l y : R.obj i) • b l) =
        ∑ l, R.map f (d l y) • M.map f (b l) := by
      exact (map_sum (M.restrictₛₗ f) (fun l => (d l y : R.obj i) • b l) _).trans
        (Finset.sum_congr rfl fun l _ => M.map_smul f _ _)
    refine (Finset.sum_congr rfl fun l _ => congrArg (fun z : R.obj j => z • M.map f (b l))
      (hd l y)).trans ?_
    exact hh.symm.trans (congrArg (M.map f) (h y))
  exact (ht x).symm.trans (congrArg (fun k => k x) ht')

/-- Glue a matching family by gluing its scalar coordinates for a finite
dual basis on the target. Cartesianity transports the dual basis identity
to every object of the covering sieve. -/
theorem projective_sheafFor
    (M : PresheafOfModulesOfCommRing.{u} R) (hM : FiniteCartesian R M) {X : C} (S : Sieve X)
    (hR : Presieve.IsSheafFor (R ⋙ forget CommRingCat) (S : Presieve X)) :
    Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat) (S : Presieve X) := by
  intro s hs
  obtain ⟨hf, hp⟩ := hM.1 (op X)
  obtain ⟨n, b, d, hd⟩ := dual_frame (A := R.obj (op X)) (M.obj (op X))
  let U : PresheafOfModulesOfCommRing.{u} R := PresheafOfModules.unit _
  let e {Y : C} (f : Y ⟶ X) (l : Fin n) :=
    (extend_component (M' := U) hM f.op (d l)).choose
  have he {Y : C} (f : Y ⟶ X) l x : e f l (M.map f.op x) = R.map f.op (d l x) :=
    (extend_component (M' := U) hM f.op (d l)).choose_spec.1 x
  have hen {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) l x :
      e (g ≫ f) l (M.map g.op x) = R.map g.op (e f l x) := by
    obtain ⟨k, hk, _⟩ := extend_component (M' := U) hM g.op (e f l)
    have eq : e (g ≫ f) l = k := by
      symm
      apply (extend_component (M' := U) hM (g ≫ f).op (d l)).choose_spec.2
      intro y
      exact (congrArg k (M.map_comp_apply f.op g.op y)).trans ((hk _).trans
        ((congrArg (U.map g.op) (he f l y)).trans (U.map_comp_apply f.op g.op _).symm))
    exact (congrArg (fun t => t (M.map g.op x)) eq).trans (hk x)
  let scalars (l : Fin n) : Presieve.FamilyOfElements (R ⋙ forget CommRingCat) (S : Presieve X) :=
    fun _ f h => e f l (s f h)
  have hc (l : Fin n) : (scalars l).Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro Y Z f g h
    exact (congrArg (e (g ≫ f) l) (hs.to_sieveCompatible f g h)).trans (hen f g l _)
  have glu (l : Fin n) := hR (scalars l) (hc l)
  let a (l : Fin n) : R.obj (op X) := (glu l).choose
  refine ⟨∑ l, a l • b l, ?_, ?_⟩
  · intro Y f h
    have w : M.map f.op (∑ l, a l • b l) = ∑ l, R.map f.op (a l) • M.map f.op (b l) :=
      (map_sum (M.restrictₛₗ f.op) (fun l => a l • b l) _).trans
        (Finset.sum_congr rfl fun l _ => M.map_smul f.op _ _)
    exact w.trans ((Finset.sum_congr rfl (fun l _ =>
      congrArg (fun z : R.obj (op Y) => z • M.map f.op (b l)) ((glu l).choose_spec.1 f h))).trans
      (dual_restrict hM f.op b d hd (e f) (he f) (s f h)))
  · intro y hy
    have ha (l : Fin n) : d l y = a l := by
      apply (glu l).choose_spec.2
      intro Y f h
      exact (he f l y).symm.trans (congrArg (e f l) (hy f h))
    exact (hd y).symm.trans (Finset.sum_congr rfl fun l _ =>
      congrArg (fun z : R.obj (op X) => z • b l) (ha l))

private theorem projective_sheaf (J : GrothendieckTopology C)
    (M : PresheafOfModulesOfCommRing.{u} R) (hM : FiniteCartesian R M)
    (hR : Presieve.IsSheaf J (R ⋙ forget CommRingCat)) : Presheaf.IsSheaf J M.presheaf := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun X S hS => projective_sheafFor M hM S (hR S hS)
end

section Restriction
open ModuleCat
variable {C : Type*} [Category* C] {K : Type*} [Category* K]
  (V : K ⥤ C) (R : Cᵒᵖ ⥤ CommRingCat.{u})

/-- Comparison of coefficient morphisms can be checked on charts when
every costructured arrow category is connected. -/
theorem restriction_bijective [V.op.Initial]
    {M M' : PresheafOfModulesOfCommRing.{u} R} (hM : FiniteCartesian R M) :
    Function.Bijective
      ((PresheafOfModules.pushforward₀OfCommRingCat V R).map (X := M) (Y := M')) := by
  let Compat {i j : Cᵒᵖ} (p : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i) (χ : M.obj j ⟶ M'.obj j) :=
    ∀ x, χ (M.map p x) = M'.map p (ψ x)
  have extend {i j : Cᵒᵖ} (p : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i) :
      ∃! χ, Compat p ψ χ := extend_component (M' := M') hM p ψ
  have trans {i j k : Cᵒᵖ} {p : i ⟶ j} {q : j ⟶ k}
      {ψ : M.obj i ⟶ M'.obj i} {χ : M.obj j ⟶ M'.obj j} {ω : M.obj k ⟶ M'.obj k}
      (hp : Compat p ψ χ) (hq : Compat q χ ω) : Compat (p ≫ q) ψ ω :=
    fun x => (congrArg ω (M.map_comp_apply p q x)).trans ((hq _).trans
      ((congrArg (M'.map q) (hp x)).trans (M'.map_comp_apply p q (ψ x)).symm))
  let a (Y : Cᵒᵖ) := Classical.arbitrary (CostructuredArrow V.op Y)
  constructor
  · intro g h e
    apply PresheafOfModules.hom_ext
    intro Y
    have he : g.app _ = h.app (V.op.obj (a Y).left) :=
      congrArg (fun k => k.app (a Y).left) e
    exact (extend (a Y).hom _).unique (fun x => PresheafOfModules.naturality_apply g (a Y).hom x)
      (fun x => (PresheafOfModules.naturality_apply h (a Y).hom x).trans
        (congrArg (M'.map (a Y).hom) (congrArg (fun k => k x) he.symm)))
  · intro φ
    let app (Y : Cᵒᵖ) (b : CostructuredArrow V.op Y) :=
      (extend b.hom (φ.app b.left)).exists.choose
    have ha (Y : Cᵒᵖ) (b : CostructuredArrow V.op Y) :
        Compat b.hom (φ.app b.left) (app Y b) := (extend _ _).exists.choose_spec
    have const (Y : Cᵒᵖ) (b : CostructuredArrow V.op Y) : app Y b = app Y (a Y) := by
      apply constant_of_preserves_morphisms (app Y) _ b (a Y)
      intro i j g
      apply (extend i.hom (φ.app i.left)).unique (ha Y i)
      have hn : Compat (V.op.map g.left) (φ.app i.left) (φ.app j.left) :=
        fun x => PresheafOfModules.naturality_apply φ g.left x
      exact (CostructuredArrow.w g) ▸ trans hn (ha Y j)
    have all (Y : Cᵒᵖ) (i : Kᵒᵖ) (p : V.op.obj i ⟶ Y) :
        Compat p (φ.app i) (app Y (a Y)) := by
      rw [← const Y (CostructuredArrow.mk p)]
      exact ha Y (CostructuredArrow.mk p)
    have nat {Y Z : Cᵒᵖ} (g : Y ⟶ Z) : Compat g (app Y (a Y)) (app Z (a Z)) := by
      obtain ⟨ω, hω, _⟩ := extend g (app Y (a Y))
      have hw := (extend ((a Y).hom ≫ g) _).unique (trans (ha _ _) hω) (all Z _ _)
      exact hw ▸ hω
    let ψ : M ⟶ M' := { app := fun Y => app Y (a Y),
                         naturality := fun {_ _} g => ModuleCat.hom_ext (LinearMap.ext (nat g)) }
    refine ⟨ψ, ?_⟩
    apply PresheafOfModules.hom_ext
    intro i
    apply (extend (𝟙 (V.op.obj i)) _).unique (all _ i _)
    intro x
    rw [M.map_id_apply, M'.map_id_apply]
end Restriction

section
variable {C : Type*} [Category* C] {K : Type*} [Category* K]
  (V : K ⥤ C) (R : Cᵒᵖ ⥤ CommRingCat.{u})
  {D : Type*} [Category* D] (U : D ⥤ PresheafOfModulesOfCommRing.{u} R)
local notation "res" => PresheafOfModules.pushforward₀OfCommRingCat V R
local notation "Q" => ObjectProperty.FullSubcategory (FiniteCartesian (V.op ⋙ R))

/-- A fully faithful restriction admitting extensions induces an equivalence. -/
theorem restriction_equiv_of_bijective [U.Full] [U.Faithful]
    (hU : ∀ X, FiniteCartesian R (U.obj X))
    (hb : ∀ X Y, Function.Bijective ((res).map (X := U.obj X) (Y := U.obj Y)))
    (extend : ∀ Y : Q, ∃ X, Nonempty ((res).obj (U.obj X) ≅ Y.obj)) :
    ∃ e : D ≌ Q, Nonempty (e.functor ⋙ ObjectProperty.ι (FiniteCartesian (V.op ⋙ R)) ≅
      U ⋙ res) := by
  have h (X : D) : FiniteCartesian (V.op ⋙ R) ((U ⋙ res).obj X) :=
    ⟨fun i => (hU X).1 (V.op.obj i), fun {_ _} g => by
      change IsIso (chartPullback (V.op ⋙ R) ((res).obj (U.obj X)) g)
      rw [chartPullback_pushforward₀ R V (U.obj X) g]
      exact (hU X).2 (V.op.map g)⟩
  let L : D ⥤ Q := ObjectProperty.lift _ (U ⋙ res) h
  have : L.Full := by
    constructor
    intro X Y f
    obtain ⟨g, hg⟩ := (hb X Y).2 f.hom
    obtain ⟨t, rfl⟩ := U.map_surjective g
    exact ⟨t, ObjectProperty.hom_ext _ hg⟩
  have : L.Faithful := by
    constructor
    intro X Y f g e
    apply U.map_injective
    exact (hb X Y).1
      (congrArg (fun k => k.hom) e)
  have : L.EssSurj := by
    constructor
    intro Y
    obtain ⟨X, ⟨i⟩⟩ := extend Y
    exact ⟨X, ⟨ObjectProperty.isoMk _ i⟩⟩
  have : L.IsEquivalence := {}
  exact ⟨L.asEquivalence, ⟨ObjectProperty.liftCompιIso _ _ _⟩⟩

/-- For initial restriction, existence of extensions suffices to obtain an equivalence. -/
theorem restriction_equiv [V.op.Initial] [U.Full] [U.Faithful]
    (hU : ∀ X, FiniteCartesian R (U.obj X))
    (extend : ∀ Y : Q, ∃ X, Nonempty ((res).obj (U.obj X) ≅ Y.obj)) :
    ∃ e : D ≌ Q, Nonempty (e.functor ⋙ ObjectProperty.ι (FiniteCartesian (V.op ⋙ R)) ≅
      U ⋙ res) := by
  exact restriction_equiv_of_bijective V R U hU
    (fun X Y => restriction_bijective V R (M' := U.obj Y) (hU X)) extend
end

/-! ### Descent along lists of lifts

A point consists of a chart and a homomorphism into a test ring. A step
from one point to another is a substitution commuting with the two maps
to that ring. The comparison on scalar extensions is determined on
generators. This lets us verify every commutative square before choosing
any particular list of lifts.

The descent construction needs a compatible module over each test ring,
connectedness of the lists there, and closure under postcomposition. In
the affine application we prepend one fixed lift to each list. Passing to
a common factorial precision first makes this construction functorial.
-/
namespace ChartDescent

section
open ModuleCat
variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]

/-- The image of a vector under the unit of scalar extension. -/
@[reducible, expose] def gen (f : S →+* T) {M : ModuleCat.{u} S} (x : M) :
    (extendScalars f).obj M := (extendRestrictScalarsAdj f).unit.app M x

private theorem gen_ext (f : S →+* T) {M : ModuleCat.{u} S} {N : ModuleCat.{u} T}
    {g h : (extendScalars f).obj M ⟶ N} (w : ∀ x : M, g (gen f x) = h (gen f x)) :
    g = h := by
  apply ((extendRestrictScalarsAdj f).homEquiv M N).injective
  exact ModuleCat.hom_ext (LinearMap.ext w)

/-- Maps out of a scalar extension are determined by their values on generators. -/
theorem gen_ext_iso {f : S →+* T} {M : ModuleCat.{u} S} {N V : ModuleCat.{u} T}
    (e : (extendScalars f).obj M ≅ N) {g h : N ⟶ V}
    (w : ∀ x : M, g (e.hom (gen f x)) = h (e.hom (gen f x))) : g = h :=
  (cancel_epi e.hom).mp (gen_ext f w)

private theorem map_gen (f : S →+* T) {M N : ModuleCat.{u} S} (g : M ⟶ N) (x : M) :
    (extendScalars f).map g (gen f x) = gen f (g x) :=
  congrArg (fun h => h x) ((extendRestrictScalarsAdj f).unit.naturality g).symm

/-- Successive scalar extensions agree with extension along the composite on generators. -/
theorem comp_iso (f : S →+* T) (g : T →+* U) (h : S →+* U)
    (w : g.comp f = h) {M : ModuleCat.{u} S} {N : ModuleCat.{u} T}
    (e : (extendScalars f).obj M ≅ N) :
    ∃ a : (extendScalars h).obj M ≅ (extendScalars g).obj N,
      ∀ x : M, a.hom (gen h x) = gen g (e.hom (gen f x)) := by
  subst h
  refine ⟨(extendScalarsComp f g).app M ≪≫ (extendScalars g).mapIso e, fun x => ?_⟩
  exact (congrArg ((extendScalars g).map e.hom)
    (extendScalarsComp_hom_app_one_tmul f g M x)).trans (map_gen g e.hom _)

/-- Finite projectivity is preserved by scalar extension. -/
theorem extend_finite (f : S →+* T) {M : ModuleCat.{u} S} {N : ModuleCat.{u} T}
    (e : (extendScalars f).obj M ≅ N) (h : Module.Finite S M ∧ Module.Projective S M) :
    Module.Finite T N ∧ Module.Projective T N := by
  obtain ⟨h₁, h₂⟩ := h
  let _ := f.toAlgebra
  let e' : TensorProduct S T M ≃ₗ[T] N := e.toLinearEquiv
  exact ⟨Module.Finite.equiv e', Module.Projective.of_equiv e'⟩

end

open ModuleCat
variable {C : Type v} [Category.{w} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {F : PresheafOfModulesOfCommRing.{u} R}

/-- A coefficient chart evaluated in a ring B. -/
structure Point (R : Cᵒᵖ ⥤ CommRingCat.{u}) (B : CommRingCat.{u}) where
  i : Cᵒᵖ
  map : R.obj i →+* B

variable {B D : CommRingCat.{u}}

/-- Postcompose the evaluation map with a homomorphism of test rings. -/
@[expose] def Point.post (s : Point R B) (q : B →+* D) : Point R D :=
  ⟨s.i, q.comp s.map⟩

/-- Evaluate the coefficient at a point by extension of scalars. -/
@[reducible, expose] def Point.val (s : Point R B) (F : PresheafOfModulesOfCommRing.{u} R) :=
  (extendScalars s.map).obj (F.obj s.i)

/-- A substitution of charts compatible with evaluation in the test ring. -/
structure Step (s t : Point R B) where
  p : s.i ⟶ t.i
  comm : t.map.comp (R.map p).hom = s.map

private theorem compare_step (hF : FiniteCartesian R F) {s t : Point R B} (a : Step s t) :
    ∃ e : s.val F ≅ t.val F, ∀ x : F.obj s.i,
      e.hom (gen s.map x) = gen t.map (F.map a.p x) := by
  let _ := hF.2 a.p
  obtain ⟨e, he⟩ := comp_iso _ _ _ a.comm (asIso (chartPullback R F a.p))
  exact ⟨e, fun x => (he x).trans (congrArg (fun y : F.obj t.i => gen t.map y)
    (chartPullback_one_tmul R F a.p x))⟩

private def stepIso (hF : FiniteCartesian R F) {s t : Point R B} (a : Step s t) :
    s.val F ≅ t.val F := (compare_step hF a).choose

private theorem step_square (hF : FiniteCartesian R F) {s t s' t' : Point R B}
    (a : Step s t) (b : Step t t') (c : Step s s') (d : Step s' t')
    (w : a.p ≫ b.p = c.p ≫ d.p) :
    stepIso hF a ≪≫ stepIso hF b = stepIso hF c ≪≫ stepIso hF d := by
  apply Iso.ext
  apply gen_ext s.map
  intro x
  simp only [Iso.trans_hom, ModuleCat.comp_apply, stepIso, (compare_step hF a).choose_spec,
    (compare_step hF c).choose_spec]
  rw [(compare_step hF b).choose_spec (F.map a.p x), (compare_step hF d).choose_spec (F.map c.p x)]
  exact congrArg (fun y : F.obj t'.i => gen t'.map y)
    (((F.map_comp_apply a.p b.p x).symm.trans (F.congr_map_apply w x)).trans
      (F.map_comp_apply c.p d.p x))

/-- A consistent identification of all the charts evaluating at a fixed object. -/
structure Fibre {I : Type*} (F : PresheafOfModulesOfCommRing.{u} R) (d : I → Point R B) where
  M : ModuleCat.{u} B
  e : ∀ i, (d i).val F ≅ M
  compat : ∀ i j (a : Step (d i) (d j)) (x : F.obj (d i).i),
    (e j).hom (gen (d j).map (F.map a.p x)) = (e i).hom (gen (d i).map x)

/-- Every property invariant under steps is constant on the family of points. -/
def Linked {I : Type*} (d : I → Point R B) : Prop :=
  ∀ P : I → Prop, (∀ i j, Step (d i) (d j) → (P i ↔ P j)) → ∀ i j, P i → P j

variable {I : Type*}

private theorem uniform {d : I → Point R B} (hF : FiniteCartesian R F) (L : Linked d) (U : Fibre F d)
    {M : ModuleCat.{u} B} (b : ∀ i, (d i).val F ⟶ M)
    (hb : ∀ i j (a : Step (d i) (d j)) (x : F.obj (d i).i),
      b j (gen (d j).map (F.map a.p x)) = b i (gen (d i).map x))
    (g : U.M ⟶ M) (i : I) (hi : (U.e i).hom ≫ g = b i) :
    ∀ j, (U.e j).hom ≫ g = b j := by
  intro j
  refine L (fun k => (U.e k).hom ≫ g = b k) ?_ i j hi
  intro k l a
  obtain ⟨e, he⟩ := compare_step hF a
  have hu : e.hom ≫ (U.e l).hom = (U.e k).hom := by
    apply gen_ext (d k).map
    intro x
    rw [ModuleCat.comp_apply, he]
    exact U.compat k l a x
  have hv : e.hom ≫ b l = b k := by
    apply gen_ext (d k).map
    intro x
    rw [ModuleCat.comp_apply, he]
    exact hb k l a x
  rw [← hu, ← hv, Category.assoc, cancel_epi]

private def Fibre.atPoint {d : I → Point R B} (U : Fibre F d) (s : Point R B) (h : s ∈ Set.range d) :
    s.val F ≅ U.M := by
  classical
  exact eqToIso (congrArg (fun z : Point R B => z.val F) h.choose_spec.symm) ≪≫ U.e h.choose

private theorem Fibre.atSelf {d : I → Point R B} (U : Fibre F d) (i : I) :
    U.atPoint (d i) (Set.mem_range_self i) = U.e i := by
  have h : ∀ (j : I) (w : d j = d i),
      eqToIso (congrArg (fun z : Point R B => z.val F) w.symm) ≪≫ U.e j = U.e i := by
    intro j w
    have : ∀ (s t : Point R B) (w : s = t) (a : s.val F ≅ U.M) (b : t.val F ≅ U.M),
        (∀ (p : Step s t) (x : F.obj s.i), b.hom (gen t.map (F.map p.p x)) = a.hom (gen s.map x)) →
        eqToIso (congrArg (fun z : Point R B => z.val F) w.symm) ≪≫ a = b := by
      rintro s _ rfl a b hab
      simp only [eqToIso_refl, Iso.refl_trans]
      apply Iso.ext
      apply gen_ext s.map
      intro x
      have he := hab ⟨𝟙 _, by rw [R.map_id]; rfl⟩ x
      dsimp only at he
      have hm : F.map (𝟙 s.i) x = x := congrArg (fun k => k x) (F.map_id s.i)
      exact he.symm.trans (congrArg (fun y : F.obj s.i => b.hom (gen s.map y)) hm)
    exact this _ _ w _ _ (U.compat j i)
  exact h (Set.mem_range_self (f := d) i).choose (Set.mem_range_self (f := d) i).choose_spec

private theorem Fibre.atCompat {d : I → Point R B} (U : Fibre F d) {s t : Point R B}
    (hs : s ∈ Set.range d) (ht : t ∈ Set.range d) (a : Step s t) (x : F.obj s.i) :
    (U.atPoint t ht).hom (gen t.map (F.map a.p x)) =
      (U.atPoint s hs).hom (gen s.map x) := by
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := ht
  rw [U.atSelf, U.atSelf]
  exact U.compat i j a x

private theorem along {d : I → Point R B} {J : Type*} {d' : J → Point R D}
    (hF : FiniteCartesian R F) (L : Linked d) (U : Fibre F d) (V : Fibre F d')
    (i₀ : I) (q : B →+* D) (push : ∀ i, (d i).post q ∈ Set.range d') :
    ∃ g : U.M ⟶ (restrictScalars q).obj V.M,
      IsIso (((extendRestrictScalarsAdj q).homEquiv _ _).symm g) ∧
      ∀ i j (a : Step ((d i).post q) (d' j)) (x : F.obj (d i).i),
        g ((U.e i).hom (gen (d i).map x)) =
          (V.e j).hom (gen (d' j).map (F.map a.p x)) := by
  let a (i : I) := V.atPoint _ (push i)
  choose c hc using fun i => comp_iso (d i).map q _ rfl (U.e i)
  let b (i : I) : (d i).val F ⟶ (restrictScalars q).obj V.M :=
    ((extendRestrictScalarsAdj q).homEquiv _ _)
      (((extendScalarsComp (d i).map q).app _).inv ≫ (a i).hom)
  have hb (i : I) (x : F.obj (d i).i) :
      b i (gen (d i).map x) = (a i).hom (gen ((d i).post q).map x) := by
    let e := (extendScalarsComp (d i).map q).app (F.obj (d i).i)
    have hh : e.hom (gen ((d i).post q).map x) = gen q (gen (d i).map x) :=
      extendScalarsComp_hom_app_one_tmul _ _ _ _
    exact (congrArg (e.inv ≫ (a i).hom) hh.symm).trans
      (congrArg (fun k => k (gen ((d i).post q).map x)) (e.hom_inv_id_assoc (a i).hom))
  let iso := (c i₀).symm ≪≫ a i₀
  let g := ((extendRestrictScalarsAdj q).homEquiv _ _) iso.hom
  have hi : (U.e i₀).hom ≫ g = b i₀ := by
    apply gen_ext (d i₀).map
    intro x
    rw [hb]
    exact (congrArg iso.hom (hc i₀ x).symm).trans
      (congrArg (fun k => k (gen ((d i₀).post q).map x)) ((c i₀).hom_inv_id_assoc (a i₀).hom))
  have hn := uniform hF L U b (by
    intro i j p x
    rw [hb j (F.map p.p x), hb i x]
    exact V.atCompat (push i) (push j)
      ⟨p.p, (RingHom.comp_assoc _ _ _).trans (congrArg q.comp p.comm)⟩ x) g i₀ hi
  refine ⟨g, ?_, fun i j p x => ?_⟩
  · dsimp only [g]
    rw [Equiv.symm_apply_apply]
    infer_instance
  · have h := V.atCompat (push i) (Set.mem_range_self j) p x
    rw [V.atSelf] at h
    exact (congrArg (fun k => k (gen (d i).map x)) (hn i)).trans ((hb i x).trans h.symm)

section Global
variable {K : Type*} [Category* K] {W : Kᵒᵖ ⥤ CommRingCat.{u}}
  {J : Kᵒᵖ → Type*}

/-- The lists of lifts over each object, stable under postcomposition. -/
structure Charts (R : Cᵒᵖ ⥤ CommRingCat.{u}) (W : Kᵒᵖ ⥤ CommRingCat.{u})
    (J : Kᵒᵖ → Type*) where
  pt : ∀ Y, J Y → Point R (W.obj Y)
  base : ∀ Y, J Y
  linked : ∀ Y, Linked (pt Y)
  push : ∀ {Y Z} (q : Y ⟶ Z) i, (pt Y i).post (W.map q).hom ∈ Set.range (pt Z)

/-- An identification of the coefficient with the given chart values, natural in steps. -/
structure Realization (H : Charts R W J) (F : PresheafOfModulesOfCommRing.{u} R)
    (E : PresheafOfModulesOfCommRing.{u} W) where
  e : ∀ Y i, (H.pt Y i).val F ≅ E.obj Y
  compat : ∀ {Y Z} (q : Y ⟶ Z) i j (a : Step ((H.pt Y i).post (W.map q).hom) (H.pt Z j))
    (x : F.obj (H.pt Y i).i),
    E.map q ((e Y i).hom (gen (H.pt Y i).map x)) =
      (e Z j).hom (gen (H.pt Z j).map (F.map a.p x))

private theorem value_post (H : Charts R W J) {Y Z : Kᵒᵖ} (q : Y ⟶ Z)
    (U : Fibre F (H.pt Y)) (V : Fibre F (H.pt Z))
    (g : U.M ⟶ (restrictScalars (W.map q).hom).obj V.M)
    (hg : ∀ i j (a : Step ((H.pt Y i).post (W.map q).hom) (H.pt Z j)) (x : F.obj (H.pt Y i).i),
      g ((U.e i).hom (gen (H.pt Y i).map x)) =
        (V.e j).hom (gen (H.pt Z j).map (F.map a.p x)))
    ⦃s : Point R (W.obj Y)⦄ (hs : s ∈ Set.range (H.pt Y))
    {t : Point R (W.obj Z)} (ht : t ∈ Set.range (H.pt Z))
    (he : s.post (W.map q).hom = t) (x : F.obj s.i) :
    g ((U.atPoint s hs).hom (gen s.map x)) =
      (V.atPoint (s.post (W.map q).hom) (he.symm ▸ ht)).hom
        (gen (s.post (W.map q).hom).map x) := by
  subst t
  obtain ⟨i, rfl⟩ := hs
  rw [U.atSelf]
  obtain ⟨j, hj⟩ := ht
  have h : ∃ a : Step ((H.pt Y i).post (W.map q).hom) (H.pt Z j),
      (V.e j).hom (gen (H.pt Z j).map (F.map a.p x)) =
      (V.atPoint _ (H.push q i)).hom (gen ((H.pt Y i).post (W.map q).hom).map x) := by
    have ha : Nonempty (Step ((H.pt Y i).post (W.map q).hom) (H.pt Z j)) := by
      rw [hj]
      exact ⟨⟨𝟙 _, by rw [R.map_id]; rfl⟩⟩
    obtain ⟨a⟩ := ha
    have hw := V.atCompat (H.push q i) (Set.mem_range_self j) a x
    rw [V.atSelf] at hw
    exact ⟨a, hw⟩
  obtain ⟨a, ha⟩ := h
  exact (hg i j a x).trans ha

/-- Assemble the local modules into a cartesian coefficient. Compatibility
on all presentations forces the identity and composition laws. -/
theorem descend (H : Charts R W J) (hF : FiniteCartesian R F) (fibres : ∀ Y, Nonempty (Fibre F (H.pt Y))) :
    ∃ E : PresheafOfModulesOfCommRing.{u} W, FiniteCartesian W E ∧ Nonempty (Realization H F E) := by
  let U := fun Y => (fibres Y).some
  have trans {Y Z : Kᵒᵖ} (q : Y ⟶ Z) := along hF (H.linked Y) (U Y) (U Z) (H.base Y)
    (W.map q).hom (H.push q)
  let g {Y Z : Kᵒᵖ} (q : Y ⟶ Z) := (trans q).choose
  have hg {Y Z : Kᵒᵖ} (q : Y ⟶ Z) := value_post H q (U Y) (U Z) (g q) (trans q).choose_spec.2
  let E : PresheafOfModulesOfCommRing.{u} W := {
    obj := fun Y => (U Y).M
    map := fun q => g q
    map_id := fun Y => by
      apply gen_ext_iso ((U Y).e (H.base Y))
      intro x
      have h := (trans (𝟙 Y)).choose_spec.2 (H.base Y) (H.base Y)
        ⟨𝟙 _, by rw [W.map_id]; dsimp only [Point.post]; rw [R.map_id]; rfl⟩ x
      have hm : F.map (𝟙 (H.pt Y (H.base Y)).i) x = x :=
        congrArg (fun k => k x) (F.map_id _)
      exact h.trans (congrArg (fun y => ((U Y).e _).hom (gen _ y)) hm)
    map_comp := fun {Y Z T} p q => by
      let i := H.base Y
      let s := H.pt Y i
      apply gen_ext_iso ((U Y).e i)
      intro x
      have he : s.post (W.map (p ≫ q)).hom = (s.post (W.map p).hom).post (W.map q).hom := by
        rw [W.map_comp]
        rfl
      have ht : (s.post (W.map p).hom).post (W.map q).hom ∈ Set.range (H.pt T) :=
        he ▸ H.push (p ≫ q) i
      have eq : ∀ (a b : W.obj Y →+* W.obj T) (ha : s.post a ∈ Set.range (H.pt T))
          (hb : s.post b ∈ Set.range (H.pt T)), a = b →
          ((U T).atPoint _ ha).hom (gen (s.post a).map x) =
            ((U T).atPoint _ hb).hom (gen (s.post b).map x) := by
        rintro _ _ _ _ rfl
        rfl
      have h₁ := hg (p ≫ q) (Set.mem_range_self i) (H.push (p ≫ q) i) rfl x
      have h₂ := hg p (Set.mem_range_self i) (H.push p i) rfl x
      have h₃ := hg q (H.push p i) ht rfl x
      rw [Fibre.atSelf] at h₁ h₂
      exact h₁.trans ((eq _ ((W.map q).hom.comp (W.map p).hom) (H.push (p ≫ q) i) ht (congrArg CommRingCat.Hom.hom
        (W.map_comp p q))).trans ((congrArg (g q) h₂).trans h₃).symm) }
  exact ⟨E, ⟨fun Y => extend_finite _ ((U Y).e (H.base Y)) (hF.1 _),
    fun {_ _} q => by rw [chartPullback_eq]; exact (trans q).choose_spec.1⟩,
    ⟨⟨fun Y => (U Y).e, fun {_ _} q => (trans q).choose_spec.2⟩⟩⟩

variable {E E' : PresheafOfModulesOfCommRing.{u} W}

private def Realization.fibre {H : Charts R W J} (P : Realization H F E) (Y : Kᵒᵖ) : Fibre F (H.pt Y) where
  M := E.obj Y
  e := P.e Y
  compat i j a x := by
    have h := P.compat (𝟙 Y) i j ⟨a.p, by rw [W.map_id]; exact a.comm⟩ x
    exact h.symm.trans (congrArg (fun k => k ((P.e Y i).hom (gen _ x))) (E.map_id Y))

/-- Realizations of a cartesian coefficient are uniquely isomorphic over the charts. -/
theorem compare {H : Charts R W J} (hF : FiniteCartesian R F) (P : Realization H F E)
    (P' : Realization H F E') :
    ∃! e : E ≅ E', ∀ Y i, (P.e Y i).hom ≫ e.hom.app Y = (P'.e Y i).hom := by
  let e Y := (P.e Y (H.base Y)).symm ≪≫ P'.e Y (H.base Y)
  have he (Y : Kᵒᵖ) (i : J Y) : (P.e Y i).hom ≫ (e Y).hom = (P'.e Y i).hom :=
    uniform hF (H.linked Y) (P.fibre Y) (fun j => (P'.e Y j).hom)
      (P'.fibre Y).compat (e Y).hom (H.base Y) ((P.e Y _).hom_inv_id_assoc _) i
  have nat {Y Z : Kᵒᵖ} (q : Y ⟶ Z) :
      E.map q ≫ (restrictScalars (W.map q).hom).map (e Z).hom = (e Y).hom ≫ E'.map q := by
    let i := H.base Y
    obtain ⟨j, hj⟩ := H.push q i
    have h : Nonempty (Step ((H.pt Y i).post (W.map q).hom) (H.pt Z j)) := by
      rw [hj]
      exact ⟨⟨𝟙 _, by rw [R.map_id]; rfl⟩⟩
    obtain ⟨a⟩ := h
    apply gen_ext_iso (P.e Y i)
    intro x
    exact (congrArg (e Z).hom (P.compat q i j a x)).trans
      ((congrArg (fun k => k (gen (H.pt Z j).map (F.map a.p x))) (he Z j)).trans
        ((P'.compat q i j a x).symm.trans
          (congrArg (E'.map q) (congrArg (fun k => k (gen (H.pt Y i).map x)) (he Y i)).symm)))
  refine ⟨PresheafOfModules.isoMk e (fun {_ _} q => nat q), he, fun g hg => ?_⟩
  apply Iso.ext
  apply PresheafOfModules.hom_ext
  intro Y
  exact (cancel_epi (P.e Y (H.base Y)).hom).mp ((hg Y _).trans (he Y _).symm)

end Global

/-- For every test, refine it and a fixed base test to a common precision
and include both refined tests into a longer list. -/
structure Join {I : Type*} (d : I → Point R B) (base i : I) where
  left : I
  right : I
  both : I
  l : Step (d left) (d i)
  r : Step (d right) (d base)
  a : Step (d left) (d both)
  b : Step (d right) (d both)

/-- Joining each test to the base test connects the entire family. -/
theorem joined {d : I → Point R B} {base : I} (c : ∀ i, Join d base i) : Linked d := by
  intro P h i j hi
  have hb (k : I) : P k ↔ P base :=
    (h _ _ (c k).l).symm.trans ((h _ _ (c k).a).trans
      ((h _ _ (c k).b).symm.trans (h _ _ (c k).r)))
  exact (hb j).mpr ((hb i).mp hi)

/-- Commuting squares between two such comparisons yield the same identification. -/
theorem square_chain {V : Type*} [Category V] {x x' y y' z z' t t' u : V}
    (l : y ≅ x) (a : y ≅ z) (b : t ≅ z) (r : t ≅ u)
    (l' : y' ≅ x') (a' : y' ≅ z') (b' : t' ≅ z') (r' : t' ≅ u)
    (f : x ≅ x') (g : y ≅ y') (h : z ≅ z') (k : t ≅ t')
    (hl : l ≪≫ f = g ≪≫ l') (ha : a ≪≫ h = g ≪≫ a')
    (hb : b ≪≫ h = k ≪≫ b') (hr : r.hom = k.hom ≫ r'.hom) :
    f ≪≫ l'.symm ≪≫ a' ≪≫ b'.symm ≪≫ r' = l.symm ≪≫ a ≪≫ b.symm ≪≫ r := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom]
  have hbk : h.hom ≫ b'.inv = b.inv ≫ k.hom := by
    apply (cancel_epi b.hom).mp
    rw [← Category.assoc, ← Iso.trans_hom, hb, Iso.trans_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  apply (cancel_epi l.hom).mp
  rw [← Category.assoc, ← Iso.trans_hom, hl, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← Iso.trans_hom, ← ha,
    Iso.trans_hom, Category.assoc, hr, ← Category.assoc h.hom, hbk, Category.assoc]

/-- A family of joins compatible with substitutions identifies all scalar extensions. -/
theorem contracted {d : I → Point R B} (hF : FiniteCartesian R F) {base : I} (c : ∀ i, Join d base i)
    (hc : ∀ i j (p : Step (d i) (d j)),
      ∃ (l : Step (d (c i).left) (d (c j).left)) (r : Step (d (c i).right) (d (c j).right))
        (b : Step (d (c i).both) (d (c j).both)),
        (c i).l.p ≫ p.p = l.p ≫ (c j).l.p ∧ (c i).a.p ≫ b.p = l.p ≫ (c j).a.p ∧
        (c i).b.p ≫ b.p = r.p ≫ (c j).b.p ∧ (c i).r.p = r.p ≫ (c j).r.p) :
    Nonempty (Fibre F d) := by
  let e i := (stepIso hF (c i).l).symm ≪≫ stepIso hF (c i).a ≪≫
    (stepIso hF (c i).b).symm ≪≫ stepIso hF (c i).r
  refine ⟨⟨(d base).val F, e, ?_⟩⟩
  intro i j p x
  obtain ⟨l, r, b, hl, ha, hb, hr⟩ := hc i j p
  have hlast : (stepIso hF (c i).r).hom = (stepIso hF r).hom ≫ (stepIso hF (c j).r).hom := by
    apply gen_ext
    intro y
    rw [ModuleCat.comp_apply, stepIso, stepIso, stepIso,
      (compare_step hF (c i).r).choose_spec, (compare_step hF r).choose_spec,
      (compare_step hF (c j).r).choose_spec (F.map r.p y)]
    exact congrArg (fun z : F.obj (d base).i => gen (d base).map z)
      ((F.congr_map_apply hr y).trans (F.map_comp_apply _ _ y))
  have h : stepIso hF p ≪≫ e j = e i := square_chain _ _ _ _ _ _ _ _ _ _ _ _
    (step_square hF _ _ _ _ hl) (step_square hF _ _ _ _ ha) (step_square hF _ _ _ _ hb) hlast
  exact (congrArg (e j).hom ((compare_step hF p).choose_spec x).symm).trans
    (congrArg (fun z => z.hom (gen (d i).map x)) h)

end ChartDescent

namespace ChartDescent

section
variable {C : Type*} [Category* C] {K : Type*} [Category* K]
  (V : K ⥤ C) (R : Cᵒᵖ ⥤ CommRingCat.{u})
local notation "D" => V.op ⋙ R

private def basisPoint (Y : Cᵒᵖ) (i : CostructuredArrow V.op Y) : Point (D) (R.obj Y) :=
  ⟨i.left, (R.map i.hom).hom⟩

open ModuleCat
local notation "I" => CostructuredArrow V.op

private def basisStep {Y : Cᵒᵖ} {i j : I Y} (t : i ⟶ j) :
    Step (basisPoint V R Y i) (basisPoint V R Y j) :=
  ⟨t.left, congrArg CommRingCat.Hom.hom
    ((R.map_comp (V.op.map t.left) j.hom).symm.trans (congrArg R.map (CostructuredArrow.w t)))⟩

private def comparisons {M : PresheafOfModulesOfCommRing.{u} (D)} (hM : FiniteCartesian (D) M) (Y : Cᵒᵖ) : I Y ⥤ ModuleCat.{u} (R.obj Y) where
  obj i := (basisPoint V R Y i).val M
  map t := (stepIso hM (basisStep V R t)).hom
  map_id i := by
    apply gen_ext (R.map i.hom).hom
    intro x
    exact ((compare_step hM (basisStep V R (𝟙 i))).choose_spec x).trans
      (congrArg (fun z : M.obj i.left => gen (R.map i.hom).hom z) (M.map_id_apply _ x))
  map_comp {i j k} p q := by
    apply gen_ext (R.map i.hom).hom
    intro x
    have hp := (compare_step hM (basisStep V R p)).choose_spec x
    have hq := (compare_step hM (basisStep V R q)).choose_spec (M.map p.left x)
    exact ((compare_step hM (basisStep V R (p ≫ q))).choose_spec x).trans
      ((congrArg (fun z : M.obj k.left => gen (R.map k.hom).hom z)
        (M.map_comp_apply p.left q.left x)).trans
        ((congrArg (stepIso hM (basisStep V R q)).hom hp).trans hq).symm)

private theorem comparison_iso {M : PresheafOfModulesOfCommRing.{u} (D)} (hM : FiniteCartesian (D) M)
    (Y : Cᵒᵖ) {i j : I Y} (t : i ⟶ j) : IsIso ((comparisons V R hM Y).map t) :=
  (stepIso hM (basisStep V R t)).isIso_hom

/-- For a point of a basis over Y, pull the module up to Y and use the
chosen identification there. The resulting map on generators is coherent
under all factorizations in the comma category. -/
private structure CompatibleValues (M : PresheafOfModulesOfCommRing.{u} (D)) (Y : Cᵒᵖ) where
  obj : ModuleCat.{u} (R.obj Y)
  e : ∀ i : I Y, (basisPoint V R Y i).val M ≅ obj
  comm : ∀ {i j : I Y} (t : i ⟶ j) (x : M.obj i.left),
    (e j).hom (gen (R.map j.hom).hom (M.map t.left x)) = (e i).hom (gen (R.map i.hom).hom x)

private theorem compatible_of_trivial {M : PresheafOfModulesOfCommRing.{u} (D)} (hM : FiniteCartesian (D) M) (Y : Cᵒᵖ)
    (h : ∃ (B : ModuleCat.{u} (R.obj Y)) (e : ∀ i, (comparisons V R hM Y).obj i ≅ B),
      ∀ {i j} (t : i ⟶ j), (comparisons V R hM Y).map t ≫ (e j).hom = (e i).hom) :
    Nonempty (CompatibleValues V R M Y) := by
  obtain ⟨B, e, he⟩ := h
  refine ⟨⟨B, e, fun {i j} t x => ?_⟩⟩
  exact (congrArg (e j).hom ((compare_step hM (basisStep V R t)).choose_spec x).symm).trans
    (congrArg (fun k => k (gen (R.map i.hom).hom x)) (he t))

private def push {Y Z : Cᵒᵖ} (q : Y ⟶ Z) (i : I Y) : I Z :=
  CostructuredArrow.mk (i.hom ≫ q)

/-- Choose a presentation at the source of an arrow. The induced
transition is independent of the choice by connectedness. -/
private theorem basis_along {M : PresheafOfModulesOfCommRing.{u} (D)} [V.op.Initial]
    {Y Z : Cᵒᵖ} (q : Y ⟶ Z) (U : CompatibleValues V R M Y) (W : CompatibleValues V R M Z) :
    ∃ g : U.obj ⟶ (restrictScalars (R.map q).hom).obj W.obj,
      IsIso (((extendRestrictScalarsAdj (R.map q).hom).homEquiv _ _).symm g) ∧
      ∀ (i : I Y) (j : I Z) (t : push V q i ⟶ j) (x : M.obj i.left),
        g ((U.e i).hom (gen (R.map i.hom).hom x)) =
          (W.e j).hom (gen (R.map j.hom).hom (M.map t.left x)) := by
  choose c hc using fun i : I Y => comp_iso (R.map i.hom).hom (R.map q).hom
    (R.map (i.hom ≫ q)).hom (congrArg CommRingCat.Hom.hom (R.map_comp i.hom q).symm) (U.e i)
  let e (i : I Y) := (c i).symm ≪≫ W.e (push V q i)
  let g (i : I Y) := (extendRestrictScalarsAdj (R.map q).hom).homEquiv _ _ (e i).hom
  have hg (i : I Y) (x : M.obj i.left) :
      g i ((U.e i).hom (gen (R.map i.hom).hom x)) =
        (W.e (push V q i)).hom (gen (R.map (i.hom ≫ q)).hom x) :=
    (congrArg (e i).hom (hc i x).symm).trans
      (congrArg (fun k => k (gen (R.map (i.hom ≫ q)).hom x)) ((c i).hom_inv_id_assoc (W.e (push V q i)).hom))
  have uniform : ∀ i j, g i = g j := by
    apply constant_of_preserves_morphisms g
    intro i j t
    let u : push V q i ⟶ push V q j :=
      CostructuredArrow.homMk t.left (by
        change V.op.map t.left ≫ j.hom ≫ q = i.hom ≫ q
        rw [← Category.assoc, CostructuredArrow.w])
    apply gen_ext_iso (U.e i)
    intro x
    exact (hg i x).trans ((W.comm u x).symm.trans
      ((hg j (M.map t.left x)).symm.trans (congrArg (g j) (U.comm t x))))
  let i₀ := Classical.arbitrary (I Y)
  refine ⟨g i₀, ?_, fun i j t x => ?_⟩
  · dsimp only [g]
    rw [Equiv.symm_apply_apply]
    infer_instance
  · rw [uniform i₀ i]
    exact (hg i x).trans (W.comm t x).symm

/-- Assemble compatible scalar extensions over all objects, with the
identity point giving the comparison on the original diagram. -/
private theorem extend_basis {M : PresheafOfModulesOfCommRing.{u} (D)} [V.op.Initial] (hM : FiniteCartesian (D) M)
    (hf : ∀ Y, Nonempty (CompatibleValues V R M Y)) :
    ∃ E : PresheafOfModulesOfCommRing.{u} R, FiniteCartesian R E ∧
      Nonempty ((PresheafOfModules.pushforward₀OfCommRingCat V R).obj E ≅ M) := by
  let P := fun Y => (hf Y).some
  let b (Y : Cᵒᵖ) := Classical.arbitrary (I Y)
  have trans {Y Z : Cᵒᵖ} (q : Y ⟶ Z) := basis_along V R q (P Y) (P Z)
  let g {Y Z : Cᵒᵖ} (q : Y ⟶ Z) := (trans q).choose
  have act {Y Z : Cᵒᵖ} (q : Y ⟶ Z) {k : Kᵒᵖ} (p : V.op.obj k ⟶ Y)
      (r : V.op.obj k ⟶ Z) (hr : r = p ≫ q) (x : M.obj k) :
      g q (((P Y).e (CostructuredArrow.mk p)).hom (gen (R.map p).hom x)) =
        ((P Z).e (CostructuredArrow.mk r)).hom (gen (R.map r).hom x) := by
    let t : push V q (CostructuredArrow.mk p) ⟶ CostructuredArrow.mk r :=
      CostructuredArrow.homMk (𝟙 k) (by
        change V.op.map (𝟙 k) ≫ r = p ≫ q
        rw [V.op.map_id, Category.id_comp, hr])
    exact ((trans q).choose_spec.2 _ _ t x).trans
      (congrArg (fun z : M.obj k => ((P Z).e (CostructuredArrow.mk r)).hom (gen (R.map r).hom z))
        (M.map_id_apply _ x))
  let E : PresheafOfModulesOfCommRing.{u} R := {
    obj := fun Y => (P Y).obj
    map := fun q => g q
    map_id := fun Y => by
      apply gen_ext_iso ((P Y).e (CostructuredArrow.mk (b Y).hom))
      intro x
      exact act (𝟙 Y) (b Y).hom (b Y).hom (Category.comp_id _).symm x
    map_comp := fun {Y Z T} p q => by
      let r := (b Y).hom
      apply gen_ext_iso ((P Y).e (CostructuredArrow.mk r))
      intro x
      exact (act (p ≫ q) r ((r ≫ p) ≫ q) (Category.assoc _ _ _) x).trans
        ((congrArg (g q) (act p r (r ≫ p) rfl x)).trans (act q (r ≫ p) _ rfl x)).symm }
  have hE : FiniteCartesian R E :=
    ⟨fun Y => extend_finite _ ((P Y).e (b Y)) (hM.1 _),
      fun {_ _} q => by rw [chartPullback_eq]; exact (trans q).choose_spec.1⟩
  let a (i : Kᵒᵖ) : CostructuredArrow V.op (V.op.obj i) :=
    CostructuredArrow.mk (V.op.map (𝟙 i))
  have (i : Kᵒᵖ) : IsIso (chartPullback (D) M (𝟙 i)) := hM.2 _
  let e (i : Kᵒᵖ) : M.obj i ≅ E.obj (V.op.obj i) :=
    (asIso (chartPullback (D) M (𝟙 i))).symm ≪≫ (P (V.op.obj i)).e (a i)
  have he (i : Kᵒᵖ) (x : M.obj i) : (e i).hom x =
      ((P (V.op.obj i)).e (a i)).hom (gen ((D).map (𝟙 i)).hom x) := by
    have hh : chartPullback (D) M (𝟙 i) (gen ((D).map (𝟙 i)).hom x) = x :=
      (chartPullback_one_tmul (D) M (𝟙 i) x).trans (M.map_id_apply _ _)
    have hinv := (asIso (chartPullback (D) M (𝟙 i))).hom_inv_id_apply
      (gen ((D).map (𝟙 i)).hom x)
    exact congrArg ((P (V.op.obj i)).e (a i)).hom
      ((congrArg (asIso (chartPullback (D) M (𝟙 i))).inv hh.symm).trans hinv)
  refine ⟨E, hE, ⟨(PresheafOfModules.isoMk (M₁ := M) (M₂ :=
    (PresheafOfModules.pushforward₀OfCommRingCat V R).obj E) e ?_).symm⟩⟩
  intro i j g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let t : push V (V.op.map g) (a i) ⟶ a j := CostructuredArrow.homMk g (by
    change V.op.map g ≫ V.op.map (𝟙 j) = V.op.map (𝟙 i) ≫ V.op.map g
    rw [V.op.map_id, V.op.map_id, Category.id_comp, Category.comp_id])
  exact (he j (M.map g x)).trans (((trans (V.op.map g)).choose_spec.2 (a i) (a j) t x).symm.trans
    (congrArg (E.map (V.op.map g)) (he i x).symm))

/-- Extend a coefficient when every diagram of isomorphisms on the
factorizations of each object admits a compatible trivialization. -/
theorem extend_of_trivial {M : PresheafOfModulesOfCommRing.{u} (D)} [V.op.Initial]
    (hM : FiniteCartesian (D) M)
    (trivialize : ∀ (Y : Cᵒᵖ) (F : I Y ⥤ ModuleCat.{u} (R.obj Y))
      [∀ {i j : I Y} (t : i ⟶ j), IsIso (F.map t)],
      ∃ (B : ModuleCat.{u} (R.obj Y)) (e : ∀ i, F.obj i ≅ B),
        ∀ {i j} (t : i ⟶ j), F.map t ≫ (e j).hom = (e i).hom) :
    ∃ E : PresheafOfModulesOfCommRing.{u} R, FiniteCartesian R E ∧
      Nonempty ((PresheafOfModules.pushforward₀OfCommRingCat V R).obj E ≅ M) := by
  apply extend_basis V R hM
  intro Y
  apply compatible_of_trivial V R hM
  have : ∀ {i j : I Y} (t : i ⟶ j), IsIso ((comparisons V R hM Y).map t) :=
    fun {_ _} t => comparison_iso V R hM Y t
  exact trivialize Y (comparisons V R hM Y)
end
end ChartDescent

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)
namespace PrismaticOpen

local notation "incl" => ObjectProperty.ι (transportCharts f N)
local notation "O" => crystalRings f N

section
variable [Smooth f]
local notation "Tr" => ObjectProperty.FullSubcategory (transportCharts f N)
local notation "I" => Functor.op (ObjectProperty.ι (transportCharts f N))

private def faceObj (Y : (PrismaticOpen N f)ᵒᵖ) (a : ℕ) (ha : a ≤ 2) : Tr :=
  ⟨⟨((Y.unop.index.1.1, .mk a), Y.unop.index.2), ⊤⟩, rfl, ha⟩

private def faceArrow (Y : (PrismaticOpen N f)ᵒᵖ) {a : ℕ} (ha : a ≤ 2)
    (θ : SimplexCategory.mk a ⟶ Y.unop.index.1.2) :
    (I).obj (op (faceObj f N Y a ha)) ⟶ Y :=
  Quiver.Hom.op (⟨((𝟙 _, θ), 𝟙 _), fun _ _ => trivial⟩ :
    Y.unop ⟶ (faceObj f N Y a ha).obj)

/-- The inclusion of the transport charts is initial on the opposite categories. -/
theorem initial_transport : (I).Initial := by
  constructor
  intro Y
  let vertex (k : Fin (Y.unop.index.1.2.len + 1)) : CostructuredArrow I Y :=
    CostructuredArrow.mk (faceArrow f N Y (Nat.zero_le 2) (SimplexCategory.const _ _ k))
  have : Nonempty (CostructuredArrow I Y) := ⟨vertex 0⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α F h
  have hv (k : Fin (Y.unop.index.1.2.len + 1)) : F (vertex k) = F (vertex 0) := by
    let edge : CostructuredArrow I Y := CostructuredArrow.mk
      (faceArrow f N Y (show 1 ≤ 2 by decide) (SimplexCategory.mkOfLe 0 k (Fin.zero_le _)))
    let i (l : Fin 2) : op (faceObj f N Y 0 (Nat.zero_le 2)) ⟶ edge.left :=
      (ObjectProperty.homMk (⟨((𝟙 _, SimplexCategory.const _ _ l), 𝟙 _), fun _ _ => trivial⟩ :
        edge.left.unop.obj ⟶ (faceObj f N Y 0 (Nat.zero_le 2)).obj)).op
    have a : vertex k ⟶ edge := CostructuredArrow.homMk (i 1) rfl
    have b : vertex 0 ⟶ edge := CostructuredArrow.homMk (i 0) rfl
    exact (h a).trans (h b).symm
  have ht (t : CostructuredArrow I Y) : F t = F (vertex 0) := by
    let Z := (I).obj t.left
    let p := faceArrow f N Z (Nat.zero_le 2) (SimplexCategory.const _ _ 0)
    let s : CostructuredArrow I Y := CostructuredArrow.mk (p ≫ t.hom)
    let k := t.hom.unop.indices.1.2.toOrderHom 0
    let a : s ⟶ t := CostructuredArrow.homMk (ObjectProperty.homMk p.unop).op rfl
    let j : s.left ⟶ (vertex k).left :=
      (ObjectProperty.homMk (⟨((t.hom.unop.indices.1.1, 𝟙 _), t.hom.unop.indices.2),
        fun _ _ => trivial⟩ : (vertex k).left.unop.obj ⟶ s.left.unop.obj)).op
    let b : s ⟶ vertex k := CostructuredArrow.homMk j rfl
    exact (h a).symm.trans ((h b).trans (hv k))
  exact fun s t => (ht s).trans (ht t).symm
end

section
variable [Smooth f] (Y : (PrismaticOpen N f)ᵒᵖ)
local notation "I" => Functor.op (ObjectProperty.ι (transportCharts f N))
local notation "J" => CostructuredArrow (I) Y

private def face {n : ℕ} (hn : n ≤ 2) (θ : SimplexCategory.mk n ⟶ Y.unop.index.1.2) : J :=
  CostructuredArrow.mk (faceArrow f N Y hn θ)

private def between {n m : ℕ} {hn : n ≤ 2} {hm : m ≤ 2}
    {θ : SimplexCategory.mk n ⟶ Y.unop.index.1.2} {η : SimplexCategory.mk m ⟶ Y.unop.index.1.2}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) (h : α ≫ η = θ) :
    face f N Y hn θ ⟶ face f N Y hm η := by
  refine CostructuredArrow.homMk (ObjectProperty.homMk (⟨((𝟙 _, α), 𝟙 _), fun _ _ => trivial⟩ :
    (faceObj f N Y m hm).obj ⟶ (faceObj f N Y n hn).obj)).op ?_
  apply Quiver.Hom.unop_inj
  apply (Hom.eq_iff _ _).2
  exact Prod.ext (Prod.ext rfl h) rfl

private def vertex (k : Fin (Y.unop.index.1.2.len + 1)) : J :=
  face f N Y (Nat.zero_le 2) (SimplexCategory.const _ _ k)

private def side {a b : Fin (Y.unop.index.1.2.len + 1)} (h : a ≤ b) : J :=
  face f N Y (show 1 ≤ 2 by decide) (SimplexCategory.mkOfLe a b h)

private def first {a b : Fin (Y.unop.index.1.2.len + 1)} (h : a ≤ b) : vertex f N Y a ⟶ side f N Y h :=
  between f N Y (SimplexCategory.const _ _ 0) rfl

private def last {a b : Fin (Y.unop.index.1.2.len + 1)} (h : a ≤ b) : vertex f N Y b ⟶ side f N Y h :=
  between f N Y (SimplexCategory.const _ _ 1) rfl

private def im (i : J) : J := face f N Y i.left.unop.property.2 i.hom.unop.indices.1.2

private def toIm (i : J) : i ⟶ im f N Y i :=
  CostructuredArrow.homMk (ObjectProperty.homMk (⟨((i.hom.unop.indices.1.1, 𝟙 _), i.hom.unop.indices.2),
    by rw [i.left.unop.property.1]; exact fun _ _ => trivial⟩ : (im f N Y i).left.unop.obj ⟶ i.left.unop.obj)).op (by
      apply Quiver.Hom.unop_inj
      apply (Hom.eq_iff _ _).2
      exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (Category.id_comp _)) (Subsingleton.elim _ _))

private def pos (i : J) (k : Fin (i.left.unop.obj.index.1.2.len+1)) : Fin (Y.unop.index.1.2.len + 1) :=
  i.hom.unop.indices.1.2.toOrderHom k

private def toImVertex (i : J) (k : Fin (i.left.unop.obj.index.1.2.len+1)) :
    vertex f N Y (pos f N Y i k) ⟶ im f N Y i :=
  between f N Y (SimplexCategory.const _ _ k) rfl

private def imMap {i j : J} (t : i ⟶ j) : im f N Y i ⟶ im f N Y j :=
  between f N Y t.left.unop.hom.indices.1.2
    (congrArg (fun g => g.unop.indices.1.2) (CostructuredArrow.w t))

private def path {D : Type*} [Category* D] (F : J ⥤ D)
    [∀ {i j : J} (t : i ⟶ j), IsIso (F.map t)]
    {a b : Fin (Y.unop.index.1.2.len + 1)} (h : a ≤ b) :
    F.obj (vertex f N Y a) ≅ F.obj (vertex f N Y b) :=
  asIso (F.map (first f N Y h)) ≪≫ (asIso (F.map (last f N Y h))).symm

private theorem path_comm {D : Type*} [Category* D] (F : J ⥤ D)
    [∀ {i j : J} (t : i ⟶ j), IsIso (F.map t)]
    {a b : Fin (Y.unop.index.1.2.len + 1)} (h : a ≤ b) {i : J}
    (u : vertex f N Y a ⟶ i) (v : vertex f N Y b ⟶ i) (w : side f N Y h ⟶ i)
    (hu : first f N Y h ≫ w = u) (hv : last f N Y h ≫ w = v) :
    (path f N Y F h).hom ≫ F.map v = F.map u := by
  rw [← hu, ← hv, F.map_comp, F.map_comp]
  simp only [path, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id_assoc]

/-- The three faces of the simplex on 0, a and b give the cocycle law. -/
private theorem path_trans {D : Type*} [Category* D] (F : J ⥤ D)
    [∀ {i j : J} (t : i ⟶ j), IsIso (F.map t)]
    (a b : Fin (Y.unop.index.1.2.len + 1)) (h : a ≤ b) :
    (path f N Y F (Fin.zero_le a)).hom ≫ (path f N Y F h).hom =
      (path f N Y F (Fin.zero_le b)).hom := by
  let T := face f N Y (le_refl 2) (SimplexCategory.mkOfLeComp 0 a b (Fin.zero_le _) h)
  let x : vertex f N Y 0 ⟶ T := between f N Y (SimplexCategory.const _ _ 0) rfl
  let y : vertex f N Y a ⟶ T := between f N Y (SimplexCategory.const _ _ 1) rfl
  let z : vertex f N Y b ⟶ T := between f N Y (SimplexCategory.const _ _ 2) rfl
  let p : side f N Y (Fin.zero_le a) ⟶ T := between f N Y
    (SimplexCategory.mkOfLe 0 1 (by decide)) (SimplexCategory.Hom.ext_one_left _ _)
  let q : side f N Y h ⟶ T := between f N Y
    (SimplexCategory.mkOfLe 1 2 (by decide)) (SimplexCategory.Hom.ext_one_left _ _)
  let r : side f N Y (Fin.zero_le b) ⟶ T := between f N Y
    (SimplexCategory.mkOfLe 0 2 (by decide)) (SimplexCategory.Hom.ext_one_left _ _)
  rw [← cancel_mono (F.map z), Category.assoc, path_comm f N Y F h y z q rfl rfl,
    path_comm f N Y F _ x y p rfl rfl, path_comm f N Y F _ x z r rfl rfl]

private def radial {D : Type*} [Category* D] (F : J ⥤ D)
    [∀ {i j : J} (t : i ⟶ j), IsIso (F.map t)]
    (i : J) : F.obj (vertex f N Y 0) ≅ F.obj (im f N Y i) :=
  path f N Y F (Fin.zero_le (pos f N Y i 0)) ≪≫ asIso (F.map (toImVertex f N Y i 0))

private theorem radial_vertex {D : Type*} [Category* D] (F : J ⥤ D)
    [∀ {i j : J} (t : i ⟶ j), IsIso (F.map t)]
    (i : J) (k : Fin (i.left.unop.obj.index.1.2.len+1)) :
    (path f N Y F (Fin.zero_le (pos f N Y i k))).hom ≫ F.map (toImVertex f N Y i k) =
      (radial f N Y F i).hom := by
  have h : pos f N Y i 0 ≤ pos f N Y i k :=
    i.hom.unop.indices.1.2.toOrderHom.monotone (Fin.zero_le _)
  let w : side f N Y h ⟶ im f N Y i :=
    between f N Y (SimplexCategory.mkOfLe 0 k (Fin.zero_le _)) (SimplexCategory.Hom.ext_one_left _ _)
  rw [← path_trans f N Y F _ _ h, Category.assoc, path_comm f N Y F h
    (toImVertex f N Y i 0) (toImVertex f N Y i k) w rfl rfl]
  rfl

private theorem radial_any {D : Type*} [Category* D] (F : J ⥤ D)
    [∀ {i j : J} (t : i ⟶ j), IsIso (F.map t)]
    (i : J) (a : Fin (Y.unop.index.1.2.len + 1))
    (v : vertex f N Y a ⟶ im f N Y i) :
    (path f N Y F (Fin.zero_le a)).hom ≫ F.map v = (radial f N Y F i).hom := by
  let k := v.left.unop.hom.indices.1.2.toOrderHom 0
  have ha : pos f N Y i k = a :=
    congrArg (fun g => g.unop.indices.1.2.toOrderHom 0) (CostructuredArrow.w v)
  generalize hk : k = l at ha
  subst a
  have hv : v = toImVertex f N Y i l := by
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply (Hom.eq_iff _ _).2
    refine Prod.ext (Prod.ext (Subsingleton.elim _ _) ?_) (Subsingleton.elim _ _)
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext x
    have hx : x = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst x
    exact hk
  rw [hv]
  exact radial_vertex f N Y F i l

private theorem toIm_natural {i j : J} (t : i ⟶ j) :
    t ≫ toIm f N Y j = toIm f N Y i ≫ imMap f N Y t := by
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply (Hom.eq_iff _ _).2
  exact Prod.ext (Prod.ext (Subsingleton.elim _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)) (Subsingleton.elim _ _)

/-- Contract the diagram over an arbitrary open to its zeroth vertex.
Each incoming chart maps to its image simplex over the target chart.
The triangle identity makes the comparison independent of the vertex
used to enter that simplex. -/
private theorem trivialization {D : Type*} [Category* D] (F : J ⥤ D)
    [∀ {i j : J} (t : i ⟶ j), IsIso (F.map t)] :
    ∃ (V : D) (e : ∀ i, F.obj i ≅ V), ∀ {i j} (t : i ⟶ j), F.map t ≫ (e j).hom = (e i).hom := by
  let e (i : J) := asIso (F.map (toIm f N Y i)) ≪≫ (radial f N Y F i).symm
  refine ⟨F.obj (vertex f N Y 0), e, ?_⟩
  intro i j t
  have h : (radial f N Y F i).hom ≫ F.map (imMap f N Y t) = (radial f N Y F j).hom := by
    rw [← radial_vertex f N Y F i 0, Category.assoc, ← F.map_comp]
    exact radial_any f N Y F j _ _
  have u : F.map (imMap f N Y t) ≫ (radial f N Y F j).inv = (radial f N Y F i).inv := by
    rw [← cancel_epi (radial f N Y F i).hom, ← Category.assoc, h, Iso.hom_inv_id, Iso.hom_inv_id]
  dsimp only [e, Iso.trans_hom, asIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← F.map_comp, toIm_natural, F.map_comp, Category.assoc, u]
end

section
variable [Smooth f]

/-- Paper: Complete §II.2.2 (related results). Earlier formulation in ADIV Theorem 4.1.2, p. 19. A cartesian module with finite projective
values satisfies descent for open coverings of each chart. -/
theorem cartesian_sheaf (M : PresheafOfModulesOfCommRing.{u} O)
    (hM : FiniteCartesian O M) : Presheaf.IsSheaf (topology f N) M.presheaf := by
  apply projective_sheaf (R := O) (topology f N) M hM
  let F := (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
    Under.forget _ ⋙ forget CommRingCat
  let : Limits.PreservesLimits (forget (CommAlgCat.{u} A)) :=
    (inferInstance : Limits.PreservesLimits F)
  exact (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (CommAlgCat.{u} A))).mp (structure_isSheaf f N))

/-- Paper: Complete §II.2.2 (related results). Earlier formulation in ADIV Theorem 4.1.2, p. 19. Object extension from the first three
degrees. The construction uses a vertex for the value on a whole
simplex, its edges to change vertex, and its triangles for composition. -/
theorem extend_from_faces (M : (IsIConnection f N).FullSubcategory) :
    ∃ E : PresheafOfModulesOfCommRing.{u} O, FiniteCartesian O E ∧
      Nonempty ((PresheafOfModules.pushforward₀OfCommRingCat incl O).obj E ≅ M.obj) := by
  have : (incl).op.Initial := initial_transport f N
  apply ChartDescent.extend_of_trivial incl O M.property
  intro Y F _
  exact trivialization f N Y F
end

end PrismaticOpen

end Masullo.ADIV
