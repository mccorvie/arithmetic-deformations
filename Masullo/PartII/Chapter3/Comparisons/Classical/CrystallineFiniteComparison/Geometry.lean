module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
ADIV §5.3 and §6.1. Interpreting the base-changed coordinate rings
as sections on the affine opens of the smooth lifting.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

universe u

section Opens

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- The structural ring map on an open, for any affine base. -/
@[expose] public def baseSectionsMap (U : X.Opens) : R →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

/-- Sections on one open over the affine base. -/
@[expose] public def ringOn (U : X.Opens) : CommAlgCat.{u} R :=
  letI := (baseSectionsMap f U).toAlgebra
  CommAlgCat.of R Γ(X, U)

/-- The actual rings of sections, regarded as algebras via Γ-Spec. -/
@[expose] public def ringsOn : X.Opensᵒᵖ ⥤ CommAlgCat.{u} R where
  obj U := ringOn f U.unop
  map {U V} g := by
    exact CommAlgCat.ofHom (X := ringOn f U.unop) (Y := ringOn f V.unop)
      { toRingHom := (X.presheaf.map g).hom
        commutes' := fun x => by
          change ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
            X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op ≫ X.presheaf.map g) x = _
          rw [← X.presheaf.map_comp]
          rfl }
  map_id U := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => ?_
    exact ConcreteCategory.congr_hom (X.presheaf.map_id U) x
  map_comp g h := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => ?_
    exact ConcreteCategory.congr_hom (X.presheaf.map_comp g h) x

/-- Restriction to inverse images of charts along a map to X. -/
@[expose] public def chartOpens {A : Type u} [CommRing A] {G : GlobalPrism A}
    (k : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) {Y : Scheme.{u}} (g : Y ⟶ X) :
    DiagonalChart k ⥤ Y.Opensᵒᵖ where
  obj C := op (g ⁻¹ᵁ C.U)
  map {C D} h := (homOfLE (g.preimage_mono (show C.Refines D from leOfHom h).subset)).op

end Opens

section Geometry

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
local notation "A₀" => A ⧸ G.I
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) {T : Type u} [CommRing T] (q : (A ⧸ G.I) →+* T)
local notation "q₀" => CommRingCat.ofHom q
local notation "a" => Spec.map q₀
local notation "Y" => pullback f a
local notation "g" => pullback.fst f a
local notation "h" => pullback.snd f a
local notation:max "V" U:arg => (g ⁻¹ᵁ U)
local notation "O" => chartOpens f g
local notation "D" => Functor.comp O (ringsOn h)

/-- Every affine chart pulls back to an affine open. -/
public theorem chartOpen_affine (C : DiagonalChart f) : IsAffineOpen (V C.U) := by
  have i : ⊤ ≤ a ⁻¹ᵁ ⊤ := le_top
  have j : C.U ≤ f ⁻¹ᵁ ⊤ := le_top
  have k : V C.U = V C.U ⊓ h ⁻¹ᵁ ⊤ := (inf_top_eq _).symm
  have : IsAffine (⊤ : (Spec (CommRingCat.of A₀)).Opens) := isAffineOpen_top _
  have : IsAffine (⊤ : (Spec (CommRingCat.of T)).Opens) := isAffineOpen_top _
  have : IsAffine C.U := C.affine
  exact IsAffine.of_isIso (Scheme.Hom.isPullback_resLE
    (IsPullback.of_hasPullback f a) i j k).isoPullback.hom

private theorem square (U : X.Opens) (hU : IsAffineOpen U) :
    IsPushout q₀ (CommRingCat.ofHom (baseSectionsMap f U))
      (CommRingCat.ofHom (baseSectionsMap h (V U))) ((g).appLE U (V U) le_rfl) := by
  have i : ⊤ ≤ a ⁻¹ᵁ ⊤ := le_top
  have j : U ≤ f ⁻¹ᵁ ⊤ := le_top
  have k : V U = V U ⊓ h ⁻¹ᵁ ⊤ := (inf_top_eq _).symm
  have b := IsPullback.of_hasPullback f a
  have d := (isIso_pushoutSection_iff b i j k).mp
    (isIso_pushoutSection_of_isAffineOpen b i j k (isAffineOpen_top _) (isAffineOpen_top _) hU)
  refine d.flip.of_iso (Scheme.ΓSpecIso _) (Scheme.ΓSpecIso _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · exact Scheme.ΓSpecIso_naturality q₀
  · rw [Iso.refl_hom, Category.comp_id]
    exact ((Scheme.ΓSpecIso _).hom_inv_id_assoc (f.appLE ⊤ U j)).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact ((Scheme.ΓSpecIso _).hom_inv_id_assoc ((h).appLE ⊤ (V U) le_top)).symm
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]

private theorem chart_equiv (C : DiagonalChart f) :
    letI := q.toAlgebra
    ∃ b : T ⊗[A₀] (sections C) ≃ₐ[T] (D).obj C, ∀ x : sections C,
      b (1 ⊗ₜ[A₀] x) = (g).appLE C.U (V C.U) le_rfl x := by
  let := q.toAlgebra
  let t := CommRingCat.isPushout_tensorProduct A₀ T (sections C)
  let e := t.isoIsPushout _ _ (square f q C.U C.affine)
  let b : T ⊗[A₀] (sections C) ≃ₐ[T] (D).obj C :=
    AlgEquiv.ofCommutes (R := T) (A₁ := T ⊗[A₀] (sections C)) (A₂ := (D).obj C)
      e.commRingCatIsoToRingEquiv
      (fun z => ConcreteCategory.congr_hom
        (t.inl_isoIsPushout_hom _ _ (square f q C.U C.affine)) z)
  exact ⟨b, fun x => ConcreteCategory.congr_hom
    (t.inr_isoIsPushout_hom _ _ (square f q C.U C.affine)) x⟩

/-- The actual affine chart diagram on the lifting is the diagram of tensor
products. This includes compatibility on every generator refinement. -/
public def chartRingsIso :
    letI := q.toAlgebra
    chartRings f ⋙ tensorFunctor A₀ T ≅ D := by
  let := q.toAlgebra
  refine NatIso.ofComponents (fun C => CommAlgCat.isoMk (chart_equiv f q C).choose) ?_
  intro C C' l
  let b := (chart_equiv f q C).choose
  let b' := (chart_equiv f q C').choose
  let r := Algebra.TensorProduct.map (AlgHom.id T T) (restriction l)
  let s := ((D).map l).hom
  have hr (x : sections C) : b' (r (1 ⊗ₜ[A₀] x)) = s (b (1 ⊗ₜ[A₀] x)) := by
    refine ((chart_equiv f q C').choose_spec (restriction l x)).trans
      (Eq.trans ?_ (congrArg s ((chart_equiv f q C).choose_spec x)).symm)
    let i := (homOfLE (show C.Refines C' from leOfHom l).subset).op
    exact ConcreteCategory.congr_hom (((g).map_appLE (le_refl (V C'.U)) i).trans
      ((g).appLE_map (le_refl (V C.U)) ((O).map l)).symm) x
  apply CommAlgCat.hom_ext
  suffices hmap : ∀ z : T ⊗[A₀] (sections C), b' (r z) = s (b z) from AlgHom.ext hmap
  intro z
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul y x =>
    have hz : y ⊗ₜ[A₀] x = y • ((1 : T) ⊗ₜ[A₀] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, map_smul, map_smul, map_smul, hr]

private theorem appLE_transport {W Z : Scheme.{u}} {a₁ b : W ⟶ Z} (e : a₁ = b)
    (U : Z.Opens) (V₁ : W.Opens) (i : V₁ ≤ a₁ ⁻¹ᵁ U) (j : V₁ ≤ b ⁻¹ᵁ U) :
    a₁.appLE U V₁ i = b.appLE U V₁ j := by subst e; rfl

private theorem map_base {R S : Type u} [CommRing R] [CommRing S] (v : R →+* S)
    {W Z : Scheme.{u}} {a₁ : W ⟶ Spec (CommRingCat.of S)} {b : Z ⟶ Spec (CommRingCat.of R)}
    (k : W ⟶ Z) (e : k ≫ b = a₁ ≫ Spec.map (CommRingCat.ofHom v))
    (U : Z.Opens) (V₁ : W.Opens) (i : V₁ ≤ k ⁻¹ᵁ U) (x : R) :
    k.appLE U V₁ i (baseSectionsMap b U x) = baseSectionsMap a₁ V₁ (v x) := by
  suffices h₀ : (Scheme.ΓSpecIso _).inv ≫ b.appLE ⊤ U le_top ≫ k.appLE U V₁ i =
      CommRingCat.ofHom v ≫ (Scheme.ΓSpecIso _).inv ≫ a₁.appLE ⊤ V₁ le_top from
    ConcreteCategory.congr_hom h₀ x
  erw [Scheme.Hom.appLE_comp_appLE k b ⊤ U V₁ le_top i, appLE_transport e _ _ _ le_top,
    Scheme.Hom.comp_appLE, Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

variable {W : Type u} [CommRing W] (v : T →+* W)
local notation "a'" => Spec.map (CommRingCat.ofHom (v.comp q))
local notation "g'" => pullback.fst f a'
local notation "h'" => pullback.snd f a'
local notation "D'" => Functor.comp (chartOpens f g') (ringsOn h')

/-- The tensor descriptions commute with geometric pullback along a change of base. -/
public theorem chartRingsIso_reduction
    (k : pullback f a' ⟶ Y)
    (e : k ≫ g = g') (d : k ≫ h = h' ≫ Spec.map (CommRingCat.ofHom v))
    (C : DiagonalChart f) (i : g' ⁻¹ᵁ C.U ≤ k ⁻¹ᵁ (V C.U)) :
    letI := q.toAlgebra
    letI := v.toAlgebra
    letI := (v.comp q).toAlgebra
    letI : IsScalarTower A₀ T W := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ x : T ⊗[A₀] (sections C),
      (chartRingsIso f (v.comp q)).hom.app C
        (Algebra.TensorProduct.cancelBaseChange A₀ T W W (sections C) (1 ⊗ₜ[T] x)) =
      k.appLE (V C.U) (g' ⁻¹ᵁ C.U) i ((chartRingsIso f q).hom.app C x) := by
  let := q.toAlgebra
  let := v.toAlgebra
  let := (v.comp q).toAlgebra
  have : IsScalarTower A₀ T W := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let b := (chart_equiv f q C).choose
  let c := (chart_equiv f (v.comp q) C).choose
  let l : (D).obj C →+* (D').obj C := (k.appLE (V C.U) (g' ⁻¹ᵁ C.U) i).hom
  let j := Algebra.TensorProduct.cancelBaseChange A₀ T W W (sections C)
  have h₀ (x : sections C) : c (1 ⊗ₜ[A₀] x) = l (b (1 ⊗ₜ[A₀] x)) := by
    refine ((chart_equiv f (v.comp q) C).choose_spec x).trans (Eq.trans ?_
      (congrArg l ((chart_equiv f q C).choose_spec x)).symm)
    exact ConcreteCategory.congr_hom ((Scheme.Hom.appLE_comp_appLE k g C.U _ _ le_rfl i).trans
      (appLE_transport e _ _ _ le_rfl)).symm x
  have h₁ (t : T) : l (algebraMap T ((D).obj C) t) = algebraMap W ((D').obj C) (v t) :=
    map_base v k d _ _ i t
  intro x
  change c (j (1 ⊗ₜ[T] x)) = l (b x)
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul t x =>
    have ht : t ⊗ₜ[A₀] x = t • ((1 : T) ⊗ₜ[A₀] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hw : j (1 ⊗ₜ[T] (t ⊗ₜ[A₀] x)) = v t • ((1 : W) ⊗ₜ[A₀] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [j, Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
      rfl
    rw [hw, ht, map_smul, map_smul, h₀, Algebra.smul_def, Algebra.smul_def, map_mul, h₁]

end Geometry

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
