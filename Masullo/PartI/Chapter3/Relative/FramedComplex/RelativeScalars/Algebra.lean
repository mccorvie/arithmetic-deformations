module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. Complete, Theorem I.3.5.5.1, pp. 107–108.
The compatible Taylor lifts give a strict cosimplicial algebra over the
completed constant base. We compare the two orders of imposing the scalar
action and taking normalized cochains. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

section

variable {K B : Type} [CommRing K] [CommRing B]

/-- Present a commutative algebra over a new base via the specified map. -/
@[expose] def over (X : CommAlgCat.{0} K) (v : B →+* X) : CommAlgCat.{0} B :=
  letI := v.toAlgebra
  CommAlgCat.of B X

/-- Keep the same ring homomorphism when changing the structural maps. -/
@[expose] def overMap {X Y : CommAlgCat.{0} K} (v : B →+* X) (w : B →+* Y)
    (f : X ⟶ Y) (hf : ∀ r, f (v r) = w r) : over X v ⟶ over Y w :=
  ConcreteCategory.ofHom (C := CommAlgCat B)
    (show over X v →ₐ[B] over Y w from { f.hom.toRingHom with commutes' := hf })

/-- Restrict a commutative algebra along a homomorphism of base rings. -/
@[expose] def restrictAlgebras (u : K →+* B) : CommAlgCat.{0} B ⥤ CommAlgCat.{0} K where
  obj X := over X ((algebraMap B X).comp u)
  map f := overMap _ _ f fun r => f.hom.commutes (u r)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The module underlying a commutative algebra. -/
@[expose] def algebraModules (B : Type) [CommRing B] : CommAlgCat.{0} B ⥤ ModuleCat.{0} B :=
  forget₂ (CommAlgCat B) (AlgCat B) ⋙ forget₂ (AlgCat B) (ModuleCat B)

/-- Compatible scalar homomorphisms lift the entire diagram, keeping
the underlying algebras and all arrows unchanged. -/
@[expose] def overDiagram {J : Type*} [Category* J]
    (N : J ⥤ CosimplicialObject (CommAlgCat.{0} K)) (v : ∀ E a, B →+* (N.obj E).obj a)
    (hs : ∀ E {a b} (g : a ⟶ b) r, (N.obj E).map g (v E a r) = v E b r)
    (hn : ∀ {E E'} (f : E ⟶ E') a r, (N.map f).app a (v E a r) = v E' a r) :
    J ⥤ CosimplicialObject (CommAlgCat.{0} B) where
  obj E :=
    { obj := fun a => over _ (v E a)
      map := fun {a b} g => overMap (v E a) (v E b)
        ((N.obj E).map g) (hs E g)
      map_id := fun a => CommAlgCat.hom_ext (AlgHom.ext fun x =>
        ConcreteCategory.congr_hom ((N.obj E).map_id a) x)
      map_comp := fun g k => CommAlgCat.hom_ext (AlgHom.ext fun x =>
        ConcreteCategory.congr_hom ((N.obj E).map_comp g k) x) }
  map {E E'} f :=
    { app := fun a => overMap (v E a) (v E' a)
        ((N.map f).app a) (hn f a)
      naturality := fun _ _ g => CommAlgCat.hom_ext (AlgHom.ext fun x =>
        ConcreteCategory.congr_hom ((N.map f).naturality g) x) }
  map_id E := NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (N.map_id E) a) x))
  map_comp f g := NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (N.map_comp f g) a) x))

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The expanded nerve as a
cosimplicial commutative R⟦h⟧-algebra on all smooth R-algebras. -/
@[expose] def relativeNerve : Sm ⥤ CosimplicialObject (CommAlgCat.{0} (A)) :=
  overDiagram (expandedNerve F) (scalars F) (fun E {_ _} g => scalars_simplex F E g)
    (fun {_ _} f => scalars_natural F f)

theorem relativeNerve_algebraMap (E : Sm) (a : SimplexCategory) (r : A) :
    algebraMap (A) (((relativeNerve F).obj E).obj a) r = scalars F E a r := rfl

theorem relativeNerve_simplex (E : Sm) {a b : SimplexCategory} (g : a ⟶ b)
    (x : ((expandedNerve F).obj E).obj a) :
    ((relativeNerve F).obj E).map g x = ((expandedNerve F).obj E).map g x := rfl

theorem relativeNerve_map {E E' : Sm} (f : E ⟶ E') (a : SimplexCategory)
    (x : ((expandedNerve F).obj E).obj a) :
    ((relativeNerve F).map f).app a x = ((expandedNerve F).map f).app a x := rfl

/-- Restriction to ℋ gives the original expanded diagram as algebras. -/
def relativeNerveIso :
    relativeNerve F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
      (restrictAlgebras (ground R)) ≅ expandedNerve F :=
  NatIso.ofComponents (fun E => NatIso.ofComponents
    (fun a => CommAlgCat.isoMk (AlgEquiv.ofCommutes (R := Habiro)
      (A₁ := (restrictAlgebras (ground R)).obj (((relativeNerve F).obj E).obj a))
      (A₂ := ((expandedNerve F).obj E).obj a) (RingEquiv.refl _)
      (scalars_ground F E a))) (by intros; rfl)) (by intros; ext a : 1; rfl)

theorem relativeNerveIso_hom_apply (E : Sm) (a : SimplexCategory)
    (x : ((relativeNerve F).obj E).obj a) :
    ((relativeNerveIso F).hom.app E).app a x = x := by rfl

/-- The cosimplicial modules to be normalized over the completed constant base. -/
@[expose] def relativeModules : Sm ⥤ CosimplicialObject (ModuleCat.{0} (A)) :=
  relativeNerve F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj (algebraModules (A))

section

local notation "X(" E ")" => (Functor.obj (expandedNerve F) E ⋙ Taylor.underlying)
local notation "Y(" E ")" => (Functor.obj (relativeModules F) E)

private theorem term_iff (E : Sm) (n : ℕ) (x : ((expandedNerve F).obj E).obj ⦋n⦌) :
    (show X(E).obj ⦋n⦌ from x) ∈ term X(E) n ↔
      (show Y(E).obj ⦋n⦌ from x) ∈ term Y(E) n := by
  cases n with
  | zero => exact iff_of_true Submodule.mem_top Submodule.mem_top
  | succ n => rw [mem_term, mem_term]; rfl

private def sameKernel (E : Sm) (n : ℕ) : term X(E) n ≃+ term Y(E) n where
  toFun x := ⟨x.val, (term_iff F E n _).mp x.property⟩
  invFun x := ⟨x.val, (term_iff F E n _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def asTerm (E : Sm) (n : ℕ) :
    ((relativeComplex F).obj E).X n ≃ₗ[(A)] term Y(E) n :=
  let e := (HomologicalComplex.Hom.isoApp ((restrictionIso F).app E) n).toLinearEquiv
  { e.toAddEquiv.trans (sameKernel F E n) with
    map_smul' := by
      intro r x
      apply Subtype.ext
      exact (congrArg Subtype.val (restrictionIso_smul F E n r x)).trans
        (strictScalars_val F r E n _) }

private theorem sameKernel_step (E : Sm) (n : ℕ) (x : term X(E) n) :
    step Y(E) n (sameKernel F E n x) = sameKernel F E (n+1) (step X(E) n x) := by
  apply Subtype.ext
  change (step Y(E) n _).val = (step X(E) n x).val
  rw [step_val, step_val]
  rfl

private def toNormalized (E : Sm) :
    (relativeComplex F).obj E ≅ normalized Y(E) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (asTerm F E n).toModuleIso) (by
    intro n m hnm
    obtain rfl : n + 1 = m := hnm
    rw [normalized_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have he := ((restrictionIso F).hom.app E).comm n (n+1)
    change _ ≫ (normalized X(E)).d n (n+1) = _ at he
    rw [normalized_d] at he
    exact (sameKernel_step F E n (((restrictionIso F).hom.app E).f n x)).trans
      (congrArg (sameKernel F E (n+1)) (ConcreteCategory.congr_hom he x)))

/-- Paper: Complete (I.3.5.5.1), p. 107. Normalizing over R⟦h⟧ gives
the strict relative complex, naturally on all maps of smooth algebras. -/
def relativeNormalizationIso : relativeModules F ⋙ normalization (A) ≅ relativeComplex F :=
  (NatIso.ofComponents (F := relativeComplex F) (G := relativeModules F ⋙ normalization (A))
    (toNormalized F) (by
      intro E E' f
      ext n : 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have he := HomologicalComplex.congr_hom ((restrictionIso F).hom.naturality f) n
      refine (congrArg (sameKernel F E' n) (ConcreteCategory.congr_hom he x)).trans ?_
      apply Subtype.ext
      let y := ((restrictionIso F).hom.app E).f n x
      exact (normalization_map_val (Functor.whiskerRight ((expandedNerve F).map f)
        Taylor.underlying) n y).trans (normalization_map_val ((relativeModules F).map f)
          n (sameKernel F E n y)).symm)).symm

/-- On elements the inverse simply regards the original normalized component
as a member of the same joint kernel over the larger base. -/
theorem relativeNormalizationIso_inv_val (E : Sm) (n : ℕ)
    (x : ((relativeComplex F).obj E).X n) :
    (((relativeNormalizationIso F).inv.app E).f n x).val =
      (((restrictionIso F).hom.app E).f n x).val := by rfl

/-- The forward identification preserves every coefficient. -/
theorem relativeNormalizationIso_hom_val (E : Sm) (n : ℕ)
    (x : term Y(E) n) :
    (((restrictionIso F).hom.app E).f n (((relativeNormalizationIso F).hom.app E).f n x)).val =
      x.val := by
  rw [← relativeNormalizationIso_inv_val]
  exact congrArg Subtype.val (ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom ((relativeNormalizationIso F).app E).hom_inv_id n) x)

end

end Masullo.ADII.Scholze.RelativeTotal
