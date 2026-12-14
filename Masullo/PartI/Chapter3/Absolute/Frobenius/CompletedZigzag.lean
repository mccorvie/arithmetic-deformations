module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Unit
public import Masullo.PartI.Chapter3.Absolute.Frobenius.AffineCompletion

/-! Computing the completed comparison via the completed affine zigzag. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze
open CategoryTheory Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "P(" p ")" => Functor.mapHomologicalComplex (modulePrimeCompletion p) (ComplexShape.up ℕ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem completed_diagram {C D : Type*} [Category* C] [Category* D]
    (Q : C ⥤ D) (P : C ⥤ C) (u : 𝟭 C ⟶ P)
    {L K T Z Y Y' : C} (j : L ⟶ K) (a : K ⟶ T) (b : Z ⟶ T) (c : Z ⟶ Y)
    (v : Y ⟶ Y') (c' : P.obj Z ⟶ Y') (e : Q.obj L ⟶ Q.obj Y)
    (e' : Q.obj (P.obj L) ⟶ Q.obj Y') [Epi (Q.map b)] [IsIso (Q.map (P.map b))]
    (hc : u.app Z ≫ c' = c ≫ v)
    (he : ∃ m : Q.obj T ⟶ Q.obj Y, Q.map b ≫ m = Q.map c ∧
      e = Q.map j ≫ Q.map a ≫ m)
    (hu : Q.map (u.app L) ≫ e' = e ≫ Q.map v)
    (hi : Function.Injective (fun g : Q.obj (P.obj L) ⟶ Q.obj Y' => Q.map (u.app L) ≫ g)) :
    ∃ m' : Q.obj (P.obj T) ⟶ Q.obj Y',
      Q.map (P.map b) ≫ m' = Q.map c' ∧ e' = Q.map (P.map j) ≫ Q.map (P.map a) ≫ m' := by
  obtain ⟨m, hm, heq⟩ := he
  let m' := inv (Q.map (P.map b)) ≫ Q.map c'
  have hm' : Q.map (P.map b) ≫ m' = Q.map c' := IsIso.hom_inv_id_assoc _ _
  have nat {X W : C} (f : X ⟶ W) :
      Q.map (u.app X) ≫ Q.map (P.map f) = Q.map f ≫ Q.map (u.app W) := by
    rw [← Q.map_comp, ← Q.map_comp, ← u.naturality, Functor.id_map]
  have hT : Q.map (u.app T) ≫ m' = m ≫ Q.map v := by
    apply (cancel_epi (Q.map b)).mp
    rw [← Category.assoc, ← nat, Category.assoc, hm', ← Q.map_comp, hc,
      Q.map_comp, ← Category.assoc (Q.map b), hm]
  refine ⟨m', hm', hi ?_⟩
  change Q.map (u.app L) ≫ e' =
    Q.map (u.app L) ≫ Q.map (P.map j) ≫ Q.map (P.map a) ≫ m'
  rw [hu, heq, ← Category.assoc (Q.map (u.app L)), nat,
    Category.assoc (Q.map j) (Q.map (u.app K)),
    ← Category.assoc (Q.map (u.app K)), nat,
    Category.assoc (Q.map a) (Q.map (u.app T)), hT]
  simp only [Category.assoc]

private theorem derived_quasi_iso {X Y : CochainComplex (ModuleCat.{0} Sh) ℕ} (f : X ⟶ Y) :
    IsIso ((Qh).map f) ↔ QuasiIso f :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).trans
    (HomologicalComplex.quasiIso_extendMap_iff f _)

variable (p : Nat.Primes) {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]

/-- Paper: Proposition I.3.5.2.2, p. 101. The canonical completed equivalence
is the composite of the completed arrows of (I.3.2.4.1), using the completed
Čech comparison with the normalization of the levelwise completion. -/
theorem completedFramedEquiv_spec (F : FramedPresentation d k R)
    (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃ m : (Qh).obj ((P(p)).obj ((Hh).obj F.presentation.affineTotal)) ⟶
        (Qh).obj (normalize (completedCommon p A)),
      (Qh).map ((P(p)).map ((Hh).map F.presentation.iota)) ≫ m =
        (Qh).map (lastArrowToCompletedCommon p F.presentation A φ) ∧
      (completedFramedEquiv p F A φ).hom = (Qh).map ((P(p)).map ((Hh).map F.comparison)) ≫
        (Qh).map ((P(p)).map ((Hh).map F.presentation.eta)) ≫ m := by
  have := (derived_quasi_iso _).mpr F.presentation.quasiIso_iota_completedBase
  have := (derived_quasi_iso _).mpr (quasiIso_completed_iota p F.presentation)
  exact completed_diagram (Qh) (P(p)) ((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ))
    ((Hh).map F.comparison) ((Hh).map F.presentation.eta) ((Hh).map F.presentation.iota)
    (lastArrow F.presentation A φ) (normalizeMap (toCompletedCommon p A))
    (lastArrowToCompletedCommon p F.presentation A φ) (framedEquiv F A φ).hom
    (completedFramedEquiv p F A φ).hom (lastArrowToCompletedCommon_unit p F.presentation A φ)
    (framedEquiv_spec F A φ) (completedFramedEquiv_unit p F A φ)
    ((framed_derivedCompletion p F).2 _ (completedCommon_derivedCompletion p A).1).injective

end Masullo.ADII.Scholze
