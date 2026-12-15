module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Cech
public import Masullo.PartI.Chapter3.Absolute.Frobenius.AffineCompletion
import StacksFrontier.RingTheory.AdicCompletion.HomCompletion
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete I.3.5.2.2. The final Frobenius square in the completed affine zigzag. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze
open CategoryTheory Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "P(" p ")" => Functor.mapHomologicalComplex (modulePrimeCompletion p) (ComplexShape.up ℕ)

variable {l : ℕ} {R : Type} [CommRing R] [Algebra S R]

private theorem factor_original (U : ToricPresentation l R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    lastArrow U A φ =
      (exists_finiteIdentification U).exists.choose.hom ≫ normalizeMap (liftMap U A φ) := by
  let e := (exists_finiteIdentification U).exists.choose
  let a := lastArrow U A φ
  let b := e.hom ≫ normalizeMap (liftMap U A φ)
  apply HomologicalComplex.hom_ext
  intro n
  have hf : ∀ x : normalizedCoeff U.cech n,
      let y := AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X n) x
      a.f n y = b.f n y := by
    intro x y
    apply Subtype.ext
    refine (lastArrow_apply_val U A φ n x).trans ?_
    exact ((normalizeMap_apply_val (liftMap U A φ) n (e.hom.f n y)).trans
      (congrArg ((liftMap U A φ).app ⦋n⦌) ((exists_finiteIdentification U).exists.choose_spec n x))).symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, hx⟩ := (U.termwise_h_complete (normalizedCochains U.cech) (Or.inl rfl) n).surjective y
  exact (congrArg (a.f n) hx.symm).trans ((hf x).trans (congrArg (b.f n) hx))

private theorem sub_hausdorff {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    (I : Ideal B) (hM : IsHausdorff I M) (N : Submodule B M) : IsHausdorff I N := by
  constructor
  intro x hx
  apply Subtype.ext
  apply hM.haus
  intro n
  have hm := (hx n).map N.subtype
  rw [Submodule.map_smul''] at hm
  exact SModEq.mono (Submodule.smul_mono le_rfl le_top) hm

private theorem separated_prime (p : Nat.Primes) (B : CommAlgCat.{0} Sh)
    {I : Ideal Sh} (hI : I.map (algebraMap Sh B) ≤ primeIdeal p B) :
    IsHausdorff I (primeCompletion p B) := by
  change IsHausdorff I (AdicCompletion (primeIdeal p B) B)
  exact IsHausdorff.of_map hI

private theorem p_separated (p : Nat.Primes) (A : SmoothZ) (n : ℕ) :
    IsHausdorff (Ideal.span {(p.val : Sh)}) ((normalize (completedCommon p A)).X n) := by
  let B := (common A).obj ⦋n⦌
  have hi : (Ideal.span {(p.val : Sh)}).map (algebraMap Sh B) ≤ primeIdeal p B := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  exact sub_hausdorff _ (separated_prime p B hi) (normalizedTerm (completedCommon p A) n)

private theorem p_ext (p : Nat.Primes) (A : SmoothZ)
    {C : CochainComplex (ModuleCat.{0} Sh) ℕ}
    {f g : (P(p)).obj C ⟶ normalize (completedCommon p A)}
    (he : ((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app C ≫ f =
          ((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app C ≫ g) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  have := p_separated p A n
  exact AdicCompletion.linearMap_ext_of (Submodule.fg_span_singleton (p.val : Sh))
    (M := C.X n) (N := (normalize (completedCommon p A)).X n) (f.f n).hom (g.f n).hom
    (fun m => ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he n) m)

private theorem conjugate_square {C : Type*} [Category* C] (σ : C ⥤ C)
    {X Y Z : C} (e : X ≅ Y) (l : X ⟶ Z) (f : Y ⟶ Z)
    (g : Y ⟶ σ.obj Y) (k : Z ⟶ σ.obj Z)
    (hl : l = e.hom ≫ f) (hf : f ≫ k = g ≫ σ.map f) :
    l ≫ k = (e.hom ≫ g ≫ σ.map e.inv) ≫ σ.map l := by
  rw [hl, Category.assoc, hf, Category.assoc, Category.assoc, ← σ.map_comp, e.inv_hom_id_assoc]

variable (p : Nat.Primes) (U : ToricPresentation l R)

/-- Paper: Proposition I.3.5.2.2, p. 101. The finite identification
followed by the completed lift agrees with the specified completed arrow. -/
theorem completedLastArrow_factor (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    lastArrowToCompletedCommon p U A φ = (completedFiniteIdentification p U).hom ≫
      normalizeMap (Functor.whiskerRight (liftMap U A φ) (primeCompletionFunctor p)) := by
  rw [← completed_liftMap_square, ← factor_original]
  apply p_ext p A
  exact (lastArrowToCompletedCommon_unit p U A φ).trans
    (AffineCompletion.comparison_unit p A (lastArrow U A φ)).symm

/-- Paper: Proposition I.3.5.2.2, p. 101. The affine Čech action in the
termwise p-completed model, transported from the completed coefficients. -/
def cechFrobenius :
    let Z := (P(p)).obj ((Hh).obj (normalizedCochains U.cech))
    let σ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
    Z ⟶ (σ.mapHomologicalComplex (.up ℕ)).obj Z :=
  let e := completedFiniteIdentification p U
  let σ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
  e.hom ≫ ToricCochains.normalizedMap p U ≫ (σ.mapHomologicalComplex (.up ℕ)).map e.inv

/-- The transported action is the one obtained by applying the normalized
map through the comparison with the finite presentation. -/
theorem cechFrobenius_formula :
    cechFrobenius p U = (completedFiniteIdentification p U).hom ≫
      ToricCochains.normalizedMap p U ≫
      ((ModuleCat.restrictScalars.{0} (qPow (p : ℕ))).mapHomologicalComplex (.up ℕ)).map
        (completedFiniteIdentification p U).inv := by
  rw [cechFrobenius]

/-- Paper: Proposition I.3.5.2.2, p. 101. The final square commutes
before localization. Both arrows use the specified completion units. -/
theorem cechFrobenius_lastArrow (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    let σ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
    let c := lastArrowToCompletedCommon p U A φ
    c ≫ (envelopeFrobenius p).normalizedMap A =
      cechFrobenius p U ≫ (σ.mapHomologicalComplex (.up ℕ)).map c := by
  intro σ c
  refine conjugate_square (σ.mapHomologicalComplex (.up ℕ)) (completedFiniteIdentification p U)
    c (normalizeMap (Functor.whiskerRight (liftMap U A φ) (primeCompletionFunctor p)))
    (ToricCochains.normalizedMap p U) ((envelopeFrobenius p).normalizedMap A)
    ?_ (ToricCochains.lift_square p U A φ)
  exact completedLastArrow_factor p U A φ

end Masullo.ADII.Scholze
